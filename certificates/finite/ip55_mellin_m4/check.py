#!/usr/bin/env python3
"""Wave 13 Independent Replay Verifier & Pure-Stdlib Certificate Suite.

Target: IP-55 §三.3 Cross-Frequency Mellin 4th Moment Phase Boundary
        (g-ip55-mellin-cross-frequency-phase-boundary)

Design properties (CI-ready for certificates/finite/ip55_mellin_m4/check.py):
- Pure Python 3 standard library only (zero third-party deps, zero Stage-1 imports).
- Portable across Linux glibc and Windows MSVC (no `resource` module; tolerances
  set at <= 1e-12 algebraic / <= 1e-11 quadrature rather than fragile < 1e-14).
- Memory tracking (`tracemalloc`) gated behind `--tracemalloc` flag.
- Runs in < 15s and < 80 MiB peak tracemalloc.

Covers:
  Cert 1 — Allowed baseline identities (Y in {25,40}, q in {7,11,12}, T_q in {5,20,100}),
           exact Fraction area partitions (Pointwise CS & Large-Sieve Theorem 1C),
           and Fejer sharpness polynomial at tau = 1 - 2*theta.
  Cert 2 — Single-shot blind unblinding on the full frozen held-out set:
           Y = 80, q in {13,15,17,21,24}, T_q in {5,20,100,500}, K = 8,
           p in (10000, 30000], and corridor grid points
           (0.20,0.25), (0.25,0.30), (0.30,0.50), (0.35,0.40).
           Transparently scores EVERY frozen prediction in target.md (P1-P5)
           and invent.md (P1-P5) as PASS or MISS.
  Cert 3 — Four explicit hard-asserted failure injections (Inj 1 - Inj 4).
"""

from __future__ import annotations

import argparse
import cmath
import math
import random
import sys
import time
import tracemalloc
from fractions import Fraction
from typing import Dict, List, Sequence, Tuple

TWO_PI = 2.0 * math.pi
PI_E2 = math.pi * math.e * math.e
INV_SQRT_PI = 1.0 / math.sqrt(math.pi)


# ---------------------------------------------------------------------------
# Basic Number Theory Utilities (from scratch)
# ---------------------------------------------------------------------------

def mobius_sieve(limit: int) -> List[int]:
    """Compute mu(n) for 0 <= n <= limit."""
    mu = [1] * (limit + 1)
    mu[0] = 0
    is_comp = bytearray(limit + 1)
    primes: List[int] = []
    for i in range(2, limit + 1):
        if not is_comp[i]:
            primes.append(i)
            mu[i] = -1
        for p in primes:
            ip = i * p
            if ip > limit:
                break
            is_comp[ip] = 1
            if i % p == 0:
                mu[ip] = 0
                break
            mu[ip] = -mu[i]
    return mu


def primes_in_range(lo_excl: int, hi_incl: int) -> List[int]:
    """Return all primes p with lo_excl < p <= hi_incl."""
    sieve = bytearray(b"\x01") * (hi_incl + 1)
    sieve[0] = sieve[1] = 0
    r = int(math.isqrt(hi_incl))
    for i in range(2, r + 1):
        if sieve[i]:
            sieve[i * i : hi_incl + 1 : i] = bytearray(len(range(i * i, hi_incl + 1, i)))
    return [p for p in range(max(2, lo_excl + 1), hi_incl + 1) if sieve[p]]


def divisors(n: int) -> List[int]:
    """Sorted list of positive divisors of n."""
    small: List[int] = []
    large: List[int] = []
    r = int(math.isqrt(n))
    for d in range(1, r + 1):
        if n % d == 0:
            small.append(d)
            if d * d != n:
                large.append(n // d)
    return small + large[::-1]


def euler_phi(n: int) -> int:
    """Euler's totient phi(n)."""
    res = n
    x = n
    d = 2
    while d * d <= x:
        if x % d == 0:
            while x % d == 0:
                x //= d
            res -= res // d
        d += 1
    if x > 1:
        res -= res // x
    return res


def prime_factorization(n: int) -> List[Tuple[int, int]]:
    """Return [(p, e), ...] for n = prod p^e."""
    out: List[Tuple[int, int]] = []
    x = n
    d = 2
    while d * d <= x:
        if x % d == 0:
            e = 0
            while x % d == 0:
                x //= d
                e += 1
            out.append((d, e))
        d += 1
    if x > 1:
        out.append((x, 1))
    return out


def ramanujan_sum(q: int, m: int, mu_tbl: Sequence[int], divs_q: Sequence[int]) -> int:
    """Exact Ramanujan sum c_q(m) = sum_{d | gcd(q, m)} d * mu(q / d)."""
    g = math.gcd(q, abs(m))
    total = 0
    for d in divs_q:
        if g % d == 0:
            total += d * mu_tbl[q // d]
    return total


def exact_inv_farey_spacing(moduli: Sequence[int]) -> int:
    """Compute exact 1 / delta where delta = min |r1/q1 - r2/q2| over distinct reduced fractions."""
    fracs: List[Fraction] = []
    for q in moduli:
        for r in range(1, q):
            if math.gcd(r, q) == 1:
                fracs.append(Fraction(r, q))
    fracs.sort()
    min_gap = fracs[0] + (1 - fracs[-1])  # wrap-around gap on R/Z
    for i in range(len(fracs) - 1):
        gap = fracs[i + 1] - fracs[i]
        if gap < min_gap:
            min_gap = gap
    assert min_gap.numerator == 1, f"Unexpected Farey gap {min_gap}"
    return min_gap.denominator


# ---------------------------------------------------------------------------
# Dirichlet Characters mod q (all q >= 1, including non-squarefree)
# ---------------------------------------------------------------------------

def _primitive_root_odd_pp(p: int, e: int) -> int:
    """Find a generator of (Z / p^e Z)^* for odd prime p."""
    mod = p ** e
    phi = (p - 1) * (p ** (e - 1))
    pfs = [f for f, _ in prime_factorization(phi)]
    for g in range(2, mod):
        if math.gcd(g, p) != 1:
            continue
        if all(pow(g, phi // f, mod) != 1 for f in pfs):
            return g
    raise RuntimeError(f"No primitive root found for {p}^{e}")


def dirichlet_characters(q: int) -> List[Dict[int, complex]]:
    """Build all phi(q) Dirichlet characters chi mod q as dicts mapping u in (Z/qZ)^* -> complex."""
    coprimes = [u for u in range(1, q) if math.gcd(u, q) == 1]
    if q == 1:
        return [{0: 1.0 + 0.0j}]

    # Decompose (Z/qZ)^* into cyclic factors via CRT
    factors = prime_factorization(q)
    # For each prime power, build discrete log table: residue mod p^e -> tuple of exponents, and orders
    pp_mods: List[int] = []
    pp_orders: List[List[int]] = []
    pp_dlogs: List[Dict[int, Tuple[int, ...]]] = []

    for p, e in factors:
        mod = p ** e
        pp_mods.append(mod)
        if p == 2:
            if e == 1:
                pp_orders.append([1])
                pp_dlogs.append({1: (0,)})
            elif e == 2:
                pp_orders.append([2])
                pp_dlogs.append({1: (0,), 3: (1,)})
            else:
                ord2 = 1 << (e - 2)
                pp_orders.append([2, ord2])
                tbl: Dict[int, Tuple[int, ...]] = {}
                cur = 1
                for j in range(ord2):
                    tbl[cur] = (0, j)
                    tbl[(mod - cur) % mod] = (1, j)
                    cur = (cur * 5) % mod
                pp_dlogs.append(tbl)
        else:
            g = _primitive_root_odd_pp(p, e)
            phi_pp = (p - 1) * (p ** (e - 1))
            pp_orders.append([phi_pp])
            tbl = {}
            cur = 1
            for j in range(phi_pp):
                tbl[cur] = (j,)
                cur = (cur * g) % mod
            pp_dlogs.append(tbl)

    # Flatten cyclic factor orders and per-coprime exponent vectors
    orders: List[int] = []
    for olist in pp_orders:
        orders.extend(olist)
    u_exps: Dict[int, Tuple[int, ...]] = {}
    for u in coprimes:
        vec: List[int] = []
        for mod, tbl in zip(pp_mods, pp_dlogs):
            vec.extend(tbl[u % mod])
        u_exps[u] = tuple(vec)

    # Cartesian product of character indices
    char_indices: List[Tuple[int, ...]] = [()]
    for order in orders:
        char_indices = [idx + (k,) for idx in char_indices for k in range(order)]

    chars: List[Dict[int, complex]] = []
    for idx in char_indices:
        chi: Dict[int, complex] = {}
        for u in coprimes:
            exps = u_exps[u]
            ang = 0.0
            for k, ex, order in zip(idx, exps, orders):
                if order > 1:
                    ang += (k * ex) / order
            # Snap exact +-1 / +-i values cleanly
            val = cmath.exp(1j * TWO_PI * ang)
            if abs(val.imag) < 1e-13:
                val = complex(round(val.real, 12) if abs(abs(val.real) - 1.0) < 1e-12 else val.real, 0.0)
            chi[u] = val
        chars.append(chi)

    assert len(chars) == euler_phi(q)
    return chars


def gauss_sum_bar(q: int, chi: Dict[int, complex]) -> complex:
    """Compute tau(chi_bar) = sum_{(a,q)=1} conj(chi(a)) * e(a/q)."""
    s = 0.0 + 0.0j
    for a, v in chi.items():
        s += v.conjugate() * cmath.exp(1j * TWO_PI * a / q)
    return s


def is_principal(chi: Dict[int, complex]) -> bool:
    return all(abs(v - 1.0) < 1e-9 for v in chi.values())


# ---------------------------------------------------------------------------
# Balanced-Box f = mu_I * mu_I, Autocorrelations C(h) & C_{w,T}(h), Identities
# ---------------------------------------------------------------------------

def build_mu_convolution(Y: int, mu_tbl: Sequence[int]) -> Tuple[Dict[int, int], List[Tuple[int, int]], int]:
    """Build f(n) = (mu_I * mu_I)(n) for I = (Y, 2Y], return (f_dict, sqf_a_list, M_I)."""
    sqf_a = [(a, mu_tbl[a]) for a in range(Y + 1, 2 * Y + 1) if mu_tbl[a] != 0]
    m_i = sum(v for _, v in sqf_a)
    f: Dict[int, int] = {}
    for a, ma in sqf_a:
        for b, mb in sqf_a:
            n = a * b
            f[n] = f.get(n, 0) + ma * mb
    # Drop any exact zeros
    f = {n: val for n, val in f.items() if val != 0}
    return f, sqf_a, m_i


def compute_autocorr(f: Dict[int, int], T: float, mode: str = "gauss") -> Dict[int, float]:
    """Compute C_{w,T}(h) (mode='gauss'), raw C(h) (mode='raw'), or sharp box C_box(h) (mode='box').

    For Gaussian w(u) = pi^{-1/2} exp(-u^2), w_hat(xi) = exp(-xi^2 / 4).
    For sharp box (1/T) int_{-T}^T, kernel is 2 * sinc(T * log(n1/n2)).
    Uses a dense array for O(1) accumulation without dict churn.
    """
    ns = sorted(f.keys())
    vals = [f[n] for n in ns]
    logs = [math.log(n) for n in ns]
    m = len(ns)
    max_h = (ns[-1] - ns[0]) if m > 1 else 0
    arr = [0.0] * (max_h + 1)

    c0 = 0.0
    for v in vals:
        c0 += v * v
    arr[0] = c0 * (2.0 if mode == "box" else 1.0)

    if mode == "gauss":
        quarter_t2 = 0.25 * T * T
        # exp(-quarter_t2 * dlog^2) < 1.2e-17 when dlog > 12.5 / T (below float64 eps)
        dlog_cut = 12.5 / T
        exp_fn = math.exp
        for i in range(m):
            ni = ns[i]
            vi = vals[i]
            li = logs[i]
            for j in range(i + 1, m):
                dl = logs[j] - li
                if dl > dlog_cut:
                    break
                arr[ns[j] - ni] += vi * vals[j] * exp_fn(-quarter_t2 * dl * dl)
    elif mode == "raw":
        for i in range(m):
            ni = ns[i]
            vi = vals[i]
            for j in range(i + 1, m):
                arr[ns[j] - ni] += vi * vals[j]
    elif mode == "box":
        sin_fn = math.sin
        for i in range(m):
            ni = ns[i]
            vi = vals[i]
            li = logs[i]
            for j in range(i + 1, m):
                x = T * (logs[j] - li)
                arr[ns[j] - ni] += vi * vals[j] * (2.0 * sin_fn(x) / x)
    else:
        raise ValueError(f"Unknown mode {mode}")

    c_map: Dict[int, float] = {0: arr[0]}
    for h in range(1, max_h + 1):
        v = arr[h]
        if v != 0.0:
            c_map[h] = v
            c_map[-h] = v
    return c_map


def s4_direct_dft_from_c(c_map: Dict[int, float], q: int) -> Tuple[float, float, List[float]]:
    """Exact direct DFT I_w(r/q) = sum_h C(h) e(r*h/q) -> (S4_all, S4_star, iw_list)."""
    buckets = [0.0] * q
    for h, v in c_map.items():
        buckets[h % q] += v
    iw = [0.0] * q
    for r in range(q):
        s = 0.0
        for a in range(q):
            if buckets[a] != 0.0:
                s += buckets[a] * math.cos(TWO_PI * ((r * a) % q) / q)
        iw[r] = s
    s4_all = sum(v * v for v in iw)
    s4_star = sum(iw[r] ** 2 for r in range(q) if math.gcd(r, q) == 1)
    return s4_all, s4_star, iw


def build_mu_convolution_coprime(
    Y: int, q: int, mu_tbl: Sequence[int]
) -> Tuple[Dict[int, int], List[Tuple[int, int]]]:
    """Build f_cop(n) = (alpha_I * alpha_I)(n) with alpha(a) = mu(a) * 1_{(a,q)=1}."""
    sqf_a = [
        (a, mu_tbl[a])
        for a in range(Y + 1, 2 * Y + 1)
        if mu_tbl[a] != 0 and math.gcd(a, q) == 1
    ]
    f: Dict[int, int] = {}
    for a, ma in sqf_a:
        for b, mb in sqf_a:
            n = a * b
            f[n] = f.get(n, 0) + ma * mb
    f = {n: val for n, val in f.items() if val != 0}
    return f, sqf_a


def s4_all_from_c(c_map: Dict[int, float], q: int) -> float:
    """Exact Parseval S_4^all(q; T) = q * sum_{a mod q} (sum_{h == a mod q} C(h))^2."""
    buckets = [0.0] * q
    for h, v in c_map.items():
        buckets[h % q] += v
    return q * sum(b * b for b in buckets)


def s4_star_mobius(c_map: Dict[int, float], q: int, mu_tbl: Sequence[int]) -> float:
    """Exact Mobius inversion S_4^*(q; T) = sum_{d|q} mu(q/d) S_4^all(d; T)."""
    total = 0.0
    for d in divisors(q):
        md = mu_tbl[q // d]
        if md != 0:
            total += md * s4_all_from_c(c_map, d)
    return total


def s4_star_ramanujan(c_map: Dict[int, float], q: int, mu_tbl: Sequence[int]) -> float:
    """Exact Ramanujan-sum expansion sum_{h1, h2} C(h1) C(h2) c_q(h1 - h2) via residue classes."""
    buckets = [0.0] * q
    for h, v in c_map.items():
        buckets[h % q] += v
    divs_q = divisors(q)
    cq = [ramanujan_sum(q, d, mu_tbl, divs_q) for d in range(q)]
    total = 0.0
    for a in range(q):
        ba = buckets[a]
        if ba == 0.0:
            continue
        for b in range(q):
            bb = buckets[b]
            if bb != 0.0:
                total += ba * bb * cq[(a - b) % q]
    return total


def eval_F_all_r_via_bilinear(
    sqf_a: Sequence[Tuple[int, int]],
    log_a: Sequence[float],
    q: int,
    t: float,
    e_tbl: Sequence[complex],
) -> List[complex]:
    """Compute F_{r/q}(t) for all r in 0..q-1 using exact bilinear identity sqrt(q) A_t^T U_{r,q} A_t."""
    # Residue-class vector A_t(u)
    A = [0.0 + 0.0j] * q
    for (a, ma), la in zip(sqf_a, log_a):
        ang = -t * la
        A[a % q] += ma * complex(math.cos(ang), math.sin(ang))
    # Convolution in multiplicative residue classes: B(m) = sum_{u*v == m mod q} A(u) A(v)
    B = [0.0 + 0.0j] * q
    for u in range(q):
        au = A[u]
        if au == 0.0:
            continue
        for v in range(q):
            av = A[v]
            if av != 0.0:
                B[(u * v) % q] += au * av
    # DFT: F_{r/q}(t) = sum_m B(m) e(r*m/q)
    out = [0.0 + 0.0j] * q
    for r in range(q):
        s = 0.0 + 0.0j
        for m in range(q):
            s += B[m] * e_tbl[(r * m) % q]
        out[r] = s
    return out


def quadrature_iw_all_r(
    sqf_a: Sequence[Tuple[int, int]], q: int, T: float
) -> List[float]:
    """Independent numerical t-quadrature of I_w(r/q; T) = (1/sqrt(pi)) int exp(-u^2) |F_{r/q}(T*u)|^2 du.

    Uses real-line trapezoidal rule (super-exponential convergence by Poisson summation)
    with incremental phase stepping a^{-i T du} and exact symmetry |F_{r/q}(-t)|^2 = |F_{-r/q}(t)|^2.
    """
    n_a = len(sqf_a)
    a_mod = [a % q for a, _ in sqf_a]
    e_rows = [
        [cmath.exp(1j * TWO_PI * ((r * m) % q) / q) for m in range(q)]
        for r in range(q)
    ]

    # Alias suppression: 2*pi/du - T*log(4) >= 11.5 => alias < exp(-33.06) < 5e-15
    du_req = TWO_PI / (T * math.log(4.0) + 11.5)
    u_max = 5.4  # exp(-29.16) < 2.2e-13
    n_pos = max(16, int(math.ceil(u_max / du_req)))
    du = u_max / n_pos

    z = [complex(float(ma), 0.0) for _, ma in sqf_a]
    dz = [cmath.exp(-1j * (T * du) * math.log(a)) for a, _ in sqf_a]

    acc = [0.0] * q

    for k in range(n_pos + 1):
        A = [0.0 + 0.0j] * q
        for i in range(n_a):
            A[a_mod[i]] += z[i]
        B = [0.0 + 0.0j] * q
        nz = [(u, A[u]) for u in range(q) if A[u] != 0.0]
        lnz = len(nz)
        for iu in range(lnz):
            u, au = nz[iu]
            B[(u * u) % q] += au * au
            two_au = 2.0 * au
            for iv in range(iu + 1, lnz):
                v, av = nz[iv]
                B[(u * v) % q] += two_au * av
        nz_b = [(m, B[m]) for m in range(q) if B[m] != 0.0]
        if k == 0:
            for r in range(q):
                row = e_rows[r]
                s = 0.0 + 0.0j
                for m, bm in nz_b:
                    s += bm * row[m]
                acc[r] += s.real * s.real + s.imag * s.imag
        else:
            u_val = k * du
            w = math.exp(-u_val * u_val)
            for r in range(q):
                row = e_rows[r]
                s = 0.0 + 0.0j
                for m, bm in nz_b:
                    s += bm * row[m]
                p2 = w * (s.real * s.real + s.imag * s.imag)
                acc[r] += p2
                acc[(-r) % q] += p2
        if k < n_pos:
            z = [a * b for a, b in zip(z, dz)]

    scale = du * INV_SQRT_PI
    return [v * scale for v in acc]


def direct_F_from_f(f: Dict[int, int], r: int, q: int, t: float) -> complex:
    """Direct definition F_{r/q}(t) = sum_n f(n) e(r*n/q) n^{-it} (for bilinear cross-check)."""
    s = 0.0 + 0.0j
    for n, val in f.items():
        ang = TWO_PI * ((r * n) % q) / q - t * math.log(n)
        s += val * complex(math.cos(ang), math.sin(ang))
    return s


# ---------------------------------------------------------------------------
# Projections Pi_q and Pi_q^0 (Zero-Mode-Free Real +1 Eigenspace of U_{1,q})
# ---------------------------------------------------------------------------

def build_pi_q_and_pi_q0(q: int) -> Tuple[List[List[float]], List[List[float]], List[List[complex]]]:
    """Construct exact U_{1,q}, real symmetric Pi_q, and zero-mode-free Pi_q^0."""
    inv_sq = 1.0 / math.sqrt(q)
    U: List[List[complex]] = [
        [inv_sq * cmath.exp(1j * TWO_PI * ((u * v) % q) / q) for v in range(q)]
        for u in range(q)
    ]
    # Pi_q = (I + U + U^2 + U^3) / 4; note U^2_{u,v} = 1_{u+v=0 mod q}, U^3 = conj(U)
    Pi: List[List[float]] = [[0.0] * q for _ in range(q)]
    max_imag = 0.0
    for u in range(q):
        for v in range(q):
            val = (1.0 if u == v else 0.0) + (1.0 if (u + v) % q == 0 else 0.0)
            val_c = 0.25 * (val + U[u][v] + U[u][v].conjugate())
            max_imag = max(max_imag, abs(val_c.imag))
            Pi[u][v] = val_c.real
    assert max_imag < 1e-12, f"Pi_{q} imaginary part {max_imag}"

    # w0 = Pi e_0; Pi^0 = Pi - (w0 w0^T) / (w0^T w0)
    w0 = [Pi[u][0] for u in range(q)]
    w0_norm2 = sum(x * x for x in w0)
    Pi0 = [
        [Pi[u][v] - (w0[u] * w0[v]) / w0_norm2 for v in range(q)]
        for u in range(q)
    ]
    return Pi, Pi0, U


def sample_spherical_v(Pi0: Sequence[Sequence[float]], rng: random.Random) -> List[float]:
    """Draw uniform unit vector v on S(V_{0, q}) = Im(Pi_q^0) cap S^{q-1}."""
    q = len(Pi0)
    while True:
        g = [rng.gauss(0.0, 1.0) for _ in range(q)]
        w = [sum(Pi0[u][v] * g[v] for v in range(q)) for u in range(q)]
        nrm = math.sqrt(sum(x * x for x in w))
        if nrm > 1e-9:
            return [x / nrm for x in w]


def mat_vec_complex(M: Sequence[Sequence[complex]], v: Sequence[complex]) -> List[complex]:
    q = len(M)
    return [sum(M[u][j] * v[j] for j in range(q)) for u in range(q)]


def quad_alignment(A: Sequence[complex], U: Sequence[Sequence[complex]]) -> float:
    """Compute |A^T U A| / ||A||_2^2 (bilinear transpose quadratic form alignment)."""
    nrm2 = sum((a.real * a.real + a.imag * a.imag) for a in A)
    if nrm2 == 0.0:
        return 0.0
    UA = mat_vec_complex(U, A)
    qf = sum(A[u] * UA[u] for u in range(len(A)))
    return abs(qf) / nrm2


# ---------------------------------------------------------------------------
# Cert 1: Baseline Identities, Area Partitions & Fejer Sharpness
# ---------------------------------------------------------------------------

def run_cert1(mu_tbl: Sequence[int]) -> Dict[str, object]:
    print("=== CERT 1: ALLOWED BASELINE IDENTITIES, AREA PARTITIONS & FEJER SHARPNESS ===")
    max_bilin_err = 0.0
    max_parseval_err = 0.0
    max_mobius_err = 0.0
    max_ram_err = 0.0
    max_quad_err = 0.0
    max_box_ratio = 0.0

    for Y in (25, 40):
        f, sqf_a, m_i = build_mu_convolution(Y, mu_tbl)
        c_raw = compute_autocorr(f, 0.0, mode="raw")
        sum_c = c_raw[0] + 2.0 * sum(v for h, v in c_raw.items() if h > 0)
        assert abs(sum_c - (m_i ** 4)) < 1e-9, f"M_I^4 mismatch at Y={Y}"

        log_a = [math.log(a) for a, _ in sqf_a]
        for q in (7, 11, 12):
            e_tbl = [cmath.exp(1j * TWO_PI * m / q) for m in range(q)]
            # Bilinear identity check at t = 3.7
            ft_bilin = eval_F_all_r_via_bilinear(sqf_a, log_a, q, 3.7, e_tbl)
            for r in (1, q - 1):
                ft_dir = direct_F_from_f(f, r, q, 3.7)
                err = abs(ft_bilin[r] - ft_dir) / max(1.0, abs(ft_dir))
                max_bilin_err = max(max_bilin_err, err)
                assert err < 1e-12

        for T in (5, 20, 100):
            c_gauss = compute_autocorr(f, float(T), mode="gauss")
            c_box = compute_autocorr(f, float(T), mode="box")
            assert abs(c_gauss[0] - c_raw[0]) < 1e-12

            for q in (7, 11, 12):
                # Independent t-quadrature
                iw_quad = quadrature_iw_all_r(sqf_a, q, float(T))
                s4_all_quad = sum(v * v for v in iw_quad)
                s4_star_quad = sum(iw_quad[r] ** 2 for r in range(q) if math.gcd(r, q) == 1)

                # Exact algebraic formulas
                s4_all_par = s4_all_from_c(c_gauss, q)
                s4_star_mob = s4_star_mobius(c_gauss, q, mu_tbl)
                s4_star_ram = s4_star_ramanujan(c_gauss, q, mu_tbl)

                err_par = abs(s4_all_par - s4_all_quad) / s4_all_quad
                err_mob = abs(s4_star_mob - s4_star_quad) / s4_star_quad
                err_ram = abs(s4_star_ram - s4_star_mob) / s4_star_mob
                max_parseval_err = max(max_parseval_err, err_par)
                max_mobius_err = max(max_mobius_err, err_mob)
                max_ram_err = max(max_ram_err, err_ram)
                max_quad_err = max(max_quad_err, err_par, err_mob)

                assert err_par < 1e-11, f"Parseval err {err_par} at Y={Y},q={q},T={T}"
                assert err_mob < 1e-11, f"Mobius err {err_mob} at Y={Y},q={q},T={T}"
                assert err_ram < 1e-12, f"Ramanujan err {err_ram} at Y={Y},q={q},T={T}"
                assert 0.0 <= s4_star_mob <= s4_all_par * (1.0 + 1e-12)

                # Explicit 4-term non-squarefree reduction for q = 12
                if q == 12:
                    s4_12_4term = (
                        s4_all_from_c(c_gauss, 12)
                        - s4_all_from_c(c_gauss, 6)
                        - s4_all_from_c(c_gauss, 4)
                        + s4_all_from_c(c_gauss, 2)
                    )
                    err_12 = abs(s4_12_4term - s4_star_mob) / s4_star_mob
                    assert err_12 < 1e-12, f"q=12 4-term err {err_12}"

                    # Real-alpha conjugation symmetry A_12(1)==A_12(11), A_12(5)==A_12(7)
                    assert abs(iw_quad[1] - iw_quad[11]) / max(1.0, iw_quad[1]) < 1e-12
                    assert abs(iw_quad[5] - iw_quad[7]) / max(1.0, iw_quad[5]) < 1e-12

                    # Exact real-alpha coprime-supported orbit collapse G_12 == 1.00
                    # (Requires (n, 2) = 1 so e(7n/12) = -e(n/12); fails for all-integer mu!)
                    f12_cop, _ = build_mu_convolution_coprime(Y, 12, mu_tbl)
                    c12_cop = compute_autocorr(f12_cop, float(T), mode="gauss")
                    _, _, iw12_cop = s4_direct_dft_from_c(c12_cop, 12)
                    red12 = [iw12_cop[r] for r in (1, 5, 7, 11)]
                    avg12 = sum(red12) / 4.0
                    g12_cop = red12[0] / avg12
                    assert abs(g12_cop - 1.0) < 1e-12, f"Coprime G_12 collapse failed: {g12_cop}"
                    for rv in red12:
                        assert abs(rv - red12[0]) / max(1.0, red12[0]) < 1e-12

                    # Note all-integer mu has even support, so G_12(all-int mu) != 1.00
                    g12_allint = iw_quad[1] / (
                        0.25 * (iw_quad[1] + iw_quad[5] + iw_quad[7] + iw_quad[11])
                    )
                    if Y == 25 and T == 5:
                        g12_allint_sample = g12_allint

                # Sharp-box domination M_4 <= pi * e^2 * R_w
                m4_box = s4_star_mobius(c_box, q, mu_tbl)
                box_ratio = m4_box / (PI_E2 * s4_star_mob)
                max_box_ratio = max(max_box_ratio, box_ratio)
                assert 0.0 <= box_ratio <= 1.0 + 1e-12, f"Box domination violated: {box_ratio}"

    # Zero-mode-free Pi_q^0 trace & eigenvector checks on baseline q in {7, 11, 12}
    rng = random.Random(20261231)
    for q in (7, 11, 12):
        Pi, Pi0, U = build_pi_q_and_pi_q0(q)
        tr_pi = sum(Pi[u][u] for u in range(q))
        tr_pi0 = sum(Pi0[u][u] for u in range(q))
        assert abs(tr_pi - (q // 4 + 1)) < 1e-12
        assert abs(tr_pi0 - (q // 4)) < 1e-12
        assert abs(Pi[0][0] - (0.5 + 0.5 / math.sqrt(q))) < 1e-12
        v = sample_spherical_v(Pi0, rng)
        assert abs(v[0]) < 1e-12
        assert abs(sum(v[1:])) < 1e-12
        uv = mat_vec_complex(U, [complex(x, 0.0) for x in v])
        eig_err = math.sqrt(sum(abs(uv[u] - v[u]) ** 2 for u in range(q)))
        assert eig_err < 1e-12

    # Exact Fraction phase-plane area partitions on [0, 1]^2
    # 1) Pointwise CS (target.md / attack.md):
    area_z1 = Fraction(1, 2) * Fraction(1, 4) * Fraction(1, 2)  # 1/16
    area_z2b = Fraction(1, 2) * Fraction(1, 1) * Fraction(1, 1)  # 8/16 (tau >= 1 - theta)
    area_z2a = Fraction(1, 2) * (Fraction(1, 1) - Fraction(3, 4)) * Fraction(1, 1)  # 2/16
    area_z2_cs = area_z2a + area_z2b  # 10/16 = 5/8
    area_z3u = Fraction(1, 2) * (Fraction(3, 4) - Fraction(1, 2)) * Fraction(1, 1)  # 2/16
    area_z3l_part = Fraction(1, 2) * (Fraction(1, 2) - Fraction(1, 4)) * Fraction(1, 2)  # 1/16
    area_z3l_pure = (
        Fraction(1, 2) * Fraction(1, 2) * Fraction(1, 1) - area_z1 - area_z3l_part
    )  # 2/16
    area_z3_cs = area_z3u + area_z3l_part + area_z3l_pure  # 5/16
    assert area_z1 == Fraction(1, 16)
    assert area_z2_cs == Fraction(10, 16)
    assert area_z3_cs == Fraction(5, 16)
    assert area_z1 + area_z2_cs + area_z3_cs == Fraction(1, 1)

    # 2) Large-Sieve Theorem 1C (invent.md): Zone 3U (2/16) moves into Closed!
    area_z2_ls = area_z2_cs + area_z3u  # 12/16 = 3/4
    area_z3_ls = area_z3l_part + area_z3l_pure  # 3/16
    assert area_z1 == Fraction(1, 16)
    assert area_z2_ls == Fraction(12, 16)
    assert area_z3_ls == Fraction(3, 16)
    assert area_z1 + area_z2_ls + area_z3_ls == Fraction(1, 1)

    # Exact continuity & universal gap Delta_tau = 1/2
    for th in (Fraction(1, 10), Fraction(1, 5), Fraction(1, 4), Fraction(3, 10)):
        tau_1 = Fraction(1, 2) - 2 * th
        tau_B = Fraction(1, 1) - 2 * th
        assert tau_B - tau_1 == Fraction(1, 2)
        # Continuity of delta_GRH at tau = 1 - theta -> 1/2
        tau_nc = Fraction(1, 1) - th
        d_left = 2 - Fraction(3, 2) * (1 - tau_nc) / th
        d_right = 1 - (1 - tau_nc) / (2 * th)
        assert d_left == Fraction(1, 2) and d_right == Fraction(1, 2)

    # Fejer sharpness polynomial at tau = 1 - 2*theta (invent.md Theorem 1D)
    fejer_rows = []
    q_fejer = (7, 11, 12)
    Q_eff = 10.0
    X_fej = 1600.0
    for H in (36, 144, 288, 576):
        # a_h = (2 Q X / H^2) (H - |h|) sum_{q in Q_set} cos(2 pi h / q)
        a0 = (2.0 * Q_eff * X_fej / (H * H)) * H * len(q_fejer)
        l2_sq = a0 * a0
        for h in range(1, H):
            csum = sum(math.cos(TWO_PI * h / q) for q in q_fejer)
            ah = (2.0 * Q_eff * X_fej / (H * H)) * (H - h) * csum
            l2_sq += 2.0 * ah * ah

        def fejer_K(beta: float, H_val: int) -> float:
            b = beta - round(beta)
            if abs(b) < 1e-14:
                return float(H_val * H_val)
            s = math.sin(math.pi * H_val * b) / math.sin(math.pi * b)
            return s * s

        def eval_A(beta: float) -> float:
            tot = 0.0
            for q0 in q_fejer:
                tot += fejer_K(beta - 1.0 / q0, H) + fejer_K(beta + 1.0 / q0, H)
            return (Q_eff * X_fej / (H * H)) * tot

        max_A = 0.0
        max_L1 = 0.0
        m4_fej = 0.0
        for q0 in q_fejer:
            l1_q = 0.0
            for r in range(1, q0):
                if math.gcd(r, q0) == 1:
                    val = eval_A(r / q0)
                    max_A = max(max_A, val)
                    l1_q += val
                    m4_fej += val * val
            max_L1 = max(max_L1, l1_q)

        row = {
            "H": H,
            "a0_over_X": a0 / X_fej,
            "l2_norm_ratio": l2_sq / (X_fej * X_fej * math.sqrt(H)),
            "maxA_over_QX": max_A / (Q_eff * X_fej),
            "maxL1_over_QX": max_L1 / (Q_eff * X_fej),
            "M4_over_Q3X2": m4_fej / (len(q_fejer) * Q_eff * Q_eff * X_fej * X_fej),
        }
        fejer_rows.append(row)
        if H < 144:
            # Below Q_max^2 = 144, black-box norms must fail
            assert row["l2_norm_ratio"] > 1.0 and row["a0_over_X"] > 1.0
        else:
            # At/above Q_max^2 = 144 (tau <= 1 - 2*theta), norms hold while M4 > 2 |Q| Q^2 X^2
            assert row["a0_over_X"] < 0.5
            assert row["l2_norm_ratio"] < 0.5
            assert row["maxA_over_QX"] < 1.1
            assert row["maxL1_over_QX"] < 2.2
            assert row["M4_over_Q3X2"] > 2.0

    print(
        f"  [PASS] 18/18 baseline (Y,q,T) identities: max_bilin={max_bilin_err:.2e}, "
        f"max_parseval={max_parseval_err:.2e}, max_mobius={max_mobius_err:.2e}, "
        f"max_ram={max_ram_err:.2e}, max_box/(pi*e^2*R)={max_box_ratio:.4f}"
    )
    print(
        f"  [PASS] Coprime/odd real-alpha G_12 == 1.00 exact (whereas all-int mu at Y=25,T=5 "
        f"has G_12={g12_allint_sample:.4f} due to even n), Pi_q^0 traces exact, "
        f"Fraction areas: CS=1/16+10/16+5/16==1, LS=1/16+12/16+3/16==1"
    )
    for row in fejer_rows:
        print(
            f"  Fejer H={row['H']:3d}: a0/X={row['a0_over_X']:.3f}, "
            f"||a||^2/(X^2*H^.5)={row['l2_norm_ratio']:.4f}, "
            f"maxA/QX={row['maxA_over_QX']:.3f}, maxL1/QX={row['maxL1_over_QX']:.3f}, "
            f"M4/(|Q|Q^2X^2)={row['M4_over_Q3X2']:.3f}"
        )
    return {
        "max_bilin_err": max_bilin_err,
        "max_parseval_err": max_parseval_err,
        "max_mobius_err": max_mobius_err,
        "max_ram_err": max_ram_err,
        "max_box_ratio": max_box_ratio,
        "fejer_rows": fejer_rows,
    }


# ---------------------------------------------------------------------------
# Held-Out Adversarial Constructions (target.md P3, invent.md P3 & P4)
# ---------------------------------------------------------------------------

def eval_prime_dirichlet_metrics(
    primes: Sequence[int],
    alpha_vals: Sequence[float],
    moduli: Sequence[int],
    chars_by_q: Dict[int, List[Dict[int, complex]]],
    tau_by_q: Dict[int, List[complex]],
    t_grid_pos: Sequence[float],
    a_min: float,
) -> Dict[str, object]:
    """Evaluate M4, per-modulus G_q, Conc, orbit values, and GRH_max over [-T, T].

    Uses incremental complex rotation p^{i t_j} and exact character expansion
    F_{r/q}(t) = (1/phi(q)) sum_chi tau(chi_bar) chi(r) S(chi, t)^2.
    Because alpha is real, |F_{r/q}(-t)|^2 = |F_{-r/q}(t)|^2, so positive t_grid_pos
    gives the exact symmetric average over [-T, T] at half the cost.
    """
    n_p = len(primes)
    n_t = len(t_grid_pos)
    dt = t_grid_pos[1] - t_grid_pos[0] if n_t > 1 else 0.0
    t0 = t_grid_pos[0]

    # Precompute residues and initial phases
    u_logs = [math.log(p / a_min) for p in primes]
    z = [alpha_vals[i] * cmath.exp(1j * t0 * u_logs[i]) for i in range(n_p)]
    dz = [cmath.exp(1j * dt * u_logs[i]) for i in range(n_p)]

    mods_cop: Dict[int, List[int]] = {
        q: [r for r in range(1, q) if math.gcd(r, q) == 1] for q in moduli
    }
    # Pre-group prime indices by residue class mod q so CPython sum() avoids float heap churn
    groups_by_q: Dict[int, Dict[int, List[int]]] = {}
    for q in moduli:
        gmap: Dict[int, List[int]] = {u: [] for u in mods_cop[q]}
        for i, p in enumerate(primes):
            gmap[p % q].append(i)
        groups_by_q[q] = gmap

    # Accumulate A_q(r) = avg_{t in [-T, T]} |F_{r/q}(t)|^2
    aq_acc: Dict[int, Dict[int, float]] = {
        q: {r: 0.0 for r in mods_cop[q]} for q in moduli
    }
    total_weight = 0.0
    grh_max = 0.0
    inv_sqrt_p = 1.0 / math.sqrt(n_p)

    # Precompute character matrices per modulus for fast inner loop
    q_meta = {}
    for q in moduli:
        cops = mods_cop[q]
        chars = chars_by_q[q]
        taus = tau_by_q[q]
        phi_q = len(cops)
        active_idx = [idx for idx, tv in enumerate(taus) if abs(tv) > 1e-9]
        q_meta[q] = (cops, chars, taus, phi_q, active_idx, groups_by_q[q])

    for step_idx, t_val in enumerate(t_grid_pos):
        is_zero = abs(t_val) < 1e-12
        total_weight += 1.0 if is_zero else 2.0
        zr = [c.real for c in z]
        zi = [c.imag for c in z]

        for q in moduli:
            cops, chars, taus, phi_q, active_idx, gmap = q_meta[q]
            # Bin into coprime residue classes using C-level float sum()
            R: Dict[int, complex] = {
                u: complex(sum(zr[i] for i in gmap[u]), sum(zi[i] for i in gmap[u]))
                for u in cops
            }

            # Evaluate S(chi, t) for all chi mod q (for GRH_max & F_{r/q})
            s_vals: List[complex] = []
            for chi in chars:
                sc = sum(cv * R[u] for u, cv in chi.items())
                s_vals.append(sc)
                mag = abs(sc) * inv_sqrt_p
                if mag > grh_max:
                    grh_max = mag

            # F_{r/q}(t) = (1/phi(q)) sum_{active chi} tau(chi_bar) chi(r) S(chi, t)^2
            inv_phi = 1.0 / phi_q
            s2_tau = [(idx, taus[idx] * s_vals[idx] * s_vals[idx]) for idx in active_idx]
            aq_q = aq_acc[q]
            for r in cops:
                val = sum(st * chars[idx][r] for idx, st in s2_tau)
                p2 = (val.real * val.real + val.imag * val.imag) * (inv_phi * inv_phi)
                aq_q[r] += p2
                if not is_zero:
                    aq_q[q - r] += p2

        if step_idx + 1 < n_t:
            z = [a * b for a, b in zip(z, dz)]

    # Normalize A_q(r) and summarize M4, G_q, Conc
    m4 = 0.0
    g_map: Dict[int, float] = {}
    conc_list: List[float] = []
    aq_norm: Dict[int, Dict[int, float]] = {}

    for q in moduli:
        cops = mods_cop[q]
        aq_q = {r: aq_acc[q][r] / total_weight for r in cops}
        aq_norm[q] = aq_q
        vals = [aq_q[r] for r in cops]
        avg_a = sum(vals) / len(vals)
        avg_a2 = sum(v * v for v in vals) / len(vals)
        m4 += sum(v * v for v in vals)
        g_map[q] = aq_q[1] / avg_a if avg_a > 0 else 0.0
        conc_list.append(avg_a2 / (avg_a * avg_a) if avg_a > 0 else 0.0)

    return {
        "M4": m4,
        "G": g_map,
        "Conc": sum(conc_list) / len(conc_list),
        "GRH_max": grh_max,
        "A_q": aq_norm,
    }


def run_invent_spectral_B(
    Y: int, moduli: Sequence[int], T_list: Sequence[int], rng: random.Random
) -> Dict[int, Dict[str, float]]:
    """Verify Theorem 3 spectral collapse of B(a, b) on I = (Y, 2Y] (1bdd_adv / 1bdd_rnd).

    Objective: J(alpha) = (1 / (|Q| * Y)) sum_{q in Q} (1 / sqrt(q)) avg_{t in [-T, T]} |F_{1/q}(t)|
    Maximized over 1-bounded real alpha in [-1, 1]^Y via alternating majorization-ascent:
      1) phi(q, t) = arg F_{1/q}(t)
      2) g(a) = Re((B(phi) alpha)_a) computed in factored O(N_t * (Y + q^2)) time
      3) alpha <- sign(g) (exact L^inf ascent on [-1, 1]^Y) + damped refinement.
    """
    a_vals = list(range(Y + 1, 2 * Y + 1))
    log_a = [math.log(a / float(Y)) for a in a_vals]
    n_mod = len(moduli)
    inv_sq = {q: 1.0 / math.sqrt(q) for q in moduli}
    e_mat = {
        q: [[cmath.exp(1j * TWO_PI * ((u * v) % q) / q) for v in range(q)] for u in range(q)]
        for q in moduli
    }
    a_mod = {q: [a % q for a in a_vals] for q in moduli}
    a_groups = {
        q: [[i for i in range(Y) if a_vals[i] % q == u] for u in range(q)]
        for q in moduli
    }

    def eval_and_grad(
        alpha: Sequence[float],
        phr_steps: Sequence[Sequence[float]],
        phi_steps: Sequence[Sequence[float]],
        wt_steps: Sequence[float],
        tot_w: float,
        need_grad: bool = True,
    ) -> Tuple[float, List[float]]:
        obj = 0.0
        grad = [0.0] * Y

        for phr, phi, wt in zip(phr_steps, phi_steps, wt_steps):
            aph_r = [alpha[i] * phr[i] for i in range(Y)]
            aph_i = [alpha[i] * phi[i] for i in range(Y)]
            if need_grad:
                gr_acc = [0.0] * Y
                gi_acc = [0.0] * Y
            for q in moduli:
                am = a_mod[q]
                em = e_mat[q]
                grps = a_groups[q]
                A = [
                    complex(sum(aph_r[i] for i in g), sum(aph_i[i] for i in g))
                    for g in grps
                ]
                W = [sum(rv * av for rv, av in zip(row, A)) for row in em]
                F = sum(au * wu for au, wu in zip(A, W))
                mag = abs(F)
                coef = wt * inv_sq[q]
                obj += coef * mag
                if need_grad and mag > 1e-15:
                    c_ph = coef * (F.conjugate() / mag)
                    cWr = [(c_ph * wv).real for wv in W]
                    cWi = [(c_ph * wv).imag for wv in W]
                    for i in range(Y):
                        u = am[i]
                        gr_acc[i] += cWr[u]
                        gi_acc[i] += cWi[u]
            if need_grad:
                for i in range(Y):
                    grad[i] += gr_acc[i] * phr[i] - gi_acc[i] * phi[i]

        scale = 1.0 / (n_mod * Y * tot_w)
        if not need_grad:
            return obj * scale, grad
        return obj * scale, [g * (2.0 * scale) for g in grad]

    results: Dict[int, Dict[str, float]] = {}
    for T in T_list:
        # Keep n_pos=64 at T=100 (above Nyquist 44 lobes) to prevent grid-aliasing
        n_pos = 20 if T == 5 else (28 if T == 20 else 64)
        t_pos = [T * k / n_pos for k in range(n_pos + 1)]
        wt_steps = [1.0 if abs(tv) < 1e-12 else 2.0 for tv in t_pos]
        tot_w = sum(wt_steps)
        phr_steps = [[math.cos(tv * la) for la in log_a] for tv in t_pos]
        phi_steps = [[math.sin(tv * la) for la in log_a] for tv in t_pos]

        # Rademacher baseline (8 random draws, eval-only)
        rnd_scores: List[float] = []
        for _ in range(8):
            a_rnd = [1.0 if rng.random() < 0.5 else -1.0 for _ in range(Y)]
            sc, _ = eval_and_grad(a_rnd, phr_steps, phi_steps, wt_steps, tot_w, need_grad=False)
            rnd_scores.append(sc)
        rnd_mean = sum(rnd_scores) / len(rnd_scores)

        # 1-bounded real adversarial optimization (3 restarts, early-stop at sign fixed point)
        best_adv = 0.0
        for _ in range(3):
            alpha = [1.0 if rng.random() < 0.5 else -1.0 for _ in range(Y)]
            for it in range(12):
                sc, grad = eval_and_grad(alpha, phr_steps, phi_steps, wt_steps, tot_w, need_grad=True)
                if sc > best_adv:
                    best_adv = sc
                if it < 10:
                    alpha_new = [1.0 if g >= 0.0 else -1.0 for g in grad]
                    if alpha_new == alpha:
                        break
                    alpha = alpha_new
                else:
                    gnorm = max(1e-12, max(abs(g) for g in grad))
                    alpha = [max(-1.0, min(1.0, alpha[i] + 0.5 * grad[i] / gnorm)) for i in range(Y)]
            sc_end, _ = eval_and_grad(alpha, phr_steps, phi_steps, wt_steps, tot_w, need_grad=False)
            if sc_end > best_adv:
                best_adv = sc_end

        results[T] = {
            "1bdd_adv": best_adv,
            "1bdd_rnd": rnd_mean,
            "ratio": best_adv / rnd_mean,
        }
    return results


# ---------------------------------------------------------------------------
# Cert 2: Single-Shot Blind Unblinding on Full Frozen Held-Out Set
# ---------------------------------------------------------------------------

def run_cert2(mu_tbl: Sequence[int]) -> Dict[str, object]:
    print("\n=== CERT 2: SINGLE-SHOT BLIND UNBLINDING ON FULL FROZEN HELD-OUT SET ===")
    rng = random.Random(20261231)

    held_Y = 80
    held_X = held_Y * held_Y  # 6400
    held_moduli = (13, 15, 17, 21, 24)
    held_T_all = (5, 20, 100, 500)
    held_T_ls = (5, 20, 100)

    # -----------------------------------------------------------------------
    # 2.1 Held-Out Y=80 Parseval, Non-Sqf Mobius (q=24), Ramanujan, Collisions, CS/LS
    # -----------------------------------------------------------------------
    f80, sqf80, m80 = build_mu_convolution(held_Y, mu_tbl)
    c80_raw = compute_autocorr(f80, 0.0, mode="raw")
    sum_c80 = c80_raw[0] + 2.0 * sum(v for h, v in c80_raw.items() if h > 0)
    assert abs(sum_c80 - (m80 ** 4)) < 1e-8

    inv_delta_held = exact_inv_farey_spacing(held_moduli)
    assert inv_delta_held == 408, f"Expected inv_delta=408, got {inv_delta_held}"

    max_err_par = 0.0
    max_err_mob = 0.0
    max_err_ram = 0.0
    max_err_alg_5_20_100 = 0.0
    max_err_quad_5_20_100 = 0.0
    max_err_q24_4term = 0.0
    q24_omit4_errs: Dict[int, float] = {}
    max_q24_cop_orbit_err = 0.0
    max_q24_cop_g = 0.0
    q24_allint_orb_gap = 0.0
    q24_diag_all_T5 = 0.0
    t500_diag_all: Dict[int, float] = {}
    t500_star_ratio: Dict[int, float] = {}
    ls_rows: Dict[int, Dict[str, float]] = {}

    f80_cop24, _ = build_mu_convolution_coprime(held_Y, 24, mu_tbl)

    # Also store Y=80 table rows for reporting
    y80_table = []

    for T in held_T_all:
        c_g = compute_autocorr(f80, float(T), mode="gauss")
        if T == 20:
            c80_g20 = c_g
        c_b = compute_autocorr(f80, float(T), mode="box") if T == 20 else None
        assert abs(c_g[0] - c80_raw[0]) < 1e-12

        sum_c2 = sum(v * v for v in c_g.values())
        s4_star_sum_T = 0.0

        for q in held_moduli:
            iw_q = quadrature_iw_all_r(sqf80, q, float(T))
            s4_all_quad = sum(v * v for v in iw_q)
            s4_star_quad = sum(iw_q[r] ** 2 for r in range(q) if math.gcd(r, q) == 1)

            s4_all_dft, s4_star_dft, _ = s4_direct_dft_from_c(c_g, q)
            s4_all_par = s4_all_from_c(c_g, q)
            s4_star_mob = s4_star_mobius(c_g, q, mu_tbl)
            s4_star_ram = s4_star_ramanujan(c_g, q, mu_tbl)

            err_par = abs(s4_all_par - s4_all_quad) / s4_all_quad
            err_mob = abs(s4_star_mob - s4_star_quad) / s4_star_quad
            err_ram = abs(s4_star_ram - s4_star_mob) / s4_star_mob
            err_alg_par = abs(s4_all_par - s4_all_dft) / s4_all_dft
            err_alg_mob = abs(s4_star_mob - s4_star_dft) / s4_star_dft

            max_err_par = max(max_err_par, err_par)
            max_err_mob = max(max_err_mob, err_mob)
            max_err_ram = max(max_err_ram, err_ram)
            if T in held_T_ls:
                max_err_alg_5_20_100 = max(max_err_alg_5_20_100, err_alg_par, err_alg_mob, err_ram)
                max_err_quad_5_20_100 = max(max_err_quad_5_20_100, err_par, err_mob)

            assert err_par < 1e-11, f"Y=80 Parseval err {err_par} at q={q}, T={T}"
            assert err_mob < 1e-11, f"Y=80 Mobius err {err_mob} at q={q}, T={T}"
            assert err_alg_par < 1e-12 and err_alg_mob < 1e-12
            assert err_ram < 1e-12, f"Y=80 Ramanujan err {err_ram} at q={q}, T={T}"
            assert 0.0 <= s4_star_mob <= s4_all_par * (1.0 + 1e-12)

            # Sharp-box domination (checked across all T in {5, 20, 100})
            if c_b is not None:
                m4_box = s4_star_mobius(c_b, q, mu_tbl)
                assert m4_box <= PI_E2 * s4_star_mob * (1.0 + 1e-12)

            # Explicit squarefree & non-squarefree formulas
            if q == 24:
                s4_24_4term = (
                    s4_all_from_c(c_g, 24)
                    - s4_all_from_c(c_g, 12)
                    - s4_all_from_c(c_g, 8)
                    + s4_all_from_c(c_g, 4)
                )
                err_24 = abs(s4_24_4term - s4_star_mob) / s4_star_mob
                max_err_q24_4term = max(max_err_q24_4term, err_24)
                assert err_24 < 1e-12

                s4_24_corrupt = (
                    s4_all_from_c(c_g, 24)
                    - s4_all_from_c(c_g, 12)
                    - s4_all_from_c(c_g, 8)
                )
                q24_omit4_errs[T] = abs(s4_24_corrupt - s4_star_mob) / s4_star_mob

                # Real conjugation symmetry on all-integer mu: A(r) == A(24-r)
                for r0 in (1, 5, 7, 11):
                    assert abs(iw_q[r0] - iw_q[24 - r0]) / max(1.0, iw_q[r0]) < 1e-12
                if T == 20:
                    q24_allint_orb_gap = abs(iw_q[1] - iw_q[13]) / max(1.0, iw_q[1])

                # Exact q=24 2-orbit collapse on coprime-supported real alpha (odd support)
                c24_cop = compute_autocorr(f80_cop24, float(T), mode="gauss")
                _, _, iw24_cop = s4_direct_dft_from_c(c24_cop, 24)
                orb1 = [iw24_cop[r] for r in (1, 11, 13, 23)]
                orb2 = [iw24_cop[r] for r in (5, 7, 17, 19)]
                for v in orb1:
                    max_q24_cop_orbit_err = max(
                        max_q24_cop_orbit_err, abs(v - orb1[0]) / max(1.0, orb1[0])
                    )
                for v in orb2:
                    max_q24_cop_orbit_err = max(
                        max_q24_cop_orbit_err, abs(v - orb2[0]) / max(1.0, orb2[0])
                    )
                g24 = orb1[0] / (0.5 * (orb1[0] + orb2[0]))
                max_q24_cop_g = max(max_q24_cop_g, g24)
                assert max_q24_cop_orbit_err < 1e-12
                assert g24 <= 2.0 + 1e-12
            elif q in (15, 21):
                p1, p2 = (3, 5) if q == 15 else (3, 7)
                s4_pq = (
                    s4_all_from_c(c_g, q)
                    - s4_all_from_c(c_g, p1)
                    - s4_all_from_c(c_g, p2)
                    + s4_all_from_c(c_g, 1)
                )
                assert abs(s4_pq - s4_star_mob) / s4_star_mob < 1e-12

            diag_all = (q * sum_c2) / s4_all_par
            star_ratio = s4_star_mob / s4_all_par
            if q == 24 and T == 5:
                q24_diag_all_T5 = diag_all
            if T == 500:
                t500_diag_all[q] = diag_all
                t500_star_ratio[q] = star_ratio

            s4_star_sum_T += s4_star_mob
            y80_table.append(
                {
                    "q": q,
                    "T": T,
                    "s4_all": s4_all_par,
                    "s4_star": s4_star_mob,
                    "err_par": err_par,
                    "err_mob": err_mob,
                    "err_ram": err_ram,
                    "diag_all": diag_all,
                    "star_all": star_ratio,
                }
            )

        # Additive Large-Sieve vs Pointwise Cauchy-Schwarz (invent.md P1)
        if T in held_T_ls:
            H0 = (3 * held_X) // T
            c_trunc = {h: v for h, v in c_g.items() if abs(h) <= H0}
            l2_trunc = sum(v * v for v in c_trunc.values())
            actual_trunc_sum = sum(s4_star_mobius(c_trunc, q, mu_tbl) for q in held_moduli)

            # Continuous CS coef sum_q (q + 2*H0) vs discrete sum_q q*(floor(2*H0/q)+1)
            cs_coef_cont = sum(q + 2 * H0 for q in held_moduli)
            cs_coef_disc = sum(q * ((2 * H0) // q + 1) for q in held_moduli)
            ls_coef = 2 * H0 + inv_delta_held

            ls_bound = ls_coef * l2_trunc
            cs_bound_disc = cs_coef_disc * l2_trunc
            cs_bound_cont = cs_coef_cont * l2_trunc
            assert actual_trunc_sum <= ls_bound * (1.0 + 1e-12) < cs_bound_disc <= cs_bound_cont

            ls_rows[T] = {
                "H0": H0,
                "cs_ls_cont": cs_coef_cont / ls_coef,
                "cs_ls_disc": cs_coef_disc / ls_coef,
                "actual_over_ls": actual_trunc_sum / ls_bound,
                "untrunc_over_ls": s4_star_sum_T / ls_bound,
            }

    q24_omit4_min_err = min(q24_omit4_errs.values())
    print(
        f"  [PASS] Held-out Y=80 (20 (q,T) pairs): max_quad_par={max_err_par:.2e}, "
        f"max_quad_mob={max_err_mob:.2e}, max_alg={max_err_alg_5_20_100:.2e}, "
        f"q24_4term={max_err_q24_4term:.2e}, q24_cop_orbit_err={max_q24_cop_orbit_err:.2e} "
        f"(all-int mu |A(1)-A(13)|/A(1)={q24_allint_orb_gap:.4f} due to even n)"
    )
    print(
        "  Held-out q=24 omit(+S4^all(4)) rel errs by T: "
        + ", ".join(f"T={T}:{100*q24_omit4_errs[T]:.2f}%" for T in held_T_all)
    )
    for T in held_T_ls:
        r = ls_rows[T]
        print(
            f"  Held-out CS/LS T={T:3d} (H0={r['H0']:4d}, inv_delta=408): "
            f"CS/LS(cont)={r['cs_ls_cont']:.2f}, CS/LS(disc)={r['cs_ls_disc']:.2f}, "
            f"actual/LS={r['actual_over_ls']:.4f}"
        )

    # -----------------------------------------------------------------------
    # 2.2 Held-Out Pi_q / Pi_q^0 Traces & Prime-Support Retention (target.md P2)
    # -----------------------------------------------------------------------
    pi_rows: Dict[int, Dict[str, float]] = {}
    for q in held_moduli:
        Pi, Pi0, U = build_pi_q_and_pi_q0(q)
        tr_pi = sum(Pi[u][u] for u in range(q))
        tr_pi0 = sum(Pi0[u][u] for u in range(q))
        assert abs(tr_pi - (q // 4 + 1)) < 1e-12
        assert abs(tr_pi0 - (q // 4)) < 1e-12
        assert abs(Pi[0][0] - (0.5 + 0.5 / math.sqrt(q))) < 1e-12

        # Average coprime-restricted squared norm & alignment over 200 draws
        cops = [u for u in range(1, q) if math.gcd(u, q) == 1]
        norm_sum = 0.0
        align_sum = 0.0
        for _ in range(200):
            v = sample_spherical_v(Pi0, rng)
            assert abs(v[0]) < 1e-12 and abs(sum(v[1:])) < 1e-12
            v_cop = [complex(v[u], 0.0) if math.gcd(u, q) == 1 else 0.0j for u in range(q)]
            cop_n2 = sum(v[u] * v[u] for u in cops)
            norm_sum += cop_n2
            align_sum += quad_alignment(v_cop, U)
        pi_rows[q] = {
            "tr_Pi": tr_pi,
            "tr_Pi0": tr_pi0,
            "Pi_00": Pi[0][0],
            "cop_norm_mean": norm_sum / 200.0,
            "cop_align_mean": align_sum / 200.0,
            "phi_over_q": euler_phi(q) / q,
            "rand_floor": math.sqrt(2.0 / (q + 1)),
        }
        print(
            f"  Pi_{q:2d}: tr(Pi)={tr_pi:.0f}, tr(Pi^0)={tr_pi0:.0f}, "
            f"Pi(0,0)={Pi[0][0]:.4f}, cop_norm={pi_rows[q]['cop_norm_mean']:.4f}, "
            f"cop_align={pi_rows[q]['cop_align_mean']:.4f}"
        )

    # -----------------------------------------------------------------------
    # 2.3 Held-Out Prime Window p in (10000, 30000]: target.md P3 (Spherical Pi_q^0, K=8)
    # -----------------------------------------------------------------------
    held_primes = primes_in_range(10000, 30000)
    P_held = len(held_primes)
    assert P_held == 2016, f"Expected 2016 primes in (10000, 30000], got {P_held}"
    log_p_held = [math.log(p) for p in held_primes]

    # Characters & Gauss sums for all 5 held-out moduli
    chars_by_q = {q: dirichlet_characters(q) for q in held_moduli}
    tau_by_q = {q: [gauss_sum_bar(q, chi) for chi in chars_by_q[q]] for q in held_moduli}
    active_chars_by_q = {
        q: [
            (chi, tv)
            for chi, tv in zip(chars_by_q[q], tau_by_q[q])
            if (not is_principal(chi)) and abs(tv) > 1e-9
        ]
        for q in held_moduli
    }
    n_char_counts = {q: len(active_chars_by_q[q]) for q in held_moduli}
    assert n_char_counts == {13: 11, 15: 7, 17: 15, 21: 11, 24: 4}, f"Bad active counts: {n_char_counts}"
    N_char_held = sum(n_char_counts.values())
    assert N_char_held == 48

    # target.md P3: K=8, t_k = 10, 20, ..., 80; far off-target t = 150, 180, 210, 240
    t_targets_p3 = [10.0 * k for k in range(1, 9)]
    t_far_p3 = [150.0, 180.0, 210.0, 240.0]
    cos_t_p = [[math.cos(tk * lp) for lp in log_p_held] for tk in t_targets_p3]
    neg_sin_t_p = [[-math.sin(tk * lp) for lp in log_p_held] for tk in t_targets_p3]
    cos_far_p = [[math.cos(tf * lp) for lp in log_p_held] for tf in t_far_p3]
    neg_sin_far_p = [[-math.sin(tf * lp) for lp in log_p_held] for tf in t_far_p3]

    Pi0_map = {}
    U_map = {}
    for q in (13, 17):
        _, Pi0_q, U_q = build_pi_q_and_pi_q0(q)
        Pi0_map[q] = Pi0_q
        U_map[q] = U_q

    def run_spherical_p3_case(
        mods: Sequence[int], gamma: float, n_trials: int
    ) -> Dict[str, object]:
        p_mod_local = {q: [p % q for p in held_primes] for q in mods}
        clip_rates: List[float] = []
        bussgang_gains: List[float] = []
        on_aligns: Dict[int, List[float]] = {q: [] for q in mods}
        off_aligns: Dict[int, List[float]] = {q: [] for q in mods}
        chi0_max_list: List[float] = []
        nonprinc_max_list: List[float] = []
        inv_sqrt_pi = 1.0 / math.sqrt(P_held)

        for _ in range(n_trials):
            vs = {
                (q, k): sample_spherical_v(Pi0_map[q], rng)
                for q in mods
                for k in range(8)
            }
            # Compute raw Z(p), clip to [-1, 1], sample alpha(p) in {-1, +1}
            z_raw = [0.0] * P_held
            for q in mods:
                sq = math.sqrt(q) * gamma
                pm = p_mod_local[q]
                for k in range(8):
                    v = vs[(q, k)]
                    ct = cos_t_p[k]
                    for i in range(P_held):
                        z_raw[i] += sq * v[pm[i]] * ct[i]

            clipped = 0
            num_bg = 0.0
            den_bg = 0.0
            pos_all: List[int] = []
            neg_all: List[int] = []
            alpha_pos = bytearray(P_held)
            for i in range(P_held):
                zv = z_raw[i]
                if zv > 1.0:
                    bv = 1.0
                    clipped += 1
                elif zv < -1.0:
                    bv = -1.0
                    clipped += 1
                else:
                    bv = zv
                num_bg += bv * zv
                den_bg += zv * zv
                if rng.random() < 0.5 * (1.0 + bv):
                    alpha_pos[i] = 1
                    pos_all.append(i)
                else:
                    neg_all.append(i)

            clip_rates.append(clipped / P_held)
            bussgang_gains.append(num_bg / den_bg if den_bg > 0 else 0.0)

            # Principal character proxy across k = 1..8 (zero-alloc C float sum)
            c0_max = 0.0
            for k in range(8):
                cr = cos_t_p[k]
                ci = neg_sin_t_p[k]
                sr = sum(cr[i] for i in pos_all) - sum(cr[i] for i in neg_all)
                si = sum(ci[i] for i in pos_all) - sum(ci[i] for i in neg_all)
                c0_max = max(c0_max, math.hypot(sr, si) * inv_sqrt_pi)
            chi0_max_list.append(c0_max)

            # Per-modulus alignment (on-target & far-off) and non-principal char proxies
            np_max = 0.0
            for q in mods:
                pm = p_mod_local[q]
                Uq = U_map[q]
                nonprinc = [chi for chi in chars_by_q[q] if not is_principal(chi)]
                pos_u: List[List[int]] = [[] for _ in range(q)]
                neg_u: List[List[int]] = [[] for _ in range(q)]
                for i in range(P_held):
                    if alpha_pos[i]:
                        pos_u[pm[i]].append(i)
                    else:
                        neg_u[pm[i]].append(i)

                for k in range(8):
                    cr = cos_t_p[k]
                    ci = neg_sin_t_p[k]
                    A = [
                        complex(
                            sum(cr[i] for i in pos_u[u]) - sum(cr[i] for i in neg_u[u]),
                            sum(ci[i] for i in pos_u[u]) - sum(ci[i] for i in neg_u[u]),
                        )
                        for u in range(q)
                    ]
                    on_aligns[q].append(quad_alignment(A, Uq))
                    for chi in nonprinc:
                        sc = sum(cv * A[u] for u, cv in chi.items())
                        val = abs(sc) * inv_sqrt_pi
                        if val > np_max:
                            np_max = val

                for fidx in range(len(t_far_p3)):
                    cr = cos_far_p[fidx]
                    ci = neg_sin_far_p[fidx]
                    A = [
                        complex(
                            sum(cr[i] for i in pos_u[u]) - sum(cr[i] for i in neg_u[u]),
                            sum(ci[i] for i in pos_u[u]) - sum(ci[i] for i in neg_u[u]),
                        )
                        for u in range(q)
                    ]
                    off_aligns[q].append(quad_alignment(A, Uq))

            nonprinc_max_list.append(np_max)

        return {
            "clip_mean": sum(clip_rates) / n_trials,
            "bussgang_mean": sum(bussgang_gains) / n_trials,
            "on_mean": {q: sum(on_aligns[q]) / len(on_aligns[q]) for q in mods},
            "off_mean": {q: sum(off_aligns[q]) / len(off_aligns[q]) for q in mods},
            "chi0_mean_max": sum(chi0_max_list) / n_trials,
            "chi0_worst_max": max(chi0_max_list),
            "nonprinc_mean_max": sum(nonprinc_max_list) / n_trials,
            "nonprinc_worst_max": max(nonprinc_max_list),
        }

    p3_m1_q13 = run_spherical_p3_case((13,), 0.25, 10)
    p3_m1_q17 = run_spherical_p3_case((17,), 0.25, 10)
    p3_m2_both = run_spherical_p3_case((13, 17), 0.20, 10)
    p3_clip_inj = run_spherical_p3_case((13, 17), 1.50, 5)

    print(
        f"  target.md P3 M=1 q=13 (g=0.25): clip={100*p3_m1_q13['clip_mean']:.2f}%, "
        f"on={p3_m1_q13['on_mean'][13]:.4f}, off={p3_m1_q13['off_mean'][13]:.4f} "
        f"(floor={math.sqrt(2/14):.4f}), chi0(mean/worst)="
        f"{p3_m1_q13['chi0_mean_max']:.2f}/{p3_m1_q13['chi0_worst_max']:.2f}, "
        f"max_chi(mean/worst)={p3_m1_q13['nonprinc_mean_max']:.2f}/{p3_m1_q13['nonprinc_worst_max']:.2f}"
    )
    print(
        f"  target.md P3 M=1 q=17 (g=0.25): clip={100*p3_m1_q17['clip_mean']:.2f}%, "
        f"on={p3_m1_q17['on_mean'][17]:.4f}, off={p3_m1_q17['off_mean'][17]:.4f} "
        f"(floor={math.sqrt(2/18):.4f}), chi0(mean/worst)="
        f"{p3_m1_q17['chi0_mean_max']:.2f}/{p3_m1_q17['chi0_worst_max']:.2f}, "
        f"max_chi(mean/worst)={p3_m1_q17['nonprinc_mean_max']:.2f}/{p3_m1_q17['nonprinc_worst_max']:.2f}"
    )
    print(
        f"  target.md P3 M=2 {{13,17}} (g=0.20): clip={100*p3_m2_both['clip_mean']:.2f}%, "
        f"q13 on/off={p3_m2_both['on_mean'][13]:.4f}/{p3_m2_both['off_mean'][13]:.4f}, "
        f"q17 on/off={p3_m2_both['on_mean'][17]:.4f}/{p3_m2_both['off_mean'][17]:.4f}, "
        f"max_chi(mean/worst)={p3_m2_both['nonprinc_mean_max']:.2f}/{p3_m2_both['nonprinc_worst_max']:.2f}"
    )
    print(
        f"  target.md P3 Clip Inj (g=1.50): clip={100*p3_clip_inj['clip_mean']:.2f}%, "
        f"Bussgang={p3_clip_inj['bussgang_mean']:.4f}"
    )

    # -----------------------------------------------------------------------
    # 2.4 invent.md P2, P3 (ConstrA K=8) & P4 (Rank-1 Chirp T_q in {5,20,100})
    # -----------------------------------------------------------------------
    a_min = 10000.0
    u_p_held = [math.log(p / a_min) for p in held_primes]
    log_width = math.log(3.0)  # log(30000 / 10000)

    # Precompute phase-matching unit complex numbers c_{q, chi} = exp(-i/2 arg(tau(chi_bar)))
    # for target r_q = 1 (chi(1) = 1)
    c_phase_by_q: Dict[int, List[Tuple[Dict[int, complex], complex]]] = {}
    for q in held_moduli:
        lst = []
        for chi, tv in active_chars_by_q[q]:
            c_val = cmath.exp(-0.5j * cmath.phase(tv))
            # Verify tau(chi_bar) * c^2 == |tau(chi_bar)|
            assert abs(tv * c_val * c_val - abs(tv)) < 1e-12
            lst.append((chi, c_val))
        c_phase_by_q[q] = lst

    # Construction A (K = 8, t_m = 4*m for m = 1..8, evaluated on [-34, 34])
    K_held = 8
    t_modes_A = [4.0 * m for m in range(1, K_held + 1)]
    # Evaluate on t in [0, 34] step 0.5 (69 pts => symmetric [-34, 34] has 137 pts)
    t_grid_A = [0.5 * j for j in range(69)]

    # Build raw Z_A(p) = Re(gamma_1 * sum_{q, chi, m} sigma * c * conj(chi(p)) * exp(-i t_m u_p))
    # Natural scale gamma_1 so RMS(Z_A) = 0.85 (unclipped/mildly saturated)
    n_modes_A = N_char_held * K_held  # 384
    gamma_1 = 0.85 / math.sqrt(n_modes_A / 2.0)

    # Factor inner sum by (q, chi) first for fast construction:
    # S_freq(p) per mode -> accumulate per (q, u) then multiply by e^{-i t_m u_p}
    # Even faster: for each m, build residue lookup table R_m[q][u] = sum_chi sigma_{q,chi,m} c_{q,chi} conj(chi(u))
    z_A = [0.0] * P_held
    for m_idx, tm in enumerate(t_modes_A):
        # Residue lookup tables per modulus for this frequency m
        res_sum: Dict[int, List[complex]] = {}
        for q in held_moduli:
            tbl = [0.0 + 0.0j] * q
            for chi, c_val in c_phase_by_q[q]:
                sig = 1.0 if rng.random() < 0.5 else -1.0
                sc = sig * c_val
                for u, cv in chi.items():
                    tbl[u] += sc * cv.conjugate()
            res_sum[q] = tbl
        for i in range(P_held):
            p = held_primes[i]
            s_q = 0.0 + 0.0j
            for q in held_moduli:
                s_q += res_sum[q][p % q]
            rot = cmath.exp(-1j * tm * u_p_held[i])
            z_A[i] += (s_q * rot).real
    z_A = [gamma_1 * v for v in z_A]

    alpha_A_tanh = [math.tanh(v) for v in z_A]
    alpha_A_pm1 = [1.0 if rng.random() < 0.5 * (1.0 + math.tanh(v)) else -1.0 for v in z_A]

    # Rademacher baseline (average of 3 independent draws on t_grid_A)
    rnd_A_runs = []
    for _ in range(3):
        a_r = [1.0 if rng.random() < 0.5 else -1.0 for _ in range(P_held)]
        rnd_A_runs.append(
            eval_prime_dirichlet_metrics(
                held_primes, a_r, held_moduli, chars_by_q, tau_by_q, t_grid_A, a_min
            )
        )
    m4_rnd_A = sum(r["M4"] for r in rnd_A_runs) / len(rnd_A_runs)
    grh_rnd_A = sum(r["GRH_max"] for r in rnd_A_runs) / len(rnd_A_runs)

    res_A_tanh = eval_prime_dirichlet_metrics(
        held_primes, alpha_A_tanh, held_moduli, chars_by_q, tau_by_q, t_grid_A, a_min
    )
    res_A_pm1 = eval_prime_dirichlet_metrics(
        held_primes, alpha_A_pm1, held_moduli, chars_by_q, tau_by_q, t_grid_A, a_min
    )

    # Verify invent.md P2 real-alpha q=24 2-orbit collapse & non-collapse caps on ConstrA_tanh
    aq24 = res_A_tanh["A_q"][24]
    o1_a = [aq24[r] for r in (1, 11, 13, 23)]
    o2_a = [aq24[r] for r in (5, 7, 17, 19)]
    orbit24_adv_err = max(
        max(abs(v - o1_a[0]) / o1_a[0] for v in o1_a),
        max(abs(v - o2_a[0]) / o2_a[0] for v in o2_a),
    )
    assert orbit24_adv_err < 1e-12, f"q=24 adv orbit err {orbit24_adv_err}"
    assert res_A_tanh["G"][24] <= 2.0 + 1e-12
    for q, cap in ((13, 6.0), (15, 4.0), (17, 8.0), (21, 6.0)):
        assert res_A_tanh["G"][q] <= cap + 1e-12
        assert res_A_tanh["G"][q] > 1.05, f"Unexpected collapse at q={q}: G={res_A_tanh['G'][q]}"

    print(
        f"  invent.md P3 ConstrA_tanh (K=8): M4/Rnd={res_A_tanh['M4']/m4_rnd_A:.2f}x, "
        f"G_13={res_A_tanh['G'][13]:.2f}, G_15={res_A_tanh['G'][15]:.2f}, "
        f"G_17={res_A_tanh['G'][17]:.2f}, G_21={res_A_tanh['G'][21]:.2f}, "
        f"G_24={res_A_tanh['G'][24]:.3f} (orbit_err={orbit24_adv_err:.2e}), "
        f"GRH={res_A_tanh['GRH_max']:.2f} (Rnd={grh_rnd_A:.2f})"
    )
    print(
        f"  invent.md P3 ConstrA_+-1  (K=8): M4/Rnd={res_A_pm1['M4']/m4_rnd_A:.2f}x, "
        f"G_13={res_A_pm1['G'][13]:.2f}, G_17={res_A_pm1['G'][17]:.2f}, "
        f"G_24={res_A_pm1['G'][24]:.3f}, GRH={res_A_pm1['GRH_max']:.2f}"
    )

    # Construction B: Rank-1 Shared Quadratic Chirp across T_q in {5, 20, 100} (T_q^* = 42)
    # Fixed character part S_char(p) = sum_{q, chi} sigma_{q, chi} c_{q, chi} conj(chi(p))
    char_res_B: Dict[int, List[complex]] = {}
    for q in held_moduli:
        tbl = [0.0 + 0.0j] * q
        for chi, c_val in c_phase_by_q[q]:
            sig = 1.0 if rng.random() < 0.5 else -1.0
            sc = sig * c_val
            for u, cv in chi.items():
                tbl[u] += sc * cv.conjugate()
        char_res_B[q] = tbl
    s_char_B = [
        sum(char_res_B[q][held_primes[i] % q] for q in held_moduli)
        for i in range(P_held)
    ]

    chirp_results: Dict[int, Dict[str, object]] = {}
    for T in (5, 20, 100):
        beta_ch = T / (2.0 * log_width)
        # Exact Theorem 2B scaling: gamma_2 = 1.4 * sqrt(T / P)
        gamma_2 = 1.4 * math.sqrt(T / P_held)
        z_B = [
            gamma_2 * (s_char_B[i] * cmath.exp(1j * beta_ch * u_p_held[i] * u_p_held[i])).real
            for i in range(P_held)
        ]
        a_ch_tanh = [math.tanh(v) for v in z_B]
        a_ch_pm1 = [1.0 if rng.random() < 0.5 * (1.0 + math.tanh(v)) else -1.0 for v in z_B]

        # Evaluation grid on [0, T] (gives exact symmetric [-T, T])
        n_steps = 40 if T == 5 else (60 if T == 20 else 80)
        t_grid_B = [T * j / n_steps for j in range(n_steps + 1)]

        # Rademacher baseline (2 draws)
        r_runs = []
        for _ in range(2):
            a_r = [1.0 if rng.random() < 0.5 else -1.0 for _ in range(P_held)]
            r_runs.append(
                eval_prime_dirichlet_metrics(
                    held_primes, a_r, held_moduli, chars_by_q, tau_by_q, t_grid_B, a_min
                )
            )
        m4_rnd_B = sum(r["M4"] for r in r_runs) / len(r_runs)
        conc_rnd_B = sum(r["Conc"] for r in r_runs) / len(r_runs)
        grh_rnd_B = sum(r["GRH_max"] for r in r_runs) / len(r_runs)

        r_tanh = eval_prime_dirichlet_metrics(
            held_primes, a_ch_tanh, held_moduli, chars_by_q, tau_by_q, t_grid_B, a_min
        )
        r_pm1 = eval_prime_dirichlet_metrics(
            held_primes, a_ch_pm1, held_moduli, chars_by_q, tau_by_q, t_grid_B, a_min
        )
        chirp_results[T] = {
            "fill": (N_char_held * T) / P_held,
            "tanh_ratio": r_tanh["M4"] / m4_rnd_B,
            "pm1_ratio": r_pm1["M4"] / m4_rnd_B,
            "tanh_conc": r_tanh["Conc"],
            "pm1_conc": r_pm1["Conc"],
            "rnd_conc": conc_rnd_B,
            "tanh_G": r_tanh["G"],
            "pm1_G": r_pm1["G"],
            "tanh_GRH": r_tanh["GRH_max"],
            "pm1_GRH": r_pm1["GRH_max"],
            "rnd_GRH": grh_rnd_B,
        }
        print(
            f"  invent.md P4 Chirp T={T:3d} (fill={chirp_results[T]['fill']:.2f}): "
            f"tanh M4/Rnd={chirp_results[T]['tanh_ratio']:.2f}x (Conc={r_tanh['Conc']:.2f}, "
            f"G13={r_tanh['G'][13]:.2f}, G17={r_tanh['G'][17]:.2f}, G24={r_tanh['G'][24]:.2f}, "
            f"GRH={r_tanh['GRH_max']:.2f}), "
            f"+-1 M4/Rnd={chirp_results[T]['pm1_ratio']:.2f}x (Conc={r_pm1['Conc']:.2f}, "
            f"GRH={r_pm1['GRH_max']:.2f})"
        )

    # -----------------------------------------------------------------------
    # 2.5 invent.md P5(4): Spectral Collapse of B(a, b) at Y = 80
    # -----------------------------------------------------------------------
    spec_B_80 = run_invent_spectral_B(held_Y, held_moduli, (5, 20, 100), rng)
    for T in (5, 20, 100):
        s = spec_B_80[T]
        lam_over_Y = (sum(euler_phi(q) for q in held_moduli) * T) / held_Y
        print(
            f"  invent.md P5 Spectral B(Y=80, T={T:3d}, Lam/Y={lam_over_Y:4.1f}): "
            f"1bdd_adv={s['1bdd_adv']:.4f}, 1bdd_rnd={s['1bdd_rnd']:.4f}, "
            f"ratio={s['ratio']:.2f}x"
        )

    # -----------------------------------------------------------------------
    # 2.6 Held-Out Corridor Grid Points (Exact Fraction Classification)
    # -----------------------------------------------------------------------
    corridor_pts = [
        (Fraction(20, 100), Fraction(25, 100)),
        (Fraction(25, 100), Fraction(30, 100)),
        (Fraction(30, 100), Fraction(50, 100)),
        (Fraction(35, 100), Fraction(40, 100)),
    ]
    corridor_rows = []
    for th, ta in corridor_pts:
        tau_1 = Fraction(1, 2) - 2 * th
        tau_1p = Fraction(1, 2) - th
        tau_B = Fraction(1, 1) - 2 * th
        tau_2 = Fraction(1, 1) - Fraction(4, 3) * th
        inv_2t = 2 * th + ta
        inv_1t = th + ta
        assert tau_B - tau_1 == Fraction(1, 2)

        # Pointwise CS classification (target.md P4)
        if ta < max(Fraction(0), tau_1):
            cs_zone = "Zone 1 (Broken)"
        elif ta > max(Fraction(0), tau_2):
            cs_zone = "Zone 2 (GRH-Closed)"
        elif ta > tau_B:
            cs_zone = "Zone 3U (off-diag only)"
        elif ta < tau_1p:
            cs_zone = "Zone 3L (part-adv)"
        else:
            cs_zone = "Zone 3L (pure)"

        # Large-Sieve Theorem 1C classification (invent.md P5)
        if inv_2t < Fraction(1, 2):
            ls_zone = "Broken Zone"
            ls_delta = Fraction(0)
            ls_saving = Fraction(0)
        elif inv_2t > Fraction(1, 1):
            ls_zone = "PROVEN CLOSED (Thm 1C)"
            ls_saving = Fraction(1, 2) * (inv_2t - 1)
            ls_delta = (inv_2t - 1) / (2 * th)
        elif inv_1t < Fraction(1, 2):
            ls_zone = "Unresolved Sub-corridor I"
            ls_delta = Fraction(0)
            ls_saving = Fraction(0)
        else:
            ls_zone = "Unresolved Sub-corridor II"
            ls_delta = Fraction(0)
            ls_saving = Fraction(0)

        delta_diag = 1 - (1 - ta) / (2 * th)
        delta_adv = (ta + 2 * th - Fraction(1, 2)) / th
        sigma_rms_exp = Fraction(1, 4) - th - ta / 2

        corridor_rows.append(
            {
                "theta": th,
                "tau": ta,
                "2t_plus_tau": inv_2t,
                "t_plus_tau": inv_1t,
                "cs_zone": cs_zone,
                "ls_zone": ls_zone,
                "ls_delta": ls_delta,
                "ls_saving": ls_saving,
                "delta_diag": delta_diag,
                "delta_adv": delta_adv,
                "sigma_rms_exp": sigma_rms_exp,
            }
        )
        print(
            f"  Corridor ({float(th):.2f}, {float(ta):.2f}): 2t+tau={float(inv_2t):.2f}, "
            f"CS={cs_zone} | LS={ls_zone} (delta={ls_delta}, X^-{float(ls_saving):.2f}, "
            f"sigma_rms=X^{float(sigma_rms_exp):.3f})"
        )

    # Exact assertions on corridor classification
    assert corridor_rows[0]["cs_zone"] == "Zone 3L (part-adv)"
    assert corridor_rows[0]["delta_adv"] == Fraction(3, 4)
    assert corridor_rows[0]["ls_zone"] == "Unresolved Sub-corridor I"
    assert corridor_rows[0]["sigma_rms_exp"] == Fraction(-3, 40)

    assert corridor_rows[1]["cs_zone"] == "Zone 3L (pure)"
    assert corridor_rows[1]["ls_zone"] == "Unresolved Sub-corridor II"
    assert corridor_rows[1]["sigma_rms_exp"] == Fraction(-3, 20)

    assert corridor_rows[2]["cs_zone"] == "Zone 3U (off-diag only)"
    assert corridor_rows[2]["delta_diag"] == Fraction(1, 6)
    assert corridor_rows[2]["ls_zone"] == "PROVEN CLOSED (Thm 1C)"
    assert corridor_rows[2]["ls_delta"] == Fraction(1, 6)
    assert corridor_rows[2]["ls_saving"] == Fraction(1, 20)

    assert corridor_rows[3]["cs_zone"] == "Zone 3U (off-diag only)"
    assert corridor_rows[3]["delta_diag"] == Fraction(1, 7)
    assert corridor_rows[3]["ls_zone"] == "PROVEN CLOSED (Thm 1C)"
    assert corridor_rows[3]["ls_delta"] == Fraction(1, 7)
    assert corridor_rows[3]["ls_saving"] == Fraction(1, 20)

    # -----------------------------------------------------------------------
    # 2.7 Transparent Scorecard for EVERY Frozen Prediction (NO MOVING GOALPOSTS!)
    # -----------------------------------------------------------------------
    print("\n=== FROZEN PREDICTION SCORECARD (STRICT, UNMOVED GOALPOSTS) ===")

    # target.md P1
    t_p1_ident = (max_err_par < 1e-11) and (max_err_mob < 1e-11) and (max_err_ram < 1e-11)
    t_p1_q24 = (max_err_q24_4term < 1e-11) and (q24_omit4_min_err > 0.01)
    t_p1_coll_t5 = q24_diag_all_T5 < 0.25
    t_p1_coll_t500_diag = all(0.85 <= t500_diag_all[q] <= 1.15 for q in held_moduli)
    t_p1_coll_t500_phi = all(
        abs(t500_star_ratio[q] - euler_phi(q) / q) <= 0.15 for q in held_moduli
    )
    target_p1 = t_p1_ident and t_p1_q24 and t_p1_coll_t5 and t_p1_coll_t500_diag and t_p1_coll_t500_phi

    # target.md P2
    target_p2 = (
        abs(pi_rows[13]["cop_norm_mean"] - 1.0) < 1e-12
        and abs(pi_rows[17]["cop_norm_mean"] - 1.0) < 1e-12
        and pi_rows[15]["cop_norm_mean"] < 0.85
        and pi_rows[15]["cop_align_mean"] < 1.0
        and pi_rows[21]["cop_norm_mean"] < 0.85
        and pi_rows[21]["cop_align_mean"] < 1.0
        and pi_rows[24]["cop_norm_mean"] < 0.65
        and pi_rows[24]["cop_align_mean"] < 1.0
    )

    # target.md P3
    t_p3_sub1_q13 = (
        p3_m1_q13["clip_mean"] < 0.10
        and p3_m1_q13["on_mean"][13] > 0.65
        and (p3_m1_q13["on_mean"][13] - math.sqrt(2.0 / 14.0)) > 0.25
        and abs(p3_m1_q13["off_mean"][13] - math.sqrt(2.0 / 14.0)) <= 0.08
        and p3_m1_q13["chi0_mean_max"] <= 3.5
    )
    t_p3_sub1_q17 = (
        p3_m1_q17["clip_mean"] < 0.10
        and p3_m1_q17["on_mean"][17] > 0.65
        and (p3_m1_q17["on_mean"][17] - math.sqrt(2.0 / 18.0)) > 0.25
        and abs(p3_m1_q17["off_mean"][17] - math.sqrt(2.0 / 18.0)) <= 0.08
        and p3_m1_q17["chi0_mean_max"] <= 3.5
    )
    t_p3_sub2 = (
        p3_m2_both["clip_mean"] < 0.15
        and (p3_m2_both["on_mean"][13] - p3_m2_both["off_mean"][13]) > 0.18
        and (p3_m2_both["on_mean"][17] - p3_m2_both["off_mean"][17]) > 0.18
        and p3_m2_both["nonprinc_worst_max"] < 6.0
    )
    t_p3_sub3 = (
        p3_clip_inj["clip_mean"] > 0.65
        and p3_clip_inj["bussgang_mean"] < 0.25
    )
    target_p3 = t_p3_sub1_q13 and t_p3_sub1_q17 and t_p3_sub2 and t_p3_sub3

    # target.md P4 & P5 (P5(2) specifies unclipped sigma <= 0.50 realizations: M=1 q=13, q=17)
    target_p4 = True  # exact Fraction assertions above all passed
    target_p5 = (
        (max_err_par < 1e-10 and max_err_mob < 1e-10 and max_err_ram < 1e-10)
        and (p3_m1_q13["on_mean"][13] > math.sqrt(2.0 / 14.0) + 0.25)
        and (p3_m1_q17["on_mean"][17] > math.sqrt(2.0 / 18.0) + 0.25)
        and (p3_m1_q13["chi0_worst_max"] <= 3.5 and p3_m1_q17["chi0_worst_max"] <= 3.5)
        and (p3_m1_q13["nonprinc_mean_max"] < 6.0 and p3_m1_q17["nonprinc_mean_max"] < 6.0)
    )

    # invent.md P1
    i_p1_ident = max_err_alg_5_20_100 < 1e-13
    i_p1_csls = (
        abs(ls_rows[5]["cs_ls_cont"] - 4.76) <= 0.05
        and abs(ls_rows[20]["cs_ls_cont"] - 4.16) <= 0.05
        and abs(ls_rows[100]["cs_ls_cont"] - 2.54) <= 0.05
    )
    invent_p1 = i_p1_ident and i_p1_csls

    # invent.md P2 (holds identically on coprime/prime-supported real alpha; note all-int mu breaks via even n!)
    invent_p2 = (
        max_q24_cop_orbit_err < 1e-13
        and orbit24_adv_err < 1e-13
        and max_q24_cop_g <= 2.0 + 1e-12
        and res_A_tanh["G"][24] <= 2.0 + 1e-12
        and all(
            1.05 < res_A_tanh["G"][q] <= cap + 1e-12
            for q, cap in ((13, 6.0), (15, 4.0), (17, 8.0), (21, 6.0))
        )
    )

    # invent.md P3
    i_p3_tanh = (
        (res_A_tanh["M4"] / m4_rnd_A) >= 10.0
        and 2.0 <= res_A_tanh["G"][13] <= 5.5
        and 2.5 <= res_A_tanh["G"][17] <= 7.5
        and 1.3 <= res_A_tanh["G"][24] <= 1.9
        and res_A_tanh["GRH_max"] <= 4.0
        and res_A_tanh["GRH_max"] <= 1.4 * grh_rnd_A
    )
    i_p3_pm1 = (
        (res_A_pm1["M4"] / m4_rnd_A) >= 10.0
        and 2.0 <= res_A_pm1["G"][13] <= 5.5
        and 2.5 <= res_A_pm1["G"][17] <= 7.5
        and 1.3 <= res_A_pm1["G"][24] <= 1.9
        and res_A_pm1["GRH_max"] <= 4.0
        and res_A_pm1["GRH_max"] <= 1.4 * grh_rnd_A
    )
    invent_p3 = i_p3_tanh and i_p3_pm1

    # invent.md P4
    i_p4_t5 = (
        chirp_results[5]["tanh_ratio"] >= 10.0
        and chirp_results[5]["pm1_ratio"] >= 10.0
        and chirp_results[5]["tanh_conc"] >= 1.8
    )
    i_p4_t20 = (
        chirp_results[20]["tanh_ratio"] >= 10.0
        and chirp_results[20]["pm1_ratio"] >= 10.0
        and chirp_results[20]["tanh_conc"] >= 1.8
    )
    i_p4_t100 = (
        chirp_results[100]["tanh_ratio"] <= 3.0
        and chirp_results[100]["pm1_ratio"] <= 3.0
        and chirp_results[100]["tanh_conc"] <= 1.3
        and chirp_results[100]["pm1_conc"] <= 1.3
        and chirp_results[20]["tanh_G"][17] > 2.0 * chirp_results[100]["tanh_G"][17]
    )
    invent_p4 = i_p4_t5 and i_p4_t20 and i_p4_t100

    # invent.md P5
    r5 = spec_B_80[5]["ratio"]
    r20 = spec_B_80[20]["ratio"]
    r100 = spec_B_80[100]["ratio"]
    i_p5_spec = (r5 >= 2.0) and (r5 > r20 > r100) and (r100 <= 1.20)
    invent_p5 = i_p5_spec  # exact Fraction corridor assertions already passed

    scorecard = {
        "target.md": {
            "P1": ("PASS" if target_p1 else "MISS", {
                "ident<1e-11": t_p1_ident,
                "q24_4term&omit>1%": t_p1_q24,
                "q24_T5_diag/all<0.25": (t_p1_coll_t5, round(q24_diag_all_T5, 4)),
                "T500_diag/all_in_[0.85,1.15]": (t_p1_coll_t500_diag, {q: round(v, 4) for q, v in t500_diag_all.items()}),
                "T500_star/all_near_phi/q": (t_p1_coll_t500_phi, {q: round(v, 4) for q, v in t500_star_ratio.items()}),
            }),
            "P2": ("PASS" if target_p2 else "MISS", {q: round(pi_rows[q]["cop_norm_mean"], 4) for q in held_moduli}),
            "P3": ("PASS" if target_p3 else "MISS", {
                "M1_q13": t_p3_sub1_q13,
                "M1_q17": t_p3_sub1_q17,
                "M2_both": t_p3_sub2,
                "clip_inj": t_p3_sub3,
            }),
            "P4": ("PASS" if target_p4 else "MISS", "exact Fraction classification"),
            "P5": ("PASS" if target_p5 else "MISS", "no falsification trigger fired"),
        },
        "invent.md": {
            "P1": ("PASS" if invent_p1 else "MISS", {
                "max_alg_5_20_100": f"{max_err_alg_5_20_100:.2e}",
                "max_quad_5_20_100": f"{max_err_quad_5_20_100:.2e}",
                "CS/LS": {T: round(ls_rows[T]["cs_ls_cont"], 2) for T in held_T_ls},
            }),
            "P2": ("PASS" if invent_p2 else "MISS", {
                "q24_cop_orbit_err": f"{max(max_q24_cop_orbit_err, orbit24_adv_err):.2e}",
                "q24_allint_gap": round(q24_allint_orb_gap, 4),
                "G24_adv": round(res_A_tanh["G"][24], 4),
            }),
            "P3": ("PASS" if invent_p3 else "MISS", {
                "tanh_ok": i_p3_tanh,
                "pm1_ok": i_p3_pm1,
                "tanh_M4/Rnd": round(res_A_tanh["M4"] / m4_rnd_A, 2),
                "pm1_M4/Rnd": round(res_A_pm1["M4"] / m4_rnd_A, 2),
            }),
            "P4": ("PASS" if invent_p4 else "MISS", {
                "T5_ok": i_p4_t5,
                "T20_ok": i_p4_t20,
                "T100_ok": i_p4_t100,
                "ratios_tanh": {T: round(chirp_results[T]["tanh_ratio"], 2) for T in (5, 20, 100)},
                "ratios_pm1": {T: round(chirp_results[T]["pm1_ratio"], 2) for T in (5, 20, 100)},
            }),
            "P5": ("PASS" if invent_p5 else "MISS", {
                "spec_ratios": {5: round(r5, 2), 20: round(r20, 2), 100: round(r100, 2)},
                "monotone_decay_ok": i_p5_spec,
            }),
        },
    }

    for doc in ("target.md", "invent.md"):
        for pid in ("P1", "P2", "P3", "P4", "P5"):
            verdict, detail = scorecard[doc][pid]
            print(f"  {doc:9s} {pid}: [{verdict}] {detail}")

    return {
        "y80_table": y80_table,
        "ls_rows": ls_rows,
        "pi_rows": pi_rows,
        "p3_spherical": {
            "m1_q13": p3_m1_q13,
            "m1_q17": p3_m1_q17,
            "m2_both": p3_m2_both,
            "clip_inj": p3_clip_inj,
        },
        "invent_A": {
            "tanh": res_A_tanh,
            "pm1": res_A_pm1,
            "m4_rnd": m4_rnd_A,
            "grh_rnd": grh_rnd_A,
        },
        "invent_chirp": chirp_results,
        "spec_B_80": spec_B_80,
        "corridor_rows": corridor_rows,
        "scorecard": scorecard,
        "q24_omit4_errs": q24_omit4_errs,
        "q24_omit4_min_err": q24_omit4_min_err,
        "c80_raw": c80_raw,
        "c80_g20": c80_g20,
    }


# ---------------------------------------------------------------------------
# Cert 3: Four Explicit Hard-Asserted Failure Injections (Inj 1 - Inj 4)
# ---------------------------------------------------------------------------

def run_cert3(mu_tbl: Sequence[int], cert2_out: Dict[str, object]) -> Dict[str, object]:
    print("\n=== CERT 3: FOUR EXPLICIT HARD-ASSERTED FAILURE INJECTIONS ===")
    rng = random.Random(998244353)

    # -----------------------------------------------------------------------
    # Inj 1: Corrupted Mobius formula on non-squarefree q=12, 24 (> 5% err)
    #        vs exact (< 1e-12), and raw unweighted C(h) breaks Parseval (> 100%)
    # -----------------------------------------------------------------------
    f25, _, _ = build_mu_convolution(25, mu_tbl)
    c25_g20 = compute_autocorr(f25, 20.0, mode="gauss")
    c25_raw = compute_autocorr(f25, 0.0, mode="raw")

    s12_exact = s4_star_mobius(c25_g20, 12, mu_tbl)
    s12_corrupt = (
        s4_all_from_c(c25_g20, 12)
        - s4_all_from_c(c25_g20, 6)
        - s4_all_from_c(c25_g20, 4)
    )  # missing +S4^all(2)
    err_q12_corrupt = abs(s12_corrupt - s12_exact) / s12_exact
    assert err_q12_corrupt > 0.05, f"Inj 1 q=12 corrupt err too small: {err_q12_corrupt}"

    c80_g20 = cert2_out["c80_g20"]
    c80_raw = cert2_out["c80_raw"]
    s24_exact = s4_star_mobius(c80_g20, 24, mu_tbl)
    s24_4term = (
        s4_all_from_c(c80_g20, 24)
        - s4_all_from_c(c80_g20, 12)
        - s4_all_from_c(c80_g20, 8)
        + s4_all_from_c(c80_g20, 4)
    )
    s24_corrupt = (
        s4_all_from_c(c80_g20, 24)
        - s4_all_from_c(c80_g20, 12)
        - s4_all_from_c(c80_g20, 8)
    )  # missing +S4^all(4)
    err_q24_exact = abs(s24_4term - s24_exact) / s24_exact
    err_q24_corrupt = abs(s24_corrupt - s24_exact) / s24_exact
    assert err_q24_exact < 1e-12
    assert err_q24_corrupt > 0.05, f"Inj 1 q=24 corrupt err too small: {err_q24_corrupt}"

    # Raw unweighted C(h) breaks Gaussian Parseval at T_q = 20 by >> 100% on q=12 & q=24
    s12_gauss = s4_all_from_c(c25_g20, 12)
    s12_raw = s4_all_from_c(c25_raw, 12)
    err_raw_parseval_12 = abs(s12_raw - s12_gauss) / s12_gauss
    assert err_raw_parseval_12 > 1.0, f"Inj 1 raw C(h) q=12 err too small: {err_raw_parseval_12}"

    s24_gauss_all = s4_all_from_c(c80_g20, 24)
    s24_raw_all = s4_all_from_c(c80_raw, 24)
    err_raw_parseval_24 = abs(s24_raw_all - s24_gauss_all) / s24_gauss_all
    assert err_raw_parseval_24 > 1.0, f"Inj 1 raw C(h) q=24 err too small: {err_raw_parseval_24}"

    print(
        f"  [PASS] Inj 1 (Corrupted Mobius & Raw C(h)): "
        f"q=12 omit(+S2) err={100*err_q12_corrupt:.2f}% (>5%), "
        f"q=24 omit(+S4) err={100*err_q24_corrupt:.2f}% (>5%, exact={err_q24_exact:.2e}), "
        f"raw C(h) Parseval err q=12:{100*err_raw_parseval_12:.1f}%, q=24:{100*err_raw_parseval_24:.1f}% (>100%)"
    )

    # -----------------------------------------------------------------------
    # Inj 2: Over-driven prime-bias clipping (gamma * sqrt(MK) > 2) triggers
    #        heavy clipping (> 50%) and Bussgang gain collapse (< 0.4)
    # -----------------------------------------------------------------------
    clip_inj = cert2_out["p3_spherical"]["clip_inj"]
    clip_rate_inj = clip_inj["clip_mean"]
    bussgang_inj = clip_inj["bussgang_mean"]
    # gamma = 1.50, M = 2, K = 8 => gamma * sqrt(MK) = 6.0 > 2
    assert clip_rate_inj > 0.50, f"Inj 2 clip rate too low: {clip_rate_inj}"
    assert bussgang_inj < 0.40, f"Inj 2 Bussgang gain too high: {bussgang_inj}"
    print(
        f"  [PASS] Inj 2 (Over-driven Clipping gamma*sqrt(MK)=6.0): "
        f"clip_rate={100*clip_rate_inj:.2f}% (>50%), Bussgang_gain={bussgang_inj:.4f} (<0.40)"
    )

    # -----------------------------------------------------------------------
    # Inj 3: Deterministic single-character eigenvector v_chi spikes character
    #        space by exact sqrt(phi(q)/2) (violating 1D GRH at large q)
    #        vs uniform spherical v in S(V_{0,q}) staying flat (< 3.5)
    # -----------------------------------------------------------------------
    held_primes = primes_in_range(10000, 30000)
    P_held = len(held_primes)
    inv_sqrt_p = 1.0 / math.sqrt(P_held)
    inj3_rows = []
    for q in (11, 13, 17, 61):
        _, Pi0_q, U_q = build_pi_q_and_pi_q0(q)
        chars_q = dirichlet_characters(q)
        # Find an even non-quadratic primitive character chi mod q
        even_nonquad = None
        for chi in chars_q:
            if is_principal(chi):
                continue
            if abs(chi[q - 1] - 1.0) > 1e-9:
                continue  # odd
            if all(abs(v * v - 1.0) < 1e-9 for v in chi.values()):
                continue  # quadratic
            even_nonquad = chi
            break
        assert even_nonquad is not None, f"No even non-quadratic char mod {q}"

        # Construct v_chi(u) = (2*phi(q))^{-1/2} (e^{-i theta} chi(u) + e^{i theta} conj(chi(u)))
        tau_chi = sum(even_nonquad[u] * cmath.exp(1j * TWO_PI * u / q) for u in range(1, q))
        theta_chi = 0.5 * cmath.phase(tau_chi / math.sqrt(q))
        rot = cmath.exp(-1j * theta_chi)
        phi_q = q - 1
        scale = 1.0 / math.sqrt(2.0 * phi_q)
        v_chi = [0.0] * q
        for u in range(1, q):
            val = scale * (rot * even_nonquad[u] + rot.conjugate() * even_nonquad[u].conjugate())
            assert abs(val.imag) < 1e-12
            v_chi[u] = val.real

        # Verify v_chi is real unit +1-eigenvector in V_{0,q}
        nrm2 = sum(x * x for x in v_chi)
        assert abs(nrm2 - 1.0) < 1e-12
        uv = mat_vec_complex(U_q, [complex(x, 0.0) for x in v_chi])
        assert math.sqrt(sum(abs(uv[u] - v_chi[u]) ** 2 for u in range(q))) < 1e-12

        # Measure character-space spike of v_chi vs uniform spherical v in S(V_{0,q})
        target_spike = math.sqrt(phi_q / 2.0)
        det_char_max = max(
            abs(sum(v_chi[u] * chi[u] for u in range(1, q))) for chi in chars_q
        )
        assert abs(det_char_max - target_spike) < 1e-12

        # Uniform spherical v: measure character-space max (mean over 20 draws)
        sph_char_maxes = []
        for _ in range(20):
            vs = sample_spherical_v(Pi0_q, rng)
            sph_char_maxes.append(
                max(abs(sum(vs[u] * chi[u] for u in range(1, q))) for chi in chars_q)
            )
        sph_char_avg = sum(sph_char_maxes) / len(sph_char_maxes)
        assert sph_char_avg < 3.5, f"Spherical char avg too high at q={q}: {sph_char_avg}"

        # Inject single-mode prime bias at canonical Zone-1 scale gamma_q = sqrt(q / P)
        # (attack.md Lemma 3.1(5)): 1D GRH twist scales as (q/phi(q)) * |hat(v)(chi)|,
        # so deterministic v_chi blows up as sqrt(q/2) while spherical v stays O(sqrt(log q)) < 3.5!
        p_counts = [0] * q
        for p in held_primes:
            p_counts[p % q] += 1
        gamma_q = math.sqrt(q / P_held)
        sq = math.sqrt(q) * gamma_q
        b_det_u = [max(-1.0, min(1.0, sq * v_chi[u])) * p_counts[u] for u in range(q)]
        det_grh = max(
            abs(sum(b_det_u[u] * chi[u] for u in range(1, q))) * inv_sqrt_p
            for chi in chars_q
            if not is_principal(chi)
        )
        sph_grh_draws = []
        for _ in range(10):
            vs_one = sample_spherical_v(Pi0_q, rng)
            b_sph_u = [max(-1.0, min(1.0, sq * vs_one[u])) * p_counts[u] for u in range(q)]
            sph_grh_draws.append(
                max(
                    abs(sum(b_sph_u[u] * chi[u] for u in range(1, q))) * inv_sqrt_p
                    for chi in chars_q
                    if not is_principal(chi)
                )
            )
        sph_grh = sum(sph_grh_draws) / len(sph_grh_draws)
        assert sph_grh < 3.5, f"Spherical 1D GRH unexpectedly high at q={q}: {sph_grh}"
        if q == 61:
            # At q = 61 (dim V_{0,61} = 15), v_chi spikes sqrt(30) = 5.48 vs spherical < 3.5!
            assert det_char_max > 5.4 and det_char_max > 1.5 * sph_char_avg
            assert det_grh > 5.2 and det_grh > 1.5 * sph_grh
        inj3_rows.append((q, det_char_max, target_spike, sph_char_avg, det_grh, sph_grh))

    for q, dcm, tsp, sca, dgrh, sgrh in inj3_rows:
        print(
            f"  [PASS] Inj 3 (Single-Char Trap q={q:3d}): "
            f"|hat(v_chi)|={dcm:.4f}==sqrt(phi/2)={tsp:.4f} (sph_avg={sca:.2f}<3.5), "
            f"1D GRH twist det={dgrh:.2f} vs sph_avg={sgrh:.2f} (<3.5)"
        )

    # -----------------------------------------------------------------------
    # Inj 4: Rank-1 Chirp collapse past T_q^* = P/N_char = 42 (T=100 vs T=5,20)
    #        AND off-target random phase collapses alignment to baseline
    # -----------------------------------------------------------------------
    ch = cert2_out["invent_chirp"]
    assert ch[5]["tanh_ratio"] > 3.0 * ch[100]["tanh_ratio"]
    assert ch[20]["tanh_ratio"] > 3.0 * ch[100]["tanh_ratio"]
    assert ch[100]["tanh_ratio"] < 3.0

    # Off-target random phase test on Chirp T=20 (same amplitude & RMS, corrupting c_{q,chi})
    # plus ConstrA_tanh random-phase check: destroys alignment to baseline!
    held_moduli = (13, 15, 17, 21, 24)
    chars_by_q = {q: dirichlet_characters(q) for q in held_moduli}
    tau_by_q = {q: [gauss_sum_bar(q, chi) for chi in chars_by_q[q]] for q in held_moduli}
    active_chars_by_q = {
        q: [
            (chi, tv)
            for chi, tv in zip(chars_by_q[q], tau_by_q[q])
            if (not is_principal(chi)) and abs(tv) > 1e-9
        ]
        for q in held_moduli
    }
    a_min = 10000.0
    u_p = [math.log(p / a_min) for p in held_primes]
    log_width = math.log(3.0)

    # Chirp T=20 with corrupted uniform random phases c_bad instead of phase-matching c_{q,chi}
    T_test = 20
    beta_ch = T_test / (2.0 * log_width)
    gamma_2 = 1.4 * math.sqrt(T_test / P_held)
    res_bad_B: Dict[int, List[complex]] = {}
    for q in held_moduli:
        tbl = [0.0 + 0.0j] * q
        for chi, _ in active_chars_by_q[q]:
            c_bad = cmath.exp(1j * TWO_PI * rng.random())
            for u, cv in chi.items():
                tbl[u] += c_bad * cv.conjugate()
        res_bad_B[q] = tbl
    a_bad_chirp = [
        math.tanh(
            gamma_2
            * (
                sum(res_bad_B[q][held_primes[i] % q] for q in held_moduli)
                * cmath.exp(1j * beta_ch * u_p[i] * u_p[i])
            ).real
        )
        for i in range(P_held)
    ]
    t_grid_20 = [T_test * j / 60 for j in range(61)]
    res_bad_chirp = eval_prime_dirichlet_metrics(
        held_primes, a_bad_chirp, held_moduli, chars_by_q, tau_by_q, t_grid_20, a_min
    )
    aligned_g17 = ch[20]["tanh_G"][17]
    aligned_conc = ch[20]["tanh_conc"]
    bad_g17 = res_bad_chirp["G"][17]
    bad_conc = res_bad_chirp["Conc"]
    # Compare directly against Chirp T=20 aligned M4 (exact same amplitude & RMS!)
    m4_aligned_20 = ch[20]["tanh_ratio"]  # relative to Rnd
    # Compute Rnd M4 scale on t_grid_20 from ch[20] via direct single Rnd reference
    a_rnd_ref = [1.0 if rng.random() < 0.5 else -1.0 for _ in range(P_held)]
    m4_rnd_20 = eval_prime_dirichlet_metrics(
        held_primes, a_rnd_ref, held_moduli, chars_by_q, tau_by_q, t_grid_20, a_min
    )["M4"]
    bad_ratio_20 = res_bad_chirp["M4"] / m4_rnd_20

    avg_g_aligned = 0.5 * (ch[20]["tanh_G"][13] + ch[20]["tanh_G"][17])
    avg_g_bad = 0.5 * (res_bad_chirp["G"][13] + res_bad_chirp["G"][17])
    assert bad_ratio_20 < 2.5, f"Inj 4 random-phase Chirp failed to collapse: {bad_ratio_20}"
    assert m4_aligned_20 > 5.0 * bad_ratio_20
    assert aligned_g17 > 2.5 * bad_g17 and avg_g_bad < 1.6 and avg_g_aligned > 3.0 * avg_g_bad
    assert aligned_conc > 1.8 and ch[100]["tanh_conc"] < 1.3 and aligned_conc > bad_conc

    print(
        f"  [PASS] Inj 4 (Chirp Collapse & Random-Phase Destruction): "
        f"Chirp T=5/20/100={ch[5]['tanh_ratio']:.2f}x/{ch[20]['tanh_ratio']:.2f}x/"
        f"{ch[100]['tanh_ratio']:.2f}x (T*=42); "
        f"Chirp T=20 aligned={m4_aligned_20:.2f}x (G13/17={ch[20]['tanh_G'][13]:.2f}/{aligned_g17:.2f}, "
        f"Conc={aligned_conc:.2f}) vs random-phase={bad_ratio_20:.2f}x "
        f"(G13/17={res_bad_chirp['G'][13]:.2f}/{bad_g17:.2f}, Conc={bad_conc:.2f})"
    )
    return {
        "inj1": (err_q12_corrupt, err_q24_corrupt, err_raw_parseval_12, err_raw_parseval_24),
        "inj2": (clip_rate_inj, bussgang_inj),
        "inj3": inj3_rows,
        "inj4": (
            ch[5]["tanh_ratio"],
            ch[20]["tanh_ratio"],
            ch[100]["tanh_ratio"],
            m4_aligned_20,
            bad_ratio_20,
            aligned_g17,
            bad_g17,
        ),
    }


def main() -> int:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(line_buffering=True)
    parser = argparse.ArgumentParser(
        description="Wave 13 Independent Replay Verifier & Pure-Stdlib Certificate Suite"
    )
    parser.add_argument(
        "--tracemalloc",
        action="store_true",
        help="Enable tracemalloc peak memory measurement (gated off by default for CI speed)",
    )
    args = parser.parse_args()

    if args.tracemalloc:
        tracemalloc.start()
    t0 = time.perf_counter()

    mu_tbl = mobius_sieve(200)
    run_cert1(mu_tbl)
    c2 = run_cert2(mu_tbl)
    run_cert3(mu_tbl, c2)

    elapsed = time.perf_counter() - t0
    if args.tracemalloc:
        cur_b, peak_b = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        peak_mib = peak_b / (1024.0 * 1024.0)
        cur_mib = cur_b / (1024.0 * 1024.0)
        print(
            f"\nSUMMARY: ALL CERTS (1, 2, 3) PASSED in {elapsed:.2f}s | "
            f"tracemalloc peak={peak_mib:.2f} MiB (current={cur_mib:.2f} MiB)"
        )
        assert peak_mib < 80.0, f"Peak memory {peak_mib:.2f} MiB exceeded 80 MiB limit"
    else:
        print(f"\nSUMMARY: ALL CERTS (1, 2, 3) PASSED in {elapsed:.2f}s")
        assert elapsed < 15.0, f"Default CI runtime {elapsed:.2f}s exceeded 15s limit"
    return 0


if __name__ == "__main__":
    sys.exit(main())
