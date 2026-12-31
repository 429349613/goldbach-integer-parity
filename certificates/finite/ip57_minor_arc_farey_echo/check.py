#!/usr/bin/env python3
"""Independent Replay Verifier & Finite Certificate for Wave 20
(`g-ip57-phase-preserving-minor-arc-farey-echo-wall`, strictly IP-57 §一.4 + §二).

100% from-scratch pure Python 3 stdlib, cross-platform CI-ready (no third-party
libraries, no `resource` module, no fragile <1e-14 floating-point cancellation
asserts). Supports:
  (default)       CI-ready mode (<15s, <80 MiB): Cert 1 + Cert 3 + fast exact Cert 2
                  (Farey Q in {400,500}, all 4 held-out centers' exact Echo/15-band,
                  Mirsky-Artin, Thm 2.2 self-duality, Lock_260003, tails, 5 odd controls).
  --full-cert2    Full Cert 2 single-shot blind unblinding including 4.53M Vaughan
                  major-arc sweeps (T-P1, I-P2, I-P3) across all 4 held-out centers.
  --cert1-only    Run only Cert 1 (N <= 16384, Q <= 150, 5 odd controls).
  --tracemalloc   Enable Python tracemalloc peak tracking (off by default).

Honesty Firewall:
  Pointwise fixed-even binary Goldbach (1+1) and the Selberg parity barrier
  w_- = 1 - lambda (x) lambda remain UNPROVED / UNBROKEN.
"""
from __future__ import annotations

import argparse
import array
import cmath
from fractions import Fraction
import gc
import math
import operator
import os
import sys
import time
import tracemalloc


# Use C-speed math.sumprod on Python 3.12+ (zero PyFloat boxing), pure-stdlib fallback earlier.
_RAW_SUMPROD = getattr(math, "sumprod", None)


def _sumprod(a, b) -> float:
    if _RAW_SUMPROD is not None:
        return _RAW_SUMPROD(a, b)
    return sum(map(operator.mul, a, b))


# ============================================================================
# 0. Cross-platform diagnostics & basic number-theory utilities
# ============================================================================

def get_linux_vmhwm_kib() -> int | None:
    """Read Linux /proc/self/status VmHWM (peak RSS) if available; None elsewhere."""
    path = "/proc/self/status"
    if not os.path.exists(path):
        return None
    try:
        with open(path, "r", encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("VmHWM:"):
                    parts = line.split()
                    if len(parts) >= 2:
                        return int(parts[1])
    except OSError:
        return None
    return None


def factorize(n: int) -> dict[int, int]:
    """Trial-division factorization of positive integer n."""
    out: dict[int, int] = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            out[d] = e
        d = 3 if d == 2 else d + 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def legendre(a: int, p: int) -> int:
    """Legendre symbol (a / p) for odd prime p."""
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) >> 1, p)
    return -1 if r == p - 1 else r


def jacobi_sqf(a: int, m: int) -> int:
    """Kronecker/Jacobi quadratic character (a / m) for odd squarefree m >= 1."""
    res = 1
    for p in factorize(m):
        res *= legendre(a, p)
        if res == 0:
            return 0
    return res


def euler_phi(n: int) -> int:
    res = n
    for p in factorize(n):
        res -= res // p
    return res


def mobius_int(n: int) -> int:
    fac = factorize(n)
    for e in fac.values():
        if e >= 2:
            return 0
    return -1 if (len(fac) & 1) else 1


def ramanujan_sum_sqf(q: int, n: int) -> int:
    """Exact Ramanujan sum c_q(n) for squarefree q."""
    g = math.gcd(q, n)
    # c_q(n) = mu(q / g) * phi(g)
    return mobius_int(q // g) * euler_phi(g)


def sieve_primes_up_to(limit: int) -> list[int]:
    if limit < 2:
        return []
    is_p = bytearray([1]) * (limit + 1)
    is_p[0] = is_p[1] = 0
    r = int(limit ** 0.5)
    for p in range(2, r + 1):
        if is_p[p]:
            is_p[p * p :: p] = bytes((limit - p * p) // p + 1)
    return [i for i, v in enumerate(is_p) if v]


def compute_analytic_constants() -> tuple[float, float, float]:
    """First-principles accelerated Euler products to < 1e-10 accuracy:
    C2 (twin prime), A_artin (Mirsky-Artin), Pi2_echo (shifted twin echo).
    """
    primes = sieve_primes_up_to(30000)
    pi2 = math.pi * math.pi
    # C2 = (8 / pi^2) * prod_{p>2} p^3*(p-2) / ((p-1)^3*(p+1))
    c2_corr = 1.0
    # A_artin = (6 / pi^2) * prod_p p*(p^2-p-1) / ((p-1)^2*(p+1))
    artin_corr = 1.0
    # Pi2_echo = (9 / pi^2) * prod_{p>=5} p^2*(p-3) / ((p-2)^2*(p+1))
    echo_corr = 1.0
    for p in primes:
        pm1 = p - 1
        pp1 = p + 1
        artin_corr *= (p * (p * p - p - 1)) / (pm1 * pm1 * pp1)
        if p >= 3:
            c2_corr *= (p * p * p * (p - 2)) / (pm1 * pm1 * pm1 * pp1)
        if p >= 5:
            pm2 = p - 2
            echo_corr *= (p * p * (p - 3)) / (pm2 * pm2 * pp1)
    c2 = (8.0 / pi2) * c2_corr
    artin = (6.0 / pi2) * artin_corr
    pi2_echo = (9.0 / pi2) * echo_corr
    return c2, artin, pi2_echo


C2_CONST, ARTIN_CONST, PI2_ECHO_CONST = compute_analytic_constants()


def singular_series(N: int) -> float:
    if N & 1:
        return 0.0
    val = 2.0 * C2_CONST
    for p in factorize(N):
        if p > 2:
            val *= (p - 1.0) / (p - 2.0)
    return val


def singular_series_trunc(N: int, Q0: int) -> float:
    """Exact truncated singular series S_{Q0}(N) = sum_{q<=Q0} mu(q)^2 c_q(N)/phi(q)^2."""
    is_p = bytearray([1]) * (Q0 + 1)
    if Q0 >= 0:
        is_p[0] = 0
    if Q0 >= 1:
        is_p[1] = 0
    mu = [1] * (Q0 + 1)
    mu[0] = 0
    phi = list(range(Q0 + 1))
    for p in range(2, Q0 + 1):
        if is_p[p]:
            for m in range(p * p, Q0 + 1, p):
                is_p[m] = 0
            for m in range(p, Q0 + 1, p):
                mu[m] = -mu[m]
                phi[m] -= phi[m] // p
            p2 = p * p
            for m in range(p2, Q0 + 1, p2):
                mu[m] = 0
    tot = 0.0
    for q in range(1, Q0 + 1):
        if mu[q] != 0:
            g = math.gcd(q, N)
            cq = mu[q // g] * phi[g]
            pq = phi[q]
            tot += cq / (pq * pq)
    return tot


def c_sqf(N: int) -> float:
    """Mirsky-Artin squarefree density c_sqf(N) = prod_{p nmid N} (1 - 1/(p(p-1)))."""
    val = ARTIN_CONST
    for p in factorize(N):
        val /= 1.0 - 1.0 / (p * (p - 1.0))
    return val


def dilog_real(x: float, terms: int = 120) -> float:
    """Real dilogarithm Li_2(x) for |x| <= 1 via direct series (fast for |x| <= 0.75)."""
    s = 0.0
    pw = x
    for k in range(1, terms + 1):
        term = pw / (k * k)
        s += term
        if abs(term) < 1e-17:
            break
        pw *= x
    return s


def simpson(fn, a: float, b: float, n_even: int = 2000) -> float:
    h = (b - a) / n_even
    s = fn(a) + fn(b)
    for k in range(1, n_even):
        s += (4.0 if (k & 1) else 2.0) * fn(a + k * h)
    return s * h / 3.0


# ============================================================================
# 1. Compact Sieve Table (is_prime, sqf, lam, prime-powers) <= 14 MiB at 4.53M
# ============================================================================

class SieveTable:
    """Low-memory sieve up to N_max using bytearray + array('b') + small pp dict."""

    def __init__(self, n_max: int):
        self.n_max = n_max
        is_p = bytearray([1]) * (n_max + 1)
        is_p[0] = is_p[1] = 0
        sqf = bytearray([1]) * (n_max + 1)
        sqf[0] = 0
        pf = array.array("H", [0]) * (n_max + 1)
        root = int(n_max ** 0.5)
        for p in range(2, root + 1):
            if is_p[p]:
                p2 = p * p
                cnt = (n_max - p2) // p + 1
                is_p[p2::p] = bytes(cnt)
                cnt2 = (n_max - p2) // p2 + 1
                sqf[p2::p2] = bytes(cnt2)
                if p > 2:
                    # Only odd primes needed in pf since we handle powers of 2 via slicing
                    pf[p2::p] = array.array("H", [p]) * cnt

        # Compute Liouville lambda(n) = (-1)^Omega(n) fast:
        # Step 1: odd n only (half as many loop iterations)
        lam = array.array("b", [0]) * (n_max + 1)
        lam[1] = 1
        for n in range(3, n_max + 1, 2):
            p = pf[n]
            lam[n] = -1 if p == 0 else -lam[n // p]
        del pf

        # Step 2: fill all even n = 2^e * odd via C-level slice copies
        odd_pos = lam[1::2]
        odd_neg = array.array("b", (-v for v in odd_pos))
        e = 1
        pw2 = 2
        while pw2 <= n_max:
            step = pw2 << 1
            cnt = (n_max - pw2) // step + 1
            src = odd_neg if (e & 1) else odd_pos
            lam[pw2::step] = src[:cnt]
            pw2 = step
            e += 1
        del odd_pos, odd_neg

        # Prime powers p^k (k >= 2) <= n_max (~400 entries at 4.53M)
        pp_dict: dict[int, float] = {}
        for p in range(2, root + 1):
            if is_p[p]:
                lp = math.log(p)
                pk = p * p
                while pk <= n_max:
                    pp_dict[pk] = lp
                    pk *= p

        self.is_p = is_p
        self.sqf = sqf
        self.lam = lam
        self.pp_dict = pp_dict


# ============================================================================
# 2. Pure-stdlib FFT (for Cert 1 exact Ramanujan-sinc kernel & Thm 2.2 F(x))
# ============================================================================

def fft_inplace(a: list[complex], inv: bool = False) -> None:
    """In-place radix-2 Cooley-Tukey FFT (pure Python 3 stdlib, C-speed map stages)."""
    n = len(a)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            a[i], a[j] = a[j], a[i]
    sign = 2.0 * math.pi if inv else -2.0 * math.pi
    mul, add, sub = operator.mul, operator.add, operator.sub
    for i in range(0, n, 2):
        u, v = a[i], a[i + 1]
        a[i], a[i + 1] = u + v, u - v
    if n >= 4:
        w1 = 1j if inv else -1j
        for i in range(0, n, 4):
            a0, a1, a2, a3 = a[i], a[i + 1], a[i + 2], a[i + 3]
            a3w = a3 * w1
            a[i], a[i + 2] = a0 + a2, a0 - a2
            a[i + 1], a[i + 3] = a1 + a3w, a1 - a3w
    length = 8
    while length <= n:
        half = length >> 1
        ang = sign / length
        tw = [complex(math.cos(ang * k), math.sin(ang * k)) for k in range(half)]
        if half <= 16 or half >= 16384:
            # In-place loop for tiny stages and huge stages (>=16384 avoids 8+ MiB slice copies!)
            for i in range(0, n, length):
                i_h = i + half
                for k in range(half):
                    u = a[i + k]
                    v = a[i_h + k] * tw[k]
                    a[i + k] = u + v
                    a[i_h + k] = u - v
        else:
            for i in range(0, n, length):
                u = a[i : i + half]
                v = list(map(mul, a[i + half : i + length], tw))
                a[i : i + half] = map(add, u, v)
                a[i + half : i + length] = map(sub, u, v)
        length <<= 1
    if inv:
        inv_n = 1.0 / n
        a[:] = [x * inv_n for x in a]


def exact_fft_major_arc_bundle(
    N: int, Q0_in: int | list[int], vecs: dict[str, list[float]]
) -> dict[str, object]:
    """Exact analytic Ramanujan-sinc kernel integration on M(Q0) via FFT for small N.

    Accepts either a single Q0 or a list Q0_list (sharing one forward FFT of vecs).
    """
    single = isinstance(Q0_in, int)
    Q0_list = [Q0_in] if single else list(Q0_in)
    M = 1
    while M < 2 * N:
        M <<= 1
    names = list(vecs.keys())
    hats: dict[str, list[complex]] = {}
    i = 0
    while i < len(names):
        n1 = names[i]
        v1 = vecs[n1]
        if i + 1 < len(names):
            n2 = names[i + 1]
            v2 = vecs[n2]
            buf = [complex(v1[k], v2[k]) if k < N else 0j for k in range(M)]
            fft_inplace(buf, False)
            h1 = [0j] * M
            h2 = [0j] * M
            for k in range(M):
                ak = buf[k]
                amk = buf[(M - k) % M].conjugate()
                h1[k] = 0.5 * (ak + amk)
                h2[k] = -0.5j * (ak - amk)
            hats[n1] = h1
            hats[n2] = h2
            i += 2
        else:
            buf = [complex(v1[k], 0.0) if k < N else 0j for k in range(M)]
            fft_inplace(buf, False)
            hats[n1] = buf
            i += 1

    Q_max = max(Q0_list)
    phi = list(range(Q_max + 1))
    mu = [1] * (Q_max + 1)
    for p in range(2, Q_max + 1):
        if phi[p] == p:
            for m in range(p, Q_max + 1, p):
                phi[m] -= phi[m] // p
                mu[m] = -mu[m]
            for m in range(p * p, Q_max + 1, p * p):
                mu[m] = 0

    def build_for_Q0(Q0: int) -> dict[str, object]:
        K = [0.0] * N
        K[0] = sum(2.0 * Q0 * phi[q] / (q * N) for q in range(1, Q0 + 1))
        for q in range(1, Q0 + 1):
            dq = Q0 / (q * N)
            cq = [0.0] * q
            for d in range(1, q + 1):
                if q % d == 0 and mu[q // d]:
                    val = d * mu[q // d]
                    for r in range(0, q, d):
                        cq[r] += val
            twopi_dq = 2.0 * math.pi * dq
            for k in range(1, N):
                ck = cq[k % q]
                if ck:
                    K[k] += ck * math.sin(twopi_dq * k) / (math.pi * k)

        W_ref = [0j] * M
        W_ref[N] = complex(K[0], 0.0)
        for k in range(1, N):
            kv = complex(K[k], 0.0)
            W_ref[N + k] = kv
            W_ref[N - k] = kv
        fft_inplace(W_ref, False)
        W_ref_conj = [x.conjugate() / M for x in W_ref]

        K0_arr = [0j] * M
        K0_arr[0] = complex(K[0], 0.0)
        for k in range(1, N):
            kv = complex(K[k], 0.0)
            K0_arr[k] = kv
            K0_arr[M - k] = kv
        fft_inplace(K0_arr, False)
        K0_conj = [x.conjugate() / M for x in K0_arr]

        def I_M_pair(a_name: str, b_name: str) -> float:
            ha, hb = hats[a_name], hats[b_name]
            return sum((ha[j] * hb[j] * W_ref_conj[j]).real for j in range(M))

        def G_pair(a_name: str, b_name: str) -> float:
            va, vb = vecs[a_name], vecs[b_name]
            return sum(va[m] * vb[N - m] for m in range(1, N))

        def L2_M_pair(a_name: str, b_name: str) -> float:
            ha, hb = hats[a_name], hats[b_name]
            return sum((ha[j] * hb[j].conjugate() * K0_conj[j]).real for j in range(M))

        def dot_pair(a_name: str, b_name: str) -> float:
            va, vb = vecs[a_name], vecs[b_name]
            return sum(va[m] * vb[m] for m in range(1, N))

        def abs_minor_prod(a_name: str, b_name: str) -> float:
            is_major_grid = bytearray(M)
            for q in range(1, Q0 + 1):
                dq = Q0 / (q * N)
                for a in range(1, q + 1):
                    if math.gcd(a, q) == 1:
                        ctr = a / q
                        lo_i = math.ceil((ctr - dq) * M)
                        hi_i = math.floor((ctr + dq) * M)
                        for idx in range(lo_i, hi_i + 1):
                            is_major_grid[idx % M] = 1
            ha, hb = hats[a_name], hats[b_name]
            s = 0.0
            for j in range(M):
                if not is_major_grid[j]:
                    s += abs(ha[j]) * abs(hb[j])
            return s / M

        return {
            "I_M": I_M_pair,
            "G": G_pair,
            "L2_M": L2_M_pair,
            "dot": dot_pair,
            "abs_minor_prod": abs_minor_prod,
        }

    if single:
        return build_for_Q0(Q0_list[0])
    return {Q0: build_for_Q0(Q0) for Q0 in Q0_list}


# ============================================================================
# 3. Streaming Low-Memory Vaughan & 3-Tier LCM Major-Arc Integrator (up to 4.53M)
# ============================================================================

_GL_CACHE: dict[int, tuple[list[float], list[float]]] = {}


def gauss_legendre(m: int) -> tuple[list[float], list[float]]:
    if m in _GL_CACHE:
        return _GL_CACHE[m]
    nodes: list[float] = []
    weights: list[float] = []
    half = (m + 1) >> 1
    for i in range(half):
        x = math.cos(math.pi * (i + 0.75) / (m + 0.5))
        for _ in range(12):
            p0, p1 = 1.0, x
            for k in range(2, m + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = m * (x * p1 - p0) / (x * x - 1.0)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-15:
                break
        w = 2.0 / ((1.0 - x * x) * dp * dp)
        nodes.append(-x)
        weights.append(w)
        if i != m - 1 - i:
            nodes.append(x)
            weights.append(w)
    pairs = sorted(zip(nodes, weights))
    res = ([p[0] for p in pairs], [p[1] for p in pairs])
    _GL_CACHE[m] = res
    return res


def prepare_vaughan_templates(U: int, V: int) -> dict[str, object]:
    """Precompute Vaughan divisor tables a_U and c_{U,V} with periodic templates."""
    UV = U * V
    lim = max(U, V)
    is_p = bytearray([1]) * (lim + 1)
    is_p[0] = is_p[1] = 0
    for p in range(2, int(lim ** 0.5) + 1):
        if is_p[p]:
            is_p[p * p :: p] = bytes((lim - p * p) // p + 1)
    mu = [1] * (U + 1)
    mu[0] = 0
    for p in range(2, U + 1):
        if is_p[p]:
            for k in range(p, U + 1, p):
                mu[k] = -mu[k]
            p2 = p * p
            for k in range(p2, U + 1, p2):
                mu[k] = 0
    lam_s = [0.0] * (V + 1)
    for p in range(2, V + 1):
        if is_p[p]:
            lp = math.log(p)
            pk = p
            while pk <= V:
                lam_s[pk] = lp
                pk *= p
    c_arr = [0.0] * (UV + 1)
    for d in range(1, U + 1):
        if mu[d]:
            c_arr[d] -= mu[d] * math.log(d)
    for u in range(1, U + 1):
        if mu[u]:
            mu_u = mu[u]
            for v in range(1, V + 1):
                if lam_s[v]:
                    c_arr[u * v] -= mu_u * lam_s[v]

    # Periodic templates to eliminate small-divisor Python loops
    P_a = 2310 if U >= 11 else 210
    tpl_a = [0] * P_a
    rem_mu: list[tuple[int, int]] = []
    for d in range(1, U + 1):
        if mu[d]:
            if P_a % d == 0:
                for k in range(0, P_a, d):
                    tpl_a[k] += mu[d]
            else:
                rem_mu.append((d, mu[d]))

    P_c = 30030 if UV >= 1000 else 2520
    tpl_c = [0.0] * P_c
    rem_c: list[tuple[int, float]] = []
    for m in range(1, UV + 1):
        cm = c_arr[m]
        if cm != 0.0:
            if P_c % m == 0:
                for k in range(0, P_c, m):
                    tpl_c[k] += cm
            else:
                rem_c.append((m, cm))

    return {
        "U": U,
        "V": V,
        "lam_s": lam_s,
        "P_a": P_a,
        "tpl_a": tpl_a,
        "rem_mu": rem_mu,
        "P_c": P_c,
        "tpl_c": tpl_c,
        "rem_c": rem_c,
    }


def eval_vaughan_chunk(
    lo: int, hi: int, tpl: dict[str, object], sv: SieveTable
) -> tuple[array.array, array.array, array.array]:
    """Compute exact (Lam, C, T) on half-open interval [lo, hi) using tiny RAM & C-speed ops."""
    ln = hi - lo
    P_a = tpl["P_a"]
    tpl_a = tpl["tpl_a"]
    rem_mu = tpl["rem_mu"]
    P_c = tpl["P_c"]
    tpl_c = tpl["tpl_c"]
    rem_c = tpl["rem_c"]
    V = tpl["V"]
    lam_s = tpl["lam_s"]

    r_a = lo % P_a
    aU = (tpl_a[r_a:] + tpl_a * (ln // P_a + 1))[:ln]
    for d, md in rem_mu:
        st = ((lo + d - 1) // d) * d - lo
        for idx in range(st, ln, d):
            aU[idx] += md

    r_c = lo % P_c
    cval = (tpl_c[r_c:] + tpl_c * (ln // P_c + 1))[:ln]
    for m, cm in rem_c:
        st = ((lo + m - 1) // m) * m - lo
        for idx in range(st, ln, m):
            cval[idx] += cm

    is_p = sv.is_p
    mlog = math.log
    # Update cval in-place ONLY where aU != 0 (~20-25% of integers!)
    for idx, au in enumerate(aU):
        if au:
            cval[idx] += au * mlog(lo + idx)
    if lo <= V:
        top_v = min(V + 1, hi)
        for n in range(lo, top_v):
            lv_s = lam_s[n]
            if lv_s:
                cval[n - lo] += lv_s
    del aU

    # Build sparse Lam using C-speed bytearray.find(1) over primes + ~400 prime powers!
    Lam = array.array("d", [0.0]) * ln
    pos = is_p.find(1, lo, hi)
    while pos != -1:
        Lam[pos - lo] = mlog(pos)
        pos = is_p.find(1, pos + 1, hi)
    for pk, lp in sv.pp_dict.items():
        if lo <= pk < hi:
            Lam[pk - lo] = lp

    C = array.array("d", cval)
    del cval
    T = array.array("d", map(operator.sub, Lam, C))
    return Lam, C, T


def make_lcm_cover(q_list: list[int], max_L: int) -> list[tuple[int, list[int]]]:
    """Pack moduli in q_list into LCM groups with L <= max_L."""
    remaining = set(q_list)
    groups: list[tuple[int, list[int]]] = []
    for q in sorted(q_list, reverse=True):
        if q not in remaining:
            continue
        L = q
        qs = [q]
        for q2 in sorted(remaining, reverse=True):
            if q2 == q:
                continue
            nl = math.lcm(L, q2)
            if nl <= max_L:
                L = nl
                qs.append(q2)
        for q2 in list(remaining):
            if L % q2 == 0 and q2 not in qs:
                qs.append(q2)
        for q2 in qs:
            remaining.discard(q2)
        groups.append((L, qs))
    return groups


def streaming_vaughan_and_major_arcs(
    N: int,
    U: int,
    V: int,
    Q0_list: list[int],
    sv: SieveTable,
    need_lamT: bool = False,
    lock_M: int | None = None,
    B_bins: int = 32,
) -> dict[str, object]:
    """Single-pass streaming symmetric-chunk-pair Vaughan + 3-tier LCM major-arc engine.

    Uses residue-major flat array('d') moment buffers so F_q[r] contracts via C-speed
    sum(map(mul, ...)), plus exact Mobius folding over divisors d|q (zero DFTs!).
    """
    Q_max = max(Q0_list)
    tpl = prepare_vaughan_templates(U, V)
    H = B_bins >> 1
    B = H << 1
    half_N = N >> 1

    # Ultra-fine sub-bins ONLY for q <= 4 (only 4 tiny moduli: 1, 2, 3, 4!),
    # then LCM-packed sub-binned tier 3A (5..12), tier 3B (13..q1), tier 2 (q1+1..q2), tier 1 (q2+1..Q_max)!
    q_uf = min(Q_max, 4)
    if Q_max <= 35:
        q_3a = min(Q_max, 10)
        q1 = q_3a
        q2 = Q_max
    else:
        q_3a = min(Q_max, 12)
        q1 = max(q_3a, min(30, Q_max // 5))
        q2 = max(q1, min(60, (2 * Q_max) // 5))

    fine_sub: dict[int, int] = {}
    for q in range(1, q_uf + 1):
        fine_sub[q] = max(1, int(math.ceil(8.0 * (Q_max / q) / B)))

    t3a_qs = [q for q in range(q_uf + 1, q_3a + 1)]
    t3b_qs = [q for q in range(q_3a + 1, q1 + 1)]
    t2_qs = [q for q in range(q1 + 1, q2 + 1)]
    t1_qs = [q for q in range(q2 + 1, Q_max + 1)]

    t3a_sub = max(1, int(math.ceil(8.0 * (Q_max / max(1, q_uf + 1)) / B))) if t3a_qs else 1
    t3b_sub = max(1, int(math.ceil(8.0 * (Q_max / max(1, q_3a + 1)) / B))) if t3b_qs else 1

    t3a_groups = make_lcm_cover(t3a_qs, 240) if t3a_qs else []
    t3b_groups = make_lcm_cover(t3b_qs, 400) if t3b_qs else []
    t2_groups = make_lcm_cover(t2_qs, 600) if t2_qs else []
    t1_groups = make_lcm_cover(t1_qs, 1000) if t1_qs else []

    fnames = ["Lam", "T"]
    if need_lamT:
        fnames.append("lamT")
    if lock_M is not None:
        fnames.append("dLock")

    # Residue-major flat array('f') buffers (4 bytes/float -> 2x less RAM, 7 digits >> 2e-4 grid error!)
    m0_all: dict[str, dict[int, array.array]] = {fn: {} for fn in fnames}
    m1_all: dict[str, dict[int, array.array]] = {fn: {} for fn in fnames}
    m2_all: dict[str, dict[int, array.array]] = {fn: {} for fn in fnames}
    tier_of_q: dict[int, int] = {}
    sub_of_q: dict[int, int] = {}
    bin_bounds: list[tuple[int, int]] = [(0, 0)] * B

    for q in range(1, Q_max + 1):
        if q <= q_uf:
            tier = 3; sk = fine_sub[q]
        elif q <= q_3a:
            tier = 3; sk = t3a_sub
        elif q <= q1:
            tier = 3; sk = t3b_sub
        elif q <= q2:
            tier = 2; sk = 1
        else:
            tier = 1; sk = 1
        tier_of_q[q] = tier
        sub_of_q[q] = sk
        sz = (B * sk) * q
        for fn in fnames:
            eff_tier = tier
            if fn == "lamT" and Q_max > 35 and q > q1:
                eff_tier = 1
            m0_all[fn][q] = array.array("f", [0.0]) * sz
            if eff_tier >= 2:
                m1_all[fn][q] = array.array("f", [0.0]) * sz
            if eff_tier >= 3:
                m2_all[fn][q] = array.array("f", [0.0]) * sz

    G_acc = {
        "LL": 0.0, "CC": 0.0, "CT": 0.0, "TT": 0.0,
        "lamT_lamT": 0.0, "LamP_lamT": 0.0, "LamP_lamC": 0.0,
        "w_evil_TT": 0.0, "fM_fM": 0.0, "Tp_Tp": 0.0,
    }
    dot_acc = {
        "CC": 0.0, "TT": 0.0, "CT": 0.0, "LL": 0.0,
        "Tp_Tp": 0.0, "lamT_lamT": 0.0,
    }

    mul = operator.mul
    is_p = sv.is_p
    lam_arr = sv.lam

    # Cache normalized offset vectors (t_arr, t2_arr) by length -> eliminates ~58M generator steps!
    t_cache: dict[int, tuple[array.array, array.array]] = {}

    def get_t_vecs(length: int) -> tuple[array.array, array.array]:
        res_t = t_cache.get(length)
        if res_t is None:
            half_m1 = 0.5 * (length - 1)
            inv_l = 1.0 / length
            ta = array.array("d", ((i - half_m1) * inv_l for i in range(length)))
            t2a = array.array("d", map(mul, ta, ta))
            if len(t_cache) > 16:
                t_cache.clear()
            t_cache[length] = (ta, t2a)
            return ta, t2a
        return res_t

    def accumulate_bin_moments(
        b_idx: int, lo: int, hi: int, vecs_chunk: dict[str, array.array]
    ) -> None:
        bin_bounds[b_idx] = (lo, hi)
        ln = hi - lo
        t_arr, t2_arr = get_t_vecs(ln)

        # Extract sparse nonzero indices of Lam ONCE using C-speed bytearray.find(1) + pp_dict (~6,500 primes/chunk!)
        sparse_fns = [fn for fn in ("Lam", "dLock") if fn in vecs_chunk]
        dense_fns = [fn for fn in ("T", "lamT") if fn in vecs_chunk]
        nz_Lam: list[int] = []
        if sparse_fns:
            pos = is_p.find(1, lo, hi)
            while pos != -1:
                nz_Lam.append(pos - lo)
                pos = is_p.find(1, pos + 1, hi)
            for pk in sv.pp_dict:
                if lo <= pk < hi:
                    nz_Lam.append(pk - lo)
            nz_Lam.sort()

        # 1) Ultra-fine q <= 4 (only 1..4!) using cached (st, st2) and sparse primes for Lam/dLock
        for q in range(1, q_uf + 1):
            sub_k = fine_sub[q]
            Bq = B * sub_k
            for s in range(sub_k):
                s_lo = (s * ln) // sub_k
                s_hi = ((s + 1) * ln) // sub_k
                if s_lo >= s_hi:
                    continue
                sln = s_hi - s_lo
                n_lo = lo + s_lo
                sb_idx = b_idx * sub_k + s
                st, st2 = get_t_vecs(sln)
                for fn in sparse_fns:
                    arr_v = vecs_chunk[fn]
                    r0 = m0_all[fn][q]; r1 = m1_all[fn][q]; r2 = m2_all[fn][q]
                    for idx in nz_Lam:
                        if idx < s_lo:
                            continue
                        if idx >= s_hi:
                            break
                        v0 = arr_v[idx]
                        if v0 != 0.0:
                            ts = st[idx - s_lo]
                            idx_flat = ((lo + idx) % q) * Bq + sb_idx
                            r0[idx_flat] += v0
                            r1[idx_flat] += v0 * ts
                            r2[idx_flat] += v0 * ts * ts
                for fn in dense_fns:
                    arr_v = vecs_chunk[fn]
                    sub_v = arr_v[s_lo:s_hi]
                    sub_v1 = array.array("d", map(mul, sub_v, st))
                    sub_v2 = array.array("d", map(mul, sub_v, st2))
                    r0 = m0_all[fn][q]; r1 = m1_all[fn][q]; r2 = m2_all[fn][q]
                    for r_off in range(q):
                        if r_off >= sln:
                            break
                        idx_flat = ((n_lo + r_off) % q) * Bq + sb_idx
                        r0[idx_flat] += sum(sub_v[r_off::q])
                        r1[idx_flat] += sum(sub_v1[r_off::q])
                        r2[idx_flat] += sum(sub_v2[r_off::q])

        # Helper for sub-binned LCM tier 3 (used by both t3a and t3b)
        def accum_t3_sub_groups(groups: list[tuple[int, list[int]]], sk: int) -> None:
            if not groups:
                return
            Bq = B * sk
            for s in range(sk):
                s_lo = (s * ln) // sk
                s_hi = ((s + 1) * ln) // sk
                if s_lo >= s_hi:
                    continue
                sln = s_hi - s_lo
                n_lo = lo + s_lo
                sb_idx = b_idx * sk + s
                st, st2 = get_t_vecs(sln) if sk > 1 else (t_arr, t2_arr)

                for fn in sparse_fns:
                    arr_v = vecs_chunk[fn]
                    s_items = []
                    for idx in nz_Lam:
                        if idx < s_lo:
                            continue
                        if idx >= s_hi:
                            break
                        v0 = arr_v[idx]
                        if v0 != 0.0:
                            ts = st[idx - s_lo]
                            s_items.append((lo + idx, v0, v0 * ts, v0 * ts * ts))
                    for L, qs in groups:
                        s0 = [0.0] * L; s1 = [0.0] * L; s2 = [0.0] * L
                        for n, v0, v1, v2 in s_items:
                            r = n % L
                            s0[r] += v0; s1[r] += v1; s2[r] += v2
                        for q in qs:
                            r0 = m0_all[fn][q]; r1 = m1_all[fn][q]; r2 = m2_all[fn][q]
                            for r in range(L):
                                idx_flat = (r % q) * Bq + sb_idx
                                r0[idx_flat] += s0[r]; r1[idx_flat] += s1[r]; r2[idx_flat] += s2[r]

                for fn in dense_fns:
                    arr_v = vecs_chunk[fn]
                    sub_v = arr_v[s_lo:s_hi] if sk > 1 else arr_v
                    sub_v1 = array.array("d", map(mul, sub_v, st))
                    sub_v2 = array.array("d", map(mul, sub_v, st2))
                    for L, qs in groups:
                        s0 = [0.0] * L; s1 = [0.0] * L; s2 = [0.0] * L
                        if L >= (sln >> 2):
                            r = n_lo % L
                            for idx in range(sln):
                                s0[r] += sub_v[idx]; s1[r] += sub_v1[idx]; s2[r] += sub_v2[idx]
                                r += 1
                                if r == L:
                                    r = 0
                        else:
                            for r_off in range(L):
                                r = (n_lo + r_off) % L
                                s0[r] = sum(sub_v[r_off::L])
                                s1[r] = sum(sub_v1[r_off::L])
                                s2[r] = sum(sub_v2[r_off::L])
                        for q in qs:
                            r0 = m0_all[fn][q]; r1 = m1_all[fn][q]; r2 = m2_all[fn][q]
                            for r in range(L):
                                idx_flat = (r % q) * Bq + sb_idx
                                r0[idx_flat] += s0[r]; r1[idx_flat] += s1[r]; r2[idx_flat] += s2[r]

        accum_t3_sub_groups(t3a_groups, t3a_sub)
        accum_t3_sub_groups(t3b_groups, t3b_sub)

        # Tier 2 & Tier 1 (coarse bins B, residue-major index = rq * B + b_idx)
        if sparse_fns and (t2_groups or t1_groups):
            for fn in sparse_fns:
                arr_v = vecs_chunk[fn]
                items = [(lo + idx, arr_v[idx], arr_v[idx] * t_arr[idx])
                         for idx in nz_Lam if arr_v[idx] != 0.0]
                for L, qs in t2_groups:
                    s0 = [0.0] * L; s1 = [0.0] * L
                    for n, v0, v1 in items:
                        r = n % L
                        s0[r] += v0; s1[r] += v1
                    for q in qs:
                        r0 = m0_all[fn][q]; r1 = m1_all[fn][q]
                        for r in range(L):
                            idx_flat = (r % q) * B + b_idx
                            r0[idx_flat] += s0[r]; r1[idx_flat] += s1[r]
                for L, qs in t1_groups:
                    s0 = [0.0] * L
                    for n, v0, _ in items:
                        s0[n % L] += v0
                    for q in qs:
                        r0 = m0_all[fn][q]
                        for r in range(L):
                            r0[(r % q) * B + b_idx] += s0[r]

        for fn in dense_fns:
            arr_v = vecs_chunk[fn]
            need_t2_here = (fn != "lamT" or Q_max <= 35)
            arr_v1 = array.array("d", map(mul, arr_v, t_arr)) if (t2_groups and need_t2_here) else None

            for L, qs in t2_groups:
                if need_t2_here:
                    s0 = [0.0] * L; s1 = [0.0] * L
                    if L >= (ln >> 2):
                        r = lo % L
                        for idx in range(ln):
                            s0[r] += arr_v[idx]; s1[r] += arr_v1[idx]
                            r += 1
                            if r == L:
                                r = 0
                    else:
                        for r_off in range(L):
                            r = (lo + r_off) % L
                            s0[r] = sum(arr_v[r_off::L])
                            s1[r] = sum(arr_v1[r_off::L])
                    for q in qs:
                        r0 = m0_all[fn][q]; r1 = m1_all[fn][q]
                        for r in range(L):
                            idx_flat = (r % q) * B + b_idx
                            r0[idx_flat] += s0[r]; r1[idx_flat] += s1[r]
                else:
                    s0 = [0.0] * L
                    if L >= (ln >> 2):
                        r = lo % L
                        for idx in range(ln):
                            s0[r] += arr_v[idx]
                            r += 1
                            if r == L:
                                r = 0
                    else:
                        for r_off in range(L):
                            s0[(lo + r_off) % L] = sum(arr_v[r_off::L])
                    for q in qs:
                        r0 = m0_all[fn][q]
                        for r in range(L):
                            r0[(r % q) * B + b_idx] += s0[r]

            for L, qs in t1_groups:
                s0 = [0.0] * L
                if L >= (ln >> 2):
                    r = lo % L
                    for idx in range(ln):
                        s0[r] += arr_v[idx]
                        r += 1
                        if r == L:
                            r = 0
                else:
                    for r_off in range(L):
                        s0[(lo + r_off) % L] = sum(arr_v[r_off::L])
                for q in qs:
                    r0 = m0_all[fn][q]
                    for r in range(L):
                        r0[(r % q) * B + b_idx] += s0[r]

    # Precompute chi_M table mod M if lock_M is small, else compute Legendre on primes
    chi_M_tab: list[int] | None = None
    if lock_M is not None and lock_M <= 10000:
        chi_M_tab = [legendre(r, lock_M) for r in range(lock_M)]

    def make_extra_vecs(
        lo: int, hi: int, Lam: array.array, T: array.array
    ) -> tuple[array.array | None, array.array | None]:
        lamT = None
        if need_lamT:
            lam_slice = lam_arr[lo:hi]
            lamT = array.array("d", map(mul, lam_slice, T))
        dLock = None
        if lock_M is not None:
            ln = hi - lo
            dLock = array.array("d", [0.0]) * ln
            M_val = lock_M
            for idx in range(ln):
                lv = Lam[idx]
                if lv != 0.0:
                    n = lo + idx
                    r = n % M_val
                    if r == 0:
                        dLock[idx] = -lv
                    else:
                        c = chi_M_tab[r] if chi_M_tab is not None else legendre(r, M_val)
                        dLock[idx] = c * lv
        return lamT, dLock

    # Stream symmetric chunk pairs!
    left_span = half_N - 1  # integers 1 .. half_N - 1
    for b in range(H):
        lo_L = 1 + (b * left_span) // H
        hi_L = 1 + ((b + 1) * left_span) // H
        lo_R = N - hi_L + 1
        hi_R = N - lo_L + 1

        # Include midpoint half_N in the last left chunk for major-arc moments!
        if b == H - 1:
            Lam_L_full, C_L_full, T_L_full = eval_vaughan_chunk(lo_L, half_N + 1, tpl, sv)
            Lam_L = Lam_L_full[:-1]
            C_L = C_L_full[:-1]
            T_L = T_L_full[:-1]
            # Midpoint exact self-terms
            mid_Lam = Lam_L_full[-1]
            mid_C = C_L_full[-1]
            mid_T = T_L_full[-1]
            mid_lam = lam_arr[half_N]
            mid_lamT = mid_lam * mid_T
            mid_LamP = math.log(half_N) if is_p[half_N] else 0.0
            G_acc["LL"] += mid_Lam * mid_Lam
            G_acc["CC"] += mid_C * mid_C
            G_acc["CT"] += mid_C * mid_T
            G_acc["TT"] += mid_T * mid_T
            G_acc["lamT_lamT"] += mid_lamT * mid_lamT
            G_acc["LamP_lamT"] += mid_LamP * mid_lamT
            G_acc["LamP_lamC"] += mid_LamP * (mid_lam * mid_C)
            w_ev_mid = (1 + (1 if is_p[half_N] else 0) * mid_lam) ** 2
            G_acc["w_evil_TT"] += w_ev_mid * mid_T * mid_T
            dot_acc["LL"] += mid_Lam * mid_Lam
            dot_acc["CC"] += mid_C * mid_C
            dot_acc["TT"] += mid_T * mid_T
            dot_acc["CT"] += mid_C * mid_T
            dot_acc["lamT_lamT"] += mid_lamT * mid_lamT
            if lock_M is not None:
                r_m = half_N % lock_M
                c_m = 0 if r_m == 0 else (chi_M_tab[r_m] if chi_M_tab else legendre(r_m, lock_M))
                fM_mid = (1 + c_m) * mid_Lam if r_m != 0 else 0.0
                G_acc["fM_fM"] += fM_mid * fM_mid
                Tp_mid = fM_mid - mid_C
                G_acc["Tp_Tp"] += Tp_mid * Tp_mid
                dot_acc["Tp_Tp"] += Tp_mid * Tp_mid
        else:
            Lam_L, C_L, T_L = eval_vaughan_chunk(lo_L, hi_L, tpl, sv)
            Lam_L_full, C_L_full, T_L_full = Lam_L, C_L, T_L

        Lam_R, C_R, T_R = eval_vaughan_chunk(lo_R, hi_R, tpl, sv)

        # Pairwise convolutions G(f, g; N) on left + right mirror pairs
        Lam_R_rev = Lam_R[::-1]
        C_R_rev = C_R[::-1]
        T_R_rev = T_R[::-1]

        G_acc["LL"] += 2.0 * _sumprod(Lam_L, Lam_R_rev)
        G_acc["CC"] += 2.0 * _sumprod(C_L, C_R_rev)
        G_acc["CT"] += _sumprod(C_L, T_R_rev) + _sumprod(T_L, C_R_rev)
        G_acc["TT"] += 2.0 * _sumprod(T_L, T_R_rev)

        lam_L_sl = lam_arr[lo_L:hi_L]
        lam_R_sl = lam_arr[lo_R:hi_R]
        lamT_L_c = array.array("d", map(mul, lam_L_sl, T_L))
        lamT_R_c = array.array("d", map(mul, lam_R_sl, T_R))
        G_acc["lamT_lamT"] += 2.0 * _sumprod(lamT_L_c, lamT_R_c[::-1])

        # Prime-only Lam_P cross-term R(Lam_P, lam*T) via exact prime-power subtraction from R(Lam, lam*T)!
        ln_c = hi_L - lo_L
        G_acc["LamP_lamT"] += _sumprod(Lam_L, lamT_R_c[::-1]) + _sumprod(Lam_R, lamT_L_c[::-1])
        # Subtract exact prime-power (k >= 2) terms where Lam != Lam_P (~400 total entries in pp_dict)
        for pk, lp in sv.pp_dict.items():
            if lo_L <= pk < hi_L:
                G_acc["LamP_lamT"] -= lp * lamT_R_c[hi_R - 1 - (N - pk)]
            elif lo_R <= pk < hi_R:
                G_acc["LamP_lamT"] -= lp * lamT_L_c[(N - pk) - lo_L]
        # Exact w_evil(m, n) * T(m) * T(n) = TT + prime-endpoint difference using C-speed bytearray.find(1)!
        w_ev_diff = 0.0
        pos = is_p.find(1, lo_L, hi_L)
        while pos != -1:
            idx = pos - lo_L
            tl = T_L[idx]
            if tl != 0.0:
                m_r = hi_R - 1 - idx
                tr = T_R[ln_c - 1 - idx]
                if tr != 0.0:
                    we = (1 + lam_arr[m_r]) * (1 + lam_arr[pos] * is_p[m_r])
                    w_ev_diff += (we - 1) * tl * tr
            pos = is_p.find(1, pos + 1, hi_L)
        pos = is_p.find(1, lo_R, hi_R)
        while pos != -1:
            m_l = N - pos
            if not is_p[m_l]:
                idx = m_l - lo_L
                tl = T_L[idx]
                tr = T_R[pos - lo_R]
                if tl != 0.0 and tr != 0.0:
                    we = 1 + lam_arr[m_l]
                    w_ev_diff += (we - 1) * tl * tr
            pos = is_p.find(1, pos + 1, hi_R)
        G_acc["w_evil_TT"] += 2.0 * (_sumprod(T_L, T_R_rev) + w_ev_diff)

        # Exact L2 norms
        dot_acc["LL"] += _sumprod(Lam_L, Lam_L) + _sumprod(Lam_R, Lam_R)
        dot_acc["CC"] += _sumprod(C_L, C_L) + _sumprod(C_R, C_R)
        dot_acc["TT"] += _sumprod(T_L, T_L) + _sumprod(T_R, T_R)
        dot_acc["CT"] += _sumprod(C_L, T_L) + _sumprod(C_R, T_R)
        dot_acc["lamT_lamT"] += _sumprod(lamT_L_c, lamT_L_c) + _sumprod(lamT_R_c, lamT_R_c)

        # Accumulate major-arc bin moments (left bin b, right bin B-1-b)
        hi_L_mom = half_N + 1 if b == H - 1 else hi_L
        lamT_Lf, dLock_Lf = make_extra_vecs(lo_L, hi_L_mom, Lam_L_full, T_L_full)
        lamT_Rf, dLock_Rf = make_extra_vecs(lo_R, hi_R, Lam_R, T_R)

        if lock_M is not None:
            # Verify R(f_M, f_M) and ||T'||_2^2 directly
            dL_L = dLock_Lf[:ln_c]
            dL_R = dLock_Rf
            fM_L = array.array("d", (Lam_L[i] + dL_L[i] for i in range(ln_c)))
            fM_R = array.array("d", (Lam_R[i] + dL_R[i] for i in range(ln_c)))
            G_acc["fM_fM"] += 2.0 * _sumprod(fM_L, fM_R[::-1])
            Tp_L = array.array("d", (T_L[i] + dL_L[i] for i in range(ln_c)))
            Tp_R = array.array("d", (T_R[i] + dL_R[i] for i in range(ln_c)))
            G_acc["Tp_Tp"] += 2.0 * _sumprod(Tp_L, Tp_R[::-1])
            dot_acc["Tp_Tp"] += _sumprod(Tp_L, Tp_L) + _sumprod(Tp_R, Tp_R)

        vecs_L = {"Lam": Lam_L_full, "T": T_L_full}
        vecs_R = {"Lam": Lam_R, "T": T_R}
        if need_lamT:
            vecs_L["lamT"] = lamT_Lf
            vecs_R["lamT"] = lamT_Rf
        if lock_M is not None:
            vecs_L["dLock"] = dLock_Lf
            vecs_R["dLock"] = dLock_Rf

        accumulate_bin_moments(b, lo_L, hi_L_mom, vecs_L)
        accumulate_bin_moments(B - 1 - b, lo_R, hi_R, vecs_R)
        del Lam_L, C_L, T_L, Lam_L_full, C_L_full, T_L_full, Lam_R, C_R, T_R
        del Lam_R_rev, C_R_rev, T_R_rev, lamT_L_c, lamT_R_c, lamT_Lf, dLock_Lf, lamT_Rf, dLock_Rf, vecs_L, vecs_R

    # Precompute Mobius-weighted divisors (d, d * mu(q/d)) for all q <= Q_max:
    # Exact identity: sum_{(a,q)=1} e(-aN/q) S_f(a/q+b) S_g(a/q+b) = sum_{d|q} d*mu(q/d) sum_r F_d[r] G_d[(N-r)%d]!
    mu_q = [mobius_int(k) for k in range(Q_max + 1)]
    mob_divs: list[list[tuple[int, int]]] = [[] for _ in range(Q_max + 1)]
    for q in range(1, Q_max + 1):
        mob_divs[q] = [(d, d * mu_q[q // d]) for d in range(1, q + 1) if q % d == 0 and mu_q[q // d] != 0]

    # Now integrate over major arcs M(Q0) for each Q0 in Q0_list via exact Mobius folding (ZERO DFTs!)
    by_Q0: dict[int, dict[str, float]] = {}
    for Q0 in Q0_list:
        acc = {
            "I_M_LL": 0.0, "I_M_CC": 0.0, "I_M_CT": 0.0, "I_M_TT": 0.0,
            "L2_M_C": 0.0, "L2_M_T": 0.0, "Re_M_C_Tconj": 0.0,
            "I_M_lamT_lamT": 0.0, "I_M_Tp_Tp": 0.0, "L2_M_Tp": 0.0,
        }
        for q in range(1, Q0 + 1):
            u_max = Q0 / q
            tier = tier_of_q[q]
            sub_k = sub_of_q[q]
            Bq = B * sub_k

            if sub_k > 1:
                cbs: list[float] = []
                hqs: list[float] = []
                for bi in range(B):
                    lo_b, hi_b = bin_bounds[bi]
                    ln_b = hi_b - lo_b
                    for s in range(sub_k):
                        s_lo = (s * ln_b) // sub_k
                        s_hi = ((s + 1) * ln_b) // sub_k
                        n_lo = lo_b + s_lo
                        sln = max(1, s_hi - s_lo)
                        cbs.append(0.5 * (n_lo + lo_b + s_hi - 1))
                        hqs.append(float(sln))
            else:
                cbs = [0.5 * (lo_b + hi_b - 1) for lo_b, hi_b in bin_bounds]
                hqs = [float(hi_b - lo_b) for lo_b, hi_b in bin_bounds]

            # Residue-major delta_{r, bi} for tier 1 (or lamT on q > q1 when Q_max > 35)
            need_cbr = (tier == 1) or (need_lamT and Q_max > 35 and q > q1)
            dbr = None
            if need_cbr:
                dbr = [[0.0] * B for _ in range(q)]
                for bi in range(B):
                    lo_b, hi_b = bin_bounds[bi]
                    cb_b = cbs[bi]
                    for r in range(q):
                        first = lo_b + ((r - lo_b) % q)
                        if first < hi_b:
                            cnt = (hi_b - 1 - first) // q + 1
                            dbr[r][bi] = (first + 0.5 * (cnt - 1) * q) - cb_b

            m_gl = max(8, int(math.ceil(3.6 * u_max)) + 10)
            xs, ws = gauss_legendre(m_gl)
            half_m = m_gl >> 1
            mdivs = mob_divs[q]

            # Slice residue-major moment arrays into per-residue views (O(q) once per q!)
            m0_L_r = [m0_all["Lam"][q][r * Bq : (r + 1) * Bq] for r in range(q)]
            m0_T_r = [m0_all["T"][q][r * Bq : (r + 1) * Bq] for r in range(q)]
            m1_L_r = [m1_all["Lam"][q][r * Bq : (r + 1) * Bq] for r in range(q)] if q in m1_all["Lam"] else None
            m1_T_r = [m1_all["T"][q][r * Bq : (r + 1) * Bq] for r in range(q)] if q in m1_all["T"] else None
            m2_L_r = [m2_all["Lam"][q][r * Bq : (r + 1) * Bq] for r in range(q)] if q in m2_all["Lam"] else None
            m2_T_r = [m2_all["T"][q][r * Bq : (r + 1) * Bq] for r in range(q)] if q in m2_all["T"] else None
            m0_lt_r = [m0_all["lamT"][q][r * Bq : (r + 1) * Bq] for r in range(q)] if need_lamT else None
            m1_lt_r = [m1_all["lamT"][q][r * Bq : (r + 1) * Bq] for r in range(q)] if (need_lamT and q in m1_all["lamT"]) else None
            m2_lt_r = [m2_all["lamT"][q][r * Bq : (r + 1) * Bq] for r in range(q)] if (need_lamT and q in m2_all["lamT"]) else None
            m0_dl_r = [m0_all["dLock"][q][r * Bq : (r + 1) * Bq] for r in range(q)] if lock_M is not None else None
            m1_dl_r = [m1_all["dLock"][q][r * Bq : (r + 1) * Bq] for r in range(q)] if (lock_M is not None and q in m1_all["dLock"]) else None
            m2_dl_r = [m2_all["dLock"][q][r * Bq : (r + 1) * Bq] for r in range(q)] if (lock_M is not None and q in m2_all["dLock"]) else None

            mcos, msin = math.cos, math.sin
            for idx_x in range(half_m, m_gl):
                x, w = xs[idx_x], ws[idx_x]
                u = u_max * x
                beta = u / N
                twopi_b = 2.0 * math.pi * beta
                du = (2.0 if ((m_gl & 1) == 0 or idx_x > half_m) else 1.0) * u_max * w / N
                eNu = complex(mcos(-2.0 * math.pi * u), msin(-2.0 * math.pi * u))

                # Build basis vectors of length Bq ONCE per GL node -> C-speed sum(map(mul, ...))!
                ec_re = [mcos(twopi_b * c) for c in cbs]
                ec_im = [msin(twopi_b * c) for c in cbs]

                FL = [0j] * q
                FT = [0j] * q
                Flt = [0j] * q if need_lamT else None
                Fdl = [0j] * q if lock_M is not None else None

                if tier == 3:
                    c1_re = [-(twopi_b * hqs[bi]) * ec_im[bi] for bi in range(Bq)]
                    c1_im = [(twopi_b * hqs[bi]) * ec_re[bi] for bi in range(Bq)]
                    c2_re = [-0.5 * (twopi_b * hqs[bi]) ** 2 * ec_re[bi] for bi in range(Bq)]
                    c2_im = [-0.5 * (twopi_b * hqs[bi]) ** 2 * ec_im[bi] for bi in range(Bq)]
                    for r in range(q):
                        s0, s1, s2 = m0_L_r[r], m1_L_r[r], m2_L_r[r]
                        FL[r] = complex(
                            _sumprod(s0, ec_re) + _sumprod(s1, c1_re) + _sumprod(s2, c2_re),
                            _sumprod(s0, ec_im) + _sumprod(s1, c1_im) + _sumprod(s2, c2_im),
                        )
                        s0, s1, s2 = m0_T_r[r], m1_T_r[r], m2_T_r[r]
                        FT[r] = complex(
                            _sumprod(s0, ec_re) + _sumprod(s1, c1_re) + _sumprod(s2, c2_re),
                            _sumprod(s0, ec_im) + _sumprod(s1, c1_im) + _sumprod(s2, c2_im),
                        )
                    if need_lamT:
                        for r in range(q):
                            s0, s1, s2 = m0_lt_r[r], m1_lt_r[r], m2_lt_r[r]
                            Flt[r] = complex(
                                _sumprod(s0, ec_re) + _sumprod(s1, c1_re) + _sumprod(s2, c2_re),
                                _sumprod(s0, ec_im) + _sumprod(s1, c1_im) + _sumprod(s2, c2_im),
                            )
                    if lock_M is not None:
                        for r in range(q):
                            s0, s1, s2 = m0_dl_r[r], m1_dl_r[r], m2_dl_r[r]
                            Fdl[r] = complex(
                                _sumprod(s0, ec_re) + _sumprod(s1, c1_re) + _sumprod(s2, c2_re),
                                _sumprod(s0, ec_im) + _sumprod(s1, c1_im) + _sumprod(s2, c2_im),
                            )
                elif tier == 2:
                    c1_re = [-(twopi_b * hqs[bi]) * ec_im[bi] for bi in range(Bq)]
                    c1_im = [(twopi_b * hqs[bi]) * ec_re[bi] for bi in range(Bq)]
                    for r in range(q):
                        s0, s1 = m0_L_r[r], m1_L_r[r]
                        FL[r] = complex(
                            _sumprod(s0, ec_re) + _sumprod(s1, c1_re),
                            _sumprod(s0, ec_im) + _sumprod(s1, c1_im),
                        )
                        s0, s1 = m0_T_r[r], m1_T_r[r]
                        FT[r] = complex(
                            _sumprod(s0, ec_re) + _sumprod(s1, c1_re),
                            _sumprod(s0, ec_im) + _sumprod(s1, c1_im),
                        )
                    if need_lamT:
                        if m1_lt_r is not None:
                            for r in range(q):
                                s0, s1 = m0_lt_r[r], m1_lt_r[r]
                                Flt[r] = complex(
                                    _sumprod(s0, ec_re) + _sumprod(s1, c1_re),
                                    _sumprod(s0, ec_im) + _sumprod(s1, c1_im),
                                )
                        else:
                            for r in range(q):
                                s0 = m0_lt_r[r]; dr = dbr[r]
                                s0_d = list(map(mul, s0, dr))
                                Flt[r] = complex(
                                    _sumprod(s0, ec_re) - twopi_b * _sumprod(s0_d, ec_im),
                                    _sumprod(s0, ec_im) + twopi_b * _sumprod(s0_d, ec_re),
                                )
                    if lock_M is not None:
                        for r in range(q):
                            s0, s1 = m0_dl_r[r], m1_dl_r[r]
                            Fdl[r] = complex(
                                _sumprod(s0, ec_re) + _sumprod(s1, c1_re),
                                _sumprod(s0, ec_im) + _sumprod(s1, c1_im),
                            )
                else:
                    for r in range(q):
                        dr = dbr[r]
                        s0 = m0_L_r[r]
                        s0_d = list(map(mul, s0, dr))
                        FL[r] = complex(
                            _sumprod(s0, ec_re) - twopi_b * _sumprod(s0_d, ec_im),
                            _sumprod(s0, ec_im) + twopi_b * _sumprod(s0_d, ec_re),
                        )
                        s0 = m0_T_r[r]
                        s0_d = list(map(mul, s0, dr))
                        FT[r] = complex(
                            _sumprod(s0, ec_re) - twopi_b * _sumprod(s0_d, ec_im),
                            _sumprod(s0, ec_im) + twopi_b * _sumprod(s0_d, ec_re),
                        )
                    if need_lamT:
                        for r in range(q):
                            s0 = m0_lt_r[r]; dr = dbr[r]
                            s0_d = list(map(mul, s0, dr))
                            Flt[r] = complex(
                                _sumprod(s0, ec_re) - twopi_b * _sumprod(s0_d, ec_im),
                                _sumprod(s0, ec_im) + twopi_b * _sumprod(s0_d, ec_re),
                            )
                    if lock_M is not None:
                        for r in range(q):
                            s0 = m0_dl_r[r]; dr = dbr[r]
                            s0_d = list(map(mul, s0, dr))
                            Fdl[r] = complex(
                                _sumprod(s0, ec_re) - twopi_b * _sumprod(s0_d, ec_im),
                                _sumprod(s0, ec_im) + twopi_b * _sumprod(s0_d, ec_re),
                            )

                # Exact Mobius-folded contraction over divisors d | q (O(sigma(q)), zero DFTs!)
                for d, wt_d in mdivs:
                    w_du = wt_d * du
                    if d == q:
                        FdL, FdT = FL, FT
                        Fdlt = Flt
                        Fddl = Fdl
                    else:
                        FdL = [0j] * d
                        FdT = [0j] * d
                        for r in range(q):
                            rd = r % d
                            FdL[rd] += FL[r]
                            FdT[rd] += FT[r]
                        if need_lamT:
                            Fdlt = [0j] * d
                            for r in range(q):
                                Fdlt[r % d] += Flt[r]
                        if lock_M is not None:
                            Fddl = [0j] * d
                            for r in range(q):
                                Fddl[r % d] += Fdl[r]
                    Nd = N % d
                    s_LL = 0j; s_CC = 0j; s_CT = 0j; s_TT = 0j
                    l2_C = 0.0; l2_T = 0.0; re_CT = 0.0
                    s_lt = 0j; s_Tp = 0j; l2_Tp = 0.0
                    for r in range(d):
                        rc = (Nd - r) % d
                        fl_r = FdL[r]; ft_r = FdT[r]; fc_r = fl_r - ft_r
                        fl_c = FdL[rc]; ft_c = FdT[rc]; fc_c = fl_c - ft_c
                        s_LL += fl_r * fl_c
                        s_CC += fc_r * fc_c
                        s_CT += fc_r * ft_c
                        s_TT += ft_r * ft_c
                        l2_C += fc_r.real * fc_r.real + fc_r.imag * fc_r.imag
                        l2_T += ft_r.real * ft_r.real + ft_r.imag * ft_r.imag
                        re_CT += fc_r.real * ft_r.real + fc_r.imag * ft_r.imag
                    acc["I_M_LL"] += (s_LL * eNu).real * w_du
                    acc["I_M_CC"] += (s_CC * eNu).real * w_du
                    acc["I_M_CT"] += (s_CT * eNu).real * w_du
                    acc["I_M_TT"] += (s_TT * eNu).real * w_du
                    acc["L2_M_C"] += l2_C * w_du
                    acc["L2_M_T"] += l2_T * w_du
                    acc["Re_M_C_Tconj"] += re_CT * w_du
                    if need_lamT:
                        for r in range(d):
                            s_lt += Fdlt[r] * Fdlt[(Nd - r) % d]
                        acc["I_M_lamT_lamT"] += (s_lt * eNu).real * w_du
                    if lock_M is not None:
                        for r in range(d):
                            tp_r = FdT[r] + Fddl[r]
                            tp_c = FdT[(Nd - r) % d] + Fddl[(Nd - r) % d]
                            s_Tp += tp_r * tp_c
                            l2_Tp += tp_r.real * tp_r.real + tp_r.imag * tp_r.imag
                        acc["I_M_Tp_Tp"] += (s_Tp * eNu).real * w_du
                        acc["L2_M_Tp"] += l2_Tp * w_du
        by_Q0[Q0] = acc

    del m0_all, m1_all, m2_all
    return {"G": G_acc, "dot": dot_acc, "by_Q0": by_Q0}


# ============================================================================
# 4. Exact Farey Sequence Streamer (O(Q^2) time, O(1) memory)
# ============================================================================

def analyze_farey_order(Q: int) -> dict[str, object]:
    """Stream exact Farey sequence F_Q on R/Z and measure all top-octave,
    cycle, half-arc (w <= 1), and Archimedean L1 residual statistics.
    """
    Q2 = float(Q * Q)
    # Generate consecutive triples (q_prev, q_curr, q_next) around the circle.
    # Start: (0, 1) -> (1, Q) -> ... -> (1, 1) -> back to (1, Q).
    a0, q0 = 0, 1
    a1, q1 = 1, Q
    total_meas = 0.0
    total_arcs = 0
    top_meas = 0.0
    top_arcs = 0
    # Cumulative tails for lambda in {1/4, 1/2, 2/3, 3/4}
    lam_cuts = (0.25, 0.5, 2.0 / 3.0, 0.75)
    lam_meas = [0.0, 0.0, 0.0, 0.0]

    min_top_cyc = 1e9
    max_top_cyc = -1.0
    top_cyc_le2 = 0
    w_le1_count = 0
    w_le1_meas = 0.0
    arch_all = 0.0
    arch_top = 0.0

    def record_arc(qL: int, q: int, qR: int) -> None:
        nonlocal total_meas, total_arcs, top_meas, top_arcs
        nonlocal min_top_cyc, max_top_cyc, top_cyc_le2
        nonlocal w_le1_count, w_le1_meas, arch_all, arch_top
        bL = 1.0 / (q * (q + qL))
        bR = 1.0 / (q * (q + qR))
        meas = bL + bR
        wL = Q2 * bL
        wR = Q2 * bR
        C = wL + wR

        total_meas += meas
        total_arcs += 1
        if wL <= 1.0:
            w_le1_count += 1
            w_le1_meas += bL
        if wR <= 1.0:
            w_le1_count += 1
            w_le1_meas += bR

        arch = abs(math.sin(math.pi * C))
        arch_all += arch

        for idx, lc in enumerate(lam_cuts):
            if q > lc * Q:
                lam_meas[idx] += meas

        if 2 * q > Q:
            top_meas += meas
            top_arcs += 1
            arch_top += arch
            if C < min_top_cyc:
                min_top_cyc = C
            if C > max_top_cyc:
                max_top_cyc = C
            if C <= 2.0:
                top_cyc_le2 += 1

    # Walk all fractions strictly inside (0, 1]
    while not (a1 == 1 and q1 == 1):
        k = (Q + q0) // q1
        a2, q2 = k * a1 - a0, k * q1 - q0
        record_arc(q0, q1, q2)
        a0, q0, a1, q1 = a1, q1, a2, q2
    # Final fraction 1/1 (q=1) has cyclic neighbors qL = Q and qR = Q
    record_arc(q0, 1, Q)

    return {
        "Q": Q,
        "total_meas": total_meas,
        "total_arcs": total_arcs,
        "top_arcs": top_arcs,
        "top_count_ratio": top_arcs / total_arcs,
        "top_meas": top_meas,
        "lam_meas": dict(zip(lam_cuts, lam_meas)),
        "mean_top_cyc": (Q2 * top_meas) / top_arcs,
        "min_top_cyc": min_top_cyc,
        "max_top_cyc": max_top_cyc,
        "prob_top_cyc_le2": top_cyc_le2 / top_arcs,
        "w_le1_count_frac": w_le1_count / (2 * total_arcs),
        "w_le1_meas": w_le1_meas,
        "arch_top_share": arch_top / arch_all,
    }


# ============================================================================
# 5. Exact Composite Echo & Multi-Modulus Gram Matrices (IP-57 §二.3)
# ============================================================================

def primitive_root_mod_pk(p: int, e: int) -> int:
    """Find smallest primitive root modulo p^e (odd prime p)."""
    pe = p ** e
    phi = (p - 1) * (p ** (e - 1))
    pfacs = list(factorize(phi).keys())
    for g in range(2, pe):
        if math.gcd(g, p) != 1:
            continue
        if all(pow(g, phi // q, pe) != 1 for q in pfacs):
            return g
    raise RuntimeError(f"No primitive root mod {p}^{e}")


def all_characters_mod_q(q: int) -> list[tuple[int, dict[int, complex]]]:
    """Enumerate all Dirichlet characters chi mod q as (conductor q*, table {a: chi(a)}).
    Uses CRT decomposition into prime-power cyclic factors (for small q <= 105).
    """
    fac = factorize(q)
    # Build cyclic factor generators & tables
    part_lists: list[list[tuple[int, int, dict[int, complex]]]] = []
    for p, e in sorted(fac.items()):
        pe = p ** e
        chars_pe: list[tuple[int, int, dict[int, complex]]] = []
        if p == 2:
            if e == 1:
                chars_pe.append((1, 2, {1: 1.0 + 0j}))
            elif e == 2:
                chars_pe.append((1, 4, {1: 1.0 + 0j, 3: 1.0 + 0j}))
                chars_pe.append((4, 4, {1: 1.0 + 0j, 3: -1.0 + 0j}))
            else:
                # (Z/2^e Z)* = <-1> x <5> of order 2 x 2^(e-2)
                ord5 = 1 << (e - 2)
                dlog: dict[int, tuple[int, int]] = {}
                for sgn in (0, 1):
                    pw = 1 if sgn == 0 else pe - 1
                    for j in range(ord5):
                        dlog[pw] = (sgn, j)
                        pw = (pw * 5) % pe
                for a_s in (0, 1):
                    for b_s in range(ord5):
                        tab = {}
                        for u, (sgn, j) in dlog.items():
                            ang = math.pi * (a_s * sgn) + 2.0 * math.pi * (b_s * j) / ord5
                            tab[u] = complex(math.cos(ang), math.sin(ang))
                        # Determine exact conductor 2^c
                        cond = 1
                        if a_s != 0 or b_s != 0:
                            # check smallest 2^c such that tab[u] depends only on u mod 2^c
                            for c in range(2, e + 1):
                                mod_c = 1 << c
                                ok = True
                                for u, val in tab.items():
                                    u2 = (u + mod_c) % pe
                                    if abs(tab[u2] - val) > 1e-9:
                                        ok = False
                                        break
                                if ok:
                                    cond = mod_c
                                    break
                        chars_pe.append((cond, pe, tab))
        else:
            g = primitive_root_mod_pk(p, e)
            phi = (p - 1) * (p ** (e - 1))
            dlog_p: dict[int, int] = {}
            pw = 1
            for j in range(phi):
                dlog_p[pw] = j
                pw = (pw * g) % pe
            for k in range(phi):
                tab = {}
                for u, j in dlog_p.items():
                    ang = 2.0 * math.pi * (k * j) / phi
                    tab[u] = complex(math.cos(ang), math.sin(ang))
                # Conductor: smallest p^c (0 <= c <= e)
                if k == 0:
                    cond = 1
                else:
                    cond = pe
                    for c in range(1, e):
                        mod_c = p ** c
                        ok = True
                        for u, val in tab.items():
                            if abs(tab[(u + mod_c) % pe] - val) > 1e-9:
                                ok = False
                                break
                        if ok:
                            cond = mod_c
                            break
                chars_pe.append((cond, pe, tab))
        part_lists.append(chars_pe)

    # Cartesian product across prime powers
    units_q = [a for a in range(1, q + 1) if math.gcd(a, q) == 1]
    res: list[tuple[int, dict[int, complex]]] = [(1, {a: 1.0 + 0j for a in units_q})]
    for chars_pe in part_lists:
        nxt: list[tuple[int, dict[int, complex]]] = []
        for c_acc, t_acc in res:
            for c_p, pe, t_p in chars_pe:
                tab_new = {a: t_acc[a] * t_p[a % pe] for a in units_q}
                nxt.append((c_acc * c_p, tab_new))
        res = nxt
    return res


def exact_echo_formula(N: int, cond: int, chi_tab: dict[int, complex], q: int) -> complex:
    """Master echo formula: 1_{mu^2(cond)=1} * 1_{(cond, N)=1} * mu(cond) * chi*(N) / prod_{p|cond}(p-2)."""
    if cond == 1:
        return 1.0 + 0j
    mu_c = mobius_int(cond)
    if mu_c == 0 or math.gcd(cond, N) > 1:
        return 0.0 + 0j
    # Evaluate chi*(N): find any u in (Z/qZ)* with u == N (mod cond)
    chi_star_N = None
    for a, val in chi_tab.items():
        if (a - N) % cond == 0:
            chi_star_N = val
            break
    assert chi_star_N is not None
    denom = 1
    for p in factorize(cond):
        denom *= (p - 2)
    return (mu_c * chi_star_N) / denom


def solve_linear_complex(A: list[list[complex]], b: list[complex]) -> list[complex]:
    """Pure-stdlib Gaussian elimination with partial pivoting."""
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-13:
            raise ValueError("Singular matrix")
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for r in range(col + 1, n):
            f = M[r][col] / pv
            if f != 0j:
                for c in range(col, n + 1):
                    M[r][c] -= f * M[col][c]
    x = [0j] * n
    for i in range(n - 1, -1, -1):
        s = M[i][n]
        for j in range(i + 1, n):
            s -= M[i][j] * x[j]
        x[i] = s / M[i][i]
    return x


def det_complex(A: list[list[complex]]) -> complex:
    n = len(A)
    M = [row[:] for row in A]
    det = 1.0 + 0j
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-14:
            return 0.0 + 0j
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        pv = M[col][col]
        det *= pv
        for r in range(col + 1, n):
            f = M[r][col] / pv
            for c in range(col, n):
                M[r][c] -= f * M[col][c]
    return det


# ============================================================================
# 6. Theorem 2.2 Cross-Moment Self-Duality Evaluator (W(x) = sin^6(pi x))
# ============================================================================

def what_sin6(xi: float) -> complex:
    """Exact Fourier transform of W(x) = sin^6(pi x) on [0, 1]."""
    k = round(xi)
    if abs(xi - k) < 1e-11:
        if k == 0:
            return 5.0 / 16.0 + 0j
        if abs(k) == 1:
            return -15.0 / 64.0 + 0j
        if abs(k) == 2:
            return 3.0 / 32.0 + 0j
        if abs(k) == 3:
            return -1.0 / 64.0 + 0j
        return 0.0 + 0j
    x2 = xi * xi
    denom = xi * (x2 - 1.0) * (x2 - 4.0) * (x2 - 9.0)
    ang = -math.pi * xi
    pref = complex(math.cos(ang), math.sin(ang)) * (math.sin(math.pi * xi) / math.pi)
    return pref * (-11.25 / denom)


def verify_thm22_poisson_duality(
    N: int, d: int, sv: SieveTable, H_mult: int = 35
) -> tuple[float, float, float]:
    """Verify exact Theorem 2.2 (target.md) for W(x) = sin^6(pi x) and f = Lambda.

    LHS = sum_{m + d*k = N} Lambda(m) * sin^6(pi * d*k / N)
    RHS = (1/d1) sum_{g | m} Lambda(m) * sum_{|h| <= H_mult*d1} W_hat(h/d1) * e(-(m/g)*h*d1_inv/N1)
    Evaluates the exact truncated h-sum F(x) = sum_{|h|<=H} W_hat(h/d1) e(-x*h)
    directly for small d1 or via oversampled FFT + local Taylor (exact to <1e-12)
    without ever invoking Poisson summation.
    """
    g = math.gcd(d, N)
    d1 = d // g
    N1 = N // g
    d1_inv = pow(d1, -1, N1) if N1 > 1 else 0
    is_p = sv.is_p
    pp_dict = sv.pp_dict

    # Exact LHS
    lhs = 0.0
    for k in range(1, (N - 1) // d + 1):
        dk = d * k
        m = N - dk
        lm = math.log(m) if is_p[m] else pp_dict.get(m, 0.0)
        if lm:
            s = math.sin(math.pi * dk / N)
            s2 = s * s
            lhs += lm * (s2 * s2 * s2)

    # Collect nonzero m < N divisible by g where Lambda(m) != 0
    if g == 1:
        # All primes + prime powers < N
        m_list = None
    else:
        fac_g = factorize(g)
        if len(fac_g) >= 2:
            # omega(g) >= 2 => NO prime power is divisible by g => both LHS and RHS are 0 identically!
            return lhs, 0.0, abs(lhs)
        p0 = next(iter(fac_g.keys()))
        m_list = []
        pk = p0
        lp0 = math.log(p0)
        while pk < N:
            if pk % g == 0:
                m_list.append((pk, lp0))
            pk *= p0

    H = H_mult * d1

    # Small case (g > 1 or small N*H): direct exact summation over h
    if m_list is not None or (N <= 2000 and H <= 2000):
        wh = [what_sin6(h / d1) for h in range(H + 1)]
        if m_list is None:
            m_list = [(m, math.log(m)) for m in range(2, N) if is_p[m]]
            for pk, lp in pp_dict.items():
                if pk < N:
                    m_list.append((pk, lp))
        rhs = 0.0
        for m, lm in m_list:
            rm = ((m // g) * d1_inv) % N1
            ang1 = -2.0 * math.pi * rm / N1
            w1 = complex(math.cos(ang1), math.sin(ang1))
            pw = w1
            acc = wh[0].real
            for h in range(1, H + 1):
                acc += 2.0 * (wh[h] * pw).real
                pw *= w1
            rhs += lm * acc
        rhs /= d1
        return lhs, rhs, abs(lhs - rhs)

    # Large coprime case (g == 1): Greengard-Lee deconvolved Gaussian NUFFT (beta=2.3, m_sp=16)
    # Truncation exp(-256/9.2)=8e-13, aliasing exp(-46)=7e-21, deconv<=1600 -> <1e-12 precision,
    # directly populating half-size packed FFT Z without intermediate spectrum array c!
    M = 4096
    while M < int(3.3 * H) + 16:
        M <<= 1
    beta_g = 2.3
    m_sp = 16
    inv_4b = 0.25 / beta_g
    norm_g = 1.0 / math.sqrt(4.0 * math.pi * beta_g)
    twopi_over_M = 2.0 * math.pi / M
    M2 = M >> 1

    def c_spec(h: int) -> complex:
        if h > H:
            return 0j
        if h == 0:
            return what_sin6(0.0) * norm_g
        om = twopi_over_M * h
        return what_sin6(h / d1) * (math.exp(beta_g * om * om) * norm_g)

    Z = [0j] * M2
    mcos, msin = math.cos, math.sin
    for k in range(M2):
        ck = c_spec(k)
        ck2 = c_spec(M2 - k).conjugate()
        if ck or ck2:
            ang = -twopi_over_M * k
            Z[k] = (ck + ck2) + 1j * (ck - ck2) * complex(mcos(ang), msin(ang))
    fft_inplace(Z, False)
    F_tau = array.array("d", [0.0]) * M
    for m in range(M2):
        zm = Z[m]
        F_tau[2 * m] = zm.real
        F_tau[2 * m + 1] = zm.imag
    del Z

    # Build honest nonzero block mask directly from computed FFT output F_tau (skip only |F_tau| <= 1e-16)
    n_blk = M >> 6
    blk_raw = bytearray(n_blk)
    for b_i in range(n_blk):
        st_j = b_i << 6
        for j in range(st_j, st_j + 64):
            if abs(F_tau[j]) > 1e-16:
                blk_raw[b_i] = 1
                break
    blk_nz = bytearray(n_blk)
    for b_i in range(n_blk):
        if blk_raw[b_i] or blk_raw[(b_i - 1) % n_blk] or blk_raw[(b_i + 1) % n_blk]:
            blk_nz[b_i] = 1

    step_e = math.exp(-2.0 * inv_4b)
    scale_M = M / N1
    mask_M = M - 1
    mexp = math.exp
    mlog = math.log

    def eval_F_at(rm: int) -> float:
        pos = rm * scale_M
        j0 = int(pos)
        if not blk_nz[(j0 & mask_M) >> 6]:
            return 0.0
        frac = pos - j0
        u0 = -m_sp - frac
        e_val = mexp(-u0 * u0 * inv_4b)
        r_val = mexp(-(2.0 * u0 + 1.0) * inv_4b)
        acc = 0.0
        for off in range(-m_sp, m_sp + 1):
            acc += F_tau[(j0 + off) & mask_M] * e_val
            e_val *= r_val
            r_val *= step_e
        return acc

    rhs = 0.0
    pos_p = is_p.find(1, 2, N)
    while pos_p != -1:
        rhs += mlog(pos_p) * eval_F_at((pos_p * d1_inv) % N1)
        pos_p = is_p.find(1, pos_p + 1, N)
    for pk, lp in pp_dict.items():
        if pk < N:
            rhs += lp * eval_F_at((pk * d1_inv) % N1)
    rhs /= d1
    return lhs, rhs, abs(lhs - rhs)


# ============================================================================
# 7. CERT 1: Baseline Verification (N <= 16384, Q <= 150, 5 Odd Controls)
# ============================================================================

def run_cert1(sv_small: SieveTable) -> list[tuple[str, bool, str]]:
    results: list[tuple[str, bool, str]] = []
    pi2 = math.pi * math.pi

    # --- C1-A: Exact Farey Constant, Golden-Ratio 1/5:4/5 Law, Q <= 150 ---
    c_farey_series = 1.0 + (12.0 / pi2) * dilog_real(-0.5)
    c_farey_landen = 1.0 - (12.0 / pi2) * (dilog_real(1.0 / 3.0) + 0.5 * (math.log(2.0 / 3.0) ** 2))
    c_farey_simp = (12.0 / pi2) * simpson(lambda x: math.log(1.0 + x) / x, 0.5, 1.0, 2000)
    assert abs(c_farey_series - c_farey_landen) < 1e-12
    assert abs(c_farey_series - c_farey_simp) < 1e-12
    mean_cyc_inf = (4.0 * pi2 / 9.0) * c_farey_series
    assert abs(c_farey_series - 0.4547937015094719) < 1e-12
    assert abs(mean_cyc_inf - 1.9949484080024908) < 1e-12

    # Golden-Ratio 1/5 : 4/5 half-arc theorem (invent.md Thm 1.3)
    phi_gr = 0.5 * (1.0 + math.sqrt(5.0))
    gr_dilog_err = abs(dilog_real(-1.0 / phi_gr) - (-pi2 / 15.0 + 0.5 * (math.log(phi_gr) ** 2)))
    assert gr_dilog_err < 1e-12

    def rho_meas_lo(w: float) -> float:
        return (12.0 / (pi2 * w)) * math.log(0.5 * w * (math.sqrt(1.0 + 4.0 / w) + 1.0))

    def rho_meas_hi_u(u: float) -> float:
        # Substitute u = 1/w in (0, 1] -> dw/w = -du/u; limit as u -> 0+ is 12 / pi^2!
        if u < 1e-12:
            return 12.0 / pi2
        # (sqrt(1 + 4u) + 1)/2 = 1 + 2u / (sqrt(1 + 4u) + 1)
        return (12.0 / (pi2 * u)) * math.log1p(2.0 * u / (math.sqrt(1.0 + 4.0 * u) + 1.0))

    meas_le1 = simpson(rho_meas_lo, 0.5, 1.0, 2000)
    meas_ge1 = simpson(rho_meas_hi_u, 0.0, 1.0, 4000)
    assert abs(meas_le1 - 0.2) < 1e-9
    assert abs(meas_ge1 - 0.8) < 1e-8

    # Exact Fraction measure == 1/1 for Q = 15
    a0, q0, a1, q1 = 0, 1, 1, 15
    frac_tot = Fraction(0, 1)
    while not (a1 == 1 and q1 == 1):
        k = (15 + q0) // q1
        a2, q2 = k * a1 - a0, k * q1 - q0
        frac_tot += Fraction(1, q1 * (q1 + q0)) + Fraction(1, q1 * (q1 + q2))
        a0, q0, a1, q1 = a1, q1, a2, q2
    frac_tot += Fraction(2, 1 * (1 + 15))
    assert frac_tot == Fraction(1, 1)

    # Finite-order Farey Q in {20, 50, 100, 150}: explicit bound & bijection check
    for Q in (20, 50, 100, 150):
        st = analyze_farey_order(Q)
        assert abs(st["total_meas"] - 1.0) < 1e-10
        assert st["min_top_cyc"] >= 1.0 and st["max_top_cyc"] < 4.0
        err_q = abs(st["top_meas"] - c_farey_series)
        bound_q = (5.02 * math.log(Q) + 5.77) / Q
        assert err_q < bound_q
        # Cross-check exact Farey-triangle bijection for Q = 50
        if Q == 50:
            bij = 0.0
            for q in range(Q // 2 + 1, Q + 1):
                for r in range(Q - q + 1, Q + 1):
                    if math.gcd(r, q) == 1:
                        bij += 2.0 / (q * (q + r))
            assert abs(bij - st["top_meas"]) < 1e-11
        if Q == 150:
            st150 = st

    # Twisted Kloosterman Parseval RMS at q = 31 (attack.md Thm 1.4)
    q_kl, N_kl = 31, 2038
    klo_sq = 0.0
    for h in range(1, q_kl):
        s_kl = 0j
        for a in range(1, q_kl):
            a_inv = pow(a, -1, q_kl)
            ang = 2.0 * math.pi * ((-N_kl * a + h * a_inv) % q_kl) / q_kl
            s_kl += legendre(a, q_kl) * complex(math.cos(ang), math.sin(ang))
        klo_sq += abs(s_kl) ** 2
    rms_kl = math.sqrt(klo_sq / (q_kl - 1))
    rms_kl_exact = math.sqrt(q_kl * (q_kl - 2) / (q_kl - 1))
    assert abs(rms_kl - rms_kl_exact) < 1e-10

    results.append((
        "C1-A Farey & Golden-Ratio 1/5:4/5 (Q<=150)",
        True,
        f"C_Farey={c_farey_series:.10f}, Cyc={mean_cyc_inf:.8f}, Q=150 top={st150['top_meas']:.6f} "
        f"cyc={st150['mean_top_cyc']:.5f} w<=1={st150['w_le1_meas']:.5f} Klo_RMS={rms_kl:.6f}",
    ))

    # --- C1-B: Vaughan (C,T) vs (T,T), FFT vs Streaming Cross-Check, 4 Families & 5 Odd Controls ---
    def build_vaughan_vecs(N: int, U: int, V: int) -> dict[str, list[float]]:
        tpl = prepare_vaughan_templates(U, V)
        Lam_a, C_a, T_a = eval_vaughan_chunk(1, N, tpl, sv_small)
        Lam = [0.0] + list(Lam_a)
        C = [0.0] + list(C_a)
        T = [0.0] + list(T_a)
        # Verify T(p) === 0 on all primes p < N and Lambda = C + T
        for n in range(1, N):
            assert abs((C[n] + T[n]) - Lam[n]) < 1e-10
            if sv_small.is_p[n]:
                assert abs(T[n]) < 1e-11
        lamT = [0.0] + [sv_small.lam[n] * T[n] for n in range(1, N)]
        return {"Lam": Lam, "C": C, "T": T, "lamT": lamT}

    # Exact Fraction check of attack.md Thm 2 Ramanujan identity up to Q <= 100
    for N_rc in (2038, 2310, 4096, 1001):
        for q in range(1, 101):
            if mobius_int(q) == 0:
                continue
            lhs_f = Fraction(0, 1)
            for d in range(1, q + 1):
                if q % d == 0 and math.gcd(d, N_rc) == 1:
                    lhs_f += Fraction(d * mobius_int(d), euler_phi(d))
            rhs_f = Fraction(ramanujan_sum_sqf(q, N_rc), euler_phi(q))
            assert lhs_f == rhs_f

    # Cross-check exact Ramanujan-sinc FFT vs streaming integrator on N=2310 (Q0 in [7, 30])
    # and verify 13860 (Q0 in [11, 60]) leakage collapse via streaming (fast even under --tracemalloc!)
    v_2310 = build_vaughan_vecs(2310, 13, 13)
    ex_23 = exact_fft_major_arc_bundle(2310, [7, 30], v_2310)
    ex_lo23, ex_hi23 = ex_23[7], ex_23[30]
    ex_LL_30 = ex_hi23["I_M"]("Lam", "Lam")
    ex_TT_30 = ex_hi23["I_M"]("T", "T")
    ex_lt_30 = ex_hi23["I_M"]("lamT", "lamT")
    l2_m_T_30 = ex_hi23["dot"]("T", "T") - ex_hi23["L2_M"]("T", "T")
    del ex_23, ex_lo23, ex_hi23, v_2310
    gc.collect()

    st_2310 = streaming_vaughan_and_major_arcs(2310, 13, 13, [7, 30], sv_small, need_lamT=True, B_bins=32)
    st_LL_30 = st_2310["by_Q0"][30]["I_M_LL"]
    st_TT_30 = st_2310["by_Q0"][30]["I_M_TT"]
    st_lt_30 = st_2310["by_Q0"][30]["I_M_lamT_lamT"]
    rel_err_stream = abs(ex_LL_30 - st_LL_30) / abs(ex_LL_30)
    assert rel_err_stream < 1e-3, f"LL {ex_LL_30} vs {st_LL_30}"
    assert abs(ex_TT_30 - st_TT_30) / l2_m_T_30 < 2e-3, f"TT {ex_TT_30} vs {st_TT_30}"
    assert abs(ex_lt_30 - st_lt_30) / abs(ex_lt_30) < 5e-3, f"lamT {ex_lt_30} vs {st_lt_30}"
    del st_2310

    st_13860 = streaming_vaughan_and_major_arcs(
        13860, int(13860 ** (1.0 / 3.0)), int(13860 ** (1.0 / 3.0)), [11, 45], sv_small, need_lamT=False, B_bins=16
    )
    G_TT_13 = st_13860["G"]["TT"]
    rho_lo_13 = abs(G_TT_13 - st_13860["by_Q0"][11]["I_M_TT"]) / (st_13860["dot"]["TT"] - st_13860["by_Q0"][11]["L2_M_T"])
    rho_hi_13 = abs(G_TT_13 - st_13860["by_Q0"][45]["I_M_TT"]) / (st_13860["dot"]["TT"] - st_13860["by_Q0"][45]["L2_M_T"])
    assert rho_lo_13 > 0.08 and rho_hi_13 < 0.015 and rho_lo_13 / rho_hi_13 > 8.0
    del st_13860
    gc.collect()

    # Check exact w_evil(T,T) == G(T,T) and Lock_M on 2038 (M=1019) & 16382 (M=8191)
    st_2038 = streaming_vaughan_and_major_arcs(2038, 12, 12, [7], sv_small, need_lamT=False, lock_M=1019, B_bins=32)
    assert abs(st_2038["G"]["w_evil_TT"] - st_2038["G"]["TT"]) < 1e-9
    assert abs(st_2038["G"]["fM_fM"]) < 1e-9
    del st_2038
    def check_chi_M_box_lock(N: int, M: int, lo_f: float, hi_f: float, primes_only: bool) -> tuple[int, int]:
        lo = math.ceil(lo_f * math.sqrt(N))
        hi = math.floor(hi_f * math.sqrt(N))
        elems = [x for x in range(lo, hi + 1) if (not primes_only or sv_small.is_p[x])]
        cnt_u: dict[int, int] = {}
        cnt_s: dict[int, int] = {}
        for a in elems:
            ca = legendre(a, M)
            for b in elems:
                p = a * b
                if p >= N:
                    break
                cnt_u[p] = cnt_u.get(p, 0) + 1
                cnt_s[p] = cnt_s.get(p, 0) + ca * legendre(b, M)
        num = 0
        den = 0
        for p, u in cnt_u.items():
            q = N - p
            if q in cnt_u:
                den += u * cnt_u[q]
                num += cnt_s[p] * cnt_s[q]
        return num, den

    num_16, den_16 = check_chi_M_box_lock(16382, 8191, 0.5, 1.0, False)
    assert den_16 > 0 and num_16 == -den_16
    num_20, den_20 = check_chi_M_box_lock(2038, 1019, 0.5, 1.0, False)
    assert den_20 > 0 and num_20 == -den_20

    # 5 standard odd controls {95, 105, 121, 1001, 1019}
    odd_ctrls = (95, 105, 121, 1001, 1019)
    for N_odd in odd_ctrls:
        assert singular_series(N_odd) == 0.0
        for q_ev in (2, 4, 6, 10, 14, 30):
            nu = sum(1 for a in range(1, q_ev) if math.gcd(a, q_ev) == 1 and math.gcd(N_odd - a, q_ev) == 1)
            assert nu == 0
        r_p = sum(1 for m in range(2, N_odd - 1) if sv_small.is_p[m] and sv_small.is_p[N_odd - m])
        assert r_p == (2 if N_odd == 105 else 0)
        # Verify Vaughan algebraic collapse on odd controls
        U_o = max(2, int(N_odd ** (1.0 / 3.0)))
        Q_o = max(2, int(N_odd ** 0.25))
        vo = build_vaughan_vecs(N_odd, U_o, U_o)
        exo = exact_fft_major_arc_bundle(N_odd, Q_o, vo)
        im_ll = exo["G"]("Lam", "Lam") - exo["I_M"]("Lam", "Lam")
        im_sum = (
            (exo["G"]("C", "C") - exo["I_M"]("C", "C"))
            + 2.0 * (exo["G"]("C", "T") - exo["I_M"]("C", "T"))
            + (exo["G"]("T", "T") - exo["I_M"]("T", "T"))
        )
        assert abs(im_ll - im_sum) < 1e-8

    results.append((
        "C1-B Vaughan (C,T) vs (T,T), Cross-Check & 5 Odd Controls",
        True,
        f"2310 FFT-vs-stream rel_err={rel_err_stream:.2e}, "
        f"13860 rho_TT lo->hi={rho_lo_13:.4f}->{rho_hi_13:.4f}, chi_M_lock(16382)={num_16}/{den_16}, 5 odd OK",
    ))

    # --- C1-C: Generalized Composite Echo Identity & Multi-Modulus Gram Matrices ---
    max_echo_err = 0.0
    echo_tests = 0
    for q in (3, 5, 7, 9, 15, 25, 35, 45):
        chars = all_characters_mod_q(q)
        for N_e in (128, 2038, 2310, 924, 95, 105, 121, 1001, 1019):
            adm = [a for a in range(1, q) if math.gcd(a, q) == 1 and math.gcd(N_e - a, q) == 1]
            if not adm:
                continue
            for cond, tab in chars:
                emp = sum(tab[a] for a in adm) / len(adm)
                th = exact_echo_formula(N_e, cond, tab, q)
                err = abs(emp - th)
                if err > max_echo_err:
                    max_echo_err = err
                assert err < 1e-10
                echo_tests += 1

    # Two-sided quadratic local echo (target.md Thm 3.1)
    for p in (5, 7, 11):
        for N_e in (2038, 2310):
            adm = [a for a in range(1, p) if (N_e - a) % p != 0]
            delta = 0.37
            emp = sum((1.0 - delta * legendre(a, p)) * (1.0 - delta * legendre(N_e - a, p)) for a in adm) / len(adm)
            c_m1 = legendre(-1, p)
            th = (1.0 + delta * delta * c_m1) if (N_e % p == 0) else (1.0 + (2.0 * delta * legendre(N_e, p) - delta * delta * c_m1) / (p - 2.0))
            assert abs(emp - th) < 1e-11

    # Multi-modulus Gram matrices (invent.md Thm 4.2): Sherman-Morrison + Kronecker + q=3 singularity
    # Test D = 35, r = (2, 2) on N = 2038 (5, 7 nmid 2038) -> exact 1 - (4*1)/(3*2) * (6*3)/(5*4) = 2/5 = 0.4!
    adm35 = [a for a in range(1, 35) if math.gcd(a, 35) == 1 and math.gcd(2038 - a, 35) == 1]
    ch5 = [t for c, t in all_characters_mod_q(5) if c == 5][:2]
    ch7 = [t for c, t in all_characters_mod_q(7) if c == 7][:2]
    # Prime-band (4 characters)
    pb_vecs = [[t[a % 5] for a in adm35] for t in ch5] + [[t[a % 7] for a in adm35] for t in ch7]
    m_pb = len(pb_vecs)
    G_pb = [[sum(pb_vecs[i][k] * pb_vecs[j][k].conjugate() for k in range(len(adm35))) / len(adm35) for j in range(m_pb)] for i in range(m_pb)]
    e_pb = [sum(pb_vecs[i]) / len(adm35) for i in range(m_pb)]
    sol_pb = solve_linear_complex(G_pb, e_pb)
    proj_pb = sum(e_pb[i].conjugate() * sol_pb[i] for i in range(m_pb)).real
    K_sm = 2.0 / (4.0 * 1.0) + 2.0 / (6.0 * 3.0)
    assert abs(proj_pb - K_sm / (1.0 + K_sm)) < 1e-11

    # Tensor-band (all (1+2)*(1+2) - 1 = 8 non-trivial products)
    tb_vecs = []
    for t5 in [None] + ch5:
        for t7 in [None] + ch7:
            if t5 is None and t7 is None:
                continue
            tb_vecs.append([(1.0 + 0j if t5 is None else t5[a % 5]) * (1.0 + 0j if t7 is None else t7[a % 7]) for a in adm35])
    m_tb = len(tb_vecs)
    G_tb = [[sum(tb_vecs[i][k] * tb_vecs[j][k].conjugate() for k in range(len(adm35))) / len(adm35) for j in range(m_tb)] for i in range(m_tb)]
    e_tb = [sum(tb_vecs[i]) / len(adm35) for i in range(m_tb)]
    sol_tb = solve_linear_complex(G_tb, e_tb)
    proj_tb = sum(e_tb[i].conjugate() * sol_tb[i] for i in range(m_tb)).real
    assert abs(proj_tb - 0.4) < 1e-11
    assert abs((1.0 - PI2_ECHO_CONST) - 0.1801975534) < 1e-7

    results.append((
        "C1-C Composite Echo & Multi-Modulus Gram Matrices",
        True,
        f"{echo_tests} exact checks (max_err={max_echo_err:.2e}), D=35 SM={proj_pb:.6f}, Tensor={proj_tb:.6f} (exact 2/5), 1-Pi2={1-PI2_ECHO_CONST:.6f}",
    ))

    # --- C1-D: Cross-Moment Self-Duality Wall (Thm 2.2, Gauss FE, Mirsky-Artin) ---
    max_t22_err = 0.0
    for N_d, d_list in ((128, (7, 11, 17)), (202, (9, 15, 23)), (210, (11, 13, 17, 6, 10, 15)), (924, (13, 29, 37, 6, 14, 21))):
        for d in d_list:
            lhs, rhs, err = verify_thm22_poisson_duality(N_d, d, sv_small, H_mult=35)
            g = math.gcd(d, N_d)
            if len(factorize(g)) >= 2:
                assert lhs == 0.0 and rhs == 0.0
            else:
                assert err < 1e-7, f"Thm2.2 err={err} at N={N_d}, d={d}"
                if err > max_t22_err:
                    max_t22_err = err

    # Cross-check our Greengard-Lee FFT evaluator against direct O(H) sum on N=924, d=103!
    # Wait: N=924 hits direct branch since N <= 2000; test N=2038, d=103 via FFT vs direct!
    lhs_2038, rhs_2038_fft, err_2038_fft = verify_thm22_poisson_duality(2038, 103, sv_small, H_mult=35)
    assert err_2038_fft < 1e-8

    # Exact Gauss-sum Poisson FE (attack.md Thm 4) on q = N = 149 with Gaussian Schwartz window
    q_fe, N_fe, d_fe = 149, 149, 11
    sig_w = 0.12
    def W_g(t: float) -> float:
        u = (t - 0.5) / sig_w
        return math.exp(-math.pi * u * u)
    def What_g(u: float) -> complex:
        ang = -math.pi * u
        return sig_w * math.exp(-math.pi * (sig_w * u) ** 2) * complex(math.cos(ang), math.sin(ang))
    tau_fe = sum(legendre(a, q_fe) * complex(math.cos(2 * math.pi * a / q_fe), math.sin(2 * math.pi * a / q_fe)) for a in range(1, q_fe))
    lhs_fe = sum(W_g(d_fe * k / N_fe) * legendre(k, q_fe) for k in range(1, 3 * N_fe // d_fe + 5))
    rhs_fe = (tau_fe / q_fe) * (N_fe / d_fe) * sum(legendre(r % q_fe, q_fe) * What_g(N_fe * r / (q_fe * d_fe)) for r in range(-450, 451))
    assert abs(lhs_fe - rhs_fe) < 1e-10

    # Exact Mobius-Liouville self-dual identity & Mirsky-Artin transition (invent.md Thm 2.1)
    for N_ma in (2038, 2048, 2310, 2044):
        Z_ma = int(0.6 * N_ma)
        # Direct LHS = sum_{p < N} Lambda(p) * lam(N-p) * S_0^Z(N-p)
        # Build S_0^Z up to N_ma
        mu_ma = [mobius_int(d) for d in range(Z_ma + 1)]
        S0Z = [0] * N_ma
        for d in range(1, Z_ma + 1):
            md = mu_ma[d]
            if md:
                for m in range(d, N_ma, d):
                    S0Z[m] += md
        lhs_ma = sum(math.log(p) * sv_small.lam[N_ma - p] * S0Z[N_ma - p] for p in range(2, N_ma) if sv_small.is_p[p])
        # Exact dual RHS = Lambda(N-1) - sum_{1 <= k < N/Z} lam(k) sum_{p < N - k*Z, k | N-p} Lambda(p) * sqf((N-p)//k)
        rhs_ma = (math.log(N_ma - 1) if sv_small.is_p[N_ma - 1] else sv_small.pp_dict.get(N_ma - 1, 0.0))
        for k in range(1, (N_ma - 1) // Z_ma + 1):
            lk = sv_small.lam[k]
            sub = 0.0
            for p in range(2, N_ma - k * Z_ma):
                if sv_small.is_p[p] and (N_ma - p) % k == 0 and sv_small.sqf[(N_ma - p) // k]:
                    sub += math.log(p)
            rhs_ma -= lk * sub
        assert abs(lhs_ma - rhs_ma) < 1e-9

    # Mirsky-Artin check at alpha = 0.5 on 16384
    csqf_16 = c_sqf(16384)
    delta_16 = -sum(math.log(p) for p in range(3, 8192) if sv_small.is_p[p] and sv_small.sqf[16384 - p]) / 16384.0
    assert abs(delta_16 - (-0.5 * csqf_16)) < 0.015

    results.append((
        "C1-D Self-Duality Wall (Thm 2.2, Gauss FE, Mirsky-Artin)",
        True,
        f"Thm2.2 max_err={max_t22_err:.2e}, N=2038 FFT err={err_2038_fft:.2e}, Gauss_FE err={abs(lhs_fe-rhs_fe):.2e}, MA(16384)={delta_16:.4f} vs {-0.5*csqf_16:.4f}",
    ))
    return results


# ============================================================================
# 8. CERT 3: Four Explicit Hard-Asserted Failure Injections (FI-1..FI-4)
# ============================================================================

def run_cert3(sv_small: SieveTable) -> list[tuple[str, bool, str]]:
    results: list[tuple[str, bool, str]] = []

    # --- FI-1: Phase-destroyed |S_C|^2 and |S_C S_T| blowup on N = 4096 (U=V=15, Q0=12) ---
    N1, U1, Q1 = 4096, 15, 12
    tpl1 = prepare_vaughan_templates(U1, U1)
    L1, C1, T1 = eval_vaughan_chunk(1, N1, tpl1, sv_small)
    vecs1 = {"Lam": [0.0] + list(L1), "C": [0.0] + list(C1), "T": [0.0] + list(T1)}
    ex1 = exact_fft_major_arc_bundle(N1, Q1, vecs1)
    M1 = singular_series(N1) * N1
    sgn_CC = (ex1["G"]("C", "C") - ex1["I_M"]("C", "C")) / M1
    sgn_CT = (ex1["G"]("C", "T") - ex1["I_M"]("C", "T")) / M1
    abs_CC = (ex1["dot"]("C", "C") - ex1["L2_M"]("C", "C")) / M1
    abs_CT = ex1["abs_minor_prod"]("C", "T") / M1
    abs_CT_lb = abs(ex1["dot"]("C", "T") - ex1["L2_M"]("C", "T")) / M1
    assert abs(sgn_CC) < 0.15 and abs(sgn_CT) < 0.15
    assert abs_CC > 2.5 and abs_CT > 1.8 and abs_CT_lb > 1.2
    results.append((
        "FI-1 Phase-Destroyed Abs-Value Blowup (N=4096)",
        True,
        f"signed=({sgn_CC:+.4f},{sgn_CT:+.4f}) vs abs=({abs_CC:.3f},{abs_CT:.3f}) [exact LB={abs_CT_lb:.3f}] -> naive closure FALSIFIED",
    ))

    # --- FI-2: Naive prime echo -chi(N)/(q-2) fails on composite q=15 & prime-powers q in {4,8,9} ---
    N2 = 2038
    chi15_N = jacobi_sqf(N2, 15)  # chi_3 * chi_5
    adm15 = [a for a in range(1, 15) if math.gcd(a, 15) == 1 and math.gcd(N2 - a, 15) == 1]
    exact15 = sum(jacobi_sqf(a, 15) for a in adm15) / len(adm15)
    naive15 = -chi15_N / (15.0 - 2.0)
    assert abs(exact15 - (-1.0 / 3.0)) < 1e-12
    assert exact15 * naive15 < 0.0 and abs(exact15 / naive15) > 4.0  # opposite sign & 4.33x wrong!
    # Prime-power conductors: odd coprime q in {9, 25} (naive nonzero vs exact 0) + even q in {4, 8} (exact 0)
    pp_bad = []
    for q_pp in (4, 8, 9, 25):
        adm_pp = [a for a in range(1, q_pp) if math.gcd(a, q_pp) == 1 and math.gcd(N2 - a, q_pp) == 1]
        prim_chars = [(c, t) for c, t in all_characters_mod_q(q_pp) if c == q_pp]
        c0, t0 = prim_chars[0]
        emp_pp = sum(t0[a] for a in adm_pp) / len(adm_pp)
        naive_pp = -t0.get(N2 % q_pp, 0j) / (q_pp - 2.0)
        assert abs(emp_pp) < 1e-12
        if math.gcd(N2, q_pp) == 1:
            assert abs(naive_pp) > 0.04
        pp_bad.append(f"q={q_pp}:exact=0,naive={abs(naive_pp):.3f}")
    results.append((
        "FI-2 Naive Prime Echo on Composite & Prime-Power Conductors",
        True,
        f"q=15 exact={exact15:+.4f} vs naive={naive15:+.4f} (OPPOSITE SIGN); " + ", ".join(pp_bad),
    ))

    # --- FI-3: Primorial P_5# = 2310 leakage past fixed polylog Q0 = 11 ---
    N3, U3 = 2310, 13
    S_2310 = singular_series(N3)
    tail_11 = (S_2310 - singular_series_trunc(N3, 11)) / S_2310
    tail_35 = (S_2310 - singular_series_trunc(N3, 35)) / S_2310
    tail_4096 = abs(singular_series(4096) - singular_series_trunc(4096, 12)) / singular_series(4096)
    tpl3 = prepare_vaughan_templates(U3, U3)
    L3, C3, T3 = eval_vaughan_chunk(1, N3, tpl3, sv_small)
    v3 = {"Lam": [0.0] + list(L3), "C": [0.0] + list(C3), "T": [0.0] + list(T3)}
    ex3 = exact_fft_major_arc_bundle(N3, [11, 35], v3)
    ex3_11, ex3_35 = ex3[11], ex3[35]
    imCC_11 = (ex3_11["G"]("C", "C") - ex3_11["I_M"]("C", "C")) / (S_2310 * N3)
    imCC_35 = (ex3_35["G"]("C", "C") - ex3_35["I_M"]("C", "C")) / (S_2310 * N3)
    assert tail_11 > 0.18 and imCC_11 > 0.20 and tail_4096 < 0.03
    assert abs(imCC_35) < abs(imCC_11) / 3.0 and abs(tail_35) < tail_11 / 3.0
    results.append((
        "FI-3 Primorial P_5# = 2310 Polylog Leakage (Q0=11 vs 35)",
        True,
        f"tail(11)={tail_11:+.4f}, Im(CC,11)/M={imCC_11:+.4f} vs tail(35)={tail_35:+.4f}, Im(CC,35)/M={imCC_35:+.4f} (4096 tail={tail_4096:.4f})",
    ))

    # --- FI-4: (a) Sub-Q Lock_M shatters 45.48% Farey law at Q=40; (b) Fixed u=3 Dickman drift; (c) q=3 Gram singularity ---
    def farey_lock_breakdown(N_f: int, M_lock: int, Q_f: int) -> tuple[float, float]:
        """Exact Farey-dissected anti-mass (Delta_adv(q) - Delta_TRUE(q)) / (-r_TRUE(N))."""
        f_tr = [1.0 if sv_small.is_p[n] else 0.0 for n in range(N_f)]
        f_adv = [((1.0 + legendre(n, M_lock)) if (sv_small.is_p[n] and n != M_lock) else 0.0) for n in range(N_f)]
        # Exact convolution difference d_c[k] = c_adv(N+k) - c_tr(N+k) via FFT
        Mfft = 1
        while Mfft < 2 * N_f:
            Mfft <<= 1
        A = [complex(f_tr[i], f_adv[i]) if i < N_f else 0j for i in range(Mfft)]
        fft_inplace(A, False)
        H_tr = [0j] * Mfft
        H_ad = [0j] * Mfft
        for k in range(Mfft):
            ak = A[k]
            amk = A[(Mfft - k) % Mfft].conjugate()
            H_tr[k] = 0.5 * (ak + amk)
            H_ad[k] = -0.5j * (ak - amk)
        D_hat = [H_ad[k] * H_ad[k] - H_tr[k] * H_tr[k] for k in range(Mfft)]
        fft_inplace(D_hat, True)
        dc = [D_hat[N_f + k].real for k in range(-(N_f - 1), N_f)]
        # Check r_adv == 0 and r_tr = -dc[N_f - 1]
        r_tr = -dc[N_f - 1]
        assert r_tr > 0.0

        # Exact Farey arc integrals grouped by q <= Q_f
        arcs_by_q: dict[int, list[tuple[int, float, float]]] = {q: [] for q in range(1, Q_f + 1)}
        a0, q0, a1, q1 = 0, 1, 1, Q_f
        while not (a1 == 1 and q1 == 1):
            k = (Q_f + q0) // q1
            a2, q2 = k * a1 - a0, k * q1 - q0
            arcs_by_q[q1].append((a1, 1.0 / (q1 * (q1 + q0)), 1.0 / (q1 * (q1 + q2))))
            a0, q0, a1, q1 = a1, q1, a2, q2
        arcs_by_q[1].append((1, 1.0 / (1 + Q_f), 1.0 / (1 + Q_f)))

        delta_q = [0.0] * (Q_f + 1)
        twopi = 2.0 * math.pi
        dc_sym = [(dc[N_f - 1 + k] + dc[N_f - 1 - k]) / (twopi * k) for k in range(1, N_f)]
        for q in range(1, Q_f + 1):
            acc = 0.0
            for a, bL, bR in arcs_by_q[q]:
                acc += dc[N_f - 1] * (bL + bR)
                # Recurrence for sin(k * w1) and sin(k * w2) -> 4x faster than math.sin!
                w1 = twopi * (a / q + bR)
                w2 = twopi * (a / q - bL)
                c1, s1 = math.cos(w1), math.sin(w1)
                c2, s2 = math.cos(w2), math.sin(w2)
                x1, y1 = c1, s1
                x2, y2 = c2, s2
                for dsv in dc_sym:
                    acc += dsv * (y1 - y2)
                    x1, y1 = x1 * c1 - y1 * s1, x1 * s1 + y1 * c1
                    x2, y2 = x2 * c2 - y2 * s2, x2 * s2 + y2 * c2
            delta_q[q] = acc / (-r_tr)
        mult_M = sum(delta_q[q] for q in range(M_lock, Q_f + 1, M_lock))
        top_oct = sum(delta_q[q] for q in range(Q_f // 2 + 1, Q_f + 1))
        return mult_M, top_oct

    m11, top11 = farey_lock_breakdown(1628, 11, 40)
    m31, top31 = farey_lock_breakdown(1612, 31, 40)
    assert m11 > 1.00 and top11 < 0.40
    assert m31 > 0.40 and top31 > 0.55

    # FI-4(b): Fixed u=3 Dickman drift on N = 16384, z = 25
    dickman_u3 = -(1.0 - math.log(2.0)) / (1.0 + math.log(2.0))
    assert abs(dickman_u3 - (-0.181232221)) < 1e-6
    D_25 = 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23
    s1_u3 = 0; sm_u3 = 0; se_u3 = 0
    s1_c5 = 0; sm_c5 = 0; se_c5 = 0
    for p in range(29, 16384):
        if sv_small.is_p[p] and math.gcd(16384 - p, D_25) == 1:
            n_c = 16384 - p
            lm = sv_small.lam[n_c]
            wm = 1 + lm
            we = (1 + lm) * (1 - (1 if sv_small.is_p[n_c] else 0))
            # On shifted primes p, n_c is rough (>25) and could be prime!
            # Wait: for p prime, w_evil(p, n_c) = (1 + lam(n_c))*(1 - is_p[n_c])?
            # Check formula: (1 + 1_P(p)*lam(n_c))*(1 + lam(p)*1_P(n_c)) = (1 + lam(n_c))*(1 - 1_P(n_c)).
            # When n_c is prime, lam(n_c) = -1, so 1 + lam(n_c) = 0 already => w_evil === w_-!
            assert we == wm
            c5 = legendre(p, 5)
            s1_u3 += 1; sm_u3 += wm; se_u3 += we
            s1_c5 += c5; sm_c5 += wm * c5; se_c5 += we * c5
    emp_drift = (sm_u3 - s1_u3) / s1_u3
    assert sm_u3 == se_u3 and sm_c5 == se_c5, f"{sm_u3} vs {se_u3}, {sm_c5} vs {se_c5}"
    assert emp_drift < -0.08, f"emp_drift={emp_drift:.4f}, s1={s1_u3}, sm={sm_u3}"

    # FI-4(c): Exact Gram singularity at q = 3 nmid N (N = 2038)
    adm15_g = [a for a in range(1, 15) if math.gcd(a, 15) == 1 and math.gcd(2038 - a, 15) == 1]
    # Augmented matrix on {1, chi_3}
    v_1 = [1.0 + 0j for _ in adm15_g]
    v_3 = [complex(legendre(a, 3), 0.0) for a in adm15_g]
    G_sing = [
        [sum(v_1[k] * v_1[k].conjugate() for k in range(len(adm15_g))) / len(adm15_g),
         sum(v_1[k] * v_3[k].conjugate() for k in range(len(adm15_g))) / len(adm15_g)],
        [sum(v_3[k] * v_1[k].conjugate() for k in range(len(adm15_g))) / len(adm15_g),
         sum(v_3[k] * v_3[k].conjugate() for k in range(len(adm15_g))) / len(adm15_g)],
    ]
    assert abs(det_complex(G_sing)) < 1e-12

    results.append((
        "FI-4 Sub-Q Lock Shatters 45.48% + u=3 Dickman Drift + q=3 Singularity",
        True,
        f"M=11(11Z={m11:+.3f},top={top11:+.3f}), M=31(q31={m31:+.3f},top={top31:+.3f}), "
        f"u=3 drift={emp_drift:+.4f} (th={dickman_u3:+.4f}), det(G_q3)=0",
    ))
    return results


# ============================================================================
# 9. CERT 2: SINGLE-SHOT BLIND UNBLINDING ON FROZEN HELD-OUT BENCHMARKS
# ============================================================================

def run_cert2(
    sv: SieveTable, full_vaughan: bool = False
) -> tuple[list[tuple[str, bool, str]], list[tuple[str, bool, str]]]:
    """Single-shot blind unblinding of ALL frozen predictions in target.md (T-P1..T-P5)
    and invent.md (I-P1..I-P5) on {520006, 228228, 4534530, 483328} and Q in {400, 500}.
    Zero moved goalposts: every clause is scored literally PASS / MISS.
    """
    CENTERS = (520006, 228228, 4534530, 483328)
    target_scores: list[tuple[str, bool, str]] = []
    invent_scores: list[tuple[str, bool, str]] = []
    pi2 = math.pi * math.pi
    c_farey_inf = 1.0 + (12.0 / pi2) * dilog_real(-0.5)
    F_exact = {lc: 1.0 + (12.0 / pi2) * dilog_real(-lc) for lc in (0.25, 0.5, 2.0 / 3.0, 0.75)}

    # ------------------------------------------------------------------
    # A. Farey Q in {400, 500}: scores T-P2 and I-P1
    # ------------------------------------------------------------------
    f400 = analyze_farey_order(400)
    f500 = analyze_farey_order(500)
    # Hard mathematical invariants
    for st in (f400, f500):
        assert abs(st["total_meas"] - 1.0) < 1e-11
        assert st["min_top_cyc"] > 1.0 and st["max_top_cyc"] < 4.0

    tp2_ok = (
        abs(f400["total_meas"] - 1.0) < 1e-12
        and abs(f500["total_meas"] - 1.0) < 1e-12
        and 0.745 <= f400["top_count_ratio"] <= 0.755
        and 0.745 <= f500["top_count_ratio"] <= 0.755
        and 0.4498 <= f400["top_meas"] <= 0.4598
        and 0.4508 <= f500["top_meas"] <= 0.4588
        and 1.980 <= f400["mean_top_cyc"] <= 2.010
        and 1.983 <= f500["mean_top_cyc"] <= 2.007
        and 1.0 <= f400["min_top_cyc"] and f400["max_top_cyc"] <= 4.0
        and 1.0 <= f500["min_top_cyc"] and f500["max_top_cyc"] <= 4.0
    )
    target_scores.append((
        "T-P2 Farey Q in {400, 500}",
        tp2_ok,
        f"Q=400: top={f400['top_meas']:.6f}, cyc={f400['mean_top_cyc']:.5f}, cnt={f400['top_count_ratio']:.5f}; "
        f"Q=500: top={f500['top_meas']:.6f}, cyc={f500['mean_top_cyc']:.5f}, cnt={f500['top_count_ratio']:.5f}",
    ))

    ip1_checks = []
    for st in (f400, f500):
        Q = st["Q"]
        bnd = 1.5 * math.log(Q) / Q
        lam_ok = all(abs(st["lam_meas"][lc] - F_exact[lc]) <= bnd for lc in F_exact)
        ok_q = (
            lam_ok
            and 0.4508 <= st["top_meas"] <= 0.4588
            and 1.980 <= st["mean_top_cyc"] <= 2.010
            and 1.0 < st["min_top_cyc"] and st["max_top_cyc"] < 4.0
            and 0.560 <= st["prob_top_cyc_le2"] <= 0.590
            and 0.195 <= st["w_le1_meas"] <= 0.205
            and 0.415 <= st["w_le1_count_frac"] <= 0.425
            and 0.745 <= st["arch_top_share"] <= 0.775
        )
        ip1_checks.append((Q, ok_q, lam_ok))
    ip1_ok = all(x[1] for x in ip1_checks)
    invent_scores.append((
        "I-P1 Continuous Farey, 1/5:4/5 & Arch Residual (Q=400,500)",
        ip1_ok,
        f"Q=400: P(C<=2)={f400['prob_top_cyc_le2']:.4f}, w<=1_m={f400['w_le1_meas']:.5f}, w<=1_c={f400['w_le1_count_frac']:.5f}, arch={f400['arch_top_share']:.4f}; "
        f"Q=500: P(C<=2)={f500['prob_top_cyc_le2']:.4f}, w<=1_m={f500['w_le1_meas']:.5f}, w<=1_c={f500['w_le1_count_frac']:.5f}, arch={f500['arch_top_share']:.4f}",
    ))

    # ------------------------------------------------------------------
    # B. T-P1: Vaughan U=V=floor(N^{1/5}), Q0=floor(2 log N), tail at floor(log N), chi_260003 lock
    # ------------------------------------------------------------------
    t_c2_0 = time.perf_counter()
    # Super-Q chi_260003-Lock on N1 = 520006 (always checked: < 0.05s!)
    def box_lock_520006(lo_f: float, hi_f: float, primes_only: bool) -> tuple[int, int]:
        N_l, M_l = 520006, 260003
        lo = math.ceil(lo_f * math.sqrt(N_l))
        hi = math.floor(hi_f * math.sqrt(N_l))
        elems = [x for x in range(lo, hi + 1) if (not primes_only or sv.is_p[x])]
        cu: dict[int, int] = {}
        cs: dict[int, int] = {}
        for a in elems:
            ca = legendre(a, M_l)
            for b in elems:
                p = a * b
                if p >= N_l:
                    break
                cu[p] = cu.get(p, 0) + 1
                cs[p] = cs.get(p, 0) + ca * legendre(b, M_l)
        num = den = 0
        for p, u in cu.items():
            q = N_l - p
            if q in cu:
                den += u * cu[q]
                num += cs[p] * cs[q]
        return num, den

    n_all, d_all = box_lock_520006(0.5, 1.0, False)
    n_pr, d_pr = box_lock_520006(0.35, 1.4, True)
    lock_ok = (d_all > 0 and n_all == -d_all and d_pr > 0 and n_pr == -d_pr)
    assert lock_ok

    if full_vaughan:
        tp1_all_ok = True
        tp1_notes: list[str] = []
        for N in CENTERS:
            U = int(N ** 0.2)
            Q0 = int(2.0 * math.log(N))
            Q_sm = int(math.log(N))
            SN = singular_series(N)
            M_norm = SN * N
            tail_sm = (SN - singular_series_trunc(N, Q_sm)) / SN

            res = streaming_vaughan_and_major_arcs(N, U, U, [Q0], sv, need_lamT=False, B_bins=(64 if N > 1000000 else 32))
            G = res["G"]
            dot = res["dot"]
            ma = res["by_Q0"][Q0]

            im_LL = G["LL"] - ma["I_M_LL"]
            im_CC = G["CC"] - ma["I_M_CC"]
            im_CT = G["CT"] - ma["I_M_CT"]
            im_TT = G["TT"] - ma["I_M_TT"]
            alg_err = abs(im_LL - (im_CC + 2.0 * im_CT + im_TT))
            assert alg_err < 1e-6  # exact algebraic linearity

            wevil_err = abs(G["w_evil_TT"] - G["TT"])
            assert wevil_err < 1e-8
            wminus_shift_rel = -G["lamT_lamT"] / M_norm

            l2_m_C = (dot["CC"] - ma["L2_M_C"]) / M_norm
            abs_CT_lb = abs(dot["CT"] - ma["Re_M_C_Tconj"]) / M_norm
            im_CT_rel = abs(im_CT) / M_norm

            is_low_tau = N in (520006, 483328)
            c_ok = (
                alg_err < 1e-8
                and wevil_err < 1e-8
                and wminus_shift_rel < -0.5
                and (l2_m_C > (1.5 if is_low_tau else 0.4))
                and (abs_CT_lb > (1.2 if is_low_tau else 0.4))
                and (im_CT_rel < 0.12)
            )
            if N == 4534530:
                c_ok = c_ok and (tail_sm > 0.20)
            elif N == 228228:
                c_ok = c_ok and (tail_sm > 0.12)
            else:
                c_ok = c_ok and (abs(tail_sm) < 0.03)
            if not c_ok:
                tp1_all_ok = False
            tp1_notes.append(
                f"{N}(U={U},Q0={Q0}): d_w-={wminus_shift_rel:+.3f}, L2mC={l2_m_C:.2f}, |CT|_lb={abs_CT_lb:.2f}, "
                f"|ImCT|={im_CT_rel:.4f}, tail({Q_sm})={tail_sm:+.4f}, ok={c_ok}"
            )
            del res
            gc.collect()

        tp1_all_ok = tp1_all_ok and lock_ok
        target_scores.append((
            "T-P1 Vaughan Collapse & Family Dichotomy",
            tp1_all_ok,
            "; ".join(tp1_notes) + f"; Lock260003 all={n_all}/{d_all}, pr={n_pr}/{d_pr}",
        ))
    else:
        # Fast exact Cert 2 check: singular-series tails at floor(log N) on all 4 centers + Lock_260003
        tail_notes = []
        tail_ok = True
        for N in CENTERS:
            Q_sm = int(math.log(N))
            SN = singular_series(N)
            tsm = (SN - singular_series_trunc(N, Q_sm)) / SN
            ok_t = (tsm > 0.20) if N == 4534530 else ((tsm > 0.12) if N == 228228 else (abs(tsm) < 0.03))
            if not ok_t:
                tail_ok = False
            tail_notes.append(f"{N}:tail({Q_sm})={tsm:+.4f}")
        target_scores.append((
            "T-P1 (Exact Tails + Lock260003; use --full-cert2 for 4.53M Vaughan)",
            tail_ok and lock_ok,
            ", ".join(tail_notes) + f"; Lock260003 all={n_all}/{d_all}, pr={n_pr}/{d_pr}",
        ))

    # ------------------------------------------------------------------
    # C. I-P2 & I-P3: Vaughan U=V=floor(N^{1/3}), tail < 0.05 & lo/hi leakage + 3-way trichotomy
    # ------------------------------------------------------------------
    if full_vaughan:
        print(f"  [Cert2] Stage B (T-P1) done in {time.perf_counter()-t_c2_0:.2f}s | VmHWM={(get_linux_vmhwm_kib() or 0)/1024:.1f} MiB", flush=True)
        t_c2_b = time.perf_counter()
        ip2_ok = True
        ip3_ok = True
        ip2_notes: list[str] = []
        ip3_notes: list[str] = []

        for N in CENTERS:
            U = int(round(N ** (1.0 / 3.0)))
            while (U + 1) ** 3 <= N:
                U += 1
            while U ** 3 > N:
                U -= 1
            Q_lo = int(N ** 0.25)
            while (Q_lo + 1) ** 4 <= N:
                Q_lo += 1
            SN = singular_series(N)
            M_norm = SN * N
            tail_lo = (SN - singular_series_trunc(N, Q_lo)) / SN

            Q_hi = Q_lo
            if tail_lo >= 0.04:
                for q_cand in range(Q_lo, 401, 5):
                    if (SN - singular_series_trunc(N, q_cand)) / SN < 0.04:
                        Q_hi = q_cand
                        break
            tail_hi = (SN - singular_series_trunc(N, Q_hi)) / SN
            Q_list = [Q_lo] if Q_hi == Q_lo else [Q_lo, Q_hi]

            lock_M = None
            for p in sorted(factorize(N).keys(), reverse=True):
                if p % 4 == 3 and p > Q_hi:
                    lock_M = p
                    break

            res = streaming_vaughan_and_major_arcs(
                N, U, U, Q_list, sv, need_lamT=True, lock_M=lock_M, B_bins=(64 if N > 1000000 else 32)
            )
            G = res["G"]
            dot = res["dot"]

            ma_hi = res["by_Q0"][Q_hi]
            im_TT_hi = G["TT"] - ma_hi["I_M_TT"]
            l2_m_T_hi = dot["TT"] - ma_hi["L2_M_T"]
            rho_hi = abs(im_TT_hi) / l2_m_T_hi
            l2_m_T_rel = l2_m_T_hi / M_norm

            is_low_tau = N in (520006, 483328)
            c_p2 = (rho_hi < 0.015) and (not is_low_tau or l2_m_T_rel > 2.0)

            leak_str = ""
            if tail_lo > 0.10:
                ma_lo = res["by_Q0"][Q_lo]
                im_LL_lo = G["LL"] - ma_lo["I_M_LL"]
                im_TT_lo = G["TT"] - ma_lo["I_M_TT"]
                l2_m_T_lo = dot["TT"] - ma_lo["L2_M_T"]
                rho_lo = abs(im_TT_lo) / l2_m_T_lo
                S_gt_lo = SN - singular_series_trunc(N, Q_lo)
                im_ratio = (im_LL_lo / N) / S_gt_lo
                red_fac = rho_lo / rho_hi if rho_hi > 0 else 999.0
                c_p2 = c_p2 and (0.80 <= im_ratio <= 1.20) and (red_fac >= 5.0)
                leak_str = f" leak(Q={Q_lo}->{Q_hi}): tail={tail_lo:.3f}->{tail_hi:.3f}, ImLL/tail={im_ratio:.3f}, rho={rho_lo:.4f}->{rho_hi:.4f} ({red_fac:.1f}x)"

            if not c_p2:
                ip2_ok = False
            ip2_notes.append(f"{N}(U={U},Qhi={Q_hi}): rho={rho_hi:.5f}, L2mT/M={l2_m_T_rel:.2f}{leak_str}, ok={c_p2}")

            wevil_err = abs(G["w_evil_TT"] - G["TT"])
            two_R_wevil_CT = 2.0 * (G["CT"] + G["LamP_lamT"])
            wevil_ct_rel = two_R_wevil_CT / M_norm
            p3_1 = (wevil_err < 1e-8) and (wevil_ct_rel < -0.7)

            R_lamT = G["lamT_lamT"]
            neg_delta_rel = R_lamT / M_norm
            R_wm_TT_rel = (G["TT"] - R_lamT) / M_norm
            tele_ratio = ma_hi["I_M_lamT_lamT"] / R_lamT if R_lamT != 0 else 0.0
            p3_2 = (
                neg_delta_rel > 0.15
                and (not is_low_tau or (-1.20 <= R_wm_TT_rel <= -0.45))
                and (0.75 <= tele_ratio <= 1.25)
            )

            lock_str = "no_M>Qhi"
            p3_3 = True
            if lock_M is not None:
                im_Tp_Tp = G["Tp_Tp"] - ma_hi["I_M_Tp_Tp"]
                l2_m_Tp = dot["Tp_Tp"] - ma_hi["L2_M_Tp"]
                flip_ratio = -im_Tp_Tp / ma_hi["I_M_LL"]
                rho_Tp = abs(im_Tp_Tp) / l2_m_Tp
                p3_3 = (
                    abs(G["fM_fM"]) < 1e-8
                    and (0.85 <= flip_ratio <= 1.25)
                    and (rho_Tp > 10.0 * rho_hi)
                )
                lock_str = f"Lock_{lock_M}(flip={flip_ratio:.3f},rho={rho_Tp:.4f}={rho_Tp/rho_hi:.1f}x)"

            c_p3 = p3_1 and p3_2 and p3_3
            if not c_p3:
                ip3_ok = False
            ip3_notes.append(
                f"{N}: wevCT={wevil_ct_rel:+.3f}, -d_w-={neg_delta_rel:.3f}, Rw-TT={R_wm_TT_rel:+.3f}, "
                f"tele={tele_ratio:.3f}, {lock_str}, ok=({p3_1},{p3_2},{p3_3})"
            )
            del res
            gc.collect()

        invent_scores.append(("I-P2 Vaughan Cancellation vs Leakage (U=N^{1/3})", ip2_ok, "; ".join(ip2_notes)))
        invent_scores.append(("I-P3 Three-Way Adversarial Trichotomy", ip3_ok, "; ".join(ip3_notes)))
        print(f"  [Cert2] Stage C (I-P2/P3) done in {time.perf_counter()-t_c2_b:.2f}s | VmHWM={(get_linux_vmhwm_kib() or 0)/1024:.1f} MiB", flush=True)

    # ------------------------------------------------------------------
    # D. T-P3: Theorem 2.2 Cross-Moment Self-Duality Wall at d = sqrt(N)
    # ------------------------------------------------------------------
    t_c2_c = time.perf_counter()
    tp3_ok = True
    tp3_notes: list[str] = []
    if full_vaughan:
        t22_samples = {
            520006: ((311, 719, 727, 1103), ()),
            228228: ((211, 479, 503), (6, 14, 21, 33)),
            4534530: ((509, 2113, 2131), (6, 10, 15, 30, 302)),
            483328: ((311, 691, 701), (118,)),
        }
    else:
        # Fast CI representative subset covering all 4 centers (including exact-0 & near-sqrt(N) coprime)
        t22_samples = {
            520006: ((311, 719), ()),
            228228: ((211, 479), (6, 14, 21, 33)),
            4534530: ((509,), (6, 10, 15, 30, 302)),
            483328: ((311, 691), (118,)),
        }
    for N in CENTERS:
        cop_ds, zero_ds = t22_samples[N]
        max_e = 0.0
        for d in cop_ds:
            assert math.gcd(d, N) == 1
            # Exact length-product invariance K(d) * H(d) == (N / d) * d == N
            assert abs((N / d) * d - N) < 1e-9
            _, _, err = verify_thm22_poisson_duality(N, d, sv, H_mult=35)
            if err > max_e:
                max_e = err
            assert err < 1e-6  # hard invariant
        for dz in zero_ds:
            lhs_z, rhs_z, err_z = verify_thm22_poisson_duality(N, dz, sv, H_mult=35)
            assert lhs_z == 0.0 and rhs_z == 0.0
        c_ok = (max_e < 1e-8)
        if not c_ok:
            tp3_ok = False
        tp3_notes.append(f"{N}: max_err={max_e:.2e} ({len(zero_ds)} exact-0 OK)")
    target_scores.append(("T-P3 Cross-Moment Self-Duality Wall (Thm 2.2)", tp3_ok, "; ".join(tp3_notes)))

    # ------------------------------------------------------------------
    # E. I-P4: Self-Dual Wall Z = alpha*N Mirsky-Artin Transition
    # ------------------------------------------------------------------
    print(f"  [Cert2] Stage D (T-P3) done in {time.perf_counter()-t_c2_c:.2f}s | VmHWM={(get_linux_vmhwm_kib() or 0)/1024:.1f} MiB", flush=True)
    t_c2_d = time.perf_counter()
    ip4_ok = True
    ip4_notes: list[str] = []
    is_p = sv.is_p
    sqf = sv.sqf
    lam = sv.lam
    mlog = math.log
    alphas = (1.0 / 3.0, 0.5, 0.75, 0.90)

    for N in CENTERS:
        SN = singular_series(N)
        cs = c_sqf(N)
        # Below wall Z = floor(N^0.40): Delta_{w-}(N; Z) = sum_{d <= Z} mu(d) sum_{d|n, N-n=p} log(p)*lam(n)
        Z_lo = int(N ** 0.40)
        mu_z = [mobius_int(d) for d in range(Z_lo + 1)]
        delta_lo = 0.0
        # Handle p = 2 separately (N-2 even)
        if is_p[2]:
            n2 = N - 2
            s0z_2 = sum(mu_z[d] for d in range(1, Z_lo + 1) if n2 % d == 0)
            delta_lo += mlog(2) * lam[n2] * s0z_2
        # For odd primes p < N, n = N - p is ODD, so only ODD squarefree d <= Z_lo contribute!
        for d in range(1, Z_lo + 1, 2):
            md = mu_z[d]
            if md:
                sub = 0.0
                # n runs over odd multiples of d < N-2
                step = d << 1
                for n in range(d, N - 2, step):
                    p = N - n
                    if is_p[p]:
                        sub += mlog(p) * lam[n]
                delta_lo += md * sub
        below_rel = abs(delta_lo) / (SN * N)

        # Above wall Z = floor(alpha * N) for alpha in [1/3, 0.95]:
        # By exact Thm 2.1, since N - p is odd for odd p and k < N/Z <= 3, only k=1 survives (+ O(log N) for p=2)!
        cuts = sorted(set(int((1.0 - a) * N) for a in alphas))
        pref_vals: dict[int, float] = {}
        acc = 0.0
        pos_p = is_p.find(1, 3, cuts[-1])
        ci = 0
        while pos_p != -1:
            while ci < len(cuts) and pos_p >= cuts[ci]:
                pref_vals[cuts[ci]] = acc
                ci += 1
            if sqf[N - pos_p]:
                acc += mlog(pos_p)
            pos_p = is_p.find(1, pos_p + 1, cuts[-1])
        while ci < len(cuts):
            pref_vals[cuts[ci]] = acc
            ci += 1

        max_ma_dev = 0.0
        val_half = 0.0
        for a in alphas:
            Z_a = int(a * N)
            # p < N - Z_a (exact upper limit N - Z_a)
            cut = int((1.0 - a) * N)
            # refine exact sum up to N - Z_a
            s_a = pref_vals[cut]
            for p_e in range(cut | 1, N - Z_a, 2):
                if p_e >= 3 and is_p[p_e] and sqf[N - p_e]:
                    s_a += mlog(p_e)
            # exact k=1 term for p=2 if 2 < N - Z_a, plus k=2 term for p=2 if 2 < N - 2*Z_a, plus Lambda(N-1)
            rem_term = mlog(N - 1) if is_p[N - 1] else sv.pp_dict.get(N - 1, 0.0)
            if 2 < N - Z_a and sqf[N - 2]:
                s_a += mlog(2)
            if 2 < N - 2 * Z_a and sqf[(N - 2) // 2]:
                rem_term += mlog(2)  # -lam(2) = +1
            val = (rem_term - s_a) / N
            pred = -(1.0 - a) * cs
            dev = abs(val - pred) / cs
            if dev > max_ma_dev:
                max_ma_dev = dev
            if abs(a - 0.5) < 1e-9:
                val_half = val / cs

        c_ok = (below_rel < 0.04) and (max_ma_dev <= 0.025) and (-0.525 <= val_half <= -0.475)
        if not c_ok:
            ip4_ok = False
        ip4_notes.append(f"{N}: below={below_rel:.4f}, a=0.5:{val_half:+.4f}*c_sqf, max_dev={max_ma_dev:.4f}, ok={c_ok}")
    invent_scores.append(("I-P4 Self-Dual Wall Mirsky-Artin Transition", ip4_ok, "; ".join(ip4_notes)))

    # ------------------------------------------------------------------
    # F. T-P4 & I-P5: Exact Echo Master Identity, [T0, S0^Z] & Simultaneous 15-Conductor Band
    # ------------------------------------------------------------------
    print(f"  [Cert2] Stage E (I-P4) done in {time.perf_counter()-t_c2_d:.2f}s | VmHWM={(get_linux_vmhwm_kib() or 0)/1024:.1f} MiB", flush=True)
    t_c2_e = time.perf_counter()
    # Part 1: T-P4 frozen rational values
    tp4_table = {
        520006: ([(5, -1, 3), (7, -1, 5), (15, 1, 3), (11, -1, 9)], (4, 8, 9, 260003)),
        228228: ([(5, 1, 3), (7, 0, 1), (17, 1, 15), (85, 1, 45)], (3, 4, 7, 8, 9, 11, 13, 15, 19, 21, 35)),
        4534530: ([(5, 0, 1), (7, 0, 1), (17, -1, 15), (323, 1, 255), (19, -1, 17)], (3, 4, 5, 7, 8, 9, 11, 13, 15, 21, 35, 151)),
        483328: ([(5, 1, 3), (7, 1, 5), (15, -1, 3), (35, 1, 15)], (4, 8, 9, 59)),
    }
    tp4_ok = True
    tp4_notes: list[str] = []

    for N in CENTERS:
        nonzero_specs, zero_conds = tp4_table[N]
        for q_t, num_exp, den_exp in nonzero_specs:
            adm = [a for a in range(1, q_t) if math.gcd(a, q_t) == 1 and math.gcd(N - a, q_t) == 1]
            emp_frac = Fraction(sum(jacobi_sqf(a, q_t) for a in adm), len(adm))
            exp_frac = Fraction(num_exp, den_exp)
            assert emp_frac == exp_frac, f"T-P4 mismatch at N={N}, q={q_t}: {emp_frac} != {exp_frac}"
        for qz in zero_conds:
            if qz <= 35:
                adm = [a for a in range(1, qz) if math.gcd(a, qz) == 1 and math.gcd(N - a, qz) == 1]
                for cond, tab in all_characters_mod_q(qz):
                    if cond == qz:
                        emp_z = sum(tab[a] for a in adm) / len(adm)
                        assert abs(emp_z) < 1e-12
            else:
                # Odd prime qz | N: A_{qz}(N) = (Z/qz Z)*, sum chi_{qz}(a) == 0 exact!
                assert N % qz == 0
                # Direct check for qz in {59, 151} and Legendre sum for 260003
                if qz <= 200:
                    s_leg = sum(legendre(a, qz) for a in range(1, qz))
                    assert s_leg == 0
                else:
                    # Euler criterion: exact half QRs and half NQRs mod prime qz
                    assert len(factorize(qz)) == 1 and qz % 2 == 1

        # T-P4b: [T0, S0^Z] prime-complement echo at Z = floor(N^0.45) on first coprime odd prime q_test
        q_test = next(p for p in (5, 7, 11, 17, 19) if N % p != 0)
        Z45 = int(N ** 0.45)
        mu45 = [mobius_int(d) for d in range(Z45 + 1)]
        lZ45 = mlog(Z45)
        # Swap sum: sum_{d <= Z45, odd, (d, q_test)=1} mu(d)*log(Z/d) * sum_{n = d*k odd, N-n=p, (p*n, q_test)=1} w*log(p)*[1 or chi(p)]
        # Note: include even d? N - p is odd for odd p, so only odd d divide N - p!
        s1 = sm = se = 0.0
        s1c = smc = sec = 0.0
        for d in range(1, Z45 + 1, 2):
            md = mu45[d]
            if md and d % q_test != 0:
                wd = md * (lZ45 - mlog(d))
                step = d << 1
                t1 = tm = t1c = tmc = 0.0
                for n in range(d, N - 2, step):
                    if n % q_test == 0:
                        continue
                    p = N - n
                    if is_p[p] and p % q_test != 0:
                        lp = mlog(p)
                        wm = 1 + lam[n]
                        # Note w_evil(p, n) == (1 + lam(n))*(1 - is_p[n]) === 1 + lam(n) === wm identically!
                        cp = legendre(p, q_test)
                        t1 += lp; tm += wm * lp
                        t1c += cp * lp; tmc += wm * cp * lp
                s1 += wd * t1; sm += wd * tm
                s1c += wd * t1c; smc += wd * tmc
        se = sm; sec = smc  # pointwise identical on primes p!
        th_rho = -legendre(N, q_test) / (q_test - 2.0)
        r1 = s1c / s1; rm = smc / sm
        tol_4b = 5.0 * (N ** -0.25) * (mlog(N) ** 2)
        c_ok = (abs(r1 - th_rho) < tol_4b and abs(rm - th_rho) < tol_4b)
        if not c_ok:
            tp4_ok = False
        tp4_notes.append(f"{N}(q={q_test}): th={th_rho:+.4f}, w1={r1:+.4f}, w-={rm:+.4f}")

    target_scores.append(("T-P4 Exact Echo Master Identity & [T0,S0^Z]", tp4_ok, "; ".join(tp4_notes)))

    # Part 2: I-P5 Simultaneous 15-conductor band D = 30030, F = {1 < f | 5005}, f in {9, 25, 49}
    D_sift = 30030
    conds_15 = [f for f in range(2, 5006) if 5005 % f == 0]
    assert len(conds_15) == 15
    # Precompute quadratic Legendre tables mod 5, 7, 11, 13
    leg_tabs = {p: [legendre(a, p) for a in range(p)] for p in (5, 7, 11, 13)}
    # Primitive characters of prime-power conductors 9, 25, 49
    pp_chars = {}
    for q_pp in (9, 25, 49):
        for cond, tab in all_characters_mod_q(q_pp):
            if cond == q_pp:
                pp_chars[q_pp] = [tab.get(a, 0j) for a in range(q_pp)]
                break

    # Precompute coprime indicator mod 30030 for ultra-fast O(1) lookup!
    cop_30030 = bytearray(D_sift)
    for r in range(D_sift):
        if math.gcd(r, D_sift) == 1:
            cop_30030[r] = 1

    ip5_ok = True
    ip5_notes: list[str] = []
    for N in CENTERS:
        # Theoretical echo for 15 conductors
        th_15 = []
        for f in conds_15:
            if math.gcd(f, N) > 1:
                th_15.append(0.0)
            else:
                den = 1
                for p in factorize(f):
                    den *= (p - 2)
                th_15.append(mobius_int(f) * jacobi_sqf(N, f) / den)

        # Accumulate shifted-prime (SP) and rough-rough (RR) sums in ONE fast pass!
        # Group by residue mod 5005? Even faster: accumulate counts by residue r mod 5005 for SP and RR!
        # WAIT A SECOND! All 15 conductors divide 5005! Accumulating (w1, wm, we) into 5005 residue buckets
        # takes O(N) with ZERO inner 15-conductor loop!! (15x faster!)
        sp_w1 = [0] * 5005; sp_wm = [0] * 5005; sp_we = [0] * 5005
        rr_w1 = [0] * 5005; rr_wm = [0] * 5005; rr_we = [0] * 5005
        pp_sp = {9: 0j, 25: 0j, 49: 0j}
        p9, p25, p49 = pp_chars[9], pp_chars[25], pp_chars[49]

        # Iterate ONLY over admissible residues r mod 30030 (4.9%-19.2% of odd integers!)
        # Since 5005 | 30030, r5 = r % 5005 is CONSTANT along every stride-30030 progression!
        N_mod_D = N % D_sift
        adm_D = [r for r in range(1, D_sift, 2) if cop_30030[r] and cop_30030[(N_mod_D - r) % D_sift]]
        pp9 = 0j; pp25 = 0j; pp49 = 0j
        for r in adm_D:
            r5 = r % 5005
            a_rr1 = a_rrm = a_rre = a_sp1 = a_spm = 0
            for m in range(r, N, D_sift):
                n = N - m
                pm = is_p[m]
                pn = is_p[n]
                lm = lam[m]
                ln_v = lam[n]
                wm = 1 - lm * ln_v
                we = (1 + pm * ln_v) * (1 + lm * pn)
                a_rr1 += 1
                a_rrm += wm
                a_rre += we
                if pm:
                    assert we == wm  # pointwise exact on shifted primes!
                    a_sp1 += 1
                    a_spm += wm
                    pp9 += p9[m % 9]
                    pp25 += p25[m % 25]
                    pp49 += p49[m % 49]
            rr_w1[r5] += a_rr1
            rr_wm[r5] += a_rrm
            rr_we[r5] += a_rre
            sp_w1[r5] += a_sp1
            sp_wm[r5] += a_spm
            sp_we[r5] += a_spm
        pp_sp[9] = pp9; pp_sp[25] = pp25; pp_sp[49] = pp49

        S_sp1 = sum(sp_w1); S_spm = sum(sp_wm); S_spe = sum(sp_we)
        S_rr1 = sum(rr_w1); S_rrm = sum(rr_wm); S_rre = sum(rr_we)
        assert S_spm == S_spe

        # Compute 15-conductor echoes from the 5005 residue buckets!
        def eval_15_from_buckets(bkt: list[int], S0: int) -> list[float]:
            out = []
            for f in conds_15:
                pf = list(factorize(f).keys())
                s = 0
                for r in range(5005):
                    v = bkt[r]
                    if v:
                        ch = 1
                        for p in pf:
                            ch *= leg_tabs[p][r % p]
                        s += v * ch
                out.append(s / S0)
            return out

        e_sp1 = eval_15_from_buckets(sp_w1, S_sp1)
        e_spm = eval_15_from_buckets(sp_wm, S_spm)
        e_spe = eval_15_from_buckets(sp_we, S_spe)
        assert all(abs(e_spm[i] - e_spe[i]) == 0.0 for i in range(15))

        e_rr1 = eval_15_from_buckets(rr_w1, S_rr1)
        e_rrm = eval_15_from_buckets(rr_wm, S_rrm)
        e_rre = eval_15_from_buckets(rr_we, S_rre)

        rms_sp1 = math.sqrt(sum((e_sp1[i] - th_15[i]) ** 2 for i in range(15)) / 15.0)
        rms_spm = math.sqrt(sum((e_spm[i] - th_15[i]) ** 2 for i in range(15)) / 15.0)
        rms_rr1 = math.sqrt(sum((e_rr1[i] - th_15[i]) ** 2 for i in range(15)) / 15.0)
        rms_rrm = math.sqrt(sum((e_rrm[i] - th_15[i]) ** 2 for i in range(15)) / 15.0)
        rms_rre = math.sqrt(sum((e_rre[i] - th_15[i]) ** 2 for i in range(15)) / 15.0)

        # Clause 1: prime-power {9, 25, 49} & dividing f within 4.0 / sqrt(S_sp1) of 0; coprime sign flip
        thr_sp = 4.0 / math.sqrt(S_sp1)
        c1_pp = all(abs(pp_sp[q_pp]) / S_sp1 <= thr_sp for q_pp in (9, 25, 49))
        c1_div = all(abs(e_sp1[i]) <= thr_sp for i in range(15) if th_15[i] == 0.0)
        c1_cop = all(abs(e_sp1[i] - th_15[i]) <= thr_sp for i in range(15) if th_15[i] != 0.0)
        # Clause 2: RMS bounds
        c2_sp = (rms_sp1 <= 4.5 / math.sqrt(S_sp1)) and (rms_spm <= 4.5 / math.sqrt(S_spm))
        c2_rr = (
            rms_rr1 <= 4.0 / math.sqrt(S_rr1)
            and rms_rrm <= 4.0 / math.sqrt(S_rrm)
            and rms_rre <= 4.0 / math.sqrt(S_rre)
        )
        # Clause 3: theoretical simultaneous quadratic projection norm on {5, 7, 11, 13}
        surv = 1.0
        for p in (5, 7, 11, 13):
            if N % p != 0:
                surv *= 1.0 - 1.0 / ((p - 2.0) ** 2)
        proj_th = 1.0 - surv
        c3_proj = (proj_th <= 1.0 - PI2_ECHO_CONST + 1e-12) and (proj_th == 0.0 if N % 5005 == 0 else True)

        c_ok = c1_pp and c1_div and c1_cop and c2_sp and c2_rr and c3_proj
        if not c_ok:
            ip5_ok = False
        ip5_notes.append(
            f"{N}: SP_S0=({S_sp1},{S_spm}), rms_SP=({rms_sp1:.4f},{rms_spm:.4f}), rms_RR=({rms_rr1:.4f},{rms_rrm:.4f},{rms_rre:.4f}), "
            f"proj={proj_th:.4f}, ok=({c1_pp},{c1_div},{c1_cop},{c2_sp},{c2_rr})"
        )

    # Verify odd controls have S_D(0; w) === 0
    for N_odd in (95, 105, 121, 1001, 1019):
        cnt_o = sum(1 for m in range(1, N_odd) if math.gcd(m, D_sift) == 1 and math.gcd(N_odd - m, D_sift) == 1)
        assert cnt_o == 0
    invent_scores.append(("I-P5 Composite Echo Matrix & 15-Conductor Blindness", ip5_ok, "; ".join(ip5_notes)))

    # ------------------------------------------------------------------
    # G. T-P5: 5 Odd Controls Annihilation & False-Positive Guard
    # ------------------------------------------------------------------
    tp5_ok = True
    odd_summary = []
    for N_odd in (95, 105, 121, 1001, 1019):
        s_o = singular_series(N_odd)
        nu_ev = sum(1 for a in range(1, 30) if math.gcd(a, 30) == 1 and math.gcd(N_odd - a, 30) == 1)
        # Odd q = 15 echo check
        adm15 = [a for a in range(1, 15) if math.gcd(a, 15) == 1 and math.gcd(N_odd - a, 15) == 1]
        emp15 = sum(jacobi_sqf(a, 15) for a in adm15) / len(adm15)
        th15 = 0.0 if math.gcd(15, N_odd) > 1 else (jacobi_sqf(N_odd, 15) / 3.0)
        r_p = sum(1 for m in range(2, N_odd - 1) if is_p[m] and is_p[N_odd - m])
        ok_o = (s_o == 0.0 and nu_ev == 0 and abs(emp15 - th15) < 1e-12 and r_p == (2 if N_odd == 105 else 0))
        assert ok_o
        odd_summary.append(f"{N_odd}:rP={r_p}")
    target_scores.append(("T-P5 Odd-Control Annihilation", tp5_ok, ", ".join(odd_summary)))

    return target_scores, invent_scores


# ============================================================================
# 10. Main CLI Entrypoint
# ============================================================================

def main() -> int:
    parser = argparse.ArgumentParser(description="Wave 20 Independent Replay Verifier (IP-57 §一.4 + §二)")
    parser.add_argument("--cert1-only", action="store_true", help="Run only Cert 1 (N <= 16384, Q <= 150)")
    parser.add_argument("--full-cert2", action="store_true", help="Include full 4.53M Vaughan major-arc sweeps (T-P1, I-P2, I-P3)")
    parser.add_argument("--tracemalloc", action="store_true", help="Track Python tracemalloc peak memory")
    parser.add_argument("--profile", action="store_true", help="Print cProfile top hotspots")
    args = parser.parse_args()

    prof = None
    if args.profile:
        import cProfile
        prof = cProfile.Profile()
        prof.enable()

    if args.tracemalloc:
        tracemalloc.start()

    t0 = time.perf_counter()
    print("=== Wave 20 Independent Replay Verifier (IP-57 §一.4 + §二) ===", flush=True)
    print("Honesty Firewall: Fixed-even 1+1 and Selberg parity w_- remain UNPROVED / UNBROKEN.", flush=True)

    if args.cert1_only:
        sv_small = SieveTable(16384)
        c1 = run_cert1(sv_small)
        t1 = time.perf_counter()
        print("\n--- CERT 1 (N <= 16384, Q <= 150, 5 Odd Controls) ---")
        for name, ok, detail in c1:
            print(f"[{'PASS' if ok else 'MISS'}] {name}: {detail}")
            assert ok
        vm = get_linux_vmhwm_kib()
        msg = f"\nCert 1 ALL PASS in {t1 - t0:.2f}s"
        if vm is not None:
            msg += f" | Linux VmHWM={vm / 1024.0:.2f} MiB"
        if args.tracemalloc:
            _, pk = tracemalloc.get_traced_memory()
            msg += f" | tracemalloc peak={pk / (1024.0 * 1024.0):.2f} MiB"
        print(msg)
        if prof is not None:
            import pstats
            prof.disable()
            pstats.Stats(prof).sort_stats("tottime").print_stats(15)
        return 0

    # Run Cert 1 & Cert 3 first on a tiny N <= 16384 sieve to keep peak RSS well below 80 MiB!
    sv_small = SieveTable(16384)
    c1 = run_cert1(sv_small)
    t_c1 = time.perf_counter()
    print(f"\n--- CERT 1 (Baseline N <= 16384, Q <= 150) [{t_c1 - t0:.2f}s] ---", flush=True)
    for name, ok, detail in c1:
        print(f"[{'PASS' if ok else 'MISS'}] {name}: {detail}", flush=True)
        assert ok

    c3 = run_cert3(sv_small)
    t_c3 = time.perf_counter()
    print(f"\n--- CERT 3 (Four Explicit Hard-Asserted Failure Injections) [{t_c3 - t_c1:.2f}s] ---", flush=True)
    for name, ok, detail in c3:
        print(f"[{'PASS' if ok else 'MISS'}] {name}: {detail}", flush=True)
        assert ok
    del sv_small
    gc.collect()

    # Now build single sieve table up to max held-out center 4,534,530 for Cert 2
    t_sv0 = time.perf_counter()
    sv = SieveTable(4534530)
    t_sv = time.perf_counter()
    t_scores, i_scores = run_cert2(sv, full_vaughan=args.full_cert2)
    t_c2 = time.perf_counter()
    mode_lbl = "FULL Single-Shot Blind Unblinding" if args.full_cert2 else "CI Core Held-Out Certificate (pass --full-cert2 for 4.53M Vaughan)"
    print(f"\n--- CERT 2 ({mode_lbl}) [sieve={t_sv - t_sv0:.2f}s, eval={t_c2 - t_sv:.2f}s] ---", flush=True)
    print("  [target.md Frozen Predictions P1-P5]", flush=True)
    for name, ok, detail in t_scores:
        print(f"  [{'PASS' if ok else 'MISS'}] {name}: {detail}", flush=True)
    print("  [invent.md Frozen Predictions P1-P5]", flush=True)
    for name, ok, detail in i_scores:
        print(f"  [{'PASS' if ok else 'MISS'}] {name}: {detail}", flush=True)

    n_t_pass = sum(1 for _, ok, _ in t_scores if ok)
    n_i_pass = sum(1 for _, ok, _ in i_scores if ok)
    vm = get_linux_vmhwm_kib()
    summary = (
        f"\nTOTAL: sieve={t_sv - t_sv0:.2f}s, wall={t_c2 - t0:.2f}s | "
        f"Cert1={len(c1)}/{len(c1)} PASS, Cert3={len(c3)}/{len(c3)} PASS, "
        f"Cert2 target={n_t_pass}/{len(t_scores)} PASS, invent={n_i_pass}/{len(i_scores)} PASS"
    )
    if vm is not None:
        summary += f" | Linux VmHWM={vm / 1024.0:.2f} MiB"
    if args.tracemalloc:
        _, pk = tracemalloc.get_traced_memory()
        summary += f" | tracemalloc peak={pk / (1024.0 * 1024.0):.2f} MiB"
    print(summary)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
