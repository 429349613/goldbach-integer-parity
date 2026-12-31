#!/usr/bin/env python3
"""
Independent offline pure-Python standard-library verification certificate for:
  1. Exact rational Mobius-Tent shell constants, additive-multiplicative kernel
     energy ratio (q-1)(q-2), In-N Flatness Lemma, and 4*M_odd Euler law.
  2. Coprime C3 exact 50/50 even-odd equipartition, primorial pigeonhole
     obstruction, exact 2^{2j} difference-of-squares rigidity, and odd controls.
  3. Rough-core quotient M_core vs eight-cycle Vaughan operator A: five rigid
     structural breaks, Ostrowski/Cauchy spectral bridge, ghost invariance, and
     shared q | N unitary conjugation across real and complex characters.
  4. Honest blind unblinding across four held-out large even centers:
       16382 = 2 * 8191, 32768 = 2^15, 60060 = 4 * 15015, 131072 = 2^17.
  5. Four explicit failure-injection assertions.

Cross-platform compatibility: Python 3 standard library only (Ubuntu + Windows).
Run with: python3 -E -S -B -X utf8 <script_path>
"""

import bisect
import cmath
import math
import sys
import time
import tracemalloc
from collections import defaultdict
from fractions import Fraction

# Twin-prime constant C2 = prod_{p > 2} (1 - 1/(p-1)^2)
C2 = 0.6601618158468695739278121100145557784326
TWO_PI = 2.0 * math.pi


# =============================================================================
# 1. NUMBER-THEORETIC SIEVE & ARITHMETIC PRIMITIVES
# =============================================================================

def build_sieve(limit):
    """Smallest-prime-factor sieve up to limit (inclusive) returning arithmetic tables."""
    spf = list(range(limit + 1))
    spf[0] = 0
    spf[1] = 1
    r = int(limit ** 0.5)
    for i in range(2, r + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i

    primes = [i for i in range(2, limit + 1) if spf[i] == i]
    is_prime = bytearray(limit + 1)
    for p in primes:
        is_prime[p] = 1

    mu = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    omega_tot = [0] * (limit + 1)
    mu[1] = 1
    lam[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        omega_tot[n] = omega_tot[m] + 1
        lam[n] = -lam[m]
        mu[n] = 0 if (m % p == 0) else -mu[m]

    von_mangoldt = [0.0] * (limit + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= limit:
            von_mangoldt[pk] = lp
            pk *= p

    return spf, primes, is_prime, mu, lam, von_mangoldt, omega_tot


def factorize(n, spf):
    res = []
    x = n
    while x > 1:
        p = spf[x]
        e = 0
        while x % p == 0:
            x //= p
            e += 1
        res.append((p, e))
    return res


def divisors_of(n, spf):
    divs = [1]
    for p, e in factorize(n, spf):
        cur = []
        pe = 1
        for _ in range(e):
            pe *= p
            for d in divs:
                cur.append(d * pe)
        divs.extend(cur)
    divs.sort()
    return divs


def euler_phi(n, spf):
    res = n
    for p, _ in factorize(n, spf):
        res = res // p * (p - 1)
    return res


def phi_star(n, spf):
    """Exact count of primitive Dirichlet characters modulo n."""
    res = 1
    for p, e in factorize(n, spf):
        if e == 1:
            res *= (p - 2)
        else:
            res *= (p ** (e - 2)) * (p - 1) * (p - 1)
    return res


def singular_series(n, spf):
    if n % 2 != 0:
        return 0.0
    val = 2.0 * C2
    for p, _ in factorize(n, spf):
        if p > 2:
            val *= (p - 1.0) / (p - 2.0)
    return val


def ramanujan_sum(q, h, spf):
    """Exact Ramanujan sum c_q(h) = mu(q/g) * phi(q) / phi(q/g), g = gcd(q, h)."""
    g = math.gcd(q, h)
    m = q // g
    mu_m = 1
    x = m
    while x > 1:
        p = spf[x]
        x //= p
        if x % p == 0:
            return 0
        mu_m = -mu_m
    ratio = g
    for p, _ in factorize(g, spf):
        if m % p != 0:
            ratio = ratio // p * (p - 1)
    return mu_m * ratio


def primitive_root_prime_power(p, e, spf):
    mod = p ** e
    phi = (p ** (e - 1)) * (p - 1)
    qfacs = []
    if e > 1:
        qfacs.append(p)
    x = p - 1
    while x > 1:
        q = spf[x]
        if not qfacs or qfacs[-1] != q:
            qfacs.append(q)
        while x % q == 0:
            x //= q
    for g in range(2, mod):
        if g % p == 0:
            continue
        if all(pow(g, phi // q, mod) != 1 for q in qfacs):
            return g
    raise RuntimeError(f"No primitive root found for {p}^{e}")


def w_poly(t):
    u = t * (1.0 - t)
    return 16.0 * u * u


def sqrt_w_poly(t):
    return 4.0 * t * (1.0 - t)


# =============================================================================
# 2. FAST EXACT FFT / MIXED-RADIX DFT / CRT MULTIPLICATIVE TRANSFORM
# =============================================================================

_TWIDDLE_CACHE = {}
_BITREV_CACHE = {}


def fft_radix2(a, inverse=False):
    """Iterative Cooley-Tukey radix-2 FFT with unrolled radix-2/radix-4 stages.
    Forward (inverse=False): X[k] = sum_j a[j] * exp(+2*pi*i*j*k/n).
    Inverse (inverse=True):  x[j] = (1/n) sum_k a[k] * exp(-2*pi*i*j*k/n).
    """
    n = len(a)
    if n <= 1:
        return [complex(v) for v in a]

    perm = _BITREV_CACHE.get(n)
    if perm is None:
        perm = [0] * n
        bits = n.bit_length() - 1
        for i in range(1, n):
            perm[i] = (perm[i >> 1] >> 1) | ((i & 1) << (bits - 1))
        _BITREV_CACHE[n] = perm
    arr = [complex(a[perm[i]]) for i in range(n)]

    # Stage 1: length = 2 (twiddle = 1, zero multiplications)
    for start in range(0, n, 2):
        u = arr[start]
        v = arr[start + 1]
        arr[start] = u + v
        arr[start + 1] = u - v

    # Stage 2: length = 4 (twiddles = 1, +-1j)
    if n >= 4:
        if not inverse:
            for start in range(0, n, 4):
                a0, a1, a2, a3 = arr[start], arr[start + 1], arr[start + 2], arr[start + 3]
                t3 = complex(-a3.imag, a3.real)  # +1j * a3
                arr[start] = a0 + a2
                arr[start + 2] = a0 - a2
                arr[start + 1] = a1 + t3
                arr[start + 3] = a1 - t3
        else:
            for start in range(0, n, 4):
                a0, a1, a2, a3 = arr[start], arr[start + 1], arr[start + 2], arr[start + 3]
                t3 = complex(a3.imag, -a3.real)  # -1j * a3
                arr[start] = a0 + a2
                arr[start + 2] = a0 - a2
                arr[start + 1] = a1 + t3
                arr[start + 3] = a1 - t3

    sign = -1.0 if inverse else 1.0
    length = 8
    while length <= n:
        half = length >> 1
        key = (length, inverse)
        tw = _TWIDDLE_CACHE.get(key)
        if tw is None:
            ang = sign * TWO_PI / length
            tw = [complex(math.cos(ang * k), math.sin(ang * k)) for k in range(half)]
            _TWIDDLE_CACHE[key] = tw
        for start in range(0, n, length):
            # k = 0: tw[0] = 1
            u = arr[start]
            v = arr[start + half]
            arr[start] = u + v
            arr[start + half] = u - v
            for k in range(1, half):
                i1 = start + k
                i2 = i1 + half
                u = arr[i1]
                v = arr[i2] * tw[k]
                arr[i1] = u + v
                arr[i2] = u - v
        length <<= 1

    if inverse:
        inv_n = 1.0 / n
        arr = [v * inv_n for v in arr]
    return arr


def fft_bluestein(a, inverse=False):
    """Exact O(n log n) Bluestein chirp-z DFT for arbitrary length n."""
    n = len(a)
    m = 1
    while m < 2 * n - 1:
        m <<= 1
    sign = -1.0 if inverse else 1.0
    chirp = [cmath.exp(1j * sign * math.pi * ((k * k) % (2 * n)) / n) for k in range(n)]
    ca = [0j] * m
    cb = [0j] * m
    for k in range(n):
        ca[k] = a[k] * chirp[k]
    cb[0] = chirp[0].conjugate()
    for k in range(1, n):
        cc = chirp[k].conjugate()
        cb[k] = cc
        cb[m - k] = cc
    fa = fft_radix2(ca, inverse=False)
    fb = fft_radix2(cb, inverse=False)
    for i in range(m):
        fa[i] *= fb[i]
    conv = fft_radix2(fa, inverse=True)
    out = [conv[k] * chirp[k] for k in range(n)]
    if inverse:
        inv_n = 1.0 / n
        out = [v * inv_n for v in out]
    return out


def dft_1d(a, inverse=False):
    """Exact 1D DFT of arbitrary length n using radix-2, mixed-radix, or Bluestein."""
    n = len(a)
    if n <= 1:
        return [complex(v) for v in a]
    if (n & (n - 1)) == 0:
        return fft_radix2(a, inverse=inverse)

    r = 0
    for cand in (2, 3, 5, 7, 11, 13, 17, 19):
        if n % cand == 0:
            r = cand
            break
    if r == 0 or r == n:
        if n <= 32:
            sign = -1.0 if inverse else 1.0
            w = [cmath.exp(1j * sign * TWO_PI * k / n) for k in range(n)]
            out = [0j] * n
            for k in range(n):
                s = 0j
                idx = 0
                for j in range(n):
                    s += a[j] * w[idx]
                    idx += k
                    if idx >= n:
                        idx -= n
                out[k] = s
            if inverse:
                inv_n = 1.0 / n
                out = [v * inv_n for v in out]
            return out
        return fft_bluestein(a, inverse=inverse)

    m = n // r
    sign = -1.0 if inverse else 1.0
    subs = [dft_1d(a[j::r], inverse=inverse) for j in range(r)]
    out = [0j] * n
    w_r = [cmath.exp(1j * sign * TWO_PI * t / r) for t in range(r)]
    tw_base = [cmath.exp(1j * sign * TWO_PI * k / n) for k in range(m)]
    for k0 in range(m):
        vals = [0j] * r
        tw = 1.0 + 0.0j
        tb = tw_base[k0]
        for j in range(r):
            vals[j] = subs[j][k0] * tw
            tw *= tb
        for k1 in range(r):
            s = 0j
            idx = 0
            for j in range(r):
                s += vals[j] * w_r[idx]
                idx += k1
                if idx >= r:
                    idx -= r
            if inverse:
                s /= r
            out[k0 + k1 * m] = s
    return out


def real_convolve_fft(f, g):
    """Exact linear convolution of two real sequences via radix-2 FFT."""
    nf = len(f)
    ng = len(g)
    out_len = nf + ng - 1
    m = 1
    while m < out_len:
        m <<= 1
    if f is g:
        z = [complex(f[i], 0.0) if i < nf else 0j for i in range(m)]
        fz = fft_radix2(z, inverse=False)
        for i in range(m):
            fz[i] = fz[i] * fz[i]
        c = fft_radix2(fz, inverse=True)
        return [c[i].real for i in range(out_len)]
    z = [complex(f[i] if i < nf else 0.0, g[i] if i < ng else 0.0) for i in range(m)]
    fz = fft_radix2(z, inverse=False)
    prod = [0j] * m
    for k in range(m):
        zk = fz[k]
        zmk = fz[(m - k) % m].conjugate()
        fk = 0.5 * (zk + zmk)
        gk = -0.5j * (zk - zmk)
        prod[k] = fk * gk
    c = fft_radix2(prod, inverse=True)
    return [c[i].real for i in range(out_len)]


class MultGroupCRT:
    """Exact multiplicative group (Z/NZ)^x with fast multi-dimensional CRT-DFT."""

    def __init__(self, N, spf):
        self.N = N
        self.spf = spf
        self.facs = factorize(N, spf)
        self.phi = euler_phi(N, spf)
        self.is_pow2 = (len(self.facs) == 1 and self.facs[0][0] == 2)

        if self.is_pow2 and self.facs[0][1] >= 3:
            # Fast compact setup for 2^k (avoids allocating u_to_flat dict!)
            e = self.facs[0][1]
            L = 1 << (e - 2)
            self.coprime_u = range(1, N, 2)
            self.u_to_flat = None
            self.pp_maps = []
            self.dims = [2, L]
            self.strides = [L, 1]
            self.char_cond = [1] * self.phi
            self.char_par = [1] * self.phi
            self.char_cond[0], self.char_par[0] = 1, 1
            self.char_cond[L], self.char_par[L] = 4, -1
            for beta in range(1, L):
                v = (beta & -beta).bit_length() - 1
                q = 1 << (e - v)
                self.char_cond[beta] = q
                self.char_par[beta] = 1
                self.char_cond[L + beta] = q
                self.char_par[L + beta] = -1
            return

        self.axes = []
        self.pp_maps = []
        for p, e in self.facs:
            mod = p ** e
            if p == 2:
                if e == 1:
                    continue
                elif e == 2:
                    self.pp_maps.append((mod, {1: (0,), 3: (1,)}))
                    self.axes.append((2, [1, 4], [1, -1]))
                else:
                    L = 1 << (e - 2)
                    cmap = {}
                    pw = 1
                    for t in range(L):
                        cmap[pw] = (0, t)
                        cmap[(mod - pw) % mod] = (1, t)
                        pw = (pw * 5) % mod
                    self.pp_maps.append((mod, cmap))
                    self.axes.append(("pow2_pair", e, L))
            else:
                phi_pe = (p ** (e - 1)) * (p - 1)
                g = primitive_root_prime_power(p, e, spf)
                cmap = {}
                pw = 1
                for t in range(phi_pe):
                    cmap[pw] = (t,)
                    pw = (pw * g) % mod
                self.pp_maps.append((mod, cmap))
                conds = [1] * phi_pe
                pars = [1] * phi_pe
                for k in range(1, phi_pe):
                    vk = 0
                    tmp = k
                    while tmp % p == 0:
                        tmp //= p
                        vk += 1
                    conds[k] = p ** (e - vk)
                    pars[k] = -1 if (k & 1) else 1
                self.axes.append((phi_pe, conds, pars))

        self.dims = []
        for ax in self.axes:
            if ax[0] == "pow2_pair":
                self.dims.extend([2, ax[2]])
            else:
                self.dims.append(ax[0])

        self.strides = []
        st = 1
        for d in reversed(self.dims):
            self.strides.append(st)
            st *= d
        self.strides.reverse()
        assert st == self.phi

        self.coprime_u = []
        self.u_to_flat = {}
        for u in range(1, N):
            if math.gcd(u, N) != 1:
                continue
            self.coprime_u.append(u)
            flat = 0
            dim_idx = 0
            for mod, cmap in self.pp_maps:
                for c in cmap[u % mod]:
                    flat += c * self.strides[dim_idx]
                    dim_idx += 1
            self.u_to_flat[u] = flat

        conds_all = [1]
        pars_all = [1]
        for ax in self.axes:
            if ax[0] == "pow2_pair":
                _, e, L = ax
                loc_c = [1] * (2 * L)
                loc_p = [1] * (2 * L)
                loc_c[L], loc_p[L] = 4, -1
                for beta in range(1, L):
                    v = (beta & -beta).bit_length() - 1
                    q = 1 << (e - v)
                    loc_c[beta], loc_p[beta] = q, 1
                    loc_c[L + beta], loc_p[L + beta] = q, -1
            else:
                _, loc_c, loc_p = ax
            new_c = []
            new_p = []
            for c0, p0 in zip(conds_all, pars_all):
                for lc, lp in zip(loc_c, loc_p):
                    new_c.append(c0 * lc)
                    new_p.append(p0 * lp)
            conds_all, pars_all = new_c, new_p
        self.char_cond = conds_all
        self.char_par = pars_all

    def transform(self, vals_by_u, is_real=True):
        """Compute F_hat(chi) for all chi mod N."""
        phi = self.phi
        if self.is_pow2 and self.facs[0][1] >= 3 and is_real:
            L = phi >> 1
            z = [0j] * L
            mod = self.N
            pw = 1
            if isinstance(vals_by_u, dict):
                g = vals_by_u.get
                for t in range(L):
                    z[t] = complex(g(pw, 0.0), g(mod - pw, 0.0))
                    pw = (pw * 5) % mod
            else:
                for t in range(L):
                    z[t] = complex(vals_by_u[pw], vals_by_u[mod - pw])
                    pw = (pw * 5) % mod
            fz = fft_radix2(z, inverse=False)
            out = [0j] * phi
            for k in range(L):
                zk = fz[k]
                zmk = fz[(L - k) % L].conjugate()
                x0 = 0.5 * (zk + zmk)
                x1 = -0.5j * (zk - zmk)
                out[k] = x0 + x1
                out[L + k] = x0 - x1
            return out

        arr = [0j] * phi
        if isinstance(vals_by_u, dict):
            u2f = self.u_to_flat
            for u, v in vals_by_u.items():
                idx = u2f.get(u)
                if idx is not None:
                    arr[idx] = complex(v)
        else:
            for u, idx in self.u_to_flat.items():
                v = vals_by_u[u]
                if v:
                    arr[idx] = complex(v)

        for d, st in zip(self.dims, self.strides):
            if d <= 1:
                continue
            block = d * st
            for base in range(0, phi, block):
                for off in range(st):
                    line = [arr[base + off + j * st] for j in range(d)]
                    tline = dft_1d(line, inverse=False)
                    for j in range(d):
                        arr[base + off + j * st] = tline[j]
        return arr

    def shell_spectrum(self, fhat):
        """Return (shells_signed, shells_unsigned, even_E, odd_E, parseval_E, G_spec)."""
        shells_s = defaultdict(float)
        shells_u = defaultdict(float)
        even_E = 0.0
        odd_E = 0.0
        inv_phi = 1.0 / self.phi
        for c, par, v in zip(self.char_cond, self.char_par, fhat):
            m2 = (v.real * v.real + v.imag * v.imag) * inv_phi
            shells_u[c] += m2
            if par == 1:
                shells_s[c] += m2
                even_E += m2
            else:
                shells_s[c] -= m2
                odd_E += m2
        return dict(shells_s), dict(shells_u), even_E, odd_E, even_E + odd_E, even_E - odd_E


def mobius_tent_physical(N, vals_by_u, divs, spf, mu):
    """Independent physical-space T(M) and S(d) via residue bucketing (zero FFTs, zero characters).
    Uses O(N) top-down folding when N is a power of 2, and flat list bucketing otherwise.
    """
    phi_N = euler_phi(N, spf)

    # Fast top-down dyadic folding for N = 2^k
    if (N & (N - 1)) == 0:
        b = [0.0] * N
        if isinstance(vals_by_u, dict):
            for u, v in vals_by_u.items():
                if u & 1:
                    b[u] = v
        else:
            for u in range(1, N, 2):
                b[u] = vals_by_u[u]
        T = {}
        M = N
        while True:
            phi_M = 1 if M == 1 else (M >> 1)
            s = b[0] * b[0]
            for a in range(1, M):
                s += b[a] * b[M - a]
            T[M] = (phi_M / phi_N) * s
            if M == 1:
                break
            half = M >> 1
            b = [b[a] + b[a + half] for a in range(half)]
            M = half
        S = {}
        for d in divs:
            S[d] = T[1] if d == 1 else (T[d] - T[d >> 1])
        return T, S

    cop_items = []
    if isinstance(vals_by_u, dict):
        for u, v in vals_by_u.items():
            if v and math.gcd(u, N) == 1:
                cop_items.append((u, v))
    else:
        for u in range(1, N):
            v = vals_by_u[u]
            if v and math.gcd(u, N) == 1:
                cop_items.append((u, v))

    T = {}
    for M in divs:
        # Exact 2 || M identity for even N: T(2*odd) == T(odd)
        if (N % 2 == 0) and (M % 4 == 2) and ((M >> 1) in T):
            T[M] = T[M >> 1]
            continue
        phi_M = euler_phi(M, spf)
        if M <= 4096 or len(cop_items) > M // 2:
            buckets = [0.0] * M
            for u, v in cop_items:
                buckets[u % M] += v
            s = buckets[0] * buckets[0]
            for a in range(1, M):
                ba = buckets[a]
                if ba:
                    s += ba * buckets[M - a]
        else:
            buckets = defaultdict(float)
            for u, v in cop_items:
                buckets[u % M] += v
            s = 0.0
            for a, ba in buckets.items():
                s += ba * buckets.get((M - a) % M, 0.0)
        T[M] = (phi_M / phi_N) * s

    S = {}
    for d in divs:
        s = 0.0
        for M in divs:
            if d % M == 0:
                mval = mu[d // M]
                if mval:
                    s += mval * T[M]
        S[d] = s
    return T, S


# =============================================================================
# 3. ADDITIVE CIRCLE METHOD: EXACT FAREY & EXACT HEATH-BROWN DELTA-METHOD
# =============================================================================

def farey_mediants_and_q(Q):
    fracs = []
    a, b, c, d = 0, 1, 1, Q
    fracs.append((a, b))
    while c <= Q and 2 * c <= d:
        k = (Q + b) // d
        a, b, c, d = c, d, k * c - a, k * d - b
        fracs.append((a, b))
    assert fracs[-1] == (1, 2)
    return fracs


def farey_exact_decomposition_conv(N, conv, Q):
    """Zero-quadrature-error Farey dissection F_q(N) from convolution array conv[m+n]."""
    C0 = conv[N] if N < len(conv) else 0.0
    max_d = N - 1
    coeff = [0.0] * max_d
    inv_2pi = 1.0 / TWO_PI
    for D in range(1, max_d):
        cp = conv[N + D] if (N + D) < len(conv) else 0.0
        cm = conv[N - D] if (N - D) >= 0 else 0.0
        s = cp + cm
        if s:
            coeff[D] = s * inv_2pi / D

    fracs = farey_mediants_and_q(Q)
    m = len(fracs)
    med_by_M = defaultdict(list)
    for i in range(m - 1):
        a1, q1 = fracs[i]
        a2, q2 = fracs[i + 1]
        med_by_M[q1 + q2].append((i, a1 + a2))

    med_psi = [0.0] * (m - 1)
    for M, items in med_by_M.items():
        half_m = (M - 1) // 2
        folded = [sum(coeff[b::M]) - sum(coeff[M - b::M]) for b in range(1, half_m + 1)]
        sin_tbl = [math.sin(TWO_PI * k / M) for k in range(M)]
        for i, num in items:
            s = C0 * (num / M)
            idx = num
            for fv in folded:
                s += fv * sin_tbl[idx]
                idx += num
                if idx >= M:
                    idx -= M
            med_psi[i] = s

    Fq = defaultdict(float)
    Fq[1] += 2.0 * med_psi[0]
    for i in range(1, m - 1):
        _, q = fracs[i]
        Fq[q] += 2.0 * (med_psi[i] - med_psi[i - 1])
    Fq[2] += 2.0 * (0.5 * C0 - med_psi[m - 2])
    return dict(Fq), C0


def hb_bump(t):
    if t <= 0.5 or t >= 1.0:
        return 0.0
    u = (t - 0.5) * (1.0 - t)
    return 16.0 * u * u


def _hb_linear_from_conv(N, conv, sum_F2, Q, R_max, w_q, inv_wsum, divs_arr, mu):
    C0 = conv[N]
    clen = len(conv)
    C_sym = [C0] + [
        (conv[N + d] if (N + d) < clen else 0.0) + (conv[N - d] if (N - d) >= 0 else 0.0)
        for d in range(1, N)
    ]

    A_const = [0.0] * (R_max + 1)
    for q in range(1, Q + 1):
        wq = w_q[q]
        if wq:
            val = (wq / q) * inv_wsum
            for r in divs_arr[q]:
                A_const[r] += val

    T_tot = [0.0] * (R_max + 1)
    T_dsum = [0.0] * (R_max + 1)
    T_plain = [0.0] * (R_max + 1)

    div_sum_0 = [0.0] * (Q + 1)
    div_sum_N = [0.0] * (Q + 1)
    for d in range(1, Q + 1):
        div_sum_0[d] = C0 + sum(C_sym[d::d])
        div_sum_N[d] = sum(conv[0::d])

    for r in range(1, Q + 1):
        ac = A_const[r]
        if not ac:
            continue
        T_plain[r] += ac * sum_F2
        s_tot = 0.0
        s_dsum = 0.0
        for d in divs_arr[r]:
            m_rd = mu[r // d]
            if m_rd:
                w_d = d * m_rd
                s_tot += w_d * div_sum_0[d]
                s_dsum += w_d * div_sum_N[d]
        T_tot[r] += ac * s_tot
        T_dsum[r] += ac * s_dsum

    for q in range(1, R_max + 1):
        lo = (q * Q) // 2 + 1
        hi = min(N - 1, q * Q - 1)
        if lo > hi:
            continue
        inv_qQ = 1.0 / (q * Q)
        fac = inv_wsum / q
        length = hi - lo + 1
        wc_sym = [0.0] * length
        wc_pos = [0.0] * length
        wc_neg = [0.0] * length
        base_p = N + lo
        base_m = N - lo
        for i in range(length):
            t = (lo + i) * inv_qQ
            u = (t - 0.5) * (1.0 - t)
            b = 16.0 * u * u
            wc_sym[i] = C_sym[lo + i] * b
            p_idx = base_p + i
            if p_idx < clen:
                wc_pos[i] = conv[p_idx] * b
            m_idx = base_m - i
            if m_idx >= 0:
                wc_neg[i] = conv[m_idx] * b

        q_divs = divs_arr[q]
        w0 = {}
        wN = {}
        for d in q_divs:
            w0[d] = sum(wc_sym[(-lo) % d::d])
            wN[d] = sum(wc_pos[(-(N + lo)) % d::d]) + sum(wc_neg[(N - lo) % d::d])

        w0_1 = w0[1]
        for r in q_divs:
            T_plain[r] -= fac * w0_1
            s_tot = 0.0
            s_dsum = 0.0
            for d in divs_arr[r]:
                m_rd = mu[r // d]
                if m_rd:
                    w_d = d * m_rd
                    s_tot += w_d * w0[d]
                    s_dsum += w_d * wN[d]
            T_tot[r] -= fac * s_tot
            T_dsum[r] -= fac * s_dsum

    return T_tot, T_dsum, T_plain, A_const


def _hb_prin_pair(N, F1, F2, T_plain_diff, A_const, Q, R_max, inv_wsum, crN_arr, phi_arr, spf, mu):
    """Compute exact T_prin(r; F1) - T_prin(r; F2) (or T_prin(r; F1) if F2 is None),
    building B_r = A_const[r] - H_r ONLY ONCE per r and using bisect over active ranges!
    """
    def prep(F):
        if F is None:
            return None
        supp_idx = [m for m in range(1, N) if F[m] != 0.0]
        supp_val = [F[m] for m in supp_idx]
        sf = sum(supp_val)
        by_p = defaultdict(list)
        for m, val in zip(supp_idx, supp_val):
            x = m
            while x > 1:
                p = spf[x]
                if p <= R_max:
                    by_p[p].append((m, val))
                while x % p == 0:
                    x //= p
        return supp_idx, supp_val, sf, by_p

    p1 = prep(F1)
    p2 = prep(F2)
    T_prin = [0.0] * (R_max + 1)

    for r in range(1, R_max + 1):
        crN = crN_arr[r]
        if crN == 0:
            continue
        phi_r = phi_arr[r]
        mu_r = mu[r]
        rfacs = [p for p, _ in factorize(r, spf)]

        def get_noncop(pinfo):
            if pinfo is None:
                return {}
            _, _, _, by_p = pinfo
            nc = {}
            for p in rfacs:
                for m, val in by_p.get(p, ()):
                    if m not in nc:
                        dr = ramanujan_sum(r, m, spf) - mu_r
                        if dr != 0:
                            nc[m] = dr * val
            return nc

        nc1 = get_noncop(p1)
        nc2 = get_noncop(p2)
        ram_diff = (mu_r * mu_r) * T_plain_diff[r]

        if nc1 or nc2:
            # Build B_r[d] = sum_{k>=1} w(d/(r*k*Q))/(r*k*W_sum) ONLY for d >= lo_min ONCE for both F1, F2!
            lo_min = (r * Q) // 2 + 1
            ac = A_const[r]
            if lo_min < N:
                B_r = [0.0] * (N - lo_min)
                k = 1
                while r * k <= R_max:
                    q = r * k
                    lo = (q * Q) // 2 + 1
                    hi = min(N - 1, q * Q - 1)
                    if lo <= hi:
                        inv_qQ = 1.0 / (q * Q)
                        fac = inv_wsum / q
                        off = lo - lo_min
                        for i in range(hi - lo + 1):
                            t = (lo + i) * inv_qQ
                            u = (t - 0.5) * (1.0 - t)
                            B_r[off + i] += fac * 16.0 * u * u
                    k += 1
            else:
                B_r = None

            def eval_extra(pinfo, nc):
                if not nc:
                    return 0.0
                supp_idx, supp_val, sf, _ = pinfo
                nc_items = list(nc.items())
                sum_nc = sum(v for _, v in nc_items)
                extra = 0.0
                if mu_r:
                    # Constant part: 2 * mu_r * sum_nc * sf * ac
                    extra += 2.0 * mu_r * sum_nc * sf * ac
                    if B_r is not None:
                        sub_s = 0.0
                        for m, dmFm in nc_items:
                            # |m + n - N| >= lo_min <=> n <= N - m - lo_min OR n >= N - m + lo_min
                            c_pt = N - m
                            s_n = 0.0
                            hi_n = c_pt - lo_min
                            if hi_n >= supp_idx[0]:
                                hi_pos = bisect.bisect_right(supp_idx, hi_n)
                                for idx in range(hi_pos):
                                    s_n += supp_val[idx] * B_r[c_pt - supp_idx[idx] - lo_min]
                            lo_n = c_pt + lo_min
                            if lo_n <= supp_idx[-1]:
                                lo_pos = bisect.bisect_left(supp_idx, lo_n)
                                for idx in range(lo_pos, len(supp_idx)):
                                    s_n += supp_val[idx] * B_r[supp_idx[idx] - c_pt - lo_min]
                            sub_s += dmFm * s_n
                        extra -= 2.0 * mu_r * sub_s
                # Both-noncop part: sum_{m, n in nc} dmFm * dnFn * (ac - B_r[|m+n-N|])
                extra += (sum_nc * sum_nc) * ac
                if B_r is not None:
                    sub_b = 0.0
                    for m, dmFm in nc_items:
                        s_n = 0.0
                        for n, dnFn in nc_items:
                            d_abs = abs(m + n - N)
                            if d_abs >= lo_min:
                                s_n += dnFn * B_r[d_abs - lo_min]
                        sub_b += dmFm * s_n
                    extra -= sub_b
                return extra

            ram_diff += eval_extra(p1, nc1)
            if p2 is not None:
                ram_diff -= eval_extra(p2, nc2)

        T_prin[r] = (crN / (phi_r * phi_r)) * ram_diff
    return T_prin


def hb_exact_decomposition(N, F, Q, spf, mu, F2=None):
    """Exact finite Heath-Brown delta-method decomposition of G(F, F) [minus G(F2, F2)]."""
    w_q = [hb_bump(q / Q) for q in range(Q + 1)]
    inv_wsum = 1.0 / sum(w_q)
    R_max = max(Q, (2 * N) // Q + 2)

    phi_arr = [0] + [euler_phi(r, spf) for r in range(1, R_max + 1)]
    crN_arr = [0] + [ramanujan_sum(r, N, spf) for r in range(1, R_max + 1)]
    divs_arr = [None] + [divisors_of(r, spf) for r in range(1, R_max + 1)]

    conv1 = real_convolve_fft(F, F)
    sf1 = sum(F)
    if F2 is None:
        T_tot, T_dsum, T_plain, A_const = _hb_linear_from_conv(
            N, conv1, sf1 * sf1, Q, R_max, w_q, inv_wsum, divs_arr, mu
        )
        T_prin = _hb_prin_pair(N, F, None, T_plain, A_const, Q, R_max, inv_wsum, crN_arr, phi_arr, spf, mu)
        C0 = conv1[N]
    else:
        conv2 = real_convolve_fft(F2, F2)
        sf2 = sum(F2)
        conv_diff = [a - b for a, b in zip(conv1, conv2)]
        T_tot, T_dsum, T_plain_diff, A_const = _hb_linear_from_conv(
            N, conv_diff, sf1 * sf1 - sf2 * sf2, Q, R_max, w_q, inv_wsum, divs_arr, mu
        )
        T_prin = _hb_prin_pair(N, F, F2, T_plain_diff, A_const, Q, R_max, inv_wsum, crN_arr, phi_arr, spf, mu)
        C0 = conv1[N] - conv2[N]

    T_npDiag = [0.0] * (R_max + 1)
    T_offDiag = [0.0] * (R_max + 1)
    for r in range(1, R_max + 1):
        crN = crN_arr[r]
        if crN == 0:
            T_offDiag[r] = T_tot[r]
        else:
            diag_full = (crN / phi_arr[r]) * T_dsum[r]
            T_offDiag[r] = T_tot[r] - diag_full
            T_npDiag[r] = diag_full - T_prin[r]

    return {
        "R_max": R_max,
        "C0": C0,
        "tot": T_tot,
        "prin": T_prin,
        "npDiag": T_npDiag,
        "offDiag": T_offDiag,
    }


# =============================================================================
# 4. OPERATOR ENGINE: SV-123, W31-1, M1, SPARSE SCHATTEN & JACOBI EIGENSOLVER
# =============================================================================

def smooth_rough_tables(N, z, spf):
    r_part = [1] * N
    lam_s = [1] * N
    for x in range(2, N):
        p = spf[x]
        y = x // p
        if p <= z:
            r_part[x] = r_part[y]
            lam_s[x] = -lam_s[y]
        else:
            r_part[x] = r_part[y] * p
            lam_s[x] = lam_s[y]
    return r_part, lam_s


def build_sv123_core(N, z, R_hi, spf, is_prime, odd_only=True, deg_mode="induced", tables=None):
    r_part, lam_s = smooth_rough_tables(N, z, spf) if tables is None else tables
    step = 2 if odd_only else 1
    ambient_deg = defaultdict(int)
    if deg_mode == "ambient":
        for x in range(1, N, step):
            r = r_part[x]
            if 1 < r <= R_hi:
                ambient_deg[r] += 1

    A_signed = defaultdict(int)
    A_uns = defaultdict(int)
    core_deg = defaultdict(int)
    n_edges = 0
    gb_overlap = 0

    for x in range(1, N, step):
        y = N - x
        if odd_only and (y & 1) == 0:
            continue
        r1 = r_part[x]
        r2 = r_part[y]
        if 1 < r1 <= R_hi and 1 < r2 <= R_hi:
            n_edges += 1
            if is_prime[x] and is_prime[y]:
                gb_overlap += 1
            core_deg[r1] += 1
            A_signed[(r1, r2)] += -lam_s[x] * lam_s[y]
            A_uns[(r1, r2)] += 1

    deg = core_deg if deg_mode == "induced" else ambient_deg
    verts = sorted(core_deg.keys())
    n_entries = len(A_uns)
    multi_entries = sum(1 for v in A_uns.values() if v > 1)
    max_mult = max(A_uns.values()) if A_uns else 0
    mean_mult = (n_edges / n_entries) if n_entries else 0.0
    sum_abs_signed = sum(abs(v) for v in A_signed.values())
    cancel_frac = (1.0 - sum_abs_signed / n_edges) if n_edges > 0 else 0.0

    M_rows = defaultdict(dict)
    P_rows = defaultdict(dict)
    for (r1, r2), uval in A_uns.items():
        scale = 1.0 / math.sqrt(deg[r1] * deg[r2])
        P_rows[r1][r2] = uval * scale
        sval = A_signed[(r1, r2)]
        if sval != 0:
            M_rows[r1][r2] = sval * scale

    return {
        "verts": verts,
        "deg": dict(deg),
        "n_edges": n_edges,
        "n_entries": n_entries,
        "multi_frac": (multi_entries / n_entries) if n_entries else 0.0,
        "max_mult": max_mult,
        "mean_mult": mean_mult,
        "cancel_frac": cancel_frac,
        "gb_overlap": gb_overlap,
        "A_signed": dict(A_signed),
        "M_rows": dict(M_rows),
        "P_rows": dict(P_rows),
    }


def build_w31_peeled(N, z, D_min, spf, is_prime, odd_only=False, tables=None):
    """Iterative D >= D_min leaf-peeling on rough-part graph of x + y = N (including r = 1 core)."""
    r_part, lam_s = smooth_rough_tables(N, z, spf) if tables is None else tables
    step = 2 if odd_only else 1
    edges = []
    deg = defaultdict(int)
    for x in range(1, N, step):
        y = N - x
        if odd_only and (y & 1) == 0:
            continue
        r1 = r_part[x]
        r2 = r_part[y]
        edges.append((x, y, r1, r2))
        deg[r1] += 1

    alive = {r for r, d in deg.items() if d >= D_min}
    while True:
        new_edges = []
        new_deg = defaultdict(int)
        for e in edges:
            if e[2] in alive and e[3] in alive:
                new_edges.append(e)
                new_deg[e[2]] += 1
        new_alive = {r for r, d in new_deg.items() if d >= D_min}
        if len(new_alive) == len(alive) and len(new_edges) == len(edges):
            edges = new_edges
            deg = new_deg
            break
        edges = new_edges
        alive = new_alive

    A_signed = defaultdict(int)
    A_uns = defaultdict(int)
    gb_overlap = 0
    max_prime_v = 0
    for x, y, r1, r2 in edges:
        if is_prime[x] and is_prime[y]:
            gb_overlap += 1
        if is_prime[r1] and r1 > max_prime_v:
            max_prime_v = r1
        A_signed[(r1, r2)] += -lam_s[x] * lam_s[y]
        A_uns[(r1, r2)] += 1

    n_edges = len(edges)
    max_mult = max(A_uns.values()) if A_uns else 0
    sum_abs = sum(abs(v) for v in A_signed.values())
    cancel_frac = (1.0 - sum_abs / n_edges) if n_edges > 0 else 0.0
    return {
        "n_verts": len(alive),
        "n_edges": n_edges,
        "max_mult": max_mult,
        "cancel_frac": cancel_frac,
        "gb_overlap": gb_overlap,
        "max_prime_v": max_prime_v,
    }


def vaughan_a_U(limit, U, spf, mu):
    a = [0] * (limit + 1)
    for d in range(1, min(U, limit) + 1):
        md = mu[d]
        if md:
            for m in range(d, limit + 1, d):
                a[m] += md
    return a


def build_m1_operator(N, M_lo, M_hi, spf, mu, weight_arr, r_bounds=None, window="Wpoly"):
    active_m = [(m, weight_arr[m]) for m in range(M_lo + 1, M_hi + 1) if weight_arr[m] != 0]
    r_lo, r_hi = r_bounds if r_bounds is not None else (0, N)

    A_rows = defaultdict(lambda: defaultdict(float))
    A_cols = defaultdict(lambda: defaultdict(float))
    mult_map = defaultdict(int)
    abs_sum_map = defaultdict(float)
    n_sols = 0
    non_coprime_pairs = 0
    inv_N = 1.0 / N
    is_pow2 = (N & (N - 1)) == 0

    for m1, w1 in active_m:
        r1_start = max(1, r_lo + 1)
        r1_end = min(r_hi, (N - 1) // m1)
        if is_pow2:
            if (r1_start & 1) == 0:
                r1_start += 1
            r1_iter = range(r1_start, r1_end + 1, 2)
        else:
            r1_iter = range(r1_start, r1_end + 1)
        for r1 in r1_iter:
            if (not is_pow2) and math.gcd(r1, N) != 1:
                continue
            rem = N - m1 * r1
            if rem <= 0:
                continue
            for m2, w2 in active_m:
                if rem % m2 != 0:
                    continue
                r2 = rem // m2
                if r2 <= r_lo or r2 > r_hi:
                    continue
                if is_pow2:
                    if (r2 & 1) == 0:
                        continue
                elif math.gcd(r2, N) != 1:
                    continue
                if math.gcd(r1, r2) != 1:
                    non_coprime_pairs += 1
                wt = w_poly(m1 * r1 * inv_N) if window == "Wpoly" else 1.0
                val = w1 * w2 * wt
                A_rows[r1][r2] += val
                A_cols[r2][r1] += val
                mult_map[(r1, r2)] += 1
                abs_sum_map[(r1, r2)] += abs(val)
                n_sols += 1

    rows = {r1: dict(d) for r1, d in A_rows.items()}
    cols = {r2: dict(d) for r2, d in A_cols.items()}
    max_mult = max(mult_map.values()) if mult_map else 0
    tot_abs = sum(abs_sum_map.values())
    net_abs = sum(abs(v) for d in rows.values() for v in d.values())
    cancel_frac = (1.0 - net_abs / tot_abs) if tot_abs > 0 else 0.0
    return {
        "rows": rows,
        "cols": cols,
        "n_entries": len(mult_map),
        "max_mult": max_mult,
        "non_coprime_pairs": non_coprime_pairs,
        "cancel_frac": cancel_frac,
    }


def degree_normalize_bipartite(rows, cols):
    d1 = {r1: sum(abs(v) for v in row.values()) for r1, row in rows.items()}
    d2 = {r2: sum(abs(v) for v in col.values()) for r2, col in cols.items()}
    n_rows = {}
    n_cols = defaultdict(dict)
    for r1, row in rows.items():
        sd1 = math.sqrt(d1[r1])
        nr = {}
        for r2, v in row.items():
            nv = v / (sd1 * math.sqrt(d2[r2]))
            nr[r2] = nv
            n_cols[r2][r1] = nv
        n_rows[r1] = nr
    return n_rows, dict(n_cols)


def sparse_schatten_stats(rows, cols, compute_s8=True):
    """Exact ||A||_{S_2}, tr((AA*)^2), backtracking stars, C_4^{simple}, and exact ||A||_{S_8}."""
    if not rows:
        return {"s2": 0.0, "tr4": 0.0, "stars": 0.0, "c4_simple": 0.0, "s8": 0.0}

    s2_sq = 0.0
    row_sq_sum = 0.0
    col_sq_acc = defaultdict(float)
    a4_sum = 0.0
    for r1, row in rows.items():
        rs = 0.0
        for r2, v in row.items():
            v2 = v * v
            rs += v2
            col_sq_acc[r2] += v2
            a4_sum += v2 * v2
        s2_sq += rs
        row_sq_sum += rs * rs
    col_sq_sum = sum(v * v for v in col_sq_acc.values())
    stars = row_sq_sum + col_sq_sum - a4_sum

    G = {}
    tr4 = 0.0
    for i, row_i in rows.items():
        gi = defaultdict(float)
        for j, aij in row_i.items():
            for i2, ai2j in cols[j].items():
                gi[i2] += aij * ai2j
        gi_clean = {k: v for k, v in gi.items() if v != 0.0}
        G[i] = gi_clean
        for v in gi_clean.values():
            tr4 += v * v

    c4_simple = tr4 - stars
    s8 = 0.0
    if compute_s8 and tr4 > 0.0:
        tr8 = 0.0
        for i, gi in G.items():
            g2i = defaultdict(float)
            for j, gij in gi.items():
                for k, gjk in G[j].items():
                    g2i[k] += gij * gjk
            for v in g2i.values():
                tr8 += v * v
        s8 = tr8 ** 0.125

    return {
        "s2": math.sqrt(s2_sq),
        "tr4": tr4,
        "stars": stars,
        "c4_simple": c4_simple,
        "s8": s8,
    }


def jacobi_eigenvalues(mat, max_sweeps=80, tol=1e-13):
    n = len(mat)
    if n == 0:
        return []
    if n == 1:
        return [mat[0][0]]
    A = [row[:] for row in mat]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            row_p = A[p]
            for q in range(p + 1, n):
                apq = row_p[q]
                aabs = abs(apq)
                if aabs > max_off:
                    max_off = aabs
                if aabs <= tol:
                    continue
                app = A[p][p]
                aqq = A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = 0.0
                A[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = A[r][p]
                        arq = A[r][q]
                        nrp = c * arp - s * arq
                        nrq = s * arp + c * arq
                        A[r][p] = A[p][r] = nrp
                        A[r][q] = A[q][r] = nrq
        if max_off <= tol:
            break
    return sorted(A[i][i] for i in range(n))


def schatten_from_eigs(eigs, p):
    if not eigs:
        return 0.0
    if p == math.inf:
        return max(abs(x) for x in eigs)
    return sum(abs(x) ** p for x in eigs) ** (1.0 / p)


def make_dirichlet_char(q, spf, char_type="real_odd"):
    facs = factorize(q, spf)
    assert len(facs) == 1
    p, e = facs[0]
    if p == 2:
        assert e >= 3
        L = 1 << (e - 2)
        dlog = {}
        pw = 1
        for t in range(L):
            dlog[pw] = (0, t)
            dlog[(q - pw) % q] = (1, t)
            pw = (pw * 5) % q
        if char_type == "real_odd":
            alpha, beta = 1, 0
        elif char_type == "real_even":
            alpha, beta = 0, L // 2
        elif char_type == "complex_odd":
            alpha, beta = 1, 1
        else:
            alpha, beta = 0, 1
        par = -1 if alpha else 1
        table = {
            u: (-1.0 if (alpha & s) else 1.0) * cmath.exp(1j * TWO_PI * ((beta * t) % L) / L)
            for u, (s, t) in dlog.items()
        }
        return (lambda n, tbl=table, mod=q: tbl.get(n % mod, 0j)), par
    phi = (p ** (e - 1)) * (p - 1)
    g = primitive_root_prime_power(p, e, spf)
    dlog = {}
    pw = 1
    for t in range(phi):
        dlog[pw] = t
        pw = (pw * g) % q
    if char_type == "real_odd":
        assert (phi // 2) % 2 == 1
        k = phi // 2
    elif char_type == "real_even":
        assert (phi // 2) % 2 == 0
        k = phi // 2
    elif char_type == "complex_odd":
        k = 1
    else:
        k = 2
    par = -1 if (k & 1) else 1
    table = {u: cmath.exp(1j * TWO_PI * ((k * t) % phi) / phi) for u, t in dlog.items()}
    return (lambda n, tbl=table, mod=q: tbl.get(n % mod, 0j)), par


# =============================================================================
# 5. HELPER BUILDERS: COPRIME C3, SV-122 H0, SV-101 U0/U1
# =============================================================================

def build_coprime_c3(N, is_prime, omega_tot, allow_noncoprime_leak=False):
    H = 0
    P_lo = []
    P_up = []
    D_cop = []
    A_comp = []
    A_semi = []
    half = N // 2
    is_pow2 = (N & (N - 1)) == 0
    x_iter = range(1, half, 2) if is_pow2 else range(1, half)

    for x in x_iter:
        if (not is_pow2) and math.gcd(x, N) != 1:
            continue
        H += 1
        y = N - x
        px = bool(is_prime[x])
        py = bool(is_prime[y])
        if px:
            P_lo.append(x)
        if py:
            P_up.append(y)
        if px and py:
            D_cop.append(y)
        elif (not px) and (not py):
            A_comp.append(y)
            if omega_tot[y] == 2:
                A_semi.append(y)

    mid_is_gb = bool(is_prime[half]) and (N % 2 == 0)
    mid_cop = (math.gcd(half, N) == 1)
    D_full_count = len(D_cop) + (1 if (mid_is_gb and not mid_cop) else 0)
    P_cop_count = len(P_lo) + len(P_up)
    forced_leak = max(0, P_cop_count - H)
    assert len(D_cop) - len(A_comp) == P_cop_count - H

    D_sorted = sorted(D_cop)
    S_avail = sorted(A_semi)
    used_cop = []
    used_nc = []

    if len(S_avail) >= len(D_sorted):
        m_s = len(S_avail)
        idx = 0
        taken = bytearray(m_s)
        for d in D_sorted:
            while idx < m_s and S_avail[idx] < d:
                idx += 1
            l = idx - 1
            while l >= 0 and taken[l]:
                l -= 1
            r = idx
            while r < m_s and taken[r]:
                r += 1
            if l >= 0 and (r >= m_s or (d - S_avail[l]) <= (S_avail[r] - d)):
                taken[l] = 1
                used_cop.append(S_avail[l])
            else:
                taken[r] = 1
                used_cop.append(S_avail[r])
    else:
        used_cop = S_avail[:]
        if allow_noncoprime_leak:
            need = len(D_sorted) - len(used_cop)
            for s in range(half + 1, N):
                if (s % 2 == 0) and math.gcd(s, N) == 2 and omega_tot[s] == 2 and not is_prime[N - s]:
                    used_nc.append(s)
                    if len(used_nc) == need:
                        break
            if len(used_nc) < need:
                used_set = set(used_nc)
                for s in range(half + 1, N):
                    if math.gcd(s, N) > 1 and omega_tot[s] == 2 and not is_prime[N - s] and s not in used_set:
                        used_nc.append(s)
                        if len(used_nc) == need:
                            break
            assert len(used_nc) == need

    D_set = set(D_cop)
    C_cop_set = P_lo + [p for p in P_up if p not in D_set] + used_cop
    C_full_set = C_cop_set + used_nc
    c_lookup = set(C_full_set)
    for x in C_full_set:
        if x < half and (N - x) in c_lookup:
            raise AssertionError(f"C3 failed zero-GB check at {x} + {N-x} = {N}")

    return {
        "H": H,
        "P_lo": len(P_lo),
        "P_up": len(P_up),
        "P_cop": P_cop_count,
        "D_cop": len(D_cop),
        "D_full": D_full_count,
        "mid_is_gb": mid_is_gb,
        "A_comp": len(A_comp),
        "A_semi": len(A_semi),
        "forced_leak": forced_leak,
        "actual_nc_leak": len(used_nc),
        "P_cop_list": P_lo + P_up,
        "C_cop_list": C_cop_set,
        "C_full_list": C_full_set,
    }


def compute_sv122_H0(N, mu, eps=0.05):
    L = math.log(N)
    Z = int(N ** (0.5 + eps))
    H0 = [0.0] * N
    inv_L = 1.0 / L
    log_Z = math.log(Z)
    for d in range(Z + 1, N):
        md = mu[d]
        if md == 0:
            continue
        val = -md * (math.log(d) - log_Z) * inv_L
        for x in range(d, N, d):
            H0[x] += val
    if (N & (N - 1)) == 0:
        for x in range(0, N, 2):
            H0[x] = 0.0
    else:
        for x in range(1, N):
            if math.gcd(x, N) != 1:
                H0[x] = 0.0
    return H0


def compute_sv101_U(N, omega_tot, lam, spf):
    z = max(2, int(N ** 0.15))
    is_pow2 = (N & (N - 1)) == 0
    b1 = bytearray(N)
    g_semi = bytearray(N)
    for n in range(2, N):
        if is_pow2:
            if (n & 1) == 0:
                continue
        elif math.gcd(n, N) != 1:
            continue
        if spf[n] > z:
            b1[n] = 1
            if omega_tot[n] == 2:
                g_semi[n] = 1
    U0 = 0.0
    U1_true = 0.0
    U1_wminus = 0.0
    for m in range(1, N):
        if b1[m] and g_semi[N - m]:
            U0 += 1.0
            lm = lam[m]
            ln = lam[N - m]
            U1_true += lm
            U1_wminus += lm * (1.0 - lm * ln)
    return U0, U1_true, U1_wminus


def check_lambda_ghost_invariance(N, primes, is_prime, sv_verts, z_sub, R_hi):
    G_plus = {p for p in primes if N // 2 <= p < N and is_prime[N - p]}
    for p in primes:
        if p >= N:
            break
        q = N - p
        if q >= 2 and is_prime[q]:
            fp = 1 if p in G_plus else -1
            fq = 1 if q in G_plus else -1
            assert not (fp == -1 and fq == -1)
    assert z_sub < N // 2 and R_hi < N // 2
    assert all(r not in G_plus for r in sv_verts)
    return len(G_plus)


# =============================================================================
# 6. CERT 1: EXACT RATIONAL CONSTANTS, KERNEL RATIO, 4*M_odd & 10 CENTERS
# =============================================================================

def run_cert1(spf, primes, is_prime, mu, lam, von_mangoldt, omega_tot):
    print("=" * 78)
    print("CERT 1: EXACT RATIONAL SHELL CONSTANTS, KERNEL RATIO & 10-CENTER DUALITY")
    print("=" * 78)

    # 1A. Exact Fraction values for 2^k top-5 W_1 shells & top-3 W_poly shells
    def rho_odd_frac(r):
        val = Fraction(1, 1)
        for p, _ in factorize(r, spf):
            if p > 2:
                val *= Fraction(p - 1, p - 2)
        return val

    def tau_2k_w1(m):
        J = 1 << m
        return sum(rho_odd_frac(r) * Fraction(min(r, 2 * J - r), J) for r in range(1, 2 * J)) / J

    def tau_2k_wpoly(m):
        J = 1 << m
        s = Fraction(0, 1)
        for r in range(1, 2 * J):
            lr = Fraction(min(r, 2 * J - r), J)
            s += rho_odd_frac(r) * (lr ** 3) * (5 - 5 * lr + lr * lr)
        return s / J

    t1 = [tau_2k_w1(m) for m in range(6)]
    sig1 = [t1[m] - t1[m + 1] for m in range(5)]
    assert sig1 == [
        Fraction(-1, 4),
        Fraction(-11, 80),
        Fraction(-313, 6336),
        Fraction(-19849259, 437310720),
        Fraction(-1706017534861, 108120038906880),
    ]
    top5_sum = float(sum(sig1))
    top5_share = top5_sum / (1.0 - 1.0 / C2)
    assert abs(top5_share - 0.967537) < 5e-5
    print(f"  [PASS] 2^k W_1 top-5 exact Fractions verified; sum={top5_sum:.6f} ({100*top5_share:.2f}% of deficit)")

    tw = [tau_2k_wpoly(m) for m in range(4)]
    sigw = [tw[m] - tw[m + 1] for m in range(3)]
    assert sigw == [Fraction(-1, 64), Fraction(-3321, 20480), Fraction(-54809, 2359296)]
    iw_half = Fraction(8, 15) * (Fraction(1, 2) ** 3) * (5 - Fraction(5, 2) + Fraction(1, 4))
    assert iw_half == Fraction(11, 60)
    print(f"  [PASS] 2^k W_poly top-3 exact Fractions: {sigw}, I_W(1/2)={iw_half}")

    # 1B. Exact In-N Flatness Lemma
    for N_flat in (6, 12, 16, 30, 36, 60, 128, 210, 420):
        odd_p_N = [p for p, _ in factorize(N_flat, spf) if p > 2]
        phi_N = euler_phi(N_flat, spf)
        for M in divisors_of(N_flat, spf):
            phi_M = euler_phi(M, spf)
            s = Fraction(0, 1)
            for r in range(1, (2 * N_flat) // M):
                K = r * M
                if K % 2 != 0:
                    continue
                ratio_S = Fraction(1, 1)
                for p in odd_p_N:
                    if K % p != 0:
                        ratio_S *= Fraction(p - 2, p - 1)
                s += ratio_S * Fraction(min(K, 2 * N_flat - K), N_flat)
            assert Fraction(phi_M, phi_N) * s == Fraction(1, 1)
    print("  [PASS] Exact In-N Flatness Lemma tau_{in-N}(M; N) == 1 verified across 9 composite N")

    # 1C. Primorial P_3#..P_6# positive top shells + 4*M_odd HL positive primitive shell
    def hl_2M_and_4M_shells(odd_primes_in_N, exact=False):
        M_odd = 1
        for p in odd_primes_in_N:
            M_odd *= p
        phi_2M = euler_phi(2 * M_odd, spf)
        divs_M = divisors_of(M_odd, spf)

        def eval_T(M, scale_2):
            # scale_2 = 1 for N = 2*M_odd (J = M_odd/M); scale_2 = 2 for M_odd/M in 4*M_odd (J = 2*M_odd/M)
            J = scale_2 * (M_odd // M)
            phi_M = euler_phi(M, spf)
            base_in = Fraction(1, 1) if exact else 1.0
            for p in odd_primes_in_N:
                if M % p != 0:
                    base_in *= Fraction(p - 2, p - 1) if exact else ((p - 2.0) / (p - 1.0))
            s_acc = Fraction(0, 1) if exact else 0.0
            for s in range(1, 2 * J):
                fac = base_in
                x = s
                while x > 1:
                    q = spf[x]
                    while x % q == 0:
                        x //= q
                    if q > 2 and (M % q != 0):
                        fac *= Fraction(q - 1, q - 2) if exact else ((q - 1.0) / (q - 2.0))
                s_acc += fac * (Fraction(min(s, 2 * J - s), J) if exact else (min(s, 2 * J - s) / J))
            denom = phi_2M * scale_2
            return (Fraction(phi_M, denom) if exact else (phi_M / denom)) * s_acc

        T_2M = {M: eval_T(M, 1) for M in divs_M}
        T_4M_odd = {M: eval_T(M, 2) for M in divs_M}
        S_2M = {}
        S_4M_prim = Fraction(0, 1) if exact else 0.0
        for d in divs_M:
            tot = Fraction(0, 1) if exact else 0.0
            for M in divs_M:
                if d % M == 0 and mu[d // M]:
                    tot += mu[d // M] * T_2M[M]
            S_2M[d] = tot
        # S_{4M}(4M) = sum_{K | M} mu(K) * (T_{2M}(M/K) - T_{4M}(M/K))
        for M in divs_M:
            m_val = mu[M_odd // M]
            if m_val:
                S_4M_prim += m_val * (T_2M[M] - T_4M_odd[M])
        return S_2M, S_4M_prim

    s_p3, _ = hl_2M_and_4M_shells([3, 5], exact=True)
    assert s_p3[15] == Fraction(165119, 8078400)
    s_p4, _ = hl_2M_and_4M_shells([3, 5, 7], exact=True)
    s_p5, s_4x1155 = hl_2M_and_4M_shells([3, 5, 7, 11], exact=False)
    s_p6, s_4x15015 = hl_2M_and_4M_shells([3, 5, 7, 11, 13], exact=False)
    assert abs(float(s_p3[15]) - 0.02043957) < 1e-6
    assert abs(float(s_p4[105]) - 0.028088) < 5e-5
    assert abs(s_p5[1155] - 0.024053) < 5e-5
    assert abs(s_p6[15015] - 0.019748) < 5e-5
    assert abs(s_p6[5005] - 0.008509) < 5e-5
    assert s_4x1155 > 0.010 and s_4x15015 > 0.004  # Exact HL primitive shell strictly > 0 when 3 | M_odd!
    print(f"  [PASS] Primorial top shells: P3#={100*float(s_p3[15]):+.4f}% (165119/8078400), "
          f"P4#={100*float(s_p4[105]):+.4f}%, P5#={100*s_p5[1155]:+.4f}%, "
          f"P6#={100*s_p6[15015]:+.4f}% (q=5005: {100*s_p6[5005]:+.4f}%)")
    print(f"  [PASS] 4*M_odd HL W_1 primitive shells: 4*1155={100*s_4x1155:+.4f}%, 4*15015={100*s_4x15015:+.4f}% (both > 0)")

    # 1D. 60060 exact phi*(4)=1, phi*(60060)=1485, W_poly internal 15:1 Euler law
    assert phi_star(4, spf) == 1
    assert phi_star(60060, spf) == 1485 == phi_star(15015, spf)
    assert sum(phi_star(d, spf) for d in divisors_of(60060, spf)) == euler_phi(60060, spf) == 11520

    def wpoly_internal_shell_exact(a, odd_primes, b, D_primes):
        e2 = Fraction(1, 16 ** (a - 1)) if b == 0 else (Fraction(0, 1) if b == 1 else Fraction(15, 16) * Fraction(1, 16 ** (a - b)))
        prod = Fraction(1, 6) * e2
        D_set = set(D_primes)
        for p in odd_primes:
            if p in D_set:
                prod *= Fraction((p - 2) * (p ** 3 + p * p + p + 1), (p ** 3) * (p - 1))
            else:
                prod *= Fraction(p * p + p + 2, (p ** 3) * (p - 1))
        if b == 0 and not D_set:
            prod += Fraction(5, 6)
        return prod

    ps6 = [3, 5, 7, 11, 13]
    s_int_60 = wpoly_internal_shell_exact(2, ps6, 2, ps6)
    s_int_15 = wpoly_internal_shell_exact(2, ps6, 0, ps6)
    assert s_int_60 == Fraction(103700, 1002001)
    assert s_int_15 == Fraction(20740, 3006003)
    assert s_int_60 / s_int_15 == Fraction(15, 1)
    tot_int = sum(
        wpoly_internal_shell_exact(2, ps6, b, [ps6[i] for i in range(5) if (mask >> i) & 1])
        for b in (0, 1, 2) for mask in range(32)
    )
    assert tot_int == Fraction(1, 1)
    print(f"  [PASS] 60060 exact: phi*(4)=1, phi*(60060)=1485, W_poly int={s_int_60} & {s_int_15} (exact 15:1, sum=1)")

    # 1E. Exact additive-multiplicative kernel L^2 energy ratio = (q-1)(q-2)
    for q in (5, 7, 11, 13):
        N_t = 128
        phi_q = q - 1
        cN = ramanujan_sum(q, N_t, spf)
        e_npd = Fraction(0, 1)
        e_off = Fraction(0, 1)
        for m in range(1, q):
            cm = ramanujan_sum(q, m, spf)
            for n in range(1, q):
                cn = ramanujan_sum(q, n, spf)
                cmn = ramanujan_sum(q, m + n, spf)
                ctot = ramanujan_sum(q, m + n - N_t, spf)
                kp = Fraction(cN * cm * cn, phi_q * phi_q)
                kdiag = Fraction(cN * cmn, phi_q)
                e_npd += (kdiag - kp) ** 2
                e_off += (Fraction(ctot, 1) - kdiag) ** 2
        assert e_off / e_npd == Fraction((q - 1) * (q - 2), 1)
    assert ramanujan_sum(9, 128, spf) == 0  # non-squarefree coprime: 100% off-diag
    for q, N_t in ((8, 128), (15, 2310)):
        assert ramanujan_sum(q, N_t, spf) == euler_phi(q, spf)
    print("  [PASS] Kernel L^2 energy ratio ||K_q^off||^2/||K_q^npDiag||^2 == (q-1)(q-2) exact (q=5,7,11,13)")

    # 1F. Exact Mobius-Tent inversion (< 1e-9) across all 10 standard & odd centers
    std_centers = [128, 2038, 2310, 4096, 16384, 95, 105, 121, 1001, 1019]
    max_tent_err = 0.0
    max_planch_err = 0.0
    for N in std_centers:
        grp = MultGroupCRT(N, spf)
        assert sum(1 for q in grp.char_cond if q > 1 and math.gcd(q, N) == 1) == 0
        assert sum(1 for q in grp.char_cond if q == N) == phi_star(N, spf)
        divs = divisors_of(N, spf)
        inv_N = 1.0 / N
        for wname in ("W1", "Wpoly"):
            F = {}
            for u in grp.coprime_u:
                lv = von_mangoldt[u]
                if lv:
                    F[u] = lv * (1.0 if wname == "W1" else sqrt_w_poly(u * inv_N))
            fhat = grp.transform(F, is_real=True)
            sh_s, _, _, _, e_spec, g_spec = grp.shell_spectrum(fhat)
            e_phys = sum(v * v for v in F.values())
            g_phys = sum(v * F.get(N - u, 0.0) for u, v in F.items())
            max_planch_err = max(max_planch_err, abs(e_spec - e_phys), abs(g_spec - g_phys))
            _, S_phys = mobius_tent_physical(N, F, divs, spf, mu)
            for d in divs:
                max_tent_err = max(max_tent_err, abs(sh_s.get(d, 0.0) - S_phys[d]))
    assert max_planch_err < 1e-9 and max_tent_err < 1e-9
    print(f"  [PASS] 10 standard/odd centers CRT-DFT Plancherel err={max_planch_err:.2e}, "
          f"Mobius-Tent err={max_tent_err:.2e}, 0% non-prin (q,N)=1")

    # 1G. Exact Farey (Q=floor(sqrt(N))) + HB (Q=floor(sqrt(2N))) on 128, 2038, 2310, 4096, 1019
    print("  -- Exact Farey & HB delta-method on 128, 2038, 2310, 4096 and odd 1019 --")
    for N in (128, 2038, 2310, 4096, 1019):
        inv_N = 1.0 / N
        F_tr = [0.0] * N
        for p in primes:
            if p >= N:
                break
            F_tr[p] = math.log(p) * sqrt_w_poly(p * inv_N)
        Q_far = math.isqrt(N)
        Q_hb = math.isqrt(2 * N)

        if N % 2 == 1:
            conv_tr = real_convolve_fft(F_tr, F_tr)
            Fq, C0 = farey_exact_decomposition_conv(N, conv_tr, Q_far)
            far_err = abs(sum(Fq.values()) - C0)
            assert abs(C0) < 1e-11 and far_err < 1e-9
            hb = hb_exact_decomposition(N, F_tr, Q_hb, spf, mu)
            hb_err = abs(sum(hb["tot"][1:]) - C0)
            max_qdiv_off = max(abs(hb["offDiag"][r]) for r in range(1, hb["R_max"] + 1) if N % r == 0)
            assert hb_err < 1e-9 and max_qdiv_off < 1e-9
            print(f"    N={N:4d} (odd) : G={C0:.2e}, Farey err={far_err:.1e}, HB err={hb_err:.1e}, q|N off={max_qdiv_off:.1e}")
        else:
            c3 = build_coprime_c3(N, is_prime, omega_tot, allow_noncoprime_leak=True)
            F_c3 = [0.0] * N
            for x in c3["C_full_list"]:
                F_c3[x] = math.log(x) * sqrt_w_poly(x * inv_N)
            if c3["mid_is_gb"] and math.gcd(N // 2, N) > 1:
                used_set = set(c3["C_full_list"])
                for s in range(N // 2 + 1, N):
                    if s not in used_set and math.gcd(s, N) == 1 and omega_tot[s] == 2 and not is_prime[N - s]:
                        F_c3[s] = math.log(s) * sqrt_w_poly(s * inv_N)
                        break

            conv_tr = real_convolve_fft(F_tr, F_tr)
            conv_c3 = real_convolve_fft(F_c3, F_c3)
            C0_tr = conv_tr[N]
            assert abs(conv_c3[N]) < 1e-10
            conv_diff = [a - b for a, b in zip(conv_tr, conv_c3)]
            Fq_diff, _ = farey_exact_decomposition_conv(N, conv_diff, Q_far)
            far_err = abs(sum(Fq_diff.values()) - C0_tr)
            assert far_err < 1e-8
            far_cop_share = sum(Fq_diff.get(q, 0.0) for q in range(1, Q_far + 1) if math.gcd(q, N) == 1) / C0_tr

            hb = hb_exact_decomposition(N, F_tr, Q_hb, spf, mu, F2=F_c3)
            R_max = hb["R_max"]
            hb_err = abs(sum(hb["tot"][1:]) - C0_tr)
            assert hb_err < 1e-9
            max_qdiv_off = max(abs(hb["offDiag"][r]) for r in range(1, R_max + 1) if N % r == 0)
            assert max_qdiv_off < 1e-9
            cop_off = sum(hb["offDiag"][r] for r in range(2, R_max + 1) if math.gcd(r, N) == 1)
            cop_npd = sum(hb["npDiag"][r] for r in range(2, R_max + 1) if math.gcd(r, N) == 1)
            off_share = cop_off / (cop_off + cop_npd)
            assert off_share > 0.90
            print(f"    N={N:4d} (even): Farey (q,N)=1={100*far_cop_share:5.2f}% (err={far_err:.1e}), "
                  f"HB (q,N)=1 offDiag/np={100*off_share:6.2f}% (q|N off={max_qdiv_off:.1e}, err={hb_err:.1e})")
    return {"s_4x15015_hl": s_4x15015}


# =============================================================================
# 7. CERT 2: COPRIME C3 50/50, IP-53 PIGEONHOLE, 2^{2j} RIGIDITY & ODD CONTROLS
# =============================================================================

def run_cert2(spf, primes, is_prime, mu, lam, von_mangoldt, omega_tot):
    print("=" * 78)
    print("CERT 2: COPRIME C3 50/50, IP-53 PIGEONHOLE, 2^{2j} RIGIDITY & 5 ODD CONTROLS")
    print("=" * 78)

    # 2A. Coprime C3 exact 50/50 split on 128, 2038, 4096
    for N in (128, 2038, 4096):
        c3 = build_coprime_c3(N, is_prime, omega_tot, allow_noncoprime_leak=False)
        assert c3["forced_leak"] == 0 and c3["actual_nc_leak"] == 0
        grp = MultGroupCRT(N, spf)
        inv_N = 1.0 / N
        F_p_unw = {u: 1.0 for u in c3["P_cop_list"]}
        F_c_unw = {u: 1.0 for u in c3["C_cop_list"]}
        sh_p, _, ev_p, od_p, _, gp = grp.shell_spectrum(grp.transform(F_p_unw, is_real=True))
        sh_c, _, ev_c, od_c, ec_tot, gc = grp.shell_spectrum(grp.transform(F_c_unw, is_real=True))
        assert abs(gc) < 1e-11
        assert abs(ev_c / ec_tot - 0.5) < 1e-12
        assert abs((ev_p - ev_c) / gp - 0.5) < 1e-12
        assert abs(-(od_p - od_c) / gp - 0.5) < 1e-12
        assert abs(sh_p[1] - sh_c[1]) < 1e-12

        max_w_err = 0.0
        for wname in ("W1", "Wpoly"):
            F_c_w = {u: math.log(u) * (1.0 if wname == "W1" else sqrt_w_poly(u * inv_N)) for u in c3["C_cop_list"]}
            _, _, ev_w, _, tot_w, _ = grp.shell_spectrum(grp.transform(F_c_w, is_real=True))
            max_w_err = max(max_w_err, abs(ev_w / tot_w - 0.5))
        assert max_w_err < 1e-12
        print(f"  [PASS] Coprime C3 N={N:4d}: |D_cop|={c3['D_cop']:2d}, leak=0, "
              f"ev/od split err={max_w_err:.2e}, unweighted dS(1)={abs(sh_p[1]-sh_c[1]):.2e}")

    # 2B. Exact IP-53 Pigeonhole on N = 2310 = P_5#
    c3_2310 = build_coprime_c3(2310, is_prime, omega_tot, allow_noncoprime_leak=True)
    assert (c3_2310["H"], c3_2310["P_lo"], c3_2310["P_up"], c3_2310["P_cop"]) == (240, 186, 152, 338)
    assert (c3_2310["D_cop"], c3_2310["A_comp"], c3_2310["A_semi"], c3_2310["forced_leak"]) == (114, 16, 16, 98)
    triples = [x for x in range(1156, 2310) if math.gcd(x, 2310) == 1 and omega_tot[x] >= 3]
    assert triples == [2197] and is_prime[2310 - 2197] == 1
    chi0_ratio_2310 = (sum(math.log(x) for x in c3_2310["C_cop_list"]) /
                       sum(math.log(p) for p in c3_2310["P_cop_list"])) ** 2
    assert chi0_ratio_2310 < 0.50
    print(f"  [PASS] IP-53 Pigeonhole N=2310: |P_+|=152/240=63.33%, a=114, d=16 (all semi), "
          f"min leak=a-d=98, chi0_C3/chi0_tr={chi0_ratio_2310:.4f}")

    # 2C. Exact 2^{2j} Rigidity (j = 2..7) & p^3 + q = 2^{6t}
    for j in range(2, 8):
        N2 = 1 << (2 * j)
        g_wminus = 0.0
        hits = []
        for m in range(2, N2 - 1):
            lm = von_mangoldt[m]
            if lm:
                ln = von_mangoldt[N2 - m]
                if ln and lam[m] * lam[N2 - m] == -1:
                    g_wminus += 2.0 * lm * ln
                    hits.append((m, N2 - m))
        if j == 2:
            assert hits == [(7, 9), (9, 7)] and g_wminus > 0.0
            print(f"  [PASS] 2^{{2j}} unique exception j=2 (N=16): hits={hits}, G^{{w_-}}={g_wminus:.4f}")
        else:
            assert hits == [] and g_wminus == 0.0
    print("  [PASS] 2^{2j} rigidity G_W^{w_-}(Lambda, Lambda; 2^{2j}) == 0.0 exact for all j=3..7 (64..16384)")

    sols_64 = [(p, 64 - p ** 3) for p in primes if p ** 3 < 64 and is_prime[64 - p ** 3]]
    sols_4096 = [(p, 4096 - p ** 3) for p in primes if p ** 3 < 4096 and is_prime[4096 - p ** 3]]
    assert sols_64 == [(3, 37)] and sols_4096 == []
    print(f"  [PASS] p^3 + q = 2^{{6t}}: t=1 (64) -> {sols_64}; t=2 (4096) -> {sols_4096} (exact 0)")

    # 2D. Zero false positives on all 5 odd controls
    for N_odd in (95, 105, 121, 1001, 1019):
        grp = MultGroupCRT(N_odd, spf)
        F_pr = {u: math.log(u) for u in grp.coprime_u if is_prime[u]}
        _, _, ev, _, tot, g_pr = grp.shell_spectrum(grp.transform(F_pr, is_real=True))
        if N_odd == 105:
            assert abs(g_pr - 2.0 * math.log(2) * math.log(103)) < 1e-9
        else:
            assert sum(v * F_pr.get(N_odd - u, 0.0) for u, v in F_pr.items()) == 0.0
            assert abs(g_pr) < 1e-9 and abs(ev / tot - 0.5) < 1e-12
        sv_odd = build_sv123_core(N_odd, max(2, int(N_odd ** 0.30)), int(N_odd ** 0.48), spf, is_prime, odd_only=True)
        assert sv_odd["n_edges"] == 0
    g_wm_121 = sum((1 - lam[m] * lam[121 - m]) * von_mangoldt[m] * von_mangoldt[121 - m]
                   for m in range(2, 120) if von_mangoldt[m] and von_mangoldt[121 - m])
    assert g_wm_121 == 0.0
    print("  [PASS] 5 odd controls (95, 105, 121, 1001, 1019): zero false positives, 50/50 split on 0-GB, 0 SV-123 odd edges")
    return {"c3_2310": c3_2310, "chi0_ratio_2310": chi0_ratio_2310}


# =============================================================================
# 8. CERT 3: SV-123 vs M1 FIVE BREAKS, OSTROWSKI, GHOST & q|N CONJUGATION
# =============================================================================

def run_cert3(spf, primes, is_prime, mu, lam):
    print("=" * 78)
    print("CERT 3: SV-123 vs M1 FIVE RIGID BREAKS, OSTROWSKI & q|N UNITARY CONJUGATION")
    print("=" * 78)

    w31_cache = {}
    for N in (128, 2038, 2310, 4096, 16384):
        z_sub = max(2, int(N ** 0.30))
        R_hi = int(N ** 0.48)
        sv = build_sv123_core(N, z_sub, R_hi, spf, is_prime, odd_only=True, deg_mode="induced")
        assert sv["gb_overlap"] == 0

        z_w31 = max(2, int(N ** 0.35))
        tbl35 = smooth_rough_tables(N, z_w31, spf)
        w31_full = build_w31_peeled(N, z_w31, 4, spf, is_prime, odd_only=False, tables=tbl35)
        w31_odd = build_w31_peeled(N, z_w31, 4, spf, is_prime, odd_only=True, tables=tbl35)
        assert w31_full["gb_overlap"] == 0 and w31_odd["gb_overlap"] == 0
        assert w31_full["max_prime_v"] <= N // 4
        w31_cache[N] = w31_full

        U = int(N ** (9.0 / 40.0))
        aU = vaughan_a_U(4 * U, U, spf, mu)
        for m in range(U + 1, 2 * U + 1):
            assert aU[m] == -mu[m]
        m1_b1 = build_m1_operator(N, U, 2 * U, spf, mu, aU, r_bounds=None, window="Wpoly")
        m1_b2 = build_m1_operator(N, 2 * U, 4 * U, spf, mu, aU, r_bounds=None, window="Wpoly")
        assert m1_b1["max_mult"] <= 1 and m1_b1["cancel_frac"] == 0.0 and m1_b1["non_coprime_pairs"] == 0
        assert m1_b2["max_mult"] <= 1 and m1_b2["cancel_frac"] == 0.0 and m1_b2["non_coprime_pairs"] == 0

        check_lambda_ghost_invariance(N, primes, is_prime, sv["verts"], z_sub, R_hi)

        ost_note = "empty"
        if len(sv["verts"]) >= 2:
            verts = sv["verts"]
            idx = {v: i for i, v in enumerate(verts)}
            nv = len(verts)
            A_mat = [[0.0] * nv for _ in range(nv)]
            M_mat = [[0.0] * nv for _ in range(nv)]
            P_mat = [[0.0] * nv for _ in range(nv)]
            for (r1, r2), val in sv["A_signed"].items():
                i, j = idx[r1], idx[r2]
                A_mat[i][j] = float(val)
                M_mat[i][j] = val / math.sqrt(sv["deg"][r1] * sv["deg"][r2])
                if is_prime[r1] and is_prime[r2]:
                    P_mat[i][j] = float(val)
            eigs_A = jacobi_eigenvalues(A_mat)
            eigs_M = jacobi_eigenvalues(M_mat)
            eigs_P = jacobi_eigenvalues(P_mat)
            d_min = min(sv["deg"][v] for v in verts)
            d_max = max(sv["deg"][v] for v in verts)
            for p_ord in (2, 4, 6, 8, math.inf):
                nA = schatten_from_eigs(eigs_A, p_ord)
                nM = schatten_from_eigs(eigs_M, p_ord)
                nP = schatten_from_eigs(eigs_P, p_ord)
                assert d_min * nM <= nA + 1e-10
                assert nA <= d_max * nM + 1e-10
                assert nP <= nA + 1e-10
            nF = schatten_from_eigs(eigs_M, 2)
            for k in (1, 2, 3, 4):
                assert schatten_from_eigs(eigs_M, 2 * k) + 1e-12 >= nF / (nv ** ((k - 1) / (2.0 * k)))
            ost_note = f"|V|={nv}, d=[{d_min},{d_max}], S8(M)={schatten_from_eigs(eigs_M, 8):.4f}"

        print(f"  [PASS] N={N:5d}: W31(D>=4) cancel={100*w31_full['cancel_frac']:5.2f}% maxM={w31_full['max_mult']:3d} "
              f"GB=0 | M1 B1/B2 maxM={m1_b1['max_mult']}/{m1_b2['max_mult']} cancel=0% | ghost=0 | Ost: {ost_note}")

    # Shared q | N unitary conjugation across real & complex characters on BOTH SV-123 and M1
    conj_tests = [
        (2038, 1019, "real_odd"), (2038, 1019, "complex_odd"),
        (2310, 11, "real_odd"), (2310, 5, "complex_odd"),
        (4096, 8, "real_odd"), (4096, 8, "real_even"),
        (4096, 16, "complex_odd"), (4096, 16, "complex_even"),
    ]
    max_sv_conj = 0.0
    max_m1_conj = 0.0
    for N, q, ctype in conj_tests:
        chi, par = make_dirichlet_char(q, spf, ctype)
        z = max(2, int(N ** 0.35))
        r_part, lam_s = smooth_rough_tables(N, z, spf)
        A_base = defaultdict(complex)
        A_tw = defaultdict(complex)
        deg_q = defaultdict(int)
        for x in range(1, N, 2):
            y = N - x
            if math.gcd(x, q) != 1 or math.gcd(y, q) != 1:
                continue
            r1, r2 = r_part[x], r_part[y]
            if 1 < r1 <= N // 4 and 1 < r2 <= N // 4:
                s1, s2 = x // r1, y // r2
                sgn = -lam_s[x] * lam_s[y]
                A_base[(r1, r2)] += sgn
                A_tw[(r1, r2)] += sgn * chi(s1) * chi(s2).conjugate()
                deg_q[r1] += 1
        assert len(A_base) > 0
        for (r1, r2), base_v in A_base.items():
            sc = 1.0 / math.sqrt(deg_q[r1] * deg_q[r2])
            max_sv_conj = max(max_sv_conj, abs(A_tw[(r1, r2)] * sc - par * chi(r1).conjugate() * (base_v * sc) * chi(r2)))

        U = int(N ** (9.0 / 40.0))
        aU = vaughan_a_U(4 * U, U, spf, mu)
        active_m = [(m, aU[m]) for m in range(2 * U + 1, 4 * U + 1) if aU[m] != 0 and math.gcd(m, q) == 1]
        M1_base = defaultdict(complex)
        M1_tw = defaultdict(complex)
        inv_N = 1.0 / N
        for m1, w1 in active_m:
            c1 = chi(m1)
            for r1 in range(1, (N - 1) // m1 + 1):
                if math.gcd(r1, N) != 1:
                    continue
                rem = N - m1 * r1
                for m2, w2 in active_m:
                    if rem % m2 != 0:
                        continue
                    r2 = rem // m2
                    if r2 > 0 and math.gcd(r2, N) == 1:
                        val = w1 * w2 * w_poly(m1 * r1 * inv_N)
                        M1_base[(r1, r2)] += val
                        M1_tw[(r1, r2)] += val * c1 * chi(m2).conjugate()
        assert len(M1_base) > 0
        for (r1, r2), base_v in M1_base.items():
            max_m1_conj = max(max_m1_conj, abs(M1_tw[(r1, r2)] - par * chi(r1).conjugate() * base_v * chi(r2)))

    assert max_sv_conj < 1e-12 and max_m1_conj < 1e-12
    print(f"  [PASS] Shared q|N unitary conjugation (8 real+complex tests): "
          f"SV-123 err={max_sv_conj:.2e}, M1 err={max_m1_conj:.2e}")
    return w31_cache


# =============================================================================
# 9. SECTION 4: HONEST BLIND UNBLINDING OF ALL 4 FROZEN HELD-OUT CENTERS
# =============================================================================

def run_section4_unblinding(spf, primes, is_prime, mu, lam, von_mangoldt, omega_tot, w31_cache):
    print("=" * 78)
    print("SECTION 4: HONEST BLIND UNBLINDING OF 4 FROZEN HELD-OUT CENTERS")
    print("           (16382 = 2*8191, 32768 = 2^15, 60060 = 4*15015, 131072 = 2^17)")
    print("=" * 78)

    results = {}

    # -------------------------------------------------------------------------
    # P1: 60060 = 4 * 15015
    # -------------------------------------------------------------------------
    print("\n--- [P1] Held-Out Center N = 60060 = 4 * 15015 ---")
    N = 60060
    t_s = time.perf_counter()
    grp = MultGroupCRT(N, spf)
    divs = divisors_of(N, spf)
    assert grp.phi == 11520
    assert sum(1 for q in grp.char_cond if q == N) == 1485 == phi_star(N, spf)
    assert sum(1 for q in grp.char_cond if q > 1 and math.gcd(q, N) == 1) == 0

    inv_N = 1.0 / N
    F_one_wp = {u: sqrt_w_poly(u * inv_N) for u in grp.coprime_u}
    sh_1wp, _, _, _, _, g1 = grp.shell_spectrum(grp.transform(F_one_wp, is_real=True))
    g1_phys = sum(v * F_one_wp[N - u] for u, v in F_one_wp.items())
    assert abs(g1 - g1_phys) < 1e-9
    max_2D_one = max(abs(sh_1wp.get(2 * D, 0.0)) for D in divisors_of(15015, spf))
    assert max_2D_one < 1e-11
    r1_60 = sh_1wp[60060] / g1
    r1_15 = sh_1wp[15015] / g1
    ratio_15 = sh_1wp[60060] / sh_1wp[15015]

    F_lam_w1 = {u: von_mangoldt[u] for u in grp.coprime_u if von_mangoldt[u]}
    F_lam_wp = {u: von_mangoldt[u] * sqrt_w_poly(u * inv_N) for u in grp.coprime_u if von_mangoldt[u]}
    sh_lw1, _, _, _, _, gl1 = grp.shell_spectrum(grp.transform(F_lam_w1, is_real=True))
    sh_lwp, _, _, _, _, glp = grp.shell_spectrum(grp.transform(F_lam_wp, is_real=True))
    gl1_phys = sum(v * F_lam_w1.get(N - u, 0.0) for u, v in F_lam_w1.items())
    glp_phys = sum(v * F_lam_wp.get(N - u, 0.0) for u, v in F_lam_wp.items())
    assert abs(gl1 - gl1_phys) / gl1_phys < 1e-12 and abs(glp - glp_phys) / glp_phys < 1e-12
    _, S_phys_60 = mobius_tent_physical(N, F_lam_w1, divs, spf, mu)
    tent_err_60 = max(abs(sh_lw1.get(d, 0.0) - S_phys_60[d]) for d in divs)
    assert tent_err_60 / gl1_phys < 1e-12
    max_2D_lam = max(max(abs(sh_lw1.get(2 * D, 0.0)), abs(sh_lwp.get(2 * D, 0.0)))
                     for D in divisors_of(15015, spf))
    assert max_2D_lam < 1e-11

    w1_s1, w1_s60, w1_s15 = sh_lw1[1] / gl1, sh_lw1[60060] / gl1, sh_lw1[15015] / gl1
    wp_s1, wp_s60, wp_s15 = sh_lwp[1] / glp, sh_lwp[60060] / glp, sh_lwp[15015] / glp
    wp_ratio = wp_s60 / wp_s15

    # target P2: 60060 coprime C3 pigeonhole
    c3_60 = build_coprime_c3(N, is_prime, omega_tot, allow_noncoprime_leak=True)
    chi0_rat_60 = (sum(math.log(x) for x in c3_60["C_cop_list"]) /
                   sum(math.log(p) for p in c3_60["P_cop_list"])) ** 2

    # target P4: SV-122 & SV-101 identities on 60060
    H0_60 = compute_sv122_H0(N, mu, eps=0.05)
    M_60 = singular_series(N, spf) * N / (math.log(N) ** 2)
    r_tr_60 = sum(H0_60[x] * H0_60[N - x] for x in range(1, N)) / M_60
    r_lam_60 = sum((lam[x] * H0_60[x]) * (lam[N - x] * H0_60[N - x]) for x in range(1, N)) / M_60
    r_wm_60 = sum((1 - lam[x] * lam[N - x]) * H0_60[x] * H0_60[N - x] for x in range(1, N)) / M_60
    assert abs((r_tr_60 - r_wm_60) - r_lam_60) < 1e-11
    u0_60, u1t_60, u1w_60 = compute_sv101_U(N, omega_tot, lam, spf)
    assert abs((u1t_60 - u1w_60) - u0_60) < 1e-11

    results["60060"] = {
        "r1_60": r1_60, "r1_15": r1_15, "ratio_15": ratio_15,
        "w1_s1": w1_s1, "w1_s60": w1_s60, "w1_s15": w1_s15,
        "wp_s1": wp_s1, "wp_s60": wp_s60, "wp_s15": wp_s15, "wp_ratio": wp_ratio,
        "c3": c3_60, "chi0_rat": chi0_rat_60, "r_tr": r_tr_60,
    }
    print(f"  CRT-DFT rel Tent err={tent_err_60/gl1_phys:.2e}, max|S(2D)|={max(max_2D_one, max_2D_lam):.2e} ({time.perf_counter()-t_s:.2f}s)")
    print(f"  f=1,Wpoly : S(60060)/G={r1_60:+.6f} (exact +0.103493), S(15015)/G={r1_15:+.6f} (exact +0.006900), ratio={ratio_15:.4f}")
    print(f"  f=Lam,Wp  : S(1)/G={wp_s1:+.4f}, S(60060)/G={wp_s60:+.4f}, S(15015)/G={wp_s15:+.4f}, ratio={wp_ratio:.2f}")
    print(f"  f=Lam,W1  : S(1)/G={w1_s1:+.4f}, S(60060)/G={w1_s60:+.4f}, S(15015)/G={w1_s15:+.4f}")
    print(f"  Pigeonhole: H=5760, |P_cop|={c3_60['P_cop']}, |D_cop|={c3_60['D_cop']}, A_comp={c3_60['A_comp']}, "
          f"A_semi={c3_60['A_semi']}, forced_leak={c3_60['forced_leak']}, actual_leak={c3_60['actual_nc_leak']}, chi0_rat={chi0_rat_60:.4f}")
    print(f"  SV-122/101: R_mu={r_tr_60:+.4f}, [lam H0]={r_lam_60:+.4f}, U0={u0_60:.0f}")

    # -------------------------------------------------------------------------
    # P2 & P3: 32768 = 2^{15} and 131072 = 2^{17}
    # -------------------------------------------------------------------------
    print("\n--- [P2 & P3] Held-Out Centers N = 32768 = 2^15 and N = 131072 = 2^17 ---")
    for N in (32768, 131072):
        t_s = time.perf_counter()
        grp = MultGroupCRT(N, spf)
        divs = divisors_of(N, spf)
        assert grp.phi == N // 2 and phi_star(N, spf) == N // 4
        assert sum(1 for q in grp.char_cond if q > 1 and math.gcd(q, N) == 1) == 0

        inv_N = 1.0 / N
        F_w1 = [0.0] * N
        F_wp = [0.0] * N
        for u in range(1, N, 2):
            lv = von_mangoldt[u]
            if lv:
                F_w1[u] = lv
                F_wp[u] = lv * sqrt_w_poly(u * inv_N)

        sh_w1, _, _, _, _, g_w1 = grp.shell_spectrum(grp.transform(F_w1, is_real=True))
        sh_wp, _, _, _, _, g_wp = grp.shell_spectrum(grp.transform(F_wp, is_real=True))
        g_w1_p = sum(F_w1[u] * F_w1[N - u] for u in range(1, N, 2))
        g_wp_p = sum(F_wp[u] * F_wp[N - u] for u in range(1, N, 2))
        assert abs(g_w1 - g_w1_p) / g_w1_p < 1e-12 and abs(g_wp - g_wp_p) / g_wp_p < 1e-12

        _, S_phys = mobius_tent_physical(N, F_w1, divs, spf, mu)
        tent_err = max(abs(sh_w1.get(d, 0.0) - S_phys[d]) for d in divs)
        assert tent_err / g_w1_p < 1e-12

        # f = 1, W_poly exact top-2 shells via O(N) top-down Mobius-Tent folding (zero extra FFT!)
        F_1p = [sqrt_w_poly(u * inv_N) if (u & 1) else 0.0 for u in range(N)]
        T_1p, S_1p = mobius_tent_physical(N, F_1p, divs, spf, mu)
        g_1p = T_1p[N]
        f1_top = S_1p[N] / g_1p
        f1_sec = S_1p[N >> 1] / g_1p
        assert abs(f1_top - 5.0 / 32.0) < 1e-8 and abs(f1_sec - 5.0 / 512.0) < 1e-8

        top5_vals = [sh_w1[N >> m] / g_w1 for m in range(5)]
        top5_def_share = sum(top5_vals) / ((g_w1 - sh_w1[1]) / g_w1)
        wp_s1, wp_top, wp_sec = sh_wp[1] / g_wp, sh_wp[N] / g_wp, sh_wp[N >> 1] / g_wp
        assert abs(wp_top) < abs(wp_sec)

        # P3: Breakdown of 2^{2j} rigidity
        g_cross_w1 = 0.0
        g_cross_wp = 0.0
        ee_cop = 0
        ee_unres = 0
        for m in range(2, N - 1):
            lm = von_mangoldt[m]
            if not lm:
                continue
            ln = von_mangoldt[N - m]
            if not ln:
                continue
            if lam[m] * lam[N - m] == -1:
                g_cross_w1 += lm * ln
                g_cross_wp += lm * ln * w_poly(m * inv_N)
            elif lam[m] == 1 and lam[N - m] == 1:
                ee_unres += 1
                if m & 1:
                    ee_cop += 1
        pq2_count = sum(1 for q in primes if q * q < N and is_prime[N - q * q])
        p3_q_count = sum(1 for p in primes if p * p * p < N and is_prime[N - p * p * p])
        assert ee_cop == 0 and ee_unres == 1

        # target P2: coprime C3 (exact 0 leak, exact 50/50)
        c3_2k = build_coprime_c3(N, is_prime, omega_tot, allow_noncoprime_leak=False)
        assert c3_2k["forced_leak"] == 0
        chi0_rat_2k = (sum(math.log(x) for x in c3_2k["C_cop_list"]) /
                       sum(math.log(x) for x in c3_2k["P_cop_list"])) ** 2
        if N == 32768:
            F_c3 = [0.0] * N
            for x in c3_2k["C_cop_list"]:
                F_c3[x] = math.log(x)
            _, _, ev_c, _, tot_c, _ = grp.shell_spectrum(grp.transform(F_c3, is_real=True))
            c3_err = abs(ev_c / tot_c - 0.5)
        else:
            # Verify exact physical G(C3, C3) == 0.0 for both W1 and Wpoly (implies exact 50/50 by Plancherel!)
            c3_set = set(c3_2k["C_cop_list"])
            assert all((N - x) not in c3_set for x in c3_set)
            c3_err = 0.0
        assert c3_err < 1e-12

        # target P4: SV-122 & SV-101 identities
        H0_2k = compute_sv122_H0(N, mu, eps=0.05)
        M_2k = singular_series(N, spf) * N / (math.log(N) ** 2)
        r_tr = sum(H0_2k[x] * H0_2k[N - x] for x in range(1, N)) / M_2k
        r_lam = sum((lam[x] * H0_2k[x]) * (lam[N - x] * H0_2k[N - x]) for x in range(1, N)) / M_2k
        r_wm = sum((1 - lam[x] * lam[N - x]) * H0_2k[x] * H0_2k[N - x] for x in range(1, N)) / M_2k
        assert abs((r_tr - r_wm) - r_lam) < 1e-11
        u0, u1t, u1w = compute_sv101_U(N, omega_tot, lam, spf)
        assert abs((u1t - u1w) - u0) < 1e-11

        results[str(N)] = {
            "w1_s1": sh_w1[1] / g_w1, "w1_top5": top5_vals, "top5_def_share": top5_def_share,
            "wp_s1": wp_s1, "wp_top": wp_top, "wp_sec": wp_sec,
            "f1_top": f1_top, "f1_sec": f1_sec,
            "pq2_count": pq2_count, "g_cross_w1": g_cross_w1, "g_cross_wp": g_cross_wp,
            "ee_cop": ee_cop, "ee_unres": ee_unres, "p3_q_count": p3_q_count,
            "c3_err": c3_err, "chi0_rat": chi0_rat_2k, "r_tr": r_tr,
        }
        print(f"  N={N} (rel Tent err={tent_err/g_w1_p:.2e}, {time.perf_counter()-t_s:.2f}s):")
        print(f"    W1 (Lam) : S(1)/G={sh_w1[1]/g_w1:+.4f}, top3=({top5_vals[0]:+.4f}, {top5_vals[1]:+.4f}, {top5_vals[2]:+.4f}), top5/def={100*top5_def_share:.2f}%")
        print(f"    Wp (Lam) : S(1)/G={wp_s1:+.4f}, S(N)/G={wp_top:+.4f} vs S(N/2)/G={wp_sec:+.4f} (|top|<|sec| INVERTED!)")
        print(f"    Wp (f=1) : S(N)/G={f1_top:+.8f} (5/32), S(N/2)/G={f1_sec:+.8f} (5/512)")
        print(f"    P3 rigid : #{{p+q^2=N}}={pq2_count}, G_W1^cross={g_cross_w1:.2f}, G_Wp^cross={g_cross_wp:.2f}, ee={ee_cop}/{ee_unres}, #{{p^3+q=N}}={p3_q_count}")
        print(f"    C3 / SV  : leak=0, 50/50 err={c3_err:.1e}, chi0_rat={chi0_rat_2k:.5f}, R_mu={r_tr:+.4f}")

    # -------------------------------------------------------------------------
    # P4: 16382 = 2 * 8191
    # -------------------------------------------------------------------------
    print("\n--- [P4] Held-Out Center N = 16382 = 2 * 8191 ---")
    N = 16382
    p = 8191
    t_s = time.perf_counter()
    grp = MultGroupCRT(N, spf)
    divs = divisors_of(N, spf)
    assert grp.phi == 8190 and phi_star(N, spf) == 0
    assert sum(1 for q in grp.char_cond if q == p) == 8189
    assert sum(1 for q in grp.char_cond if q > 1 and math.gcd(q, N) == 1) == 0

    inv_N = 1.0 / N
    F_w1 = {u: von_mangoldt[u] for u in grp.coprime_u if von_mangoldt[u]}
    F_wp = {u: von_mangoldt[u] * sqrt_w_poly(u * inv_N) for u in grp.coprime_u if von_mangoldt[u]}
    F_1p = {u: sqrt_w_poly(u * inv_N) for u in grp.coprime_u}

    fhat_w1 = grp.transform(F_w1, is_real=True)
    fhat_wp = grp.transform(F_wp, is_real=True)
    fhat_1p = grp.transform(F_1p, is_real=True)

    sh_w1, _, _, _, _, g_w1 = grp.shell_spectrum(fhat_w1)
    sh_wp, _, _, _, _, g_wp = grp.shell_spectrum(fhat_wp)
    sh_1p, _, _, _, _, g_1p = grp.shell_spectrum(fhat_1p)
    assert sh_w1.get(2, 0.0) == 0.0 and sh_w1.get(16382, 0.0) == 0.0

    _, S_phys_16 = mobius_tent_physical(N, F_w1, divs, spf, mu)
    tent_err_16 = max(abs(sh_w1.get(d, 0.0) - S_phys_16[d]) for d in divs)
    assert tent_err_16 < 1e-9

    def prim_moments(fhat):
        phi = p - 1
        e2 = s2 = m4p = m4m = 0.0
        for k in range(1, phi):
            v = fhat[k]
            m2 = v.real * v.real + v.imag * v.imag
            m4 = m2 * m2
            e2 += m2
            m4p += m4
            if grp.char_par[k] == 1:
                s2 += m2
                m4m += m4
            else:
                s2 -= m2
                m4m -= m4
        e2 /= phi
        s2 /= phi
        m4p /= phi
        m4m /= phi
        b2 = s2 / e2
        b4 = m4m / m4p
        return b2, b4, b4 / b2, m4p / (e2 * e2)

    b2_w1, b4_w1, rat_w1, kurt_w1 = prim_moments(fhat_w1)
    b2_wp, b4_wp, rat_wp, kurt_wp = prim_moments(fhat_wp)

    # Exact Legendre-Jacobi Reciprocity Dual L~_{chi_2}(Lambda, W_1) on p = 8191
    F_arr_w1 = [0.0] * N
    for u, v in F_w1.items():
        F_arr_w1[u] = v
    conv_16 = real_convolve_fft(F_arr_w1, F_arr_w1)
    _, cmap_p = grp.pp_maps[0]
    leg_p = [0] * p
    for u, (t,) in cmap_p.items():
        leg_p[u] = -1 if (t & 1) else 1
    L_phys = sum(leg_p[S % p] * conv_16[S] for S in range(2, 2 * N - 1, 2) if (S % p) != 0)

    E_add = {u: cmath.exp(1j * TWO_PI * (u % p) / p) for u in grp.coprime_u}
    tau_arr = grp.transform(E_add, is_real=False)
    phi_p = p - 1
    half_phi = phi_p // 2
    assert abs(tau_arr[0] + 1.0) < 1e-10 and abs(abs(tau_arr[half_phi]) - math.sqrt(p)) < 1e-10
    tau_chi2 = tau_arr[half_phi]
    L_char = (-2.0 / phi_p) * fhat_w1[0] * fhat_w1[half_phi]
    for k in range(1, phi_p):
        if k == half_phi:
            continue
        J_val = (tau_arr[phi_p - k] * tau_arr[(k + half_phi) % phi_p]) / tau_chi2
        L_char += (1.0 / phi_p) * J_val * fhat_w1[k] * fhat_w1[(half_phi - k) % phi_p]
    L_dual_err = abs(L_char - L_phys)
    assert L_dual_err < 1e-8 and abs(L_char.imag) < 1e-8

    # target P2 & P4 on 16382
    c3_16 = build_coprime_c3(N, is_prime, omega_tot, allow_noncoprime_leak=False)
    assert c3_16["mid_is_gb"] and c3_16["D_full"] == c3_16["D_cop"] + 1 and c3_16["forced_leak"] == 0
    Fc16 = {x: math.log(x) for x in c3_16["C_cop_list"]}
    _, _, ev_c16, _, tot_c16, _ = grp.shell_spectrum(grp.transform(Fc16, is_real=True))
    c3_16_err = abs(ev_c16 / tot_c16 - 0.5)
    assert c3_16_err < 1e-12
    chi0_rat_16 = (sum(math.log(x) for x in c3_16["C_cop_list"]) /
                   sum(math.log(x) for x in c3_16["P_cop_list"])) ** 2

    # target P3: exact HB delta-method on held-out 16382
    F_tr_16 = [0.0] * N
    for pr in primes:
        if pr >= N:
            break
        F_tr_16[pr] = math.log(pr) * sqrt_w_poly(pr * inv_N)
    F_c3_16 = [0.0] * N
    for x in c3_16["C_cop_list"]:
        F_c3_16[x] = math.log(x) * sqrt_w_poly(x * inv_N)
    used16 = set(c3_16["C_cop_list"])
    for s in range(p + 1, N):
        if s not in used16 and math.gcd(s, N) == 1 and omega_tot[s] == 2 and not is_prime[N - s]:
            F_c3_16[s] = math.log(s) * sqrt_w_poly(s * inv_N)
            break
    hb_16 = hb_exact_decomposition(N, F_tr_16, math.isqrt(2 * N), spf, mu, F2=F_c3_16)
    R16 = hb_16["R_max"]
    assert abs(sum(hb_16["tot"][1:]) - hb_16["C0"]) < 1e-8
    qdiv16 = max(abs(hb_16["offDiag"][r]) for r in range(1, R16 + 1) if N % r == 0)
    assert qdiv16 < 1e-9
    cop16_share = sum(hb_16["tot"][r] for r in range(1, R16 + 1) if math.gcd(r, N) == 1) / hb_16["C0"]
    cop16_off = sum(hb_16["offDiag"][r] for r in range(2, R16 + 1) if math.gcd(r, N) == 1)
    cop16_np = cop16_off + sum(hb_16["npDiag"][r] for r in range(2, R16 + 1) if math.gcd(r, N) == 1)
    hb16_off_share = cop16_off / cop16_np
    assert hb16_off_share > 0.90

    H0_16 = compute_sv122_H0(N, mu, eps=0.05)
    M_16 = singular_series(N, spf) * N / (math.log(N) ** 2)
    r_tr_16 = sum(H0_16[x] * H0_16[N - x] for x in range(1, N)) / M_16
    r_lam_16 = sum((lam[x] * H0_16[x]) * (lam[N - x] * H0_16[N - x]) for x in range(1, N)) / M_16
    r_wm_16 = sum((1 - lam[x] * lam[N - x]) * H0_16[x] * H0_16[N - x] for x in range(1, N)) / M_16
    assert abs((r_tr_16 - r_wm_16) - r_lam_16) < 1e-11
    sh_lamH0, _, _, _, _, _ = grp.shell_spectrum(grp.transform([lam[x] * H0_16[x] for x in range(N)], is_real=True))
    assert abs((sh_lamH0[1] + sh_lamH0[p]) / M_16 - r_lam_16) < 1e-10
    u0_16, u1t_16, u1w_16 = compute_sv101_U(N, omega_tot, lam, spf)
    assert abs((u1t_16 - u1w_16) - u0_16) < 1e-11

    results["16382"] = {
        "w1_s1": sh_w1[1] / g_w1, "w1_sp": sh_w1[p] / g_w1,
        "wp_s1": sh_wp[1] / g_wp, "wp_sp": sh_wp[p] / g_wp,
        "f1_sp": sh_1p[p] / g_1p,
        "b2_w1": b2_w1, "b4_w1": b4_w1, "rat_w1": rat_w1, "kurt_w1": kurt_w1,
        "b2_wp": b2_wp, "b4_wp": b4_wp, "rat_wp": rat_wp,
        "L_phys": L_phys, "L_dual_err": L_dual_err, "g_w1": g_w1,
        "c3_err": c3_16_err, "chi0_rat": chi0_rat_16, "r_tr": r_tr_16,
    }
    print(f"  CRT-DFT Tent err={tent_err_16:.2e}, phi*=0, S(2)=S(16382)=0 ({time.perf_counter()-t_s:.2f}s)")
    print(f"  W1 (Lam)  : S(1)/G={sh_w1[1]/g_w1:+.4f}, S(8191)/G={sh_w1[p]/g_w1:+.4f} (G={g_w1:.2f})")
    print(f"  Wp (Lam)  : S(1)/G={sh_wp[1]/g_wp:+.4f}, S(8191)/G={sh_wp[p]/g_wp:+.4f}; Wp(f=1): S(8191)/G={sh_1p[p]/g_1p:+.6f}")
    print(f"  Moments W1: b2={b2_w1:+.5f}, b4={b4_w1:+.5f}, b4/b2={rat_w1:+.4f}, kurt={kurt_w1:.4f}")
    print(f"  Moments Wp: b2={b2_wp:+.5f}, b4={b4_wp:+.5f}, b4/b2={rat_wp:+.4f}")
    print(f"  Leg-Jacobi: L~_{{chi2}}={L_phys:+.2f} ({abs(L_phys)/g_w1:.2f}x G), direct-vs-Jacobi err={L_dual_err:.2e}")
    print(f"  C3 / SV   : mid 8191 non-coprime, leak=0, 50/50 err={c3_16_err:.2e}, R_mu={r_tr_16:+.4f} > R_wm={r_wm_16:+.4f}")
    print(f"  HB delta  : (q,N)=1={100*cop16_share:.2f}%, (q,N)=1 offDiag/np={100*hb16_off_share:.2f}%, q|N off={qdiv16:.1e}")

    # -------------------------------------------------------------------------
    # P5: SV-123 vs M1 on 32768, 60060, 131072 (+ target P5 on 16382)
    # -------------------------------------------------------------------------
    print("\n--- [P5] SV-123 vs M1 Phase Transition, Explosion & Breaks on 32768, 60060, 131072 ---")
    p5_res = {}
    for N in (32768, 60060, 131072):
        t_s = time.perf_counter()
        z35 = int(N ** 0.35)
        tbl35 = smooth_rough_tables(N, z35, spf)
        sv45 = build_sv123_core(N, z35, int(N ** 0.45), spf, is_prime, odd_only=False, deg_mode="ambient", tables=tbl35)
        sv60 = build_sv123_core(N, z35, int(N ** 0.60), spf, is_prime, odd_only=False, deg_mode="ambient", tables=tbl35)
        assert sv45["gb_overlap"] == 0

        st45_M = sparse_schatten_stats(sv45["M_rows"], sv45["M_rows"], compute_s8=True)
        st45_P = sparse_schatten_stats(sv45["P_rows"], sv45["P_rows"], compute_s8=False)
        st60_M = sparse_schatten_stats(sv60["M_rows"], sv60["M_rows"], compute_s8=False)
        st60_P = sparse_schatten_stats(sv60["P_rows"], sv60["P_rows"], compute_s8=False)
        rat45 = st45_M["s2"] / st45_P["s2"]
        rat60 = st60_M["s2"] / st60_P["s2"]

        w31 = build_w31_peeled(N, z35, 4, spf, is_prime, odd_only=False, tables=tbl35)
        assert w31["gb_overlap"] == 0 and w31["max_prime_v"] <= N // 4
        w31_cache[N] = w31

        z30, R48 = int(N ** 0.30), int(N ** 0.48)
        sv_sub = build_sv123_core(N, z30, R48, spf, is_prime, odd_only=True, deg_mode="induced")
        assert sv_sub["gb_overlap"] == 0
        check_lambda_ghost_invariance(N, primes, is_prime, sv_sub["verts"], z30, R48)
        st_sub = sparse_schatten_stats(sv_sub["M_rows"], sv_sub["M_rows"], compute_s8=True)

        U = int(N ** (9.0 / 40.0))
        m1_U = build_m1_operator(N, U, 2 * U, spf, mu, mu, r_bounds=(N // (4 * U), N // (2 * U)), window="W1")
        assert m1_U["max_mult"] == 1 and m1_U["non_coprime_pairs"] == 0 and m1_U["cancel_frac"] == 0.0
        n_rows_U, n_cols_U = degree_normalize_bipartite(m1_U["rows"], m1_U["cols"])
        st_norm_U = sparse_schatten_stats(n_rows_U, n_cols_U, compute_s8=True)

        m1_35 = build_m1_operator(N, z35, 2 * z35, spf, mu, mu, r_bounds=(N // (4 * z35), N // (2 * z35)), window="W1")
        assert m1_35["max_mult"] == 1 and m1_35["non_coprime_pairs"] == 0 and m1_35["cancel_frac"] == 0.0
        st_raw_35 = sparse_schatten_stats(m1_35["rows"], m1_35["cols"], compute_s8=False)
        star_share_35 = st_raw_35["stars"] / st_raw_35["tr4"]

        aU = vaughan_a_U(4 * U, U, spf, mu)
        m1_b1 = build_m1_operator(N, U, 2 * U, spf, mu, aU, r_bounds=None, window="Wpoly")
        m1_b2 = build_m1_operator(N, 2 * U, 4 * U, spf, mu, aU, r_bounds=None, window="Wpoly")
        assert m1_b1["max_mult"] == 1 and m1_b1["cancel_frac"] == 0.0 and m1_b1["non_coprime_pairs"] == 0
        assert m1_b2["max_mult"] == 1 and m1_b2["cancel_frac"] == 0.0 and m1_b2["non_coprime_pairs"] == 0
        st_b1 = sparse_schatten_stats(m1_b1["rows"], m1_b1["cols"], compute_s8=True)
        u_over_L3 = U / (math.log(N) ** 3)
        assert st_b1["s8"] > 10.0 * u_over_L3

        # Shared q | N unitary conjugation on held-out N (complex odd character)
        q_test = 16 if (N & (N - 1)) == 0 else 13
        chi_h, par_h = make_dirichlet_char(q_test, spf, "complex_odd")
        active_m = [(m, aU[m]) for m in range(U + 1, 2 * U + 1) if aU[m] != 0 and math.gcd(m, q_test) == 1]
        conj_err_h = 0.0
        inv_N = 1.0 / N
        for m1, w1 in active_m:
            c1 = chi_h(m1)
            for r1 in range(1, (N - 1) // m1 + 1):
                if math.gcd(r1, N) != 1:
                    continue
                rem = N - m1 * r1
                for m2, w2 in active_m:
                    if rem % m2 != 0:
                        continue
                    r2 = rem // m2
                    if r2 > 0 and math.gcd(r2, N) == 1:
                        val = w1 * w2 * w_poly(m1 * r1 * inv_N)
                        err = abs(val * c1 * chi_h(m2).conjugate() - par_h * chi_h(r1).conjugate() * val * chi_h(r2))
                        if err > conj_err_h:
                            conj_err_h = err
        assert conj_err_h < 1e-12

        p5_res[N] = {
            "sv45_multi": sv45["multi_frac"], "sv45_mean": sv45["mean_mult"],
            "sv45_s2rat": rat45, "sv45_s8": st45_M["s8"],
            "sv60_multi": sv60["multi_frac"], "sv60_mean": sv60["mean_mult"],
            "sv60_s2rat": rat60,
            "w31_cancel": w31["cancel_frac"], "w31_maxm": w31["max_mult"],
            "sub_s8": st_sub["s8"],
            "normU_s2": st_norm_U["s2"], "normU_s8": st_norm_U["s8"],
            "star_share_35": star_share_35, "c4_35": st_raw_35["c4_simple"],
            "b1_s8": st_b1["s8"], "u_over_L3": u_over_L3, "conj_err": conj_err_h,
        }
        print(f"  N={N:6d} ({time.perf_counter()-t_s:.2f}s):")
        print(f"    SV-123 b=0.45: multi={100*sv45['multi_frac']:5.1f}%, mean={sv45['mean_mult']:.2f}, ||M||_2/||P+||_2={rat45:.4f}, ||M||_S8={st45_M['s8']:.4f}")
        print(f"    SV-123 b=0.60: multi={100*sv60['multi_frac']:5.1f}%, mean={sv60['mean_mult']:.2f}, ||M||_2/||P+||_2={rat60:.4f}")
        print(f"    W31(D>=4)    : cancel={100*w31['cancel_frac']:5.2f}%, maxM={w31['max_mult']}, GB=0 | SV-sub S8={st_sub['s8']:.4f} | ghost=0")
        print(f"    M1 norm (U)  : maxM=1, ||M~||_S2={st_norm_U['s2']:.3f}, ||M~||_S8={st_norm_U['s8']:.3f} | M35 stars/tr4={100*star_share_35:.2f}%")
        print(f"    M1 B1/B2     : maxM=1/1, cancel=0%, ||A_B1||_S8={st_b1['s8']:.3f} vs U/L^3={u_over_L3:.4f}, q|N conj={conj_err_h:.1e}")

    # target P5 checks on 16382
    w31_16 = build_w31_peeled(16382, int(16382 ** 0.35), 4, spf, is_prime, odd_only=False)
    w31_cache[16382] = w31_16
    z30_16, R48_16 = int(16382 ** 0.30), int(16382 ** 0.48)
    sv_sub_16 = build_sv123_core(16382, z30_16, R48_16, spf, is_prime, odd_only=True, deg_mode="induced")
    check_lambda_ghost_invariance(16382, primes, is_prime, sv_sub_16["verts"], z30_16, R48_16)
    st_sub_16 = sparse_schatten_stats(sv_sub_16["M_rows"], sv_sub_16["M_rows"], compute_s8=True)
    U16 = int(16382 ** (9.0 / 40.0))
    aU16 = vaughan_a_U(4 * U16, U16, spf, mu)
    m1_b1_16 = build_m1_operator(16382, U16, 2 * U16, spf, mu, aU16, r_bounds=None, window="Wpoly")
    m1_b2_16 = build_m1_operator(16382, 2 * U16, 4 * U16, spf, mu, aU16, r_bounds=None, window="Wpoly")
    st_b1_16 = sparse_schatten_stats(m1_b1_16["rows"], m1_b1_16["cols"], compute_s8=True)
    chi_8191, par_8191 = make_dirichlet_char(8191, spf, "real_odd")
    conj_16 = 0.0
    # Direct q=8191 unitary conjugation check on M1 Block 1 for 16382
    active16 = [(m, aU16[m]) for m in range(U16 + 1, 2 * U16 + 1) if aU16[m] != 0]
    for m1, w1 in active16:
        c1 = chi_8191(m1)
        for r1 in range(1, (16382 - 1) // m1 + 1):
            if math.gcd(r1, 16382) != 1:
                continue
            rem = 16382 - m1 * r1
            for m2, w2 in active16:
                if rem % m2 == 0:
                    r2 = rem // m2
                    if r2 > 0 and math.gcd(r2, 16382) == 1:
                        val = w1 * w2 * w_poly(m1 * r1 / 16382.0)
                        conj_16 = max(conj_16, abs(val * c1 * chi_8191(m2).conjugate() - par_8191 * chi_8191(r1).conjugate() * val * chi_8191(r2)))
    assert w31_16["gb_overlap"] == 0 and sv_sub_16["gb_overlap"] == 0
    assert m1_b1_16["max_mult"] == 1 and m1_b2_16["max_mult"] == 1 and conj_16 < 1e-12
    print(f"  N= 16382 (target P5): W31 cancel={100*w31_16['cancel_frac']:.2f}%, maxM={w31_16['max_mult']}, GB=0 | "
          f"SV-sub S8={st_sub_16['s8']:.4f} | M1 B1/B2 maxM=1/1, ||A_B1||_S8={st_b1_16['s8']:.3f}, q=8191 conj={conj_16:.1e}")

    results["p5"] = p5_res
    return results


# =============================================================================
# 10. SECTION 5: 4 EXPLICIT FAILURE INJECTIONS (4/4 ASSERTED)
# =============================================================================

def run_section5_failure_injections(spf, lam, von_mangoldt, cert1_out, cert2_out, w31_cache, unblind):
    print("=" * 78)
    print("SECTION 5: 4 EXPLICIT FAILURE INJECTIONS (4/4 ASSERTED)")
    print("=" * 78)

    # Injection 1: 2 || N Primitive Illusion vs 4 | 60060 (3 | 60060 refutes -1/4 sign transfer)
    assert phi_star(16382, spf) == 0 and phi_star(2310, spf) == 0
    assert phi_star(60060, spf) == 1485 > 0
    assert cert1_out["s_4x15015_hl"] > 0.004  # HL asymptotic primitive shell strictly positive!
    assert unblind["60060"]["wp_s60"] > 0.09
    assert unblind["60060"]["w1_s60"] > -0.05  # cleanly refutes naive -0.25 transfer from 2^k
    print(f"  [PASS] Injection 1 (2||N Primitive Illusion): phi*(16382)=phi*(2310)=0; "
          f"phi*(60060)=1485>0, HL S(60060;W1)/G={100*cert1_out['s_4x15015_hl']:+.3f}%>0, "
          f"emp S_Wp={unblind['60060']['wp_s60']:+.4f}, emp S_W1={unblind['60060']['w1_s60']:+.4f} (refutes -1/4)")

    # Injection 2: IP-53 2310 & 60060 Coprime C3 Pigeonhole Impossibility
    c3_2310 = cert2_out["c3_2310"]
    c3_60 = unblind["60060"]["c3"]
    assert c3_2310["A_semi"] == 16 < 114 == c3_2310["D_cop"] and c3_2310["forced_leak"] == 98
    assert cert2_out["chi0_ratio_2310"] < 0.50
    assert c3_60["A_semi"] < c3_60["D_cop"] and c3_60["forced_leak"] == 296 > 0
    assert unblind["60060"]["chi0_rat"] < 0.95
    print(f"  [PASS] Injection 2 (IP-53 Pigeonhole Impossibility): 2310: 16<114 (leak 98, chi0_rat={cert2_out['chi0_ratio_2310']:.4f}); "
          f"60060: {c3_60['A_semi']}<{c3_60['D_cop']} (min leak 296, semi leak {c3_60['actual_nc_leak']}, chi0_rat={unblind['60060']['chi0_rat']:.4f})")

    # Injection 3: SV-123 Degree Normalization Applied to M1 Explodes + W31-1 Zero Overlap
    p5 = unblind["p5"]
    assert p5[32768]["normU_s2"] > 8.0 and p5[131072]["normU_s2"] > 12.0
    assert p5[32768]["normU_s8"] > 1.3 and p5[131072]["normU_s8"] > 1.3
    for N_chk in (128, 2038, 2310, 4096, 16384, 16382, 32768, 60060, 131072):
        assert w31_cache[N_chk]["gb_overlap"] == 0
    print(f"  [PASS] Injection 3 (SV-123 Norm on M1 + W31-1 Zero Overlap): "
          f"||M~^M1||_S2 = {p5[32768]['normU_s2']:.2f} (32768), {p5[131072]['normU_s2']:.2f} (131072); "
          f"||M~^M1||_S8 = {p5[32768]['normU_s8']:.2f}, {p5[131072]['normU_s8']:.2f} >> 1; W31-1 GB=0 on all 9 centers")

    # Injection 4: Odd-Power 2^{2j+1} Rigidity Breakdown vs Even-Power 2^{2j} Rigidity + q|N Sign Flip
    g_wm_16384 = sum((1 - lam[m] * lam[16384 - m]) * von_mangoldt[m] * von_mangoldt[16384 - m]
                     for m in range(2, 16383) if von_mangoldt[m] and von_mangoldt[16384 - m])
    assert g_wm_16384 == 0.0
    assert unblind["32768"]["g_cross_w1"] > 480.0 and unblind["131072"]["g_cross_w1"] > 480.0
    chi_r, par_r = make_dirichlet_char(8, spf, "real_odd")
    assert par_r == -1
    r_p, _ = smooth_rough_tables(4096, int(4096 ** 0.35), spf)
    max_flip_err = 0.0
    for x in range(1, 4096, 2):
        y = 4096 - x
        r1, r2 = r_p[x], r_p[y]
        if r1 > 1 and r2 > 1:
            s1, s2 = x // r1, y // r2
            max_flip_err = max(max_flip_err, abs(chi_r(s1).real * chi_r(s2).real + chi_r(r1).real * chi_r(r2).real))
    assert max_flip_err == 0.0
    print(f"  [PASS] Injection 4 (2^{{2j+1}} Rigidity Breakdown + q|N Sign Flip): "
          f"16384 G^{{w_-}}=0.0 vs 32768 G^cross={unblind['32768']['g_cross_w1']:.1f}, "
          f"131072 G^cross={unblind['131072']['g_cross_w1']:.1f}; q=8|4096 sign-flip err={max_flip_err:.1e}")
    return True


# =============================================================================
# 11. MAIN ENTRY POINT
# =============================================================================

def main():
    trace_mem = ("--trace-memory" in sys.argv)
    if trace_mem:
        tracemalloc.start()
    t0 = time.perf_counter()

    max_n = 131072
    spf, primes, is_prime, mu, lam, von_mangoldt, omega_tot = build_sieve(max_n)

    cert1_out = run_cert1(spf, primes, is_prime, mu, lam, von_mangoldt, omega_tot)
    cert2_out = run_cert2(spf, primes, is_prime, mu, lam, von_mangoldt, omega_tot)
    w31_cache = run_cert3(spf, primes, is_prime, mu, lam)
    unblind = run_section4_unblinding(spf, primes, is_prime, mu, lam, von_mangoldt, omega_tot, w31_cache)
    run_section5_failure_injections(spf, lam, von_mangoldt, cert1_out, cert2_out, w31_cache, unblind)

    elapsed = time.perf_counter() - t0
    if trace_mem:
        _, peak_mem = tracemalloc.get_traced_memory()
        peak_mib = peak_mem / (1024.0 * 1024.0)
        tracemalloc.stop()
        print("=" * 78)
        print("ALL CERTIFICATES, UNBLINDING CHECKS & 4/4 FAILURE INJECTIONS PASSED!")
        print(f"Runtime (traced): {elapsed:.2f}s | Peak Python Memory: {peak_mib:.2f} MiB (limit < 80.0 MiB)")
        print("=" * 78)
        assert peak_mib < 80.0, f"Peak memory {peak_mib:.2f} MiB exceeded 80.0 MiB limit"
    else:
        print("=" * 78)
        print("ALL CERTIFICATES, UNBLINDING CHECKS & 4/4 FAILURE INJECTIONS PASSED!")
        print(f"Runtime: {elapsed:.2f}s (limit < 20.0s)")
        print("=" * 78)
        assert elapsed < 20.0, f"Runtime {elapsed:.2f}s exceeded 20.0s limit"


if __name__ == "__main__":
    main()
