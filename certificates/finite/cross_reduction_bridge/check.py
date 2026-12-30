#!/usr/bin/env python3
"""Offline Cross-Reduction Bridge Certificate (M5 / M1 / Unmarked Rough Surplus / Top-Shell).

Pure Python 3 standard-library verification script (cross-platform: Linux & Windows).
Verifies:
  Cert 1: Exact algebraic identities, odd-Omega vanishing, sharpened non-coprime gap,
          and both hard-window boundary leaks vs exact compact-window vanishing.
  Cert 2: Exact signed Buchstab-Dickman DDE, Euler Li_2 cancellation on [1/4, 1/2],
          4-prime integral agreement at eta = 9/40, and strict monotonicity I'(s) > 0.
  Cert 3: Exact (Z/NZ)^x operator duality A = A_+ - A_- vs B = A_+ + A_-,
          conductor-shell kappa_W sign flip (CRT-DFT / radix-2 FFT), and 1C negation.
  Cert 4: Standard even centers (2038, 2310, 4096, 16384), 5 odd controls
          (95, 105, 121, 1001, 1019), and the six-adversary separation matrix.
  Sect 5: Blind holdout evaluation on frozen large centers (30030, 32768, 70046, 131072).
  Sect 6: Four explicit failure-injection assertions.
"""

from array import array
import cmath
import math
import sys
import time
import tracemalloc

C2_TWIN = 0.66016181584686957
EULER_GAMMA = 0.57721566490153286
N_MAX = 131072

_SUMPROD = getattr(math, "sumprod", None)


def dot_prod(a, b):
    if _SUMPROD is not None:
        return _SUMPROD(a, b)
    s = 0.0
    for x, y in zip(a, b):
        s += x * y
    return s


# =============================================================================
# 0. ARITHMETIC SIEVE, WINDOWS, CRT-DFT/FFT, AND SPARSE LANCZOS
# =============================================================================

def build_sieve(n_max):
    """Build exact arithmetic tables up to n_max using compact stdlib arrays."""
    spf = array("I", range(n_max + 1))
    limit = int(math.isqrt(n_max))
    for i in range(2, limit + 1):
        if spf[i] == i:
            for j in range(i * i, n_max + 1, i):
                if spf[j] == j:
                    spf[j] = i

    mu = array("b", [0]) * (n_max + 1)
    lam = array("b", [0]) * (n_max + 1)
    phi = array("I", [0]) * (n_max + 1)
    is_prime = bytearray(n_max + 1)
    Lam = array("d", [0.0]) * (n_max + 1)
    log_tbl = array("d", [0.0]) * (n_max + 1)

    mu[1] = 1
    lam[1] = 1
    phi[1] = 1
    for i in range(2, n_max + 1):
        log_tbl[i] = math.log(i)
        p = spf[i]
        m = i // p
        lam[i] = -lam[m]
        if m % p == 0:
            mu[i] = 0
            phi[i] = phi[m] * p
        else:
            mu[i] = -mu[m]
            phi[i] = phi[m] * (p - 1)
        if p == i:
            is_prime[i] = 1
            Lam[i] = log_tbl[p]
        elif Lam[m] > 0.0 and spf[m] == p:
            Lam[i] = log_tbl[p]

    return {
        "spf": spf,
        "mu": mu,
        "lam": lam,
        "phi": phi,
        "is_prime": is_prime,
        "Lam": Lam,
        "log": log_tbl,
    }


def factorize(n, spf):
    """Return list of (prime, exponent) pairs for n >= 1."""
    out = []
    while n > 1:
        p = spf[n]
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        out.append((p, e))
    return out


def singular_series(N, spf):
    """Binary Goldbach singular series S(N); 0.0 for odd N."""
    if N % 2 != 0:
        return 0.0
    val = 2.0 * C2_TWIN
    for p, _ in factorize(N, spf):
        if p > 2:
            val *= (p - 1.0) / (p - 2.0)
    return val


def coprime_mask(N, spf):
    """Return bytearray mask of length N with 1 iff gcd(x, N) == 1."""
    mask = bytearray(b"\x01") * N
    mask[0] = 0
    for p, _ in factorize(N, spf):
        mask[p::p] = bytearray(len(mask[p::p]))
    return mask


def compute_aU(N, U, mu):
    """Compute a_U(m) = sum_{d|m, d<=U} mu(d) for 0 <= m < N."""
    aU = array("d", [0.0]) * N
    for d in range(1, min(U, N - 1) + 1):
        md = mu[d]
        if md != 0:
            fmd = float(md)
            for m in range(d, N, d):
                aU[m] += fmd
    return aU


def compute_LamZ_LH0(N, Z, sv, verify_direct=False):
    """Compute Lam_Z(x) and L*H_0(x) for 1 <= x < N."""
    mu = sv["mu"]
    Lam = sv["Lam"]
    log_tbl = sv["log"]
    logZ = math.log(Z)
    z_int = int(math.floor(Z))
    Lam_Z = array("d", [0.0]) * N
    for d in range(1, min(z_int, N - 1) + 1):
        md = mu[d]
        if md != 0:
            val = md * (logZ - log_tbl[d])
            for x in range(d, N, d):
                Lam_Z[x] += val

    LH0 = array("d", [0.0]) * N
    LH0[1] = Lam[1] - Lam_Z[1] + logZ
    for x in range(2, N):
        LH0[x] = Lam[x] - Lam_Z[x]

    if not verify_direct:
        return Lam_Z, LH0, 0.0

    LH0_dir = array("d", [0.0]) * N
    for d in range(z_int + 1, N):
        md = mu[d]
        if md != 0:
            val = -md * (log_tbl[d] - logZ)
            for x in range(d, N, d):
                LH0_dir[x] += val
    max_err = 0.0
    for x in range(1, N):
        err = abs(LH0_dir[x] - LH0[x])
        if err > max_err:
            max_err = err
    return Lam_Z, LH0, max_err


def compute_LamII(N, U, aU, sv):
    """Compute Vaughan Type-II part Lam_II(x) = -sum_{mr=x, m>U, r>U} a_U(m)*Lam(r)."""
    Lam = sv["Lam"]
    Lam_II = array("d", [0.0]) * N
    r_lim = (N - 1) // (U + 1)
    for r in range(U + 1, r_lim + 1):
        lr = Lam[r]
        if lr != 0.0:
            m_lim = (N - 1) // r
            for m in range(U + 1, m_lim + 1):
                am = aU[m]
                if am != 0.0:
                    Lam_II[m * r] -= am * lr
    return Lam_II


def compute_M5_parts(N, U, Y0, Y, aU, sv):
    """Compute T, C2_2, h_rem = T - C2_2, C, C_I, g = Lam+C, g_rem = Lam+C_I."""
    Lam = sv["Lam"]
    T = array("d", [0.0]) * N
    C2_2 = array("d", [0.0]) * N
    for r in range(Y0 + 1, min(Y, N - 1) + 1):
        lr = Lam[r]
        if lr != 0.0:
            C2_2[r] += lr
            m_lim = (N - 1) // r
            for m in range(U + 1, m_lim + 1):
                am = aU[m]
                if am != 0.0:
                    C2_2[m * r] += am * lr
    r_lim = (N - 1) // (U + 1)
    for r in range(Y + 1, r_lim + 1):
        lr = Lam[r]
        if lr != 0.0:
            m_lim = (N - 1) // r
            for m in range(U + 1, m_lim + 1):
                am = aU[m]
                if am != 0.0:
                    T[m * r] -= am * lr
    h_rem = array("d", [T[x] - C2_2[x] for x in range(N)])
    C = array("d", [Lam[x] - T[x] for x in range(N)])
    C_I = array("d", [Lam[x] - h_rem[x] for x in range(N)])
    g = array("d", [Lam[x] + C[x] for x in range(N)])
    g_rem = array("d", [Lam[x] + C_I[x] for x in range(N)])
    return T, C2_2, h_rem, C, C_I, g, g_rem


# --- Windows ---

DELTA_WC = 0.10
_WC_REF = 4.0 / ((1.0 - 2.0 * DELTA_WC) ** 2)


def psi_Wc(t):
    if t <= DELTA_WC or t >= 1.0 - DELTA_WC:
        return 0.0
    val = 1.0 / ((t - DELTA_WC) * (1.0 - DELTA_WC - t)) - _WC_REF
    return math.exp(-0.30 * val)


def W_c(t):
    p = psi_Wc(t)
    return p * p


def W_poly(t):
    return 4.0 * t * (1.0 - t)


def simpson_integrate(fn, a, b, n_even):
    h = (b - a) / n_even
    s = fn(a) + fn(b)
    for k in range(1, n_even):
        s += (4.0 if k & 1 else 2.0) * fn(a + k * h)
    return s * h / 3.0


W0_WC = simpson_integrate(W_c, DELTA_WC, 1.0 - DELTA_WC, 2000)
IPSI_WC = simpson_integrate(psi_Wc, DELTA_WC, 1.0 - DELTA_WC, 2000)
KAPPA_WC = (IPSI_WC * IPSI_WC) / W0_WC
W0_POLY = 2.0 / 3.0
KAPPA_POLY = 3.0 * math.pi * math.pi / 32.0


def build_window_arrays(N, kind):
    """Build W[x] and sqrtW[x] arrays for 0 <= x < N."""
    W = array("d", [0.0]) * N
    sW = array("d", [0.0]) * N
    invN = 1.0 / N
    if kind == "Wc":
        for x in range(1, N):
            p = psi_Wc(x * invN)
            sW[x] = p
            W[x] = p * p
    elif kind == "Wpoly":
        for x in range(1, N):
            u = x * invN
            w = 4.0 * u * (1.0 - u)
            W[x] = w
            sW[x] = math.sqrt(w)
    elif kind == "W1":
        for x in range(1, N):
            W[x] = 1.0
            sW[x] = 1.0
    elif kind == "WI":
        for x in range(2, N - 1):
            W[x] = 1.0
            sW[x] = 1.0
    else:
        raise ValueError(kind)
    return W, sW


# --- Exact Group FFT on (Z/NZ)^x ---

_FFT_TWIDDLE_CACHE = {}


def _get_twiddles(half, sign):
    key = (half, sign)
    tw = _FFT_TWIDDLE_CACHE.get(key)
    if tw is None:
        ang = sign * math.pi / half
        tw = [complex(math.cos(ang * k), math.sin(ang * k)) for k in range(half)]
        _FFT_TWIDDLE_CACHE[key] = tw
    return tw


def radix2_fft(a, inverse=False):
    """In-place iterative Cooley-Tukey radix-2 FFT on list of complex numbers."""
    n = len(a)
    if n <= 1:
        return a
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            a[i], a[j] = a[j], a[i]
    sign = 1.0 if inverse else -1.0
    length = 2
    while length <= n:
        half = length >> 1
        tw = _get_twiddles(half, sign)
        for i in range(0, n, length):
            i_h = i + half
            for k in range(half):
                u = a[i + k]
                v = a[i_h + k] * tw[k]
                a[i + k] = u + v
                a[i_h + k] = u - v
        length <<= 1
    if inverse:
        inv_n = 1.0 / n
        for i in range(n):
            a[i] *= inv_n
    return a


_BLUESTEIN_CACHE = {}


def _get_bluestein_tables(n, inverse):
    key = (n, inverse)
    if key in _BLUESTEIN_CACHE:
        return _BLUESTEIN_CACHE[key]
    m = 1
    while m < 2 * n - 1:
        m <<= 1
    sign = 1.0 if inverse else -1.0
    chirp = [cmath.exp(1j * sign * math.pi * ((k * k) % (2 * n)) / n) for k in range(n)]
    b = [0j] * m
    b[0] = chirp[0].conjugate()
    for k in range(1, n):
        val = chirp[k].conjugate()
        b[k] = val
        b[m - k] = val
    radix2_fft(b, inverse=False)
    _BLUESTEIN_CACHE[key] = (m, chirp, b)
    return m, chirp, b


def dft_1d(vec, inverse=False):
    """Exact 1D DFT (unnormalized for both forward & inverse=True!)."""
    n = len(vec)
    if n <= 1:
        return list(vec)
    if n == 2:
        return [vec[0] + vec[1], vec[0] - vec[1]]
    if (n & (n - 1)) == 0:
        out = list(vec)
        radix2_fft(out, inverse=inverse)
        if inverse:
            for i in range(n):
                out[i] *= n
        return out
    if n <= 20:
        sign = 1.0 if inverse else -1.0
        base = 2.0 * math.pi * sign / n
        w_tbl = [complex(math.cos(base * t), math.sin(base * t)) for t in range(n)]
        out = [0j] * n
        for k in range(n):
            s = 0j
            idx = 0
            for j in range(n):
                s += vec[j] * w_tbl[idx]
                idx += k
                if idx >= n:
                    idx -= n
            out[k] = s
        return out
    m, chirp, b_fft = _get_bluestein_tables(n, inverse)
    a = [0j] * m
    for k in range(n):
        a[k] = vec[k] * chirp[k]
    radix2_fft(a, inverse=False)
    for k in range(m):
        a[k] *= b_fft[k]
    radix2_fft(a, inverse=True)
    return [a[k] * chirp[k] for k in range(n)]


def primitive_root_prime_power(p, e, spf):
    """Smallest primitive root modulo odd prime power p^e."""
    mod = p ** e
    order = (p - 1) * (p ** (e - 1))
    pf = [q for q, _ in factorize(p - 1, spf)]
    if e > 1:
        pf.append(p)
    for g in range(2, mod):
        if g % p == 0:
            continue
        ok = True
        for q in pf:
            if pow(g, order // q, mod) == 1:
                ok = False
                break
        if ok:
            return g
    raise RuntimeError(f"No primitive root for {p}^{e}")


class GroupFFT:
    """Exact CRT-DFT / radix-2 FFT on (Z/NZ)^x with exact conductors & parities."""

    def __init__(self, N, spf):
        self.N = N
        factors = factorize(N, spf)
        self.is_pow2_ge8 = (len(factors) == 1 and factors[0][0] == 2 and factors[0][1] >= 3)
        self.dims = []
        res = [1]
        conds = [1]
        parities = [1]

        for p, e in factors:
            pe = p ** e
            rest = N // pe
            inv_rest = pow(rest, -1, pe)

            def crt_lift(val_pe):
                return (1 + ((val_pe - 1) * inv_rest % pe) * rest) % N

            if p == 2:
                if e == 1:
                    continue
                elif e == 2:
                    g = crt_lift(3)
                    self.dims.append(2)
                    res = [r for r in res] + [(r * g) % N for r in res]
                    conds = [c for c in conds] + [c * 4 for c in conds]
                    parities = [par for par in parities] + [-par for par in parities]
                else:
                    m2 = 1 << (e - 2)
                    g_neg = crt_lift(pe - 1)
                    g_5 = crt_lift(5)
                    p5 = [1] * m2
                    cur = 1
                    for b in range(1, m2):
                        cur = (cur * g_5) % N
                        p5[b] = cur
                    self.dims.append(2)
                    self.dims.append(m2)
                    new_res = []
                    new_conds = []
                    new_par = []
                    for r0, c0, par0 in zip(res, conds, parities):
                        for u in (0, 1):
                            ru = r0 if u == 0 else (r0 * g_neg) % N
                            pu = par0 if u == 0 else -par0
                            for v in range(m2):
                                new_res.append((ru * p5[v]) % N)
                                if v == 0:
                                    q2 = 1 if u == 0 else 4
                                else:
                                    tz = (v & -v).bit_length() - 1
                                    q2 = 1 << (e - tz)
                                new_conds.append(c0 * q2)
                                new_par.append(pu)
                    res, conds, parities = new_res, new_conds, new_par
            else:
                g_pe = primitive_root_prime_power(p, e, spf)
                g = crt_lift(g_pe)
                ord_pe = (p - 1) * (p ** (e - 1))
                pg = [1] * ord_pe
                cur = 1
                for j in range(1, ord_pe):
                    cur = (cur * g) % N
                    pg[j] = cur
                q_pe = [1] * ord_pe
                for j in range(1, ord_pe):
                    t = 0
                    tmp = j
                    while tmp % p == 0:
                        tmp //= p
                        t += 1
                    q_pe[j] = p ** (e - t)
                self.dims.append(ord_pe)
                new_res = []
                new_conds = []
                new_par = []
                for r0, c0, par0 in zip(res, conds, parities):
                    for j in range(ord_pe):
                        new_res.append((r0 * pg[j]) % N)
                        new_conds.append(c0 * q_pe[j])
                        new_par.append(par0 if (j & 1) == 0 else -par0)
                res, conds, parities = new_res, new_conds, new_par

        self.phi_N = len(res)
        self.res = res
        self.conds = conds
        self.parities = parities
        self.pos_of_x = [-1] * N
        for idx, x in enumerate(res):
            self.pos_of_x[x] = idx

    def _md_dft(self, buf, inverse=False):
        """Multi-dimensional unnormalized DFT along self.dims (fast d==2 inline path)."""
        total = self.phi_N
        data = list(buf)
        stride = total
        for d in self.dims:
            stride //= d
            block = stride * d
            if d == 2:
                for base in range(0, total, block):
                    b2 = base + stride
                    for off in range(stride):
                        u = data[base + off]
                        v = data[b2 + off]
                        data[base + off] = u + v
                        data[b2 + off] = u - v
            elif stride == 1:
                for base in range(0, total, block):
                    data[base:base + d] = dft_1d(data[base:base + d], inverse=inverse)
            else:
                for base in range(0, total, block):
                    for off in range(stride):
                        slice_in = [data[base + off + j * stride] for j in range(d)]
                        slice_out = dft_1d(slice_in, inverse=inverse)
                        for j in range(d):
                            data[base + off + j * stride] = slice_out[j]
        return data

    def transform_real_conj(self, f_by_x):
        """Exact sum_{x in G_N} f(x) conj(chi_k(x)) for real f (uses 2x real-packing on 2^k)."""
        if self.is_pow2_ge8:
            m2 = self.phi_N >> 1
            res = self.res
            z = [complex(f_by_x[res[b]], f_by_x[res[m2 + b]]) for b in range(m2)]
            radix2_fft(z, inverse=False)
            out = [0j] * self.phi_N
            # Unpack Z[v] = X0[v] + i*X1[v] using conjugate symmetry of real X0, X1
            z0 = z[0]
            x0_0 = complex(z0.real, 0.0)
            x1_0 = complex(z0.imag, 0.0)
            out[0] = x0_0 + x1_0
            out[m2] = x0_0 - x1_0
            for v in range(1, m2):
                zv = z[v]
                zmv_c = z[m2 - v].conjugate()
                x0 = 0.5 * (zv + zmv_c)
                x1 = -0.5j * (zv - zmv_c)
                out[v] = x0 + x1
                out[m2 + v] = x0 - x1
            return out
        buf = [complex(f_by_x[x], 0.0) for x in self.res]
        return self._md_dft(buf, inverse=False)

    def transform_conj(self, f_by_x):
        return self.transform_real_conj(f_by_x)

    def transform_pos(self, f_by_x):
        """Compute sum_{x in G_N} f(x) chi_k(x) for real f."""
        if self.is_pow2_ge8:
            # For real f, sum f(x) chi_k(x) == conj(sum f(x) conj(chi_k(x)))
            return [c.conjugate() for c in self.transform_real_conj(f_by_x)]
        buf = [complex(f_by_x[x], 0.0) for x in self.res]
        return self._md_dft(buf, inverse=True)

    def inverse_from_conj(self, g_hat):
        """Compute (1/phi(N)) sum_k g_hat[k] chi_k(x) indexed by multi-index."""
        out = self._md_dft(g_hat, inverse=True)
        inv_phi = 1.0 / self.phi_N
        return [v * inv_phi for v in out]


# --- Exact Symmetric Tridiagonal QL & In-Place Reorthogonalized Lanczos ---

def tridiag_eigvals(diag, offdiag):
    """Wilkinson-shifted implicit QL eigenvalues of symmetric tridiagonal matrix."""
    n = len(diag)
    if n == 0:
        return []
    if n == 1:
        return [diag[0]]
    d = list(diag)
    e = list(offdiag) + [0.0]
    for l in range(n):
        it = 0
        while True:
            m = l
            while m < n - 1:
                dd = abs(d[m]) + abs(d[m + 1])
                if abs(e[m]) <= 1e-15 * dd:
                    break
                m += 1
            if m == l:
                break
            it += 1
            if it > 60:
                break
            g = (d[l + 1] - d[l]) / (2.0 * e[l])
            r = math.hypot(g, 1.0)
            g = d[m] - d[l] + e[l] / (g + math.copysign(r, g))
            s = 1.0
            c = 1.0
            p = 0.0
            for i in range(m - 1, l - 1, -1):
                f = s * e[i]
                b = c * e[i]
                r = math.hypot(f, g)
                e[i + 1] = r
                if r == 0.0:
                    d[i + 1] -= p
                    e[m] = 0.0
                    break
                s = f / r
                c = g / r
                g = d[i + 1] - p
                r = (d[i] - g) * s + 2.0 * c * b
                p = s * r
                d[i + 1] = g + p
                g = c * r - b
            else:
                d[l] -= p
                e[l] = g
                e[m] = 0.0
    d.sort()
    return d


def dense_sym_eigvals(mat):
    """Exact eigenvalues of small dense symmetric matrix via Householder + QL."""
    n = len(mat)
    if n == 0:
        return []
    a = [list(row) for row in mat]
    d = [0.0] * n
    e = [0.0] * n
    for i in range(n - 1, 0, -1):
        l = i - 1
        h = 0.0
        scale = sum(abs(a[i][k]) for k in range(l + 1))
        if scale == 0.0 or l == 0:
            e[i] = a[i][l]
        else:
            inv_s = 1.0 / scale
            for k in range(l + 1):
                a[i][k] *= inv_s
                h += a[i][k] * a[i][k]
            f = a[i][l]
            g = -math.copysign(math.sqrt(h), f)
            e[i] = scale * g
            h -= f * g
            a[i][l] = f - g
            f = 0.0
            for j in range(l + 1):
                g = 0.0
                for k in range(j + 1):
                    g += a[j][k] * a[i][k]
                for k in range(j + 1, l + 1):
                    g += a[k][j] * a[i][k]
                e[j] = g / h
                f += e[j] * a[i][j]
            hh = f / (h + h)
            for j in range(l + 1):
                f = a[i][j]
                g = e[j] - hh * f
                e[j] = g
                for k in range(j + 1):
                    a[j][k] -= f * e[k] + g * a[i][k]
        d[i] = h
    for i in range(n):
        d[i] = a[i][i]
    return tridiag_eigvals(d, e[1:])


def lanczos_extremal(n, matvec, max_steps=40, tol=1e-9, need_min=True, v0=None):
    """Deterministic 3-term Lanczos for extremal eigenvalues (Paige-accurate, low-alloc)."""
    if n == 0:
        return 0.0, 0.0
    if v0 is None:
        v = [math.cos(0.731 * i + 0.19) + 0.37 * math.sin(1.413 * i) for i in range(n)]
    else:
        v = list(v0)
    inv_nrm = 1.0 / math.sqrt(dot_prod(v, v))
    for i in range(n):
        v[i] *= inv_nrm
    v_prev = [0.0] * n
    alphas = []
    betas = []
    b = 0.0
    prev_min = None
    prev_max = None
    steps = min(max_steps, n)
    check_start = 8 if not need_min else 14
    check_stride = 3

    for k in range(steps):
        w = matvec(v)
        if k > 0:
            for i in range(n):
                w[i] -= b * v_prev[i]
        a = dot_prod(w, v)
        alphas.append(a)
        for i in range(n):
            w[i] -= a * v[i]
        b = math.sqrt(dot_prod(w, w))
        if b < 1e-14 or k == steps - 1:
            eigs = tridiag_eigvals(alphas, betas)
            return eigs[0], eigs[-1]
        betas.append(b)
        v_prev = v
        inv_b = 1.0 / b
        v = [wi * inv_b for wi in w]

        if (k + 1) >= check_start and (k + 1 - check_start) % check_stride == 0:
            eigs = tridiag_eigvals(alphas, betas[:-1])
            cur_min, cur_max = eigs[0], eigs[-1]
            if prev_max is not None:
                ok_max = abs(cur_max - prev_max) <= tol * max(1.0, abs(cur_max))
                ok_min = (not need_min) or (abs(cur_min - prev_min) <= tol * max(1.0, abs(cur_min)))
                if ok_max and ok_min:
                    return cur_min, cur_max
            prev_min, prev_max = cur_min, cur_max

    eigs = tridiag_eigvals(alphas, betas[:-1])
    return eigs[0], eigs[-1]


# --- Bilinear Pair Correlations ---

def pair_corr(N, f, g, W, cop_mask=None, weight_fn=None):
    """Compute G_W^{(w)}(f, g) (or coprime version if cop_mask provided)."""
    s = 0.0
    if cop_mask is None and weight_fn is None:
        for x in range(1, N):
            wx = W[x]
            if wx != 0.0:
                s += wx * f[x] * g[N - x]
    elif cop_mask is not None and weight_fn is None:
        for x in range(1, N):
            if cop_mask[x]:
                wx = W[x]
                if wx != 0.0:
                    s += wx * f[x] * g[N - x]
    elif cop_mask is None and weight_fn is not None:
        for x in range(1, N):
            wx = W[x]
            if wx != 0.0:
                s += wx * weight_fn(x, N - x) * f[x] * g[N - x]
    else:
        for x in range(1, N):
            if cop_mask[x]:
                wx = W[x]
                if wx != 0.0:
                    s += wx * weight_fn(x, N - x) * f[x] * g[N - x]
    return s


def phi_prod_small_d(d, n, phi_tbl, small_primes):
    """Exact phi(d*n) for squarefree small d <= 20."""
    val = phi_tbl[n] * d
    for p in small_primes:
        if p > d:
            break
        if d % p == 0 and n % p != 0:
            val = (val // p) * (p - 1)
    return val


# =============================================================================
# CERT 1: EXACT ALGEBRAIC IDENTITIES, NON-COPRIME GAP & HARD-WINDOW LEAKS
# =============================================================================

def run_cert1(sv):
    print("=" * 78)
    print("CERT 1: EXACT ALGEBRAIC IDENTITIES, NON-COPRIME GAP & HARD-WINDOW LEAKS")
    print("=" * 78)
    Lam = sv["Lam"]
    lam = sv["lam"]
    mu = sv["mu"]
    is_prime = sv["is_prime"]
    spf = sv["spf"]
    phi = sv["phi"]
    log_tbl = sv["log"]

    odd3_cases = [3 * 5 * 7, 3 * 7 * 97, 11 * 13 * 17, 3 * 43 * 127, 17 * 19 * 23]
    odd5_cases = [2 * 3 * 5 * 7 * 11, 2 * 3 * 5 * 7 * 13, 3 * 5 * 7 * 11 * 13, 5 * 7 * 11 * 13 * 17]
    max_odd3 = 0.0
    max_odd5 = 0.0
    for cases, is_five in ((odd3_cases, False), (odd5_cases, True)):
        for x in cases:
            pfs = [p for p, _ in factorize(x, spf)]
            assert len(pfs) == (5 if is_five else 3)
            divs = [1]
            for p in pfs:
                divs = divs + [d * p for d in divs]
            z = math.sqrt(x)
            lh0_val = 0.0
            for d in divs:
                if d > z:
                    lh0_val -= mu[d] * math.log(d / z)
            if is_five:
                max_odd5 = max(max_odd5, abs(lh0_val))
            else:
                max_odd3 = max(max_odd3, abs(lh0_val))
    print(f"  Odd-Omega exact vanishing at Z=sqrt(x): max|LH0(3-prime)|={max_odd3:.2e}, max|LH0(5-prime)|={max_odd5:.2e}")
    assert max_odd3 < 1e-12 and max_odd5 < 1e-12

    centers = [2038, 2310, 4078, 4096, 16384]
    small_primes = [2, 3, 5, 7, 11, 13, 17, 19]
    print(f"  Wc constants: W0={W0_WC:.8f}, int(psi)={IPSI_WC:.8f}, kappa={KAPPA_WC:.8f} (< C2={C2_TWIN:.8f})")
    assert abs(W0_WC - 0.31473467) < 1e-6
    assert abs(KAPPA_WC - 0.51264901) < 1e-6
    assert KAPPA_WC < C2_TWIN

    cert1_rows = {}
    for N in centers:
        L = math.log(N)
        S_N = singular_series(N, spf)
        M0 = S_N * W0_WC * N
        cop = coprime_mask(N, spf)
        Wc, _ = build_window_arrays(N, "Wc")
        W1, _ = build_window_arrays(N, "W1")
        WI, _ = build_window_arrays(N, "WI")

        Z = N ** 0.5005
        Lam_Z, LH0, selberg_err = compute_LamZ_LH0(N, Z, sv, verify_direct=True)
        assert selberg_err < 1e-11

        U1 = int(N ** (9.0 / 40.0))
        aU1 = compute_aU(N, U1, mu)
        Lam_II = compute_LamII(N, U1, aU1, sv)
        Lam_ctrl = array("d", [Lam[x] - Lam_II[x] for x in range(N)])

        U5 = int(N ** (1.0 / 6.0))
        Y0 = int(N ** (1.0 / 3.0))
        Y = int(N ** 0.55)
        assert Y < DELTA_WC * N
        aU5 = compute_aU(N, U5, mu)
        T5, C2_2, h_rem, C5, C_I, g5, g_rem = compute_M5_parts(N, U5, Y0, Y, aU5, sv)

        G_LL = pair_corr(N, Lam, Lam, Wc)
        G_LL_cop = pair_corr(N, Lam, Lam, Wc, cop)
        nc_gap = G_LL - G_LL_cop
        p_bound = 2.0 * sum((log_tbl[p] ** 2) for p, _ in factorize(N, spf))
        assert 0.0 <= nc_gap <= p_bound + 1e-12
        assert nc_gap <= L * L + 1e-12
        if N in (2038, 4078):
            assert abs(nc_gap - Wc[N // 2] * (log_tbl[N // 2] ** 2)) < 1e-10
        elif N in (4096, 16384):
            assert abs(nc_gap - Wc[N // 2] * (log_tbl[2] ** 2)) < 1e-10
        elif N == 2310:
            assert abs(nc_gap) < 1e-12

        sv_rhs_Wc = (2.0 * pair_corr(N, Lam, Lam_Z, Wc, cop)
                     - pair_corr(N, Lam_Z, Lam_Z, Wc, cop)
                     + pair_corr(N, LH0, LH0, Wc, cop))
        err_sv_Wc = abs(G_LL_cop - sv_rhs_Wc) / M0
        G_LL_WI_cop = pair_corr(N, Lam, Lam, WI, cop)
        sv_rhs_WI = (2.0 * pair_corr(N, Lam, Lam_Z, WI, cop)
                     - pair_corr(N, Lam_Z, Lam_Z, WI, cop)
                     + pair_corr(N, LH0, LH0, WI, cop))
        err_sv_WI = abs(G_LL_WI_cop - sv_rhs_WI) / (S_N * N)

        m1_rhs_Wc = (2.0 * pair_corr(N, Lam, Lam_ctrl, Wc, cop)
                     - pair_corr(N, Lam_ctrl, Lam_ctrl, Wc, cop)
                     + pair_corr(N, Lam_II, Lam_II, Wc, cop))
        err_m1_Wc = abs(G_LL_cop - m1_rhs_Wc) / M0

        cross_rhs_Wc = (pair_corr(N, Lam, Lam_ctrl, Wc, cop)
                        + pair_corr(N, Lam_Z, Lam, Wc, cop)
                        - pair_corr(N, Lam_Z, Lam_ctrl, Wc, cop)
                        + pair_corr(N, LH0, Lam_II, Wc, cop))
        err_cross_Wc = abs(G_LL_cop - cross_rhs_Wc) / M0

        B_lim = (N - 1) // (U5 + 1)
        d_cop5 = [d for d in range(1, U5 + 1) if mu[d] and cop[d]]
        sum_Lam_B_raw = E_raw = 0.0
        for n in range(Y + 1, B_lim + 1):
            ln = Lam[n]
            if ln == 0.0:
                continue
            Ig = 0.0
            for m in range(U5 + 1, (N - 1) // n + 1):
                am = aU5[m]
                if am != 0.0:
                    x = m * n
                    wx = Wc[x]
                    if wx != 0.0:
                        Ig += am * wx * g5[N - x]
            Bn = (2.0 * N * W0_WC * sum(mu[d] / phi_prod_small_d(d, n, phi, small_primes) for d in d_cop5)) if cop[n] else 0.0
            sum_Lam_B_raw += ln * Bn
            E_raw -= ln * (Ig - Bn)
        err_m5_raw = abs(G_LL - ((pair_corr(N, C5, C5, Wc) - sum_Lam_B_raw) + E_raw)) / M0

        sum_Lam_B_set = E_set = 0.0
        for n in range(Y0 + 1, B_lim + 1):
            ln = Lam[n]
            if ln == 0.0:
                continue
            Ig = 0.0
            for m in range(U5 + 1, (N - 1) // n + 1):
                am = aU5[m]
                if am != 0.0:
                    x = m * n
                    wx = Wc[x]
                    if wx != 0.0:
                        Ig += am * wx * g_rem[N - x]
            Bn = (2.0 * N * W0_WC * sum(mu[d] / phi_prod_small_d(d, n, phi, small_primes) for d in d_cop5)) if cop[n] else 0.0
            sum_Lam_B_set += ln * Bn
            E_set -= ln * (Ig - Bn)
        err_m5_set = abs(G_LL - ((pair_corr(N, C_I, C_I, Wc) - sum_Lam_B_set) + E_set)) / M0
        assert max(err_sv_Wc, err_sv_WI, err_m1_Wc, err_cross_Wc, err_m5_raw, err_m5_set) < 1e-8

        # Hard-window W1 leaks
        G_LL_W1_cop = pair_corr(N, Lam, Lam, W1, cop)
        sv_rhs_W1 = (2.0 * pair_corr(N, Lam, Lam_Z, W1, cop)
                     - pair_corr(N, Lam_Z, Lam_Z, W1, cop)
                     + pair_corr(N, LH0, LH0, W1, cop))
        leak1_obs = G_LL_W1_cop - sv_rhs_W1
        leak1_exact = -2.0 * math.log(Z) * LH0[N - 1]
        assert abs(leak1_obs - leak1_exact) < 1e-9

        def w_evil_fn(x, y):
            return (1 + is_prime[x] * lam[y]) * (1 + lam[x] * is_prime[y])

        diff_hrem_Wc = pair_corr(N, h_rem, h_rem, Wc, None, w_evil_fn) - pair_corr(N, h_rem, h_rem, Wc)
        diff_hrem_W1 = pair_corr(N, h_rem, h_rem, W1, None, w_evil_fn) - pair_corr(N, h_rem, h_rem, W1)
        leak2_exact = 0.0
        for p in range(Y0 + 1, Y + 1):
            if is_prime[p]:
                q = N - p
                if not is_prime[q]:
                    leak2_exact -= 2.0 * log_tbl[p] * lam[q] * h_rem[q]
                elif Y0 < q <= Y:
                    leak2_exact -= log_tbl[p] * log_tbl[q]
        assert diff_hrem_Wc == 0.0
        assert abs(diff_hrem_W1 - leak2_exact) < 1e-8
        assert abs(diff_hrem_W1) > 50.0

        cert1_rows[N] = (selberg_err, nc_gap, leak1_obs, diff_hrem_W1)
        print(f"  N={N:5d}: selb={selberg_err:.1e} id_err={max(err_sv_Wc,err_m1_Wc,err_m5_set,err_cross_Wc):.1e} "
              f"nc_gap={nc_gap:6.2f} (<={L*L:6.1f}) leak1(W1)={leak1_obs:+7.3f} leak2(W1)={diff_hrem_W1:+7.2f} (Wc: 0.0)")
    return cert1_rows


# =============================================================================
# CERT 2: SIGNED BUCHSTAB-DICKMAN DDE, Li_2 CANCELLATION & eta=9/40 PINPOINT
# =============================================================================

def dilog(z):
    """Exact dilogarithm Li_2(z) for real z in [0, 1]."""
    if z <= 0.0:
        return 0.0
    if z == 1.0:
        return math.pi * math.pi / 6.0
    if z > 0.5:
        return math.pi * math.pi / 6.0 - math.log(z) * math.log(1.0 - z) - dilog(1.0 - z)
    s = 0.0
    zk = z
    for k in range(1, 80):
        term = zk / (k * k)
        s += term
        if term < 1e-17:
            break
        zk *= z
    return s


def run_cert2():
    print("\n" + "=" * 78)
    print("CERT 2: SIGNED BUCHSTAB-DICKMAN DDE, Li_2 CANCELLATION & eta=9/40 PINPOINT")
    print("=" * 78)

    M_STEP = 360
    h = 1.0 / M_STEP
    t_max = 12
    n_pts = t_max * M_STEP + 1

    rho = [0.0] * n_pts
    Flam = [0.0] * n_pts
    Fw = [0.0] * n_pts

    for i in range(0, M_STEP + 1):
        rho[i] = 1.0
    for i in range(M_STEP, 2 * M_STEP + 1):
        Flam[i] = -1.0
        Fw[i] = 1.0

    for k_int in range(1, t_max):
        i0 = k_int * M_STEP
        for j in range(M_STEP):
            i = i0 + j
            t = i * h
            t_mid = t + 0.5 * h
            t_nxt = t + h
            ip = i - M_STEP
            y0, y1 = rho[ip], rho[ip + 1]
            if k_int == 1:
                y_mid = 1.0
            else:
                yp0 = -rho[ip - M_STEP] / (ip * h)
                yp1 = -rho[ip + 1 - M_STEP] / ((ip + 1) * h)
                y_mid = 0.5 * (y0 + y1) + (h / 8.0) * (yp0 - yp1)
            rho[i + 1] = rho[i] + (h / 6.0) * (-y0 / t - 4.0 * y_mid / t_mid - y1 / t_nxt)

    for k_int in range(2, t_max):
        i0 = k_int * M_STEP
        for j in range(M_STEP):
            i = i0 + j
            t = i * h
            t_mid = t + 0.5 * h
            t_nxt = t + h
            ip = i - M_STEP
            fl0, fl1 = Flam[ip], Flam[ip + 1]
            fw0, fw1 = Fw[ip], Fw[ip + 1]
            if k_int == 2:
                fl_mid = -1.0
                fw_mid = 1.0
            else:
                u0m = ip * h - 1.0
                u1m = (ip + 1) * h - 1.0
                fl_mid = 0.5 * (fl0 + fl1) + (h / 8.0) * (-Flam[ip - M_STEP] / u0m + Flam[ip + 1 - M_STEP] / u1m)
                fw_mid = 0.5 * (fw0 + fw1) + (h / 8.0) * (Fw[ip - M_STEP] / u0m - Fw[ip + 1 - M_STEP] / u1m)
            Flam[i + 1] = Flam[i] + (h / 6.0) * (-fl0 / (t - 1.0) - 4.0 * fl_mid / (t_mid - 1.0) - fl1 / (t_nxt - 1.0))
            Fw[i + 1] = Fw[i] + (h / 6.0) * (fw0 / (t - 1.0) + 4.0 * fw_mid / (t_mid - 1.0) + fw1 / (t_nxt - 1.0))

    omega = [0.0] * n_pts
    omega_lam = [0.0] * n_pts
    for i in range(M_STEP, n_pts):
        t = i * h
        omega[i] = Fw[i] / t
        omega_lam[i] = Flam[i] / t

    max_dickman_err = max(abs(omega_lam[i] + rho[i - M_STEP] / (i * h)) for i in range(M_STEP, n_pts))
    assert max_dickman_err < 1e-9

    def integrate_grid(fn, a_idx, b_idx):
        m = b_idx - a_idx
        if m <= 0:
            return 0.0
        if m % 2 == 0:
            acc = fn(a_idx) + fn(b_idx)
            for j in range(1, m):
                acc += (4.0 if (j & 1) else 2.0) * fn(a_idx + j)
            return acc * h / 3.0
        if m == 1:
            return 0.5 * h * (fn(a_idx) + fn(b_idx))
        acc38 = (3.0 * h / 8.0) * (fn(a_idx) + 3.0 * fn(a_idx + 1) + 3.0 * fn(a_idx + 2) + fn(a_idx + 3))
        return acc38 if m == 3 else (acc38 + integrate_grid(fn, a_idx + 3, b_idx))

    def integrate_smooth_pieces(fn, s_idx, a_idx, b_idx):
        knots = {a_idx, b_idx}
        for k in range(1, t_max + 1):
            ki = k * M_STEP
            if a_idx < ki < b_idx:
                knots.add(ki)
            kj = s_idx - ki
            if a_idx < kj < b_idx:
                knots.add(kj)
        ks = sorted(knots)
        return sum(integrate_grid(fn, ks[i], ks[i + 1]) for i in range(len(ks) - 1))

    max_conv_err = 0.0
    for s_idx in range(2 * M_STEP, n_pts, M_STEP // 6):
        conv = integrate_smooth_pieces(lambda r_i, si=s_idx: omega_lam[r_i] * omega[si - r_i],
                                       s_idx, M_STEP, s_idx - M_STEP)
        err = abs(omega[s_idx] + omega_lam[s_idx] + conv)
        if err > max_conv_err:
            max_conv_err = err
    assert max_conv_err < 1e-7

    max_li2_err = 0.0
    for i in range(3 * M_STEP, 4 * M_STEP + 1, 10):
        a = i * h - 1.0
        exact = 1.0 - math.log(a) + 0.5 * (math.log(a) ** 2) + dilog(1.0 / a) - math.pi * math.pi / 12.0
        max_li2_err = max(max_li2_err, abs(rho[i - M_STEP] - exact))
    assert max_li2_err < 1e-9

    def compute_I_primal_dual(s_idx):
        half_idx = s_idx // 2
        s = s_idx * h
        ip = 0.5 * s * omega[s_idx] + integrate_smooth_pieces(
            lambda idx: omega_lam[idx] * (0.5 * s - idx * h) * omega[s_idx - idx],
            s_idx, M_STEP, half_idx
        )
        id_val = 1.0 - 0.5 * rho[s_idx - M_STEP] - integrate_smooth_pieces(
            lambda idx: omega[idx] * (0.5 * s - idx * h) * rho[s_idx - idx - M_STEP] / (s - idx * h),
            s_idx, M_STEP, half_idx
        )
        return ip, id_val

    max_cancel_err = 0.0
    max_primal_dual_err = 0.0
    for s_idx in range(2 * M_STEP, 4 * M_STEP + 1, 20):
        s = s_idx * h
        ip, id_val = compute_I_primal_dual(s_idx)
        closed = 0.5 + math.log(2.0 - 2.0 / s)
        max_cancel_err = max(max_cancel_err, abs(ip - closed), abs(id_val - closed))
        max_primal_dual_err = max(max_primal_dual_err, abs(ip - id_val))
    assert max_cancel_err < 1e-9 and max_primal_dual_err < 1e-9

    idx_40_9 = 1600
    I_40_9_p, _ = compute_I_primal_dual(idx_40_9)
    rho_31_9 = rho[idx_40_9 - M_STEP]
    eta_m1 = 9.0 / 40.0

    def inner_I4(a1):
        lo1, hi1 = (1.0 - a1) / 3.0, 0.5 - a1
        s1 = simpson_integrate(
            lambda a4: math.log(a4 / (1.0 - a1 - 2.0 * a4)) / (a4 * (1.0 - a1 - a4)), lo1, hi1, 48
        ) if hi1 > lo1 else 0.0
        lo2, hi2 = 0.5 - a1, min(0.5, 1.0 - 3.0 * a1)
        s2 = simpson_integrate(
            lambda a4: (1.0 - 2.0 * a4) * math.log((1.0 - 2.0 * a1 - a4) / a1) / (2.0 * a1 * a4 * (1.0 - a1 - a4)),
            lo2, hi2, 48
        ) if hi2 > lo2 else 0.0
        return s1 + s2

    I4_9_40 = -2.0 * simpson_integrate(inner_I4, eta_m1, 0.25, 48)
    I_from_4p = 0.5 + math.log(2.0 - 2.0 * eta_m1) + I4_9_40
    err_4p = abs(I_from_4p - I_40_9_p)
    e_mu_m1 = I_40_9_p * I_40_9_p
    e_cross_m1 = I_40_9_p * (1.0 - rho_31_9)
    e_m1_m1 = (1.0 - rho_31_9) ** 2
    assert err_4p < 1e-9
    assert abs(I_40_9_p - 0.937457170809) < 1e-9
    assert abs(e_mu_m1 - 0.878825947100) < 1e-9

    min_Ip = 1e9
    Ip_ratios = {}
    for s_idx in range(2 * M_STEP + 40, n_pts - 40, 40):
        I_m, _ = compute_I_primal_dual(s_idx - 20)
        I_p, _ = compute_I_primal_dual(s_idx + 20)
        Ip = (I_p - I_m) / (40.0 * h)
        if Ip < min_Ip:
            min_Ip = Ip
        if s_idx in (7 * M_STEP, 8 * M_STEP, 10 * M_STEP, 11 * M_STEP):
            Ip_ratios[s_idx // M_STEP] = Ip / rho[s_idx // 2]
    assert min_Ip > 0.0
    asymp_const = 0.5 * math.exp(-EULER_GAMMA)
    assert abs(Ip_ratios[10] - asymp_const) < 0.005

    print(f"  omega_lam == -rho(t-1)/t max err:          {max_dickman_err:.2e}")
    print(f"  omega + omega_lam + conv == 0 max err:     {max_conv_err:.2e}")
    print(f"  rho(s-1) Li_2 closed form [3,4] max err:   {max_li2_err:.2e}")
    print(f"  I(1/eta) == 1/2+log(2-2eta) [1/4,1/2] err: {max_cancel_err:.2e} (Delta_3 == 0 confirmed!)")
    print(f"  eta=9/40: I(40/9)={I_40_9_p:.12f}, 4-prime I4={I4_9_40:.12f} (diff={err_4p:.2e})")
    print(f"  eta=9/40: e_mu={e_mu_m1:.12f}, e_cross={e_cross_m1:.12f}, e_M1={e_m1_m1:.12f}, rho(31/9)={rho_31_9:.12f}")
    print(f"  Strict monotonicity min I'(s) on [2,12]:   {min_Ip:.6e} > 0; I'(10)/rho(5)={Ip_ratios[10]:.5f} (0.5e^-g={asymp_const:.5f})")


# =============================================================================
# CERT 3: EXACT (Z/NZ)^x OPERATOR DUALITY, kappa_W LAW & 1C SPECTRUM NEGATION
# =============================================================================

def verify_block_duality(N, M_lo, M_hi, R_lo, R_hi, sv, gfft, use_poly=False, coeff_fn=None):
    """Verify A = A_+ - A_-, B = A_+ + A_- and character-diagonal duality on a coprime block."""
    spf = sv["spf"]
    mu = sv["mu"]
    U = int(N ** (9.0 / 40.0))
    aU = compute_aU(N, U, mu)
    cop = coprime_mask(N, spf)
    R = [r for r in range(R_lo, R_hi + 1) if r < N and cop[r]]
    M_list = [m for m in range(M_lo, M_hi + 1) if m < N and cop[m]]
    nR = len(R)
    assert nR > 0 and len(M_list) > 0 and M_hi * R_hi < N

    def alpha_val(m):
        return coeff_fn(m) if coeff_fn is not None else aU[m]

    A_dir = [[0.0] * nR for _ in range(nR)]
    B_dir = [[0.0] * nR for _ in range(nR)]
    invN = 1.0 / N
    for i, r1 in enumerate(R):
        for j, r2 in enumerate(R):
            sa = sb = 0.0
            for m1 in M_list:
                a1 = alpha_val(m1)
                if a1 == 0.0:
                    continue
                x = m1 * r1
                y = N - x
                if y > 0 and y % r2 == 0:
                    m2 = y // r2
                    if M_lo <= m2 <= M_hi and cop[m2]:
                        w = W_poly(x * invN) if use_poly else 1.0
                        sa += a1 * alpha_val(m2) * w
                if x % r2 == 0:
                    m2 = x // r2
                    if M_lo <= m2 <= M_hi and cop[m2]:
                        w = W_poly(x * invN) if use_poly else 1.0
                        sb += a1 * alpha_val(m2) * w
            A_dir[i][j] = sa
            B_dir[i][j] = sb

    alpha_arr = [0.0] * N
    for m in M_list:
        val = alpha_val(m)
        if use_poly:
            val *= float(m)
        alpha_arr[m] = val
    a_hat = gfft.transform_pos(alpha_arr)
    phi_N = gfft.phi_N
    par = gfft.parities

    mult_A = [par[k] * (a_hat[k].real * a_hat[k].real + a_hat[k].imag * a_hat[k].imag) for k in range(phi_N)]
    mult_B = [(a_hat[k].real * a_hat[k].real + a_hat[k].imag * a_hat[k].imag) for k in range(phi_N)]
    g_A = gfft.inverse_from_conj(mult_A)
    g_B = gfft.inverse_from_conj(mult_B)

    if use_poly:
        alpha_half = [0.0] * N
        for m in M_list:
            alpha_half[m] = alpha_val(m) * math.sqrt(float(m))
        ah_hat = gfft.transform_pos(alpha_half)
        mult_Bh = [(ah_hat[k].real * ah_hat[k].real + ah_hat[k].imag * ah_hat[k].imag) for k in range(phi_N)]
        g_Bh = gfft.inverse_from_conj(mult_Bh)

    pos_x = gfft.pos_of_x
    r_inv = [pow(r, -1, N) for r in R]
    max_err_A = max_err_B = tr_A = tr_B = 0.0
    for i, r1 in enumerate(R):
        for j, r2 in enumerate(R):
            pz = pos_x[(r1 * r_inv[j]) % N]
            if not use_poly:
                a_spec = g_A[pz].real
                b_spec = g_B[pz].real
            else:
                fac1 = 4.0 * (r1 * invN) * (r2 * invN)
                a_spec = fac1 * g_A[pz].real
                fac_h = 4.0 * math.sqrt(float(r1) * float(r2)) * invN
                b_spec = fac_h * g_Bh[pz].real - fac1 * g_B[pz].real
            max_err_A = max(max_err_A, abs(A_dir[i][j] - a_spec))
            max_err_B = max(max_err_B, abs(B_dir[i][j] - b_spec))
            if i == j:
                tr_A += a_spec
                tr_B += b_spec

    tr_plus = 0.5 * (tr_B + tr_A)
    tr_minus = 0.5 * (tr_B - tr_A)
    tr_err = max(abs(tr_A), abs(tr_plus - 0.5 * tr_B), abs(tr_minus - 0.5 * tr_B))
    return A_dir, B_dir, max_err_A, max_err_B, tr_err, tr_B


def conductor_shell_breakdown(N, sv, gfft, W_kind, include_lamII=True):
    """Compute principal / mid / top conductor-shell sums for Lam, LH0 (and optionally Lam_II)."""
    spf = sv["spf"]
    mu = sv["mu"]
    Lam = sv["Lam"]
    cop = coprime_mask(N, spf)
    W, sW = build_window_arrays(N, W_kind)
    S_N = singular_series(N, spf)
    W0 = W0_WC if W_kind == "Wc" else (W0_POLY if W_kind == "Wpoly" else 1.0)
    norm = (S_N * W0 * N) if (N % 2 == 0) else (W0 * N)
    Z = N ** 0.5005
    _, LH0, _ = compute_LamZ_LH0(N, Z, sv)

    targets = [("Lam", Lam), ("LH0", LH0)]
    if include_lamII:
        U1 = int(N ** (9.0 / 40.0))
        aU1 = compute_aU(N, U1, mu)
        targets.append(("LamII", compute_LamII(N, U1, aU1, sv)))

    q_cut = N ** 0.75
    conds = gfft.conds
    par = gfft.parities
    phi_N = gfft.phi_N
    inv_den = 1.0 / (phi_N * norm)

    out = {}
    for name, arr in targets:
        f_w = [sW[x] * arr[x] if cop[x] else 0.0 for x in range(N)]
        f_hat = gfft.transform_real_conj(f_w)
        s_q1 = s_mid = s_top = 0.0
        for k in range(phi_N):
            c = f_hat[k]
            m2 = par[k] * (c.real * c.real + c.imag * c.imag)
            q = conds[k]
            if q == 1:
                s_q1 += m2
            elif q <= q_cut:
                s_mid += m2
            else:
                s_top += m2
        s_q1 *= inv_den
        s_mid *= inv_den
        s_top *= inv_den
        direct = pair_corr(N, arr, arr, W, cop) / norm
        planch_err = abs((s_q1 + s_mid + s_top) - direct)
        out[name] = (s_q1, s_mid, s_top, direct, planch_err)
    return out


def run_cert3(sv):
    print("\n" + "=" * 78)
    print("CERT 3: EXACT (Z/NZ)^x OPERATOR DUALITY, kappa_W LAW & 1C SPECTRUM NEGATION")
    print("=" * 78)
    spf = sv["spf"]
    mu = sv["mu"]

    duality_boxes = [
        (2038, 11, 20, 11, 95),
        (2310, 11, 20, 11, 100),
        (4078, 7, 12, 7, 330),
        (4096, 7, 12, 7, 339),
    ]
    gfft_cache = {}
    for N, ml, mh, rl, rh in duality_boxes:
        gfft = GroupFFT(N, spf)
        gfft_cache[N] = gfft
        A1, _, eA1, eB1, tr1, trB1 = verify_block_duality(N, ml, mh, rl, rh, sv, gfft, use_poly=False)
        Ap, _, eAp, eBp, trp, trBp = verify_block_duality(N, ml, mh, rl, rh, sv, gfft, use_poly=True)
        assert max(abs(v) for row in A1 for v in row) > 0.0
        assert max(eA1, eB1, eAp, eBp) < 1e-12
        assert max(tr1 / trB1, trp / trBp) < 1e-12
        print(f"  Duality N={N:4d} M=[{ml},{mh}] R=[{rl},{rh}]: "
              f"W1 err=({eA1:.1e},{eB1:.1e}) Wpoly err=({eAp:.1e},{eBp:.1e}) tr_rel={max(tr1/trB1,trp/trBp):.1e}")

    for N, p_half in ((2038, 1019), (4078, 2039)):
        gfft = gfft_cache[N]
        assert p_half % 4 == 3
        cop = coprime_mask(N, spf)

        def leg_chi(m, p=p_half):
            return 1 if pow(m % p, (p - 1) // 2, p) == 1 else -1

        f_mu2 = [0.0] * N
        f_1c = [0.0] * N
        for m in range(11, 41):
            if cop[m] and mu[m] != 0:
                f_mu2[m] = 1.0
                f_1c[m] = float(leg_chi(m))
        h_mu2 = gfft.transform_real_conj(f_mu2)
        h_1c = gfft.transform_real_conj(f_1c)
        k_max_mu2 = max(range(gfft.phi_N), key=lambda k: abs(h_mu2[k]))
        k_max_1c = max(range(gfft.phi_N), key=lambda k: abs(h_1c[k]))
        assert gfft.conds[k_max_mu2] == 1 and gfft.conds[k_max_1c] == p_half
        assert abs(abs(h_mu2[k_max_mu2]) - abs(h_1c[k_max_1c])) < 1e-12
        assert gfft.parities[k_max_1c] == -1

        if N == 4078:
            A_mu2, _, _, _, _, _ = verify_block_duality(
                N, 101, 200, 11, 20, sv, gfft, use_poly=False,
                coeff_fn=lambda m: 1.0 if mu[m] != 0 else 0.0
            )
            A_1c, _, _, _, _, _ = verify_block_duality(
                N, 101, 200, 11, 20, sv, gfft, use_poly=False,
                coeff_fn=lambda m: float(leg_chi(m)) if mu[m] != 0 else 0.0
            )
            eig_mu2 = dense_sym_eigvals(A_mu2)
            eig_1c = dense_sym_eigvals(A_1c)
            neg_err = max(abs(a + b) for a, b in zip(eig_mu2, reversed(eig_1c)))
            assert neg_err < 1e-12
            print(f"  1C N={N} (q={p_half}==3 mod 4): peak shifts q=1 -> q={p_half} (parity -1); "
                  f"eig(mu^2)=[{eig_mu2[0]:+.4f},{eig_mu2[-1]:+.4f}] vs eig(1C)=[{eig_1c[0]:+.4f},{eig_1c[-1]:+.4f}] (neg_err={neg_err:.1e})")
        else:
            print(f"  1C N={N} (q={p_half}==3 mod 4): peak shifts q=1 -> q={p_half} (parity -1), |hat|={abs(h_1c[k_max_1c]):.2f}")

    gfft_cache[16384] = GroupFFT(16384, spf)
    for N in (2038, 2310, 4096, 16384):
        gfft = gfft_cache[N]
        res_W1 = conductor_shell_breakdown(N, sv, gfft, "W1", include_lamII=True)
        res_Wc = conductor_shell_breakdown(N, sv, gfft, "Wc", include_lamII=True)
        for res in (res_W1, res_Wc):
            for name in ("Lam", "LH0", "LamII"):
                assert res[name][4] < 1e-8
        top_W1 = res_W1["Lam"][2]
        top_Wc = res_Wc["Lam"][2]
        if N in (2038, 4096, 16384):
            assert top_W1 < -0.35 and top_Wc > 0.15
        print(f"  Shells N={N:5d}: Lam_top(W1)={top_W1:+.4f} -> Lam_top(Wc)={top_Wc:+.4f} (flip!), "
              f"LH0_top(Wc)={res_Wc['LH0'][2]:+.4f}, planch<={max(res_W1['Lam'][4], res_Wc['Lam'][4]):.1e}")


# =============================================================================
# CERT 4: STANDARD CENTERS, 5 ODD CONTROLS & SIX-ADVERSARY SEPARATION MATRIX
# =============================================================================

def centered_m5_stats(N, U, Y, sv, W_kind="Wpoly", cop_n=True):
    """Fast centered M5 statistics across TRUE, w_-, w_+, w_evil, w_evil^(U)."""
    spf = sv["spf"]
    mu = sv["mu"]
    lam = sv["lam"]
    Lam = sv["Lam"]
    is_prime = sv["is_prime"]
    phi = sv["phi"]
    cop = coprime_mask(N, spf)
    W, _ = build_window_arrays(N, W_kind)
    W0 = W0_POLY if W_kind == "Wpoly" else W0_WC
    S_N = singular_series(N, spf)
    M0 = S_N * W0 * N
    L = math.log(N)
    unit = (N / L) ** 2

    aU = compute_aU(N, U, mu)
    T = array("d", [0.0]) * N
    B_lim = (N - 1) // (U + 1)
    for r in range(Y + 1, B_lim + 1):
        lr = Lam[r]
        if lr != 0.0:
            for m in range(U + 1, (N - 1) // r + 1):
                am = aU[m]
                if am != 0.0:
                    T[m * r] -= am * lr
    g = array("d", [2.0 * Lam[x] - T[x] for x in range(N)])

    rough = bytearray(N)
    rough[1] = 1
    for x in range(2, N):
        if spf[x] > U:
            rough[x] = 1

    # Pre-filter nonzero a_U(m) up to (N-1)//(Y+1) for fast inner loops
    max_m = (N - 1) // (Y + 1)
    m_entries = [(m, aU[m], lam[m], rough[m]) for m in range(U + 1, max_m + 1) if aU[m] != 0.0]

    small_primes = [2, 3, 5, 7, 11, 13, 17, 19]
    d_cop = [d for d in range(1, U + 1) if mu[d] and cop[d]]

    E_tr = E_wm = E_wp = E_ev = E_evU = 0.0
    V_tr = V_wm = V_wp = V_ev = V_evU = 0.0
    Vp_tr = Vp_wm = Vp_wp = Vp_ev = Vp_evU = 0.0
    Vo_tr = Vo_wm = Vo_wp = Vo_ev = Vo_evU = 0.0
    Ve_tr = Ve_wm = Ve_wp = Ve_ev = Ve_evU = 0.0

    for n in range(Y + 1, B_lim + 1):
        if cop_n and not cop[n]:
            continue
        ig_tr = ig_lam = ig_ev = ig_evU = 0.0
        ln_lam = lam[n]
        n_rough = rough[n]
        m_hi = (N - 1) // n
        for m, am, lm, rm in m_entries:
            if m > m_hi:
                break
            x = m * n
            wx = W[x]
            if wx == 0.0:
                continue
            y = N - x
            gy = g[y]
            if gy == 0.0:
                continue
            base = am * wx * gy
            ig_tr += base
            lx = lm * ln_lam
            ll = lx * lam[y]
            ig_lam += base * ll
            if is_prime[y]:
                ig_ev += base * (1 + lx)
            else:
                ig_ev += base
            if n_rough and rm and rough[y]:
                ig_evU += base * (1 - ll)
            else:
                ig_evU += base

        if cop[n]:
            sd = 0.0
            for d in d_cop:
                sd += mu[d] / phi_prod_small_d(d, n, phi, small_primes)
            Bn = 2.0 * N * W0 * sd
        else:
            Bn = 0.0

        d_tr = ig_tr - Bn
        d_wm = (ig_tr - ig_lam) - Bn
        d_wp = (ig_tr + ig_lam) - Bn
        d_ev = ig_ev - Bn
        d_evU = ig_evU - Bn

        Ln = Lam[n]
        if Ln != 0.0:
            E_tr += Ln * d_tr
            E_wm += Ln * d_wm
            E_wp += Ln * d_wp
            E_ev += Ln * d_ev
            E_evU += Ln * d_evU

        is_odd = (ln_lam == -1)
        s = n * d_tr * d_tr
        V_tr += s
        if d_tr > 0.0:
            Vp_tr += s
            if is_odd:
                Vo_tr += s
            else:
                Ve_tr += s
        s = n * d_wm * d_wm
        V_wm += s
        if d_wm > 0.0:
            Vp_wm += s
            if is_odd:
                Vo_wm += s
            else:
                Ve_wm += s
        s = n * d_wp * d_wp
        V_wp += s
        if d_wp > 0.0:
            Vp_wp += s
            if is_odd:
                Vo_wp += s
            else:
                Ve_wp += s
        s = n * d_ev * d_ev
        V_ev += s
        if d_ev > 0.0:
            Vp_ev += s
            if is_odd:
                Vo_ev += s
            else:
                Ve_ev += s
        s = n * d_evU * d_evU
        V_evU += s
        if d_evU > 0.0:
            Vp_evU += s
            if is_odd:
                Vo_evU += s
            else:
                Ve_evU += s

    def pack(e_v, v_v, vp_v, vo_v, ve_v):
        return {
            "E_M0": e_v / M0,
            "V_u": v_v / unit,
            "Vp_u": vp_v / unit,
            "Vp_ratio": vp_v / v_v if v_v > 0 else 0.0,
            "Vp_odd_ratio": vo_v / v_v if v_v > 0 else 0.0,
            "Vp_even_ratio": ve_v / v_v if v_v > 0 else 0.0,
        }

    return {
        "TRUE": pack(E_tr, V_tr, Vp_tr, Vo_tr, Ve_tr),
        "w_-": pack(E_wm, V_wm, Vp_wm, Vo_wm, Ve_wm),
        "w_+": pack(E_wp, V_wp, Vp_wp, Vo_wp, Ve_wp),
        "w_evil": pack(E_ev, V_ev, Vp_ev, Vo_ev, Ve_ev),
        "w_evil_U": pack(E_evU, V_evU, Vp_evU, Vo_evU, Ve_evU),
    }


def run_cert4(sv):
    print("\n" + "=" * 78)
    print("CERT 4: STANDARD CENTERS, 5 ODD CONTROLS & SIX-ADVERSARY MATRIX")
    print("=" * 78)
    spf = sv["spf"]
    mu = sv["mu"]
    lam = sv["lam"]
    Lam = sv["Lam"]
    is_prime = sv["is_prime"]
    phi = sv["phi"]
    small_primes = [2, 3, 5, 7, 11, 13, 17, 19]

    for N in (95, 105, 121, 1001, 1019):
        assert singular_series(N, spf) == 0.0
        Wc, _ = build_window_arrays(N, "Wc")
        rP_W1 = sum(1 for x in range(2, N) if is_prime[x] and is_prime[N - x])
        rP_Wc = sum(1 for x in range(2, N) if Wc[x] > 0.0 and is_prime[x] and is_prime[N - x])
        assert rP_Wc == 0
        gfft = GroupFFT(N, spf)
        sh = conductor_shell_breakdown(N, sv, gfft, "Wc", include_lamII=False)
        q1_lam, _, top_lam, dir_lam, perr = sh["Lam"]
        assert perr < 1e-10 and top_lam < -0.45
        print(f"  Odd control N={N:4d}: S(N)=0, rP(W1)={rP_W1}, rP(Wc)={rP_Wc}, "
              f"Lam(q1={q1_lam:+.3f}, top={top_lam:+.3f}, tot={dir_lam:+.4f}, planch={perr:.1e})")

    for N in (2038, 2310, 4096, 16384):
        S_N = singular_series(N, spf)
        M0 = S_N * W0_WC * N
        cop = coprime_mask(N, spf)
        Wc, _ = build_window_arrays(N, "Wc")
        Z = N ** 0.5005
        _, LH0, _ = compute_LamZ_LH0(N, Z, sv)

        U1 = int(N ** (9.0 / 40.0))
        aU1 = compute_aU(N, U1, mu)
        Lam_II = compute_LamII(N, U1, aU1, sv)

        U5 = int(N ** (1.0 / 6.0))
        Y0 = int(N ** (1.0 / 3.0))
        Y = int(N ** 0.55)
        aU5 = compute_aU(N, U5, mu)
        _, _, h_rem, _, C_I, _, g_rem = compute_M5_parts(N, U5, Y0, Y, aU5, sv)

        B_lim = (N - 1) // (U5 + 1)
        K_CS = sum((Lam[n] ** 2) / n for n in range(Y0 + 1, B_lim + 1))
        V_CS = (M0 * M0) / K_CS

        def w_m(x, y):
            return 1 - lam[x] * lam[y]

        def w_p(x, y):
            return 1 + lam[x] * lam[y]

        def w_ev(x, y):
            return (1 + is_prime[x] * lam[y]) * (1 + lam[x] * is_prime[y])

        def w_evU(x, y):
            rx = 1 if (x == 1 or spf[x] > U1) else 0
            ry = 1 if (y == 1 or spf[y] > U1) else 0
            return 1 - rx * ry * lam[x] * lam[y]

        Lam_c3 = array("d", Lam)
        for p in range(N // 2, N):
            if is_prime[p] and is_prime[N - p]:
                Lam_c3[p] = 0.0

        m1_tr = pair_corr(N, Lam_II, Lam_II, Wc, cop) / M0
        m1_ev = pair_corr(N, Lam_II, Lam_II, Wc, cop, w_ev) / M0
        hrem_tr = pair_corr(N, h_rem, h_rem, Wc) / M0
        hrem_ev = pair_corr(N, h_rem, h_rem, Wc, None, w_ev) / M0
        assert m1_ev == m1_tr and hrem_ev == hrem_tr

        V_tr = V_wm = V_wp = V_c3 = E_tr = E_c3 = 0.0
        g_rem_c3 = array("d", [Lam_c3[x] + C_I[x] for x in range(N)])
        d_cop5 = [d for d in range(1, U5 + 1) if mu[d] and cop[d]]
        for n in range(Y0 + 1, B_lim + 1):
            ig_tr = ig_lam = ig_c3 = 0.0
            for m in range(U5 + 1, (N - 1) // n + 1):
                am = aU5[m]
                if am == 0.0:
                    continue
                x = m * n
                wx = Wc[x]
                if wx == 0.0:
                    continue
                y = N - x
                val = am * wx * g_rem[y]
                ig_tr += val
                ig_lam += val * lam[x] * lam[y]
                ig_c3 += am * wx * g_rem_c3[y]
            Bn = (2.0 * N * W0_WC * sum(mu[d] / phi_prod_small_d(d, n, phi, small_primes) for d in d_cop5)) if cop[n] else 0.0
            d_tr = ig_tr - Bn
            d_wm = (ig_tr - ig_lam) - Bn
            d_wp = (ig_tr + ig_lam) - Bn
            d_c3 = ig_c3 - Bn
            V_tr += n * d_tr * d_tr
            V_wm += n * d_wm * d_wm
            V_wp += n * d_wp * d_wp
            V_c3 += n * d_c3 * d_c3
            E_tr -= Lam[n] * d_tr
            E_c3 -= Lam_c3[n] * d_c3

        assert V_c3 == V_tr and E_c3 == E_tr
        Rmu_tr = pair_corr(N, LH0, LH0, Wc, cop) / M0
        Rmu_wm = pair_corr(N, LH0, LH0, Wc, cop, w_m) / M0
        Rmu_wp = pair_corr(N, LH0, LH0, Wc, cop, w_p) / M0
        Rmu_ev = pair_corr(N, LH0, LH0, Wc, cop, w_ev) / M0
        Rmu_evU = pair_corr(N, LH0, LH0, Wc, cop, w_evU) / M0
        assert Rmu_wp > 0.40 and V_wp / V_CS > 2.5
        if N in (2038, 4096, 16384):
            assert V_wp / V_CS > 50.0
        print(f"  Std N={N:5d}: Rmu(TR/w-/w+/ev/evU)=({Rmu_tr:+.3f},{Rmu_wm:+.3f},{Rmu_wp:+.3f},{Rmu_ev:+.3f},{Rmu_evU:+.3f}) "
              f"V/V_CS(TR/w+)={(V_tr/V_CS):.1f}/{(V_wp/V_CS):.1f} w_evil=0.0 C3_inv=0.0")

    for N in (4078, 4096, 16384):
        st = centered_m5_stats(N, int(N ** 0.16), int(N ** 0.54), sv, "Wpoly", cop_n=True)
        r_fail = st["w_+"]["Vp_u"] / st["w_-"]["Vp_u"]
        odd_wm = st["w_-"]["Vp_odd_ratio"]
        odd_wp = st["w_+"]["Vp_odd_ratio"]
        even_wp = st["w_+"]["Vp_even_ratio"]
        assert 0.90 <= r_fail <= 1.25 and odd_wm > 0.55 and odd_wp < 0.04 and even_wp > 0.60
        print(f"  M5+ std N={N:5d}: Vp(w+)/Vp(w-)={r_fail:.3f} (fails w+!) | "
              f"Odd-Omega swap: w-={odd_wm:.4f}, w+={odd_wp:.4f}, even(w+)={even_wp:.4f}")


# =============================================================================
# SECTION 5: BLIND UNBLINDING ON ALL 4 FROZEN HELD-OUT CENTERS
# =============================================================================

def build_global_M1_operator(N, U, sv, W_kind="Wpoly", twist_fn=None, lam_weight=0, need_tr2=True):
    """Build low-memory flat CSR lifting L_U for global coprime M1 operator A_glob, B_glob, A_+, A_-."""
    spf = sv["spf"]
    mu = sv["mu"]
    lam = sv["lam"]
    cop = coprime_mask(N, spf)
    aU = compute_aU(N, U, mu)
    W_arr, sW = build_window_arrays(N, W_kind)
    r_lim = (N - 1) // (U + 1)
    R = [r for r in range(U + 1, r_lim + 1) if cop[r]]
    nR = len(R)

    m_max = (N - 1) // (R[0] if nR else (U + 1))
    m_nz = []
    for m in range(U + 1, m_max + 1):
        if cop[m] and aU[m] != 0.0:
            am = aU[m]
            if twist_fn is not None:
                am *= twist_fn(m)
            if lam_weight == 1:
                am *= lam[m]
            m_nz.append((m, am))

    # Flat Python lists (boxed once -> zero boxing allocations during matvecs!)
    col_ptr = [0] * (nR + 1)
    xs_all = []
    nxs_all = []
    ws_all = []
    if need_tr2:
        deg = array("I", [0]) * N

    for idx, r in enumerate(R):
        lr = lam[r] if lam_weight == 1 else 1
        m_lim = (N - 1) // r
        for m, am0 in m_nz:
            if m > m_lim:
                break
            x = m * r
            swx = sW[x]
            if swx == 0.0:
                continue
            am = am0 * lr
            xs_all.append(x)
            nxs_all.append(N - x)
            ws_all.append(-swx * am)
            if need_tr2:
                deg[x] += 1
        col_ptr[idx + 1] = len(xs_all)

    def matvec_A(v):
        y = [0.0] * N
        for i in range(nR):
            vi = v[i]
            if vi != 0.0:
                for k in range(col_ptr[i], col_ptr[i + 1]):
                    y[xs_all[k]] += vi * ws_all[k]
        u = [0.0] * nR
        for i in range(nR):
            s = 0.0
            for k in range(col_ptr[i], col_ptr[i + 1]):
                s += y[nxs_all[k]] * ws_all[k]
            u[i] = s
        return u

    def matvec_B(v):
        y = [0.0] * N
        for i in range(nR):
            vi = v[i]
            if vi != 0.0:
                for k in range(col_ptr[i], col_ptr[i + 1]):
                    y[xs_all[k]] += vi * ws_all[k]
        u = [0.0] * nR
        for i in range(nR):
            s = 0.0
            for k in range(col_ptr[i], col_ptr[i + 1]):
                s += y[xs_all[k]] * ws_all[k]
            u[i] = s
        return u

    def matvec_Aplus(v):
        y = [0.0] * N
        for i in range(nR):
            vi = v[i]
            if vi != 0.0:
                for k in range(col_ptr[i], col_ptr[i + 1]):
                    y[xs_all[k]] += vi * ws_all[k]
        u = [0.0] * nR
        for i in range(nR):
            s = 0.0
            for k in range(col_ptr[i], col_ptr[i + 1]):
                s += (y[xs_all[k]] + y[nxs_all[k]]) * ws_all[k]
            u[i] = 0.5 * s
        return u

    def matvec_Aminus(v):
        y = [0.0] * N
        for i in range(nR):
            vi = v[i]
            if vi != 0.0:
                for k in range(col_ptr[i], col_ptr[i + 1]):
                    y[xs_all[k]] += vi * ws_all[k]
        u = [0.0] * nR
        for i in range(nR):
            s = 0.0
            for k in range(col_ptr[i], col_ptr[i + 1]):
                s += (y[xs_all[k]] - y[nxs_all[k]]) * ws_all[k]
            u[i] = 0.5 * s
        return u

    def exact_tr2():
        # Build transient compact CSR for D[x], sum tr(A^2) and tr(B^2), then discard!
        d_ptr = array("I", [0]) * (N + 1)
        acc = 0
        for x in range(N):
            d_ptr[x] = acc
            acc += deg[x]
        d_ptr[N] = acc
        d_idx = [0] * acc
        d_am = [0.0] * acc
        cur = array("I", d_ptr[:-1])
        for idx, r in enumerate(R):
            lr = lam[r] if lam_weight == 1 else 1
            m_lim = (N - 1) // r
            for m, am0 in m_nz:
                if m > m_lim:
                    break
                x = m * r
                if sW[x] == 0.0:
                    continue
                p = cur[x]
                d_idx[p] = idx
                d_am[p] = am0 * lr
                cur[x] = p + 1
        del cur
        trA2 = 0.0
        trB2 = 0.0
        for i in range(nR):
            rowA = {}
            rowB = {}
            for k in range(col_ptr[i], col_ptr[i + 1]):
                x = xs_all[k]
                nx = nxs_all[k]
                c = -ws_all[k] * sW[x]
                for p in range(d_ptr[nx], d_ptr[nx + 1]):
                    j = d_idx[p]
                    rowA[j] = rowA.get(j, 0.0) + c * d_am[p]
                for p in range(d_ptr[x], d_ptr[x + 1]):
                    j = d_idx[p]
                    rowB[j] = rowB.get(j, 0.0) + c * d_am[p]
            for val in rowA.values():
                trA2 += val * val
            for val in rowB.values():
                trB2 += val * val
        return trA2, trB2

    return R, matvec_A, matvec_B, matvec_Aplus, matvec_Aminus, exact_tr2


def run_blind_holdouts(sv):
    print("\n" + "=" * 78)
    print("SECTION 5: BLIND UNBLINDING ON FROZEN HELD-OUT CENTERS (30030,32768,70046,131072)")
    print("=" * 78)
    spf = sv["spf"]
    mu = sv["mu"]
    lam = sv["lam"]
    Lam = sv["Lam"]
    is_prime = sv["is_prime"]
    log_tbl = sv["log"]

    holdouts = [30030, 32768, 70046, 131072]
    results = {}

    print("\n--- [P1] Even/Odd L^2 Floor, Q_-/Q_+ Equipartition & CRT-DFT/FFT Shells ---")
    p1_bounds = {
        30030: ((0.48, 0.72), (0.65, 1.35), (3.0, 1e9), (-1e9, 0.35)),
        32768: ((2.55, 2.95), (0.85, 1.15), (1.70, 2.35), (0.42, 0.58)),
        70046: ((2.85, 3.25), (0.88, 1.12), (1.65, 2.25), (0.44, 0.60)),
        131072: ((3.08, 3.50), (0.90, 1.10), (1.60, 2.15), (0.46, 0.62)),
    }

    p2_data = {}
    for N in holdouts:
        L = math.log(N)
        S_N = singular_series(N, spf)
        M0_poly = S_N * W0_POLY * N
        cop = coprime_mask(N, spf)
        Wp, _ = build_window_arrays(N, "Wpoly")
        Wc, _ = build_window_arrays(N, "Wc")
        W1, _ = build_window_arrays(N, "W1")

        Z_inv = N ** 0.505
        _, LH0_inv, _ = compute_LamZ_LH0(N, Z_inv, sv)
        U = int(N ** (9.0 / 40.0))
        aU = compute_aU(N, U, mu)
        Lam_II = compute_LamII(N, U, aU, sv)

        l2_norm_sq = 0.0
        for x in range(1, N):
            if cop[x]:
                val = LH0_inv[x]
                l2_norm_sq += Wp[x] * val * val
        l2_over_Mw = l2_norm_sq / M0_poly

        rough = bytearray(N)
        rough[1] = 1
        for x in range(2, N):
            if spf[x] > U:
                rough[x] = 1

        def fast_5modes(f, g):
            s_tr = s_lam = s_ev = s_evU = 0.0
            for x in range(1, N):
                if not cop[x]:
                    continue
                wx = Wp[x]
                if wx == 0.0:
                    continue
                y = N - x
                base = wx * f[x] * g[y]
                if base == 0.0:
                    continue
                s_tr += base
                ll = lam[x] * lam[y]
                s_lam += base * ll
                we = (1 + is_prime[x] * lam[y]) * (1 + lam[x] * is_prime[y])
                s_ev += base * we
                if rough[x] and rough[y]:
                    s_evU += base * (1 - ll)
                else:
                    s_evU += base
            return (s_tr / M0_poly, (s_tr - s_lam) / M0_poly, (s_tr + s_lam) / M0_poly,
                    s_ev / M0_poly, s_evU / M0_poly)

        Rmu = fast_5modes(LH0_inv, LH0_inv)
        Rcross = fast_5modes(LH0_inv, Lam_II)
        Rm1 = fast_5modes(Lam_II, Lam_II)

        q_ratios = {}
        for idx_m, mname in ((0, "TRUE"), (1, "w_-"), (2, "w_+")):
            qp = 0.5 * (l2_over_Mw + Rmu[idx_m])
            qm = 0.5 * (l2_over_Mw - Rmu[idx_m])
            q_ratios[mname] = qm / qp

        b_l2, b_tr, b_wm, b_wp = p1_bounds[N]
        ok_p1 = (b_l2[0] <= l2_over_Mw <= b_l2[1]
                 and b_tr[0] <= q_ratios["TRUE"] <= b_tr[1]
                 and b_wm[0] <= q_ratios["w_-"] <= b_wm[1]
                 and b_wp[0] <= q_ratios["w_+"] <= b_wp[1])
        assert ok_p1
        print(f"  N={N:6d}: ||H0||^2/MW={l2_over_Mw:.4f} {b_l2} | Q-/Q+ TR={q_ratios['TRUE']:.4f} "
              f"w-={q_ratios['w_-']:.4f} w+={q_ratios['w_+']:.4f} -> P1:PASS")

        # Exact target alignment & non-coprime gap on Wc & W1 (Z = N^0.5005)
        Z_t = N ** 0.5005
        Lam_Z_t, LH0_t, _ = compute_LamZ_LH0(N, Z_t, sv)
        M0_Wc = S_N * W0_WC * N
        G_LL_Wc = pair_corr(N, Lam, Lam, Wc)
        G_LL_Wc_cop = pair_corr(N, Lam, Lam, Wc, cop)
        nc_gap_Wc = G_LL_Wc - G_LL_Wc_cop
        assert 0.0 <= nc_gap_Wc <= L * L + 1e-12
        if N == 30030:
            assert abs(nc_gap_Wc) < 1e-12
        elif N in (32768, 131072):
            assert abs(nc_gap_Wc - Wc[N // 2] * (log_tbl[2] ** 2)) < 1e-10
        elif N == 70046:
            assert abs(nc_gap_Wc - Wc[N // 2] * (log_tbl[35023] ** 2)) < 1e-10

        sv_rhs = (2.0 * pair_corr(N, Lam, Lam_Z_t, Wc, cop)
                  - pair_corr(N, Lam_Z_t, Lam_Z_t, Wc, cop)
                  + pair_corr(N, LH0_t, LH0_t, Wc, cop))
        assert abs(G_LL_Wc_cop - sv_rhs) / M0_Wc < 1e-8
        G_LL_W1_cop = pair_corr(N, Lam, Lam, W1, cop)
        sv_rhs_W1 = (2.0 * pair_corr(N, Lam, Lam_Z_t, W1, cop)
                     - pair_corr(N, Lam_Z_t, Lam_Z_t, W1, cop)
                     + pair_corr(N, LH0_t, LH0_t, W1, cop))
        leak1_ho = G_LL_W1_cop - sv_rhs_W1
        assert abs(leak1_ho - (-2.0 * math.log(Z_t) * LH0_t[N - 1])) < 1e-8

        p2_data[N] = {
            "Rmu": Rmu, "Rcross": Rcross, "Rm1": Rm1,
            "l2_over_Mw": l2_over_Mw, "q_ratios": q_ratios,
            "nc_gap_Wc": nc_gap_Wc, "leak1_ho": leak1_ho,
        }

    # Exact CRT-DFT / Radix-2 FFT on held-out 30030, 32768, 131072
    for N in (30030, 32768, 131072):
        gfft = GroupFFT(N, spf)
        inc_ii = (N != 131072)
        res_W1 = conductor_shell_breakdown(N, sv, gfft, "W1", include_lamII=inc_ii)
        res_Wc = conductor_shell_breakdown(N, sv, gfft, "Wc", include_lamII=inc_ii)
        for res in (res_W1, res_Wc):
            for nm in res:
                assert res[nm][4] < 1e-8
        top_W1 = res_W1["Lam"][2]
        top_Wc = res_Wc["Lam"][2]
        if N in (32768, 131072):
            assert top_W1 < -0.40 and top_Wc > 0.15
        print(f"  FFT/CRT held-out N={N:6d}: Lam_top(W1)={top_W1:+.4f} -> Lam_top(Wc)={top_Wc:+.4f}, "
              f"LH0_top(Wc)={res_Wc['LH0'][2]:+.4f}, planch<={max(res_W1['Lam'][4], res_Wc['Lam'][4]):.1e}")
        del gfft

    print("\n--- [P2] Cross-Kernel w_evil Sensitivity, Primorial Collapse & 3-Way Hierarchy ---")
    ratios_mu_chain = []
    for N in holdouts:
        d = p2_data[N]
        Rmu, Rcross, Rm1 = d["Rmu"], d["Rcross"], d["Rm1"]
        dm1_ev = Rm1[3] - Rm1[0]
        dcross_ev = Rcross[3] - Rcross[0]
        assert abs(dm1_ev) < 1e-14
        r_mu = (Rmu[4] - Rmu[0]) / (Rmu[1] - Rmu[0])
        r_cr = (Rcross[4] - Rcross[0]) / (Rcross[1] - Rcross[0])
        r_m1 = (Rm1[4] - Rm1[0]) / (Rm1[1] - Rm1[0])
        if N == 30030:
            ok_ev = (-0.45 <= dcross_ev <= -0.20)
            ok_coll = max(abs(r_mu - 1.0), abs(r_cr - 1.0), abs(r_m1 - 1.0)) < 1e-14
            assert ok_ev and ok_coll
            st_p2 = "PASS"
        else:
            ok_ev = (-0.52 <= dcross_ev <= -0.35)
            assert ok_ev
            ok_hier = (0.72 <= r_mu < r_cr < r_m1 < 1.0) and (0.74 <= r_mu <= 0.88)
            ratios_mu_chain.append(r_mu)
            st_p2 = "PASS" if ok_hier else "MISS"
        print(f"  N={N:6d}: dR_M1(ev)={dm1_ev:.1e}, dR_cr(ev)={dcross_ev:+.4f}, "
              f"evU/w- ratios: (mu={r_mu:.6f}, cr={r_cr:.6f}, M1={r_m1:.6f}) -> P2:{st_p2}")
    mono_p2 = ratios_mu_chain[0] < ratios_mu_chain[1] < ratios_mu_chain[2]
    print(f"  P2 monotonicity across 32768->70046->131072: {ratios_mu_chain[0]:.5f}, {ratios_mu_chain[1]:.5f}, {ratios_mu_chain[2]:.5f} -> {'PASS' if mono_p2 else 'MISS'}")

    # Large-N signed Buchstab check on N = 131072 (W1, Z = N^0.5005)
    N_b = 131072
    M0_b = singular_series(N_b, spf) * N_b
    cop_b = coprime_mask(N_b, spf)
    Lam_Z_b, LH0_b, _ = compute_LamZ_LH0(N_b, N_b ** 0.5005, sv)
    print("  Signed Buchstab large-N check on N=131072 (W1):")
    for eta, e_ode in ((0.50, 0.500000), (1.0 / 3.0, 0.787682), (0.25, 0.905465), (9.0 / 40.0, 0.937457)):
        Ub = int(N_b ** eta)
        rb = bytearray(N_b)
        rb[1] = 1
        for x in range(2, N_b):
            if spf[x] > Ub:
                rb[x] = 1
        s_TS = s_SS = s_HH = 0.0
        for x in range(1, N_b):
            if not cop_b[x]:
                continue
            y = N_b - x
            w = (1 - lam[x] * lam[y]) if (rb[x] and rb[y]) else 1
            if w:
                s_TS += w * Lam[x] * Lam_Z_b[y]
                s_SS += w * Lam_Z_b[x] * Lam_Z_b[y]
                s_HH += w * LH0_b[x] * LH0_b[y]
        ts, ss, hh = s_TS / M0_b, s_SS / M0_b, s_HH / M0_b
        assert -1.0 < hh < 0.0 and ts > 0.40 and ss > 0.65
        print(f"    eta={eta:.4f} (U={Ub:3d}): obs=({ts:+.4f},{ss:+.4f},{hh:+.4f}) vs ODE=({e_ode:+.4f},{2*e_ode-e_ode**2:+.4f},{-e_ode**2:+.4f})")

    print("\n--- [P3 & P4] Global M1 Dephasing, Parity Wall & 70046 1C Spectral Negation ---")
    p3_bounds = {
        30030: ((200.0, 310.0), (16.0, 35.0), (0.065, 0.145), (0.0035, 0.0110), 3.5),
        32768: ((580.0, 780.0), (42.0, 72.0), (0.060, 0.105), (0.0050, 0.0105), None),
        70046: ((1050.0, 1450.0), (60.0, 108.0), (0.048, 0.088), (0.0028, 0.0065), None),
        131072: ((1700.0, 2350.0), (82.0, 148.0), (0.040, 0.075), (0.0018, 0.0045), 6.0),
    }

    p34_data = {}
    for N in holdouts:
        U = int(N ** (9.0 / 40.0))
        S_N = singular_series(N, spf)
        M0_poly = S_N * W0_POLY * N
        R, mv_A, mv_B, mv_Ap, mv_Am, exact_tr2 = build_global_M1_operator(N, U, sv, "Wpoly", need_tr2=True)
        nR = len(R)
        tol_A = 1e-13 if N == 70046 else 1e-7
        steps_A = 50 if N == 70046 else 32
        v0_psd = [1.0 / r for r in R]
        lmin_A, lmax_A = lanczos_extremal(nR, mv_A, max_steps=steps_A, tol=tol_A, need_min=True)
        _, lmax_B = lanczos_extremal(nR, mv_B, max_steps=16, tol=1e-7, need_min=False, v0=v0_psd)
        _, lmax_Ap = lanczos_extremal(nR, mv_Ap, max_steps=16, tol=1e-7, need_min=False, v0=v0_psd)
        _, lmax_Am = lanczos_extremal(nR, mv_Am, max_steps=16, tol=1e-7, need_min=False, v0=v0_psd)
        norm_A = max(abs(lmin_A), abs(lmax_A))
        norm_B = abs(lmax_B)
        ratio_AB = norm_A / norm_B
        trA2, trB2 = exact_tr2()
        rho2 = trA2 / trB2
        ap_am_ratio = lmax_Am / lmax_Ap
        dephase_blow = lmax_Am / norm_A

        norm_A_wm = None
        if N == 30030:
            _, mv_A_lam, _, _, _, _ = build_global_M1_operator(N, U, sv, "Wpoly", lam_weight=1, need_tr2=False)

            def mv_A_wm(v):
                u1 = mv_A(v)
                u2 = mv_A_lam(v)
                return [a - b for a, b in zip(u1, u2)]

            lm_wm, lx_wm = lanczos_extremal(nR, mv_A_wm, max_steps=30, tol=1e-8, need_min=True)
            norm_A_wm = max(abs(lm_wm), abs(lx_wm))
            assert norm_A_wm > 1.0

        parity_ratio = abs(lmin_A) / lmax_A
        lamR_sq = sum(Lam[r] * Lam[r] for r in R)
        rayleigh_floor = lmin_A * lamR_sq / M0_poly
        ray_thr = -2.0 if N == 30030 else -15.0
        assert rayleigh_floor < ray_thr

        bB, bA, bR, bRho, bDep = p3_bounds[N]
        ok_p3 = (bB[0] <= norm_B <= bB[1] and bA[0] <= norm_A <= bA[1]
                 and bR[0] <= ratio_AB <= bR[1] and bRho[0] <= rho2 <= bRho[1]
                 and 0.95 <= ap_am_ratio <= 1.05
                 and (bDep is None or dephase_blow > bDep)
                 and (norm_A_wm is None or norm_A_wm > 0.0))
        ok_p4_base = (0.65 <= parity_ratio <= 1.45) and (rayleigh_floor < ray_thr)

        p34_data[N] = {
            "nR": nR, "norm_A": norm_A, "norm_B": norm_B, "ratio_AB": ratio_AB,
            "rho2": rho2, "lmin_A": lmin_A, "lmax_A": lmax_A,
            "ap_am": ap_am_ratio, "dephase_blow": dephase_blow, "norm_A_wm": norm_A_wm,
            "parity_ratio": parity_ratio, "rayleigh_floor": rayleigh_floor,
        }
        wm_str = f" ||A_w-||={norm_A_wm:.3f}>0" if norm_A_wm is not None else ""
        print(f"  N={N:6d} (|R|={nR:4d}): ||B||={norm_B:7.2f} ||A||={norm_A:6.2f} A/B={ratio_AB:.4f} "
              f"rho2={rho2:.5f} Am/Ap={ap_am_ratio:.4f} Am/A={dephase_blow:.2f}{wm_str} -> P3:{'PASS' if ok_p3 else 'MISS'}")
        print(f"           P4: lmin={lmin_A:+.4f} lmax={lmax_A:+.4f} |lmin|/lmax={parity_ratio:.4f} "
              f"Rayleigh={rayleigh_floor:+.2f} (<{ray_thr:.1f}) -> P4_base:{'PASS' if ok_p4_base else 'MISS'}")
        del R, mv_A, mv_B, mv_Ap, mv_Am, exact_tr2

    # P4 part 2: Exact 1C spectral negation on 70046 = 2 * 35023 (35023 == 3 mod 4)
    p70 = 35023
    assert p70 % 4 == 3

    def leg70(m):
        return 1.0 if pow(m % p70, (p70 - 1) // 2, p70) == 1 else -1.0

    U70 = int(70046 ** (9.0 / 40.0))
    R70, mv_A70_1c, _, _, _, _ = build_global_M1_operator(70046, U70, sv, "Wpoly", twist_fn=leg70, need_tr2=False)
    lmin_1c, lmax_1c = lanczos_extremal(len(R70), mv_A70_1c, max_steps=50, tol=1e-13, need_min=True)
    err_1c_min = abs(lmin_1c + p34_data[70046]["lmax_A"])
    err_1c_max = abs(lmax_1c + p34_data[70046]["lmin_A"])
    assert err_1c_min < 1e-12 and err_1c_max < 1e-12
    del R70, mv_A70_1c

    cop70 = coprime_mask(70046, spf)
    aU70 = compute_aU(70046, U70, mu)
    M_blk = [m for m in range(201, 401) if cop70[m] and aU70[m] != 0.0]
    R_blk = [r for r in range(13, 171) if cop70[r]]
    nb = len(R_blk)
    A_blk = [[0.0] * nb for _ in range(nb)]
    A_blk_1c = [[0.0] * nb for _ in range(nb)]
    inv70 = 1.0 / 70046.0
    for i, r1 in enumerate(R_blk):
        for j, r2 in enumerate(R_blk):
            s0 = s1 = 0.0
            for m1 in M_blk:
                x = m1 * r1
                y = 70046 - x
                if y > 0 and y % r2 == 0:
                    m2 = y // r2
                    if 201 <= m2 <= 400 and cop70[m2] and aU70[m2] != 0.0:
                        w = W_poly(x * inv70) * aU70[m1] * aU70[m2]
                        s0 += w
                        s1 += w * leg70(m1) * leg70(m2)
            A_blk[i][j] = s0
            A_blk_1c[i][j] = s1
    eig_b0 = dense_sym_eigvals(A_blk)
    eig_b1 = dense_sym_eigvals(A_blk_1c)
    k3_b0 = sum(e ** 3 for e in eig_b0) / (sum(e * e for e in eig_b0) ** 1.5)
    k3_b1 = sum(e ** 3 for e in eig_b1) / (sum(e * e for e in eig_b1) ** 1.5)
    err_k3_70 = abs(k3_b0 + k3_b1)
    err_eig_b70 = max(abs(a + b) for a, b in zip(eig_b0, reversed(eig_b1)))
    assert err_k3_70 < 1e-12 and err_eig_b70 < 1e-12
    print(f"  70046 1C negation: global |lmin'+lmax|={err_1c_min:.1e}, |lmax'+lmin|={err_1c_max:.1e}; "
          f"block eig_err={err_eig_b70:.1e}, k3={k3_b0:+.6f} -> {k3_b1:+.6f} (|k3+k3'|={err_k3_70:.1e}) -> P4_1C:PASS")

    print("\n--- [P5] Centered M5 Positive-Tail w_+ Failure & Odd-Omega Mirror Swap ---")
    p5_data = {}
    for N in holdouts:
        U5 = int(N ** 0.16)
        Y5 = int(N ** 0.54)
        st = centered_m5_stats(N, U5, Y5, sv, "Wpoly", cop_n=True)
        r_wp_wm = st["w_+"]["Vp_u"] / st["w_-"]["Vp_u"]
        r_wp_tr = st["w_+"]["Vp_u"] / st["TRUE"]["Vp_u"]
        odd_wm = st["w_-"]["Vp_odd_ratio"]
        odd_wp = st["w_+"]["Vp_odd_ratio"]
        ev_wp = st["w_+"]["Vp_even_ratio"]
        ev_wm = st["w_-"]["Vp_even_ratio"]
        if N == 30030:
            assert ev_wp > 0.15 and odd_wm > 0.70 and odd_wp < 0.20
            ok_p5 = (ev_wp > 0.15) and (odd_wp < 0.08)
        else:
            ok_p5 = (0.85 <= r_wp_wm <= 1.18 and r_wp_tr > 2.2
                     and odd_wm > 0.55 and odd_wp < 0.06
                     and ev_wp > 0.55 and ev_wm < 0.06)
            assert ok_p5
        p5_data[N] = (st, r_wp_wm, r_wp_tr, ok_p5)
        print(f"  N={N:6d} (U={U5},Y={Y5:3d}): Vp(w+/w-)={r_wp_wm:.4f}, Vp(w+/TR)={r_wp_tr:.3f} | "
              f"odd(w-/w+)={odd_wm:.4f}/{odd_wp:.4f}, even(w+/w-)={ev_wp:.4f}/{ev_wm:.4f} -> P5:{'PASS' if ok_p5 else 'MISS'}")

    results["p2_data"] = p2_data
    results["p34_data"] = p34_data
    results["p4_1c_70046"] = (err_1c_min, err_1c_max, k3_b0, k3_b1, err_k3_70, err_eig_b70)
    results["p5_data"] = p5_data
    return results


# =============================================================================
# SECTION 6: FOUR EXPLICIT FAILURE INJECTIONS (4/4 ASSERTED)
# =============================================================================

def run_failure_injections(sv, ho_results):
    print("\n" + "=" * 78)
    print("SECTION 6: FOUR EXPLICIT FAILURE INJECTIONS (4/4 ASSERTED)")
    print("=" * 78)
    spf = sv["spf"]
    mu = sv["mu"]
    lam = sv["lam"]
    Lam = sv["Lam"]
    is_prime = sv["is_prime"]
    phi = sv["phi"]
    small_primes = [2, 3, 5, 7, 11, 13, 17, 19]

    # Injection 1: w_+ Two-Sided Over-Constraint (passes SV-122 R_mu > 0, blows up M5 > 10x Wall & M1)
    N1 = 16384
    S1 = singular_series(N1, spf)
    M0_1 = S1 * W0_WC * N1
    cop1 = coprime_mask(N1, spf)
    Wc1, _ = build_window_arrays(N1, "Wc")
    _, LH0_1, _ = compute_LamZ_LH0(N1, N1 ** 0.5005, sv)
    Rmu_wp_1 = pair_corr(N1, LH0_1, LH0_1, Wc1, cop1, lambda x, y: 1 + lam[x] * lam[y]) / M0_1
    U5 = int(N1 ** (1.0 / 6.0))
    Y0 = int(N1 ** (1.0 / 3.0))
    Y = int(N1 ** 0.55)
    aU5 = compute_aU(N1, U5, mu)
    _, _, _, _, _, _, g_rem = compute_M5_parts(N1, U5, Y0, Y, aU5, sv)
    B_lim = (N1 - 1) // (U5 + 1)
    K_CS = sum((Lam[n] ** 2) / n for n in range(Y0 + 1, B_lim + 1))
    V_CS = (M0_1 * M0_1) / K_CS
    d_cop1 = [d for d in range(1, U5 + 1) if mu[d] and cop1[d]]
    V_wp_1 = 0.0
    for n in range(Y0 + 1, B_lim + 1):
        ig = 0.0
        for m in range(U5 + 1, (N1 - 1) // n + 1):
            am = aU5[m]
            if am == 0.0:
                continue
            x = m * n
            wx = Wc1[x]
            if wx != 0.0:
                y = N1 - x
                ig += am * wx * (1 + lam[x] * lam[y]) * g_rem[y]
        Bn = (2.0 * N1 * W0_WC * sum(mu[d] / phi_prod_small_d(d, n, phi, small_primes) for d in d_cop1)) if cop1[n] else 0.0
        dv = ig - Bn
        V_wp_1 += n * dv * dv
    # M1 block w_+ operator-norm blowup on N = 16384 (M=(200,400], R=(20,40])
    gfft_16k = GroupFFT(16384, spf)
    U1_16 = int(16384 ** (9.0 / 40.0))
    aU1_16 = compute_aU(16384, U1_16, mu)
    A_tr_16, _, _, _, _, _ = verify_block_duality(16384, 201, 400, 21, 40, sv, gfft_16k, use_poly=False)
    A_lam_16, _, _, _, _, _ = verify_block_duality(
        16384, 201, 400, 21, 40, sv, gfft_16k, use_poly=False,
        coeff_fn=lambda m: aU1_16[m] * lam[m]
    )
    R16 = [r for r in range(21, 41) if cop1[r]]
    A_wp_16 = [[A_tr_16[i][j] + lam[R16[i]] * A_lam_16[i][j] * lam[R16[j]] for j in range(len(R16))] for i in range(len(R16))]
    eig_tr_16 = dense_sym_eigvals(A_tr_16)
    eig_wp_16 = dense_sym_eigvals(A_wp_16)
    norm_tr_16 = max(abs(eig_tr_16[0]), abs(eig_tr_16[-1]))
    norm_wp_16 = max(abs(eig_wp_16[0]), abs(eig_wp_16[-1]))
    assert Rmu_wp_1 > 0.80 and (V_wp_1 / V_CS) > 10.0 and norm_wp_16 > 1.5 * norm_tr_16
    print(f"  [INJ 1 PASS] w_+ over-constraint: R_mu(16384)={Rmu_wp_1:+.4f}>0, "
          f"M5 V_rem(w+)/Wall={V_wp_1/V_CS:.1f}x (>10x), M1 block ||A(w+)||/||A(TR)||={norm_wp_16/norm_tr_16:.2f}x")

    # Injection 2: Hard-Window Leak Detection (W_c -> W_1 triggers both SV-122 & M5 leaks)
    N2 = 4096
    cop2 = coprime_mask(N2, spf)
    W1_2, _ = build_window_arrays(N2, "W1")
    Wc_2, _ = build_window_arrays(N2, "Wc")
    Z2 = N2 ** 0.5005
    Lam_Z_2, LH0_2, _ = compute_LamZ_LH0(N2, Z2, sv)
    leak1_W1 = (pair_corr(N2, Lam, Lam, W1_2, cop2)
                - (2.0 * pair_corr(N2, Lam, Lam_Z_2, W1_2, cop2)
                   - pair_corr(N2, Lam_Z_2, Lam_Z_2, W1_2, cop2)
                   + pair_corr(N2, LH0_2, LH0_2, W1_2, cop2)))
    leak1_Wc = (pair_corr(N2, Lam, Lam, Wc_2, cop2)
                - (2.0 * pair_corr(N2, Lam, Lam_Z_2, Wc_2, cop2)
                   - pair_corr(N2, Lam_Z_2, Lam_Z_2, Wc_2, cop2)
                   + pair_corr(N2, LH0_2, LH0_2, Wc_2, cop2)))
    U5_2 = int(N2 ** (1.0 / 6.0))
    aU5_2 = compute_aU(N2, U5_2, mu)
    _, _, h_rem_2, _, _, _, _ = compute_M5_parts(N2, U5_2, int(N2 ** (1.0 / 3.0)), int(N2 ** 0.55), aU5_2, sv)
    wev = lambda x, y: (1 + is_prime[x] * lam[y]) * (1 + lam[x] * is_prime[y])
    leak2_W1 = pair_corr(N2, h_rem_2, h_rem_2, W1_2, None, wev) - pair_corr(N2, h_rem_2, h_rem_2, W1_2)
    leak2_Wc = pair_corr(N2, h_rem_2, h_rem_2, Wc_2, None, wev) - pair_corr(N2, h_rem_2, h_rem_2, Wc_2)
    assert abs(leak1_Wc) < 1e-10 and abs(leak1_W1) > 10.0
    assert leak2_Wc == 0.0 and abs(leak2_W1) > 50.0
    print(f"  [INJ 2 PASS] Hard-window W1 leaks (N={N2}): SV122={leak1_W1:+.4f} (Wc:{leak1_Wc:.1e}), "
          f"M5 h_rem w_evil={leak2_W1:+.2f} (Wc:{leak2_Wc:.1f})")

    # Injection 3: Dropping chi(-1) Dephasing Explosion
    N3 = 2038
    U3 = int(N3 ** (9.0 / 40.0))
    cop3 = coprime_mask(N3, spf)
    aU3 = compute_aU(N3, U3, mu)
    R3 = [r for r in range(U3 + 1, (N3 - 1) // (U3 + 1) + 1) if cop3[r]]
    n3 = len(R3)
    A_dense = [[0.0] * n3 for _ in range(n3)]
    B_dense = [[0.0] * n3 for _ in range(n3)]
    D3 = [[] for _ in range(N3)]
    for i, r in enumerate(R3):
        for m in range(U3 + 1, (N3 - 1) // r + 1):
            if cop3[m] and aU3[m] != 0.0:
                D3[m * r].append((i, aU3[m]))
    invN3 = 1.0 / N3
    for x in range(1, N3):
        dx = D3[x]
        if not dx:
            continue
        wx = W_poly(x * invN3)
        for i, a1 in dx:
            c1 = wx * a1
            for j, a2 in dx:
                B_dense[i][j] += c1 * a2
            for j, a2 in D3[N3 - x]:
                A_dense[i][j] += c1 * a2
    eA3 = dense_sym_eigvals(A_dense)
    eB3 = dense_sym_eigvals(B_dense)
    op_ratio_2038 = max(abs(eB3[0]), abs(eB3[-1])) / max(abs(eA3[0]), abs(eA3[-1]))
    tr8_ratio_2038 = sum(e ** 8 for e in eB3) / sum(e ** 8 for e in eA3)
    op_ratio_131k = ho_results["p34_data"][131072]["norm_B"] / ho_results["p34_data"][131072]["norm_A"]
    l2_floor_131k = ho_results["p2_data"][131072]["l2_over_Mw"]
    assert op_ratio_131k > 6.0 and tr8_ratio_2038 > 1e6 and l2_floor_131k > 1.0
    print(f"  [INJ 3 PASS] Dropping chi(-1): ||B||/||A||={op_ratio_2038:.2f}x (2038), {op_ratio_131k:.2f}x (131072 >6x); "
          f"tr8(B)/tr8(A)={tr8_ratio_2038:.3e} (>1e6); R_mu->||H0||^2/MW={l2_floor_131k:.3f} (>1.0)")

    # Injection 4: 1C p==3 (mod 4) Spectral Negation (4078 & 70046) + Naive V_cent^+ w_+ Failure
    err_1c_min, err_1c_max, _, _, err_k3, _ = ho_results["p4_1c_70046"]
    r_32k = ho_results["p5_data"][32768][1]
    r_70k = ho_results["p5_data"][70046][1]
    r_131k = ho_results["p5_data"][131072][1]
    assert err_1c_min < 1e-12 and err_1c_max < 1e-12 and err_k3 < 1e-12
    assert all(0.85 <= r <= 1.18 for r in (r_32k, r_70k, r_131k))
    print(f"  [INJ 4 PASS] 1C negation at 70046 (|lmin'+lmax|={err_1c_min:.1e}, |k3+k3'|={err_k3:.1e}); "
          f"naive V_cent^+(w+)/V_cent^+(w-) = ({r_32k:.3f}, {r_70k:.3f}, {r_131k:.3f}) in [0.85, 1.18]")


def main():
    trace_mem = ("--trace-mem" in sys.argv[1:])
    t0 = time.perf_counter()
    if trace_mem:
        tracemalloc.start()

    sv = build_sieve(N_MAX)
    run_cert1(sv)
    run_cert2()
    run_cert3(sv)
    run_cert4(sv)
    ho = run_blind_holdouts(sv)
    run_failure_injections(sv, ho)

    elapsed = time.perf_counter() - t0
    if trace_mem:
        _, peak_mem = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        peak_mib = peak_mem / (1024.0 * 1024.0)
        print("\n" + "=" * 78)
        print(f"ALL ASSERTIONS PASSED | Runtime (tracemalloc): {elapsed:.2f}s | Peak Python Memory: {peak_mib:.2f} MiB")
        print("=" * 78)
        assert peak_mib < 80.0, f"Memory budget exceeded: {peak_mib:.2f} MiB >= 80 MiB"
    else:
        print("\n" + "=" * 78)
        print(f"ALL ASSERTIONS PASSED | Runtime: {elapsed:.2f}s")
        print("=" * 78)
        assert elapsed < 20.0, f"Runtime budget exceeded: {elapsed:.2f}s >= 20s"


if __name__ == "__main__":
    main()
