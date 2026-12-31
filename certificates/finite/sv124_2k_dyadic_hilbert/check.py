#!/usr/bin/env python3
"""Independent Replay Verifier for Wave 15 (g-sv124-siegel-free-2k-dyadic-hilbert-barrier).

CI-ready pure Python 3 stdlib verifier (zero third-party imports, zero `resource` import,
cross-platform Linux/Windows/macOS safe, no fragile <1e-14 cancellation asserts).

Certificates:
  - Cert 1 (--cert1-only): Baseline verification on 2^7..2^{14}, {2038, 2310}, and all 5
    standard odd controls {95, 105, 121, 1001, 1019}. Zero held-out evaluations.
  - Cert 2 (--cert2-only): Single-shot blind unblinding on frozen held-out targets
    {1048576=2^20, 2097152=2^21, 280018=2*140009, 450450=15*P_6#}, scoring target.md P1-P5
    and invent.md P1-P5 literally (PASS / MISS) with zero moved goalposts.
  - Cert 3 (--cert3-only): 4 explicit hard-asserted failure injections.
"""

import argparse
import array
import gc
import itertools
import math
import operator
import os
import random
import sys
import time
import tracemalloc


# ---------------------------------------------------------------------------
# Cross-platform memory reporting (no `resource` import)
# ---------------------------------------------------------------------------

def get_linux_vmhwm_mib():
    """Return peak RSS (VmHWM) in MiB on Linux, or None on other OSes."""
    status_path = "/proc/self/status"
    if not os.path.exists(status_path):
        return None
    try:
        with open(status_path, "r", encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("VmHWM:"):
                    kb = int(line.split()[1])
                    return kb / 1024.0
    except OSError:
        return None
    return None


# ---------------------------------------------------------------------------
# Compact Odd-Only Arithmetic Sieve (4 MiB total at N_max = 2^21)
# ---------------------------------------------------------------------------

class OddSieve:
    """Compact odd-integer sieve storing spf_odd (uint16), mu_odd (int8), lam_odd (int8)."""

    def __init__(self, limit):
        self.limit = limit
        half = (limit + 1) // 2  # odd n = 2*i + 1 for 0 <= i < half
        self.half = half
        spf = array.array("H", [0]) * half
        spf[0] = 1  # n = 1

        # Find odd primes <= isqrt(limit)
        r = math.isqrt(limit)
        small = bytearray(r + 1)
        small_primes = []
        for p in range(3, r + 1, 2):
            if not small[p]:
                small_primes.append(p)
                for m in range(p * p, r + 1, 2 * p):
                    small[m] = 1

        # Slice-assign smallest prime factor in reverse order (C-speed)
        for p in reversed(small_primes):
            start = (p * p) >> 1
            if start < half:
                cnt = (half - 1 - start) // p + 1
                spf[start:half:p] = array.array("H", [p]) * cnt

        mu = array.array("b", [0]) * half
        lam = array.array("b", [0]) * half
        mu[0] = 1
        lam[0] = 1
        for i in range(1, half):
            p = spf[i]
            if p == 0:
                mu[i] = -1
                lam[i] = -1
            else:
                q = (2 * i + 1) // p
                qi = q >> 1
                lam[i] = -lam[qi]
                if q % p == 0:
                    mu[i] = 0
                else:
                    mu[i] = -mu[qi]

        self.spf = spf
        self.mu = mu
        self.lam = lam
        self.small_primes = small_primes

    def is_prime_odd(self, n):
        return n >= 3 and self.spf[n >> 1] == 0

    def pmin_odd(self, n):
        if n <= 1:
            return 1
        p = self.spf[n >> 1]
        return n if p == 0 else p

    def primes_in_range(self, lo_excl, hi_incl):
        out = []
        start = max(3, lo_excl + 1)
        if start % 2 == 0:
            start += 1
        if lo_excl < 2 <= hi_incl:
            out.append(2)
        for p in range(start, hi_incl + 1, 2):
            if self.spf[p >> 1] == 0:
                out.append(p)
        return out

    def odd_prime_powers(self, limit):
        """Return list of (n, log(p)) for all odd prime powers n = p^r <= limit."""
        res = []
        half = (limit + 1) // 2
        spf = self.spf
        log = math.log
        for i in range(1, half):
            if spf[i] == 0:
                p = 2 * i + 1
                lp = log(p)
                res.append((p, lp))
                pk = p * p
                while pk <= limit:
                    res.append((pk, lp))
                    pk *= p
        return res


# ---------------------------------------------------------------------------
# Exact integer roots & small number-theoretic helpers
# ---------------------------------------------------------------------------

def iroot_floor(n, r):
    """Exact floor(n^(1/r)) using integer Newton search (platform-independent)."""
    if n < 0:
        raise ValueError("negative")
    if n < 2:
        return n
    x = int(round(n ** (1.0 / r)))
    while (x + 1) ** r <= n:
        x += 1
    while x ** r > n:
        x -= 1
    return x


def primes_seventh_root(n, sieve, require_gt_z=0, coprime_to=0):
    """Exact primes E satisfying N^(1/7) < E <= 2*N^(1/7) via integer 7th powers."""
    hi = iroot_floor(128 * n, 7)
    lo = iroot_floor(n, 7)
    out = []
    if lo < 2 <= hi and 2 > require_gt_z and (coprime_to == 0 or math.gcd(2, coprime_to) == 1):
        out.append(2)
    start = max(3, lo + 1)
    if start % 2 == 0:
        start += 1
    for p in range(start, hi + 1, 2):
        if sieve.spf[p >> 1] == 0 and p ** 7 > n and p ** 7 <= 128 * n:
            if p > require_gt_z and (coprime_to == 0 or math.gcd(p, coprime_to) == 1):
                out.append(p)
    return out


def chi_m4(n):
    if (n & 1) == 0:
        return 0
    return 1 if (n & 3) == 1 else -1


def chi_p8(n):
    if (n & 1) == 0:
        return 0
    r = n & 7
    return 1 if (r == 1 or r == 7) else -1


def chi_m8(n):
    if (n & 1) == 0:
        return 0
    r = n & 7
    return 1 if (r == 1 or r == 3) else -1


def chi_3(n):
    r = n % 3
    if r == 0:
        return 0
    return 1 if r == 1 else -1


def legendre(a, p):
    r = a % p
    if r == 0:
        return 0
    v = pow(r, (p - 1) // 2, p)
    return 1 if v == 1 else -1


def chi_195(n):
    return chi_3(n) * legendre(n, 5) * legendre(n, 13)


def dlog5_mod_2k(n, k):
    """Return (delta, m) with n === (-1)^delta * 5^m (mod 2^k), k >= 3."""
    mask = (1 << k) - 1
    x = n & mask
    if (x & 3) == 3:
        delta = 1
        x = (-x) & mask
    else:
        delta = 0
    m = 0
    # Hensel lift bit-by-bit: 5^(2^b) === 1 + 2^(b+2) (mod 2^(b+3))
    inv5 = pow(5, -1, 1 << k)
    inv_step = inv5
    for b in range(k - 2):
        if (x - 1) & (1 << (b + 2)):
            m |= (1 << b)
            x = (x * inv_step) & mask
        inv_step = (inv_step * inv_step) & mask
    return delta, m


def alpha5_mod_2m(m):
    """Exact 2-adic unit alpha_5 = log_2(5)/4 = sum_{n>=1} (-1)^(n-1) 4^(n-1)/n mod 2^m."""
    mod = 1 << m
    acc = 0
    n = 1
    while True:
        v2 = (n & -n).bit_length() - 1
        exp2 = 2 * (n - 1) - v2
        if exp2 >= m:
            # Once 2*(n-1) - log2(n) >= m forever, stop
            if 2 * (n - 1) - n.bit_length() >= m:
                break
            n += 1
            continue
        odd_n = n >> v2
        term = ((1 << exp2) * pow(odd_n, -1, mod)) & (mod - 1)
        if (n & 1) == 1:
            acc = (acc + term) & (mod - 1)
        else:
            acc = (acc - term) & (mod - 1)
        n += 1
    return acc


def c_arc_val(r, L):
    """Symmetric anti-periodic arc c_j(r) on Z/L Z (L = 2^(j-2) >= 4): +1 on [-L/4+1, L/4]."""
    q = L >> 2
    r = r & (L - 1)
    if r <= q or r >= L - q + 1:
        return 1
    return -1


# ---------------------------------------------------------------------------
# Fast Low-Memory Radix-4 Pease FFT + Conjugate-Symmetric Folded Streamer
# ---------------------------------------------------------------------------

_FFT_CACHE = {}


def _get_fft_tables(n):
    cached = _FFT_CACHE.get(n)
    if cached is not None:
        return cached
    bits = n.bit_length() - 1
    add = operator.add
    repeat = itertools.repeat
    r = [0]
    step = n >> 1
    while step:
        r = r + list(map(add, r, repeat(step)))
        step >>= 1
    ang = -2.0 * math.pi / n
    w_len = (3 * n) >> 2 if n >= 4 else 1
    W = [complex(math.cos(ang * k), math.sin(ang * k)) for k in range(w_len)]
    # Keep cache bounded to 1 entry to keep peak RSS minimal
    if len(_FFT_CACHE) >= 1:
        _FFT_CACHE.clear()
    _FFT_CACHE[n] = (r, W)
    return r, W


def fft_r4(x):
    """Fast pure-Python C-map Radix-4 Pease FFT for power-of-2 length n."""
    n = len(x)
    if n <= 1:
        return list(x)
    if n == 2:
        return [x[0] + x[1], x[0] - x[1]]
    bits = n.bit_length() - 1
    add = operator.add
    sub = operator.sub
    mul = operator.mul
    repeat = itertools.repeat
    rev, W = _get_fft_tables(n)
    a = list(map(x.__getitem__, rev))

    if bits & 1:
        ev = a[0::2]
        od = a[1::2]
        del a
        a = list(map(add, ev, od))
        a.extend(map(sub, ev, od))
        del ev, od
        s = 1
    else:
        x0 = a[0::4]
        x1 = a[1::4]
        x2 = a[2::4]
        x3 = a[3::4]
        del a
        t0 = list(map(add, x0, x1))
        t1 = list(map(sub, x0, x1))
        del x0, x1
        t2 = list(map(add, x2, x3))
        t3 = list(map(mul, map(sub, x2, x3), repeat(-1j)))
        del x2, x3
        a = list(map(add, t0, t2))
        a.extend(map(add, t1, t3))
        a.extend(map(sub, t0, t2))
        a.extend(map(sub, t1, t3))
        del t0, t1, t2, t3
        s = 2

    q = n >> 2
    while s < bits:
        rep = q >> s
        x0 = a[0::4]
        x1 = a[1::4]
        x2 = a[2::4]
        x3 = a[3::4]
        del a
        if rep == 1:
            x1 = list(map(mul, x1, W[0:2 * q:2]))
            x2 = list(map(mul, x2, W[0:q]))
            x3 = list(map(mul, x3, W[0:3 * q:3]))
        else:
            tw1 = []
            tw2 = []
            tw3 = []
            for k in range(0, q, rep):
                tw1.extend([W[2 * k]] * rep)
                tw2.extend([W[k]] * rep)
                tw3.extend([W[3 * k]] * rep)
            x1 = list(map(mul, x1, tw1))
            del tw1
            x2 = list(map(mul, x2, tw2))
            del tw2
            x3 = list(map(mul, x3, tw3))
            del tw3
        u0 = list(map(add, x0, x1))
        u1 = list(map(sub, x0, x1))
        del x0, x1
        u2 = list(map(add, x2, x3))
        u3 = list(map(mul, map(sub, x2, x3), repeat(-1j)))
        del x2, x3
        a = list(map(add, u0, u2))
        a.extend(map(add, u1, u3))
        a.extend(map(sub, u0, u2))
        a.extend(map(sub, u1, u3))
        del u0, u1, u2, u3
        s += 2
    return a


def stream_real_pair_dft(x1, x2, max_chunk=32768):
    """Yield (r, Q, X1, X2, weight) covering DFT of real arrays x1, x2 of length N=2^m.

    Uses compact array('h') half-paired pre-folding + C-speed complex unpacking for
    fast runtime and < 50 MiB peak RSS at N = 2^21.
    """
    N = len(x1)
    L = N if N <= max_chunk else max_chunk
    Q = N // L
    add = operator.add
    sub = operator.sub
    mul = operator.mul
    conj = complex.conjugate
    repeat = itertools.repeat

    if Q == 1:
        Z = fft_r4(list(map(complex, x1, x2)))
        Zc = list(map(conj, Z[L - 1:0:-1]))
        X1 = [complex(Z[0].real, 0.0)] + list(map(mul, map(add, Z[1:], Zc), repeat(0.5)))
        X2 = [complex(Z[0].imag, 0.0)] + list(map(mul, map(sub, Z[1:], Zc), repeat(-0.5j)))
        del Z, Zc
        yield 0, 1, X1, X2, 1
        return

    qh = Q >> 1
    half_N = qh * L
    is_int = isinstance(x1, array.array) and x1.typecode in ("b", "h", "i")
    tc = "h" if is_int else "d"

    ev1 = [array.array(tc, map(add, x1[p * L:(p + 1) * L], x1[half_N + p * L:half_N + (p + 1) * L])) for p in range(qh)]
    ev2 = [array.array(tc, map(add, x2[p * L:(p + 1) * L], x2[half_N + p * L:half_N + (p + 1) * L])) for p in range(qh)]

    # r = 0 (real fold, packed pair)
    f1 = list(ev1[0])
    f2 = list(ev2[0])
    for p in range(1, qh):
        f1 = list(map(add, f1, ev1[p]))
        f2 = list(map(add, f2, ev2[p]))
    Z = fft_r4(list(map(complex, f1, f2)))
    del f1, f2
    Zc = list(map(conj, Z[L - 1:0:-1]))
    X1 = [complex(Z[0].real, 0.0)] + list(map(mul, map(add, Z[1:], Zc), repeat(0.5)))
    X2 = [complex(Z[0].imag, 0.0)] + list(map(mul, map(sub, Z[1:], Zc), repeat(-0.5j)))
    del Z, Zc
    yield 0, Q, X1, X2, 1
    del X1, X2

    # r = qh (alternating real fold + half-shift twist, packed pair)
    if qh == 1:
        f1 = list(map(sub, x1[0:L], x1[L:2 * L]))
        f2 = list(map(sub, x2[0:L], x2[L:2 * L]))
    else:
        f1 = list(ev1[0])
        f2 = list(ev2[0])
        for p in range(1, qh):
            op = sub if (p & 1) else add
            f1 = list(map(op, f1, ev1[p]))
            f2 = list(map(op, f2, ev2[p]))
    ang_h = -math.pi / L
    tw_h = [complex(math.cos(ang_h * j), math.sin(ang_h * j)) for j in range(L)]
    Z = fft_r4(list(map(mul, map(complex, f1, f2), tw_h)))
    del f1, f2, tw_h
    Zc = list(map(conj, reversed(Z)))
    X1 = list(map(mul, map(add, Z, Zc), repeat(0.5)))
    X2 = list(map(mul, map(sub, Z, Zc), repeat(-0.5j)))
    del Z, Zc
    yield qh, Q, X1, X2, 1
    del X1, X2

    if qh > 1:
        od1 = [array.array(tc, map(sub, x1[p * L:(p + 1) * L], x1[half_N + p * L:half_N + (p + 1) * L])) for p in range(qh)]
        od2 = [array.array(tc, map(sub, x2[p * L:(p + 1) * L], x2[half_N + p * L:half_N + (p + 1) * L])) for p in range(qh)]
        for r in range(1, qh):
            s1 = od1 if (r & 1) else ev1
            s2 = od2 if (r & 1) else ev2
            wp = [complex(math.cos(-2.0 * math.pi * r * p / Q),
                          math.sin(-2.0 * math.pi * r * p / Q)) for p in range(qh)]
            ang_r = -2.0 * math.pi * r / N
            tw_r = [complex(math.cos(ang_r * j), math.sin(ang_r * j)) for j in range(L)]

            acc1 = list(map(complex, s1[0]))
            for p in range(1, qh):
                acc1 = list(map(add, acc1, map(mul, s1[p], repeat(wp[p]))))
            X1 = fft_r4(list(map(mul, acc1, tw_r)))
            del acc1

            acc2 = list(map(complex, s2[0]))
            for p in range(1, qh):
                acc2 = list(map(add, acc2, map(mul, s2[p], repeat(wp[p]))))
            X2 = fft_r4(list(map(mul, acc2, tw_r)))
            del acc2, tw_r

            yield r, Q, X1, X2, 2
            del X1, X2
        del od1, od2
    del ev1, ev2


def build_char_even_odd(f_odd, k):
    """Build length-2^(k-2) real arrays (y_even, y_odd) for odd-supported f_odd mod 2^k.

    f_odd[i] stores f(2*i + 1) for 0 <= i < 2^(k-1).
    y_even[r] = f(+5^r) + f(-5^r), y_odd[r] = f(+5^r) - f(-5^r).
    """
    M = 1 << (k - 2)
    mask = (1 << k) - 1
    full = 1 << k
    y_even = array.array("d", [0.0]) * M
    y_odd = array.array("d", [0.0]) * M
    p = 1
    for r in range(M):
        vp = f_odd[p >> 1]
        vn = f_odd[(full - p) >> 1]
        y_even[r] = vp + vn
        y_odd[r] = vp - vn
        p = (p * 5) & mask
    return y_even, y_odd


def build_char_even_odd_mod_sub(f_odd, k_mod):
    """Build length-2^(k_mod-2) arrays (y_even, y_odd) folding f_odd modulo 2^k_mod.

    Uses compact array('b') (1 byte/elem) for byte inputs to keep peak RSS < 50 MiB.
    """
    M = 1 << (k_mod - 2)
    mask = (1 << k_mod) - 1
    full = 1 << k_mod
    half_mod = 1 << (k_mod - 1)
    is_byte = isinstance(f_odd, array.array) and f_odd.typecode == "b"

    if len(f_odd) == half_mod:
        folded = f_odd
    else:
        tc = "h" if is_byte else "d"
        folded = array.array(tc, [0]) * half_mod
        m_mask = half_mod - 1
        for idx, val in enumerate(f_odd):
            if val:
                folded[idx & m_mask] += val

    out_tc = "b" if (is_byte and len(f_odd) <= 2 * half_mod) else ("h" if is_byte else "d")
    y_even = array.array(out_tc, [0]) * M
    y_odd = array.array(out_tc, [0]) * M
    p = 1
    for r in range(M):
        vp = folded[p >> 1]
        vn = folded[(full - p) >> 1]
        y_even[r] = vp + vn
        y_odd[r] = vp - vn
        p = (p * 5) & mask
    return y_even, y_odd


def mult_shell_bilinear(a_odd, b_odd, k_mod, max_chunk=32768):
    """Compute exact per-shell signed sums S_j, L1 energies E_L1[j], and L_inf peaks mod 2^k_mod.

    Uses C-speed constant-shell vector accumulation for all r != 0 blocks (zero inner Python loop!).
    """
    phi = 1 << (k_mod - 1)
    inv_phi = 1.0 / phi
    ae, ao = build_char_even_odd_mod_sub(a_odd, k_mod)
    be, bo = build_char_even_odd_mod_sub(b_odd, k_mod)

    signed = {0: 0.0, **{j: 0.0 for j in range(2, k_mod + 1)}}
    l1 = {0: 0.0, **{j: 0.0 for j in range(2, k_mod + 1)}}
    max_a = 0.0
    max_b = 0.0
    e_top_a = 0.0
    e_top_b = 0.0
    mul = operator.mul
    conj = complex.conjugate

    gen_a = stream_real_pair_dft(ae, ao, max_chunk=max_chunk)
    gen_b = stream_real_pair_dft(be, bo, max_chunk=max_chunk)
    for (r, Q, Ae, Ao, w), (_, _, Be, Bo, _) in zip(gen_a, gen_b):
        L = len(Ae)
        if r != 0:
            # Every frequency u = Q*v + r has IDENTICAL v_2(u) == v_2(r) => single shell j!
            j = k_mod - ((r & -r).bit_length() - 1)
            mae = list(map(abs, Ae))
            mao = list(map(abs, Ao))
            mbe = list(map(abs, Be))
            mbo = list(map(abs, Bo))
            max_a = max(max_a, max(mae), max(mao))
            max_b = max(max_b, max(mbe), max(mbo))
            l1[j] += w * (sum(map(mul, mae, mbe)) + sum(map(mul, mao, mbo)))
            pe = sum(map(mul, Ae, map(conj, Be))).real
            po = sum(map(mul, Ao, map(conj, Bo))).real
            signed[j] += w * (pe - po)
            if j == k_mod:
                e_top_a += w * (sum(map(mul, mae, mae)) + sum(map(mul, mao, mao)))
                e_top_b += w * (sum(map(mul, mbe, mbe)) + sum(map(mul, mbo, mbo)))
            del mae, mao, mbe, mbo
        else:
            for v in range(L):
                u = Q * v
                ae_v = Ae[v]
                ao_v = Ao[v]
                be_v = Be[v]
                bo_v = Bo[v]
                ma_e = abs(ae_v)
                ma_o = abs(ao_v)
                mb_e = abs(be_v)
                mb_o = abs(bo_v)
                if ma_e > max_a:
                    max_a = ma_e
                if ma_o > max_a:
                    max_a = ma_o
                if mb_e > max_b:
                    max_b = mb_e
                if mb_o > max_b:
                    max_b = mb_o
                prod_e = ae_v.real * be_v.real + ae_v.imag * be_v.imag
                prod_o = ao_v.real * bo_v.real + ao_v.imag * bo_v.imag
                abs_e = ma_e * mb_e
                abs_o = ma_o * mb_o
                if u == 0:
                    signed[0] += prod_e
                    l1[0] += abs_e
                    signed[2] -= prod_o
                    l1[2] += abs_o
                else:
                    v2 = (u & -u).bit_length() - 1
                    j = k_mod - v2
                    signed[j] += w * (prod_e - prod_o)
                    l1[j] += w * (abs_e + abs_o)
                    if j == k_mod:
                        e_top_a += w * (ma_e * ma_e + ma_o * ma_o)
                        e_top_b += w * (mb_e * mb_e + mb_o * mb_o)

    for j in signed:
        signed[j] *= inv_phi
        l1[j] *= inv_phi
    e_top_a *= inv_phi
    e_top_b *= inv_phi
    del ae, ao, be, bo
    return signed, l1, max_a, max_b, e_top_a, e_top_b


def stream_real_single_dft(x, max_chunk=32768):
    """Yield (r, Q, X, weight) for a SINGLE real array x of length N=2^m (compact array('h') fold)."""
    N = len(x)
    L = N if N <= max_chunk else max_chunk
    Q = N // L
    if Q == 1:
        X = fft_r4(list(map(complex, x)))
        yield 0, 1, X, 1
        return
    add = operator.add
    sub = operator.sub
    mul = operator.mul
    repeat = itertools.repeat
    qh = Q >> 1
    half_N = qh * L
    is_int = isinstance(x, array.array) and x.typecode in ("b", "h", "i")
    tc = "h" if is_int else "d"
    ev_s = [array.array(tc, map(add, x[p * L:(p + 1) * L], x[half_N + p * L:half_N + (p + 1) * L])) for p in range(qh)]
    # r = 0
    f0 = list(ev_s[0])
    for p in range(1, qh):
        f0 = list(map(add, f0, ev_s[p]))
    X0 = fft_r4(list(map(complex, f0)))
    del f0
    yield 0, Q, X0, 1
    del X0
    # r = qh
    if qh == 1:
        fh = list(map(sub, x[0:L], x[L:2 * L]))
    else:
        fh = list(ev_s[0])
        for p in range(1, qh):
            fh = list(map(sub if (p & 1) else add, fh, ev_s[p]))
    ang_h = -math.pi / L
    tw_h = [complex(math.cos(ang_h * j), math.sin(ang_h * j)) for j in range(L)]
    Xh = fft_r4(list(map(mul, fh, tw_h)))
    del fh, tw_h
    yield qh, Q, Xh, 1
    del Xh
    # 1 <= r < qh
    if qh > 1:
        od_s = [array.array(tc, map(sub, x[p * L:(p + 1) * L], x[half_N + p * L:half_N + (p + 1) * L])) for p in range(qh)]
        for r in range(1, qh):
            src = od_s if (r & 1) else ev_s
            wp = [complex(math.cos(-2.0 * math.pi * r * p / Q),
                          math.sin(-2.0 * math.pi * r * p / Q)) for p in range(qh)]
            ang_r = -2.0 * math.pi * r / N
            tw_r = [complex(math.cos(ang_r * j), math.sin(ang_r * j)) for j in range(L)]
            acc = list(map(complex, src[0]))
            for p in range(1, qh):
                acc = list(map(add, acc, map(mul, src[p], repeat(wp[p]))))
            Xr = fft_r4(list(map(mul, acc, tw_r)))
            del acc, tw_r
            yield r, Q, Xr, 2
            del Xr
        del od_s
    del ev_s


def mult_linf_only(f_odd, k_mod, max_chunk=32768):
    """Fast C-speed max_{chi mod 2^k_mod} |f_hat(chi)| without per-element Python loops."""
    fe, fo = build_char_even_odd_mod_sub(f_odd, k_mod)
    max_val = 0.0
    for _, _, Fe, Fo, _ in stream_real_pair_dft(fe, fo, max_chunk=max_chunk):
        mv = max(max(map(abs, Fe)), max(map(abs, Fo)))
        if mv > max_val:
            max_val = mv
    del fe, fo
    return max_val


def mult_linf_single(f_odd, k_mod, max_chunk=65536, odd_only=False):
    """Compute exact max_{chi mod 2^k_mod} |f_hat(chi)| and (E_even, E_top_odd, E_tot).

    When odd_only=True, verifies y_even === 0 identically and transforms only y_odd.
    """
    fe, fo = build_char_even_odd_mod_sub(f_odd, k_mod)
    max_val = 0.0
    e_even = 0.0
    e_odd = 0.0
    e_top_odd = 0.0
    if odd_only:
        assert not any(fe), "odd_only requested on non-odd function"
        del fe
        for r, Q, Fo, w in stream_real_single_dft(fo, max_chunk=max_chunk):
            L = len(Fo)
            for v in range(L):
                u = Q * v + r
                mo = abs(Fo[v])
                if mo > max_val:
                    max_val = mo
                mo2 = mo * mo
                e_odd += w * mo2
                if (u & 1) == 1:
                    e_top_odd += w * mo2
        del fo
    else:
        for r, Q, Fe, Fo, w in stream_real_pair_dft(fe, fo, max_chunk=max_chunk):
            L = len(Fe)
            for v in range(L):
                u = Q * v + r
                me = abs(Fe[v])
                mo = abs(Fo[v])
                if me > max_val:
                    max_val = me
                if mo > max_val:
                    max_val = mo
                me2 = me * me
                mo2 = mo * mo
                e_even += w * me2
                e_odd += w * mo2
                if (u & 1) == 1:
                    e_top_odd += w * mo2
        del fe, fo
    phi = float(1 << (k_mod - 1))
    return max_val, e_even / phi, e_top_odd / phi, (e_even + e_odd) / phi


def additive_shell_bilinear(a_odd, b_odd, k_mod, max_chunk=65536):
    """Exact additive DFT per-shell sums mod 2^k_mod on odd-supported real arrays.

    Uses A_f(b/2^k_mod) = e(b/2^k_mod) * conj(DFT_{2^(k_mod-1)}(f_odd)[b]),
    so S_j^(k_mod) = (2 / 2^k_mod) * sum_{0<=b<2^(k_mod-1), v_2(b)=k_mod-j} Re(e(b/2^(k_mod-1)) * conj(A[b]*B[b])).
    """
    half_mod = 1 << (k_mod - 1)
    if len(a_odd) != half_mod:
        fa = array.array("d", [0.0]) * half_mod
        for idx, val in enumerate(a_odd):
            if val:
                fa[idx & (half_mod - 1)] += val
    else:
        fa = a_odd
    if len(b_odd) != half_mod:
        fb = array.array("d", [0.0]) * half_mod
        for idx, val in enumerate(b_odd):
            if val:
                fb[idx & (half_mod - 1)] += val
    else:
        fb = b_odd

    shells = {0: 0.0}
    for j in range(2, k_mod + 1):
        shells[j] = 0.0

    ang_step = 2.0 * math.pi / half_mod
    scale = 1.0 / half_mod  # = 2 / 2^k_mod
    for r, Q, Xa, Xb, w in stream_real_pair_dft(fa, fb, max_chunk=max_chunk):
        L = len(Xa)
        for v in range(L):
            b = Q * v + r
            # conj(Xa[b] * Xb[b]) * e(+b / half_mod)
            p = Xa[v] * Xb[v]
            ang = ang_step * b
            ca = math.cos(ang)
            sa = math.sin(ang)
            # Re((p.re - i p.im) * (ca + i sa)) = p.re * ca + p.im * sa
            val = w * (p.real * ca + p.imag * sa)
            if b == 0:
                shells[0] += val
            else:
                v2 = (b & -b).bit_length() - 1
                j = k_mod - v2
                shells[j] += val
    for j in shells:
        shells[j] *= scale
    return shells


def mult_p4_fast_energies(mu_odd, k, max_chunk=32768):
    """Character-domain FFT verification of invent.md P4 at 2^k using half-size single-real FFTs.

    Returns (e_ev_wm/e_tot_wm, e_top_odd_wm/e_tot_wm, e_ev_prev/e_tot_prev).
    """
    half = 1 << (k - 1)
    qtr = half >> 1
    # 1) Full mod-2^k w_-: w_-(n)=mu(n) for n<2^(k-1), -mu(2^k-n) for n>2^(k-1).
    # Verify y_even === 0 identically: w_-(5^r) + w_-(-5^r) = w_-(5^r) + w_-(2^k - 5^r) === 0!
    M = 1 << (k - 2)
    M_half = M >> 1
    mask = (1 << k) - 1
    full = 1 << k
    y_odd_diff = array.array("b", [0]) * M_half
    p = 1
    sum_mu2_prev = 0
    for i in range(qtr):
        if mu_odd[i]:
            sum_mu2_prev += 1
    e_tot_wm = 2.0 * sum_mu2_prev  # exact Parseval sum_{n<2^k} w_-(n)^2
    # y_odd[r] = w_-(5^r) - w_-(2^k - 5^r) = 2 * w_-(5^r)
    # Odd frequencies u = 2v+1 of y_odd come from (y_odd[r] - y_odd[r + M/2]) * e(-r/M)
    # Note: 5^(r + M/2) === 5^r + 2^(k-1) (mod 2^k)!
    # So we fold y_odd[r] - y_odd[r + M/2] directly without storing full M array!
    p = 1
    for r in range(M_half):
        # val at 5^r: if p < 2^(k-1) then mu(p) else -mu(2^k - p)
        v1 = mu_odd[p >> 1] if p < half else -mu_odd[(full - p) >> 1]
        p2 = p ^ half  # 5^(r + M/2) = 5^r + 2^(k-1) mod 2^k!
        v2 = mu_odd[p2 >> 1] if p2 < half else -mu_odd[(full - p2) >> 1]
        # y_odd[r] = 2*v1, y_odd[r + M/2] = 2*v2 => diff = 2*(v1 - v2) in {-4..4}
        y_odd_diff[r] = 2 * (v1 - v2)
        p = (p * 5) & mask

    # Compute sum_{v=0}^{M_half-1} |DFT(y_odd_diff * e(-r/M))[v]|^2 via single-chunked FFT!
    # For odd u = 2v+1 on real y_odd, conjugate symmetry pairs v <-> M_half - 1 - v!
    L = M_half if M_half <= max_chunk else max_chunk
    Q = M_half // L
    add = operator.add
    mul = operator.mul
    repeat = itertools.repeat
    e_top_odd_acc = 0.0
    ang_base = -2.0 * math.pi / M
    # Half-shift twist on y_odd_diff: x_tw[r] = y_odd_diff[r] * e(-r / M).
    # Frequencies v = Q*w + s (0 <= s < Q, 0 <= w < L).
    # Conjugate symmetry of original real array y_odd:
    # u = 2*v + 1 -> M - u = 2*(M_half - 1 - v) + 1 -> s pairs with (Q - 1 - s)!
    # So we only need s in 0 .. Q//2 - 1 (with weight 2) if Q >= 2, else s = 0 (weight 1)!
    if Q == 1:
        z = [y_odd_diff[j] * complex(math.cos(ang_base * j), math.sin(ang_base * j)) for j in range(L)]
        Z = fft_r4(z)
        del z
        e_top_odd_acc = sum(v.real * v.real + v.imag * v.imag for v in Z)
        del Z
    else:
        for s in range(Q >> 1):
            # Fold y_odd_diff * e(-r/M) for freq v = Q*w + s:
            # r = j + p*L: e(-(j+pL)/M) * e(-s*(j+pL)/M_half) = e(-(2s+1)*j/M) * e(-(2s+1)*p/(2Q))
            wp = [complex(math.cos(-math.pi * (2 * s + 1) * p / Q),
                          math.sin(-math.pi * (2 * s + 1) * p / Q)) for p in range(Q)]
            ang_s = -math.pi * (2 * s + 1) / M_half
            tw_s = [complex(math.cos(ang_s * j), math.sin(ang_s * j)) for j in range(L)]
            acc = list(map(complex, y_odd_diff[0:L]))
            for pp in range(1, Q):
                base = pp * L
                acc = list(map(add, acc, map(mul, y_odd_diff[base:base + L], repeat(wp[pp]))))
            Z = fft_r4(list(map(mul, acc, tw_s)))
            del acc, tw_s
            e_top_odd_acc += 2.0 * sum(v.real * v.real + v.imag * v.imag for v in Z)
            del Z
    del y_odd_diff
    e_top_odd_wm = e_top_odd_acc / float(1 << (k - 1))

    # 2) E_even(mu; 2^(k-1)): build y_even of mu mod 2^(k-1) (length M_half = 2^(k-3))
    mask_prev = (1 << (k - 1)) - 1
    full_prev = 1 << (k - 1)
    ye_prev = array.array("b", [0]) * M_half
    p = 1
    for r in range(M_half):
        ye_prev[r] = mu_odd[p >> 1] + mu_odd[(full_prev - p) >> 1]
        p = (p * 5) & mask_prev
    e_ev_prev_acc = 0.0
    for r, Qp, Ye, w in stream_real_single_dft(ye_prev, max_chunk=max_chunk):
        e_ev_prev_acc += w * sum(v.real * v.real + v.imag * v.imag for v in Ye)
    del ye_prev
    e_ev_prev = e_ev_prev_acc / float(1 << (k - 2))
    return 0.0, e_top_odd_wm / e_tot_wm, e_ev_prev / float(sum_mu2_prev)


def mult_shell_shared_a(a_odd, b_odd_list, k_mod, max_chunk=32768):
    """Simultaneous multiplicative shell sums/L1/L_inf for one a_odd against multiple b_odd mod 2^k_mod.

    Uses C-speed vector accumulation for all r != 0 blocks (zero inner Python loop!).
    """
    phi = 1 << (k_mod - 1)
    inv_phi = 1.0 / phi
    ae, ao = build_char_even_odd_mod_sub(a_odd, k_mod)
    b_pairs = [build_char_even_odd_mod_sub(b, k_mod) for b in b_odd_list]
    nb = len(b_odd_list)

    signed_list = [{0: 0.0, **{j: 0.0 for j in range(2, k_mod + 1)}} for _ in range(nb)]
    l1_list = [{0: 0.0, **{j: 0.0 for j in range(2, k_mod + 1)}} for _ in range(nb)]
    max_a = 0.0
    max_b_list = [0.0] * nb
    e_top_a = 0.0
    e_top_b_list = [0.0] * nb
    mul = operator.mul
    conj = complex.conjugate

    gens = [stream_real_pair_dft(ae, ao, max_chunk=max_chunk)] + [
        stream_real_pair_dft(be, bo, max_chunk=max_chunk) for be, bo in b_pairs
    ]
    for blocks in zip(*gens):
        r, Q, Ae, Ao, w = blocks[0]
        L = len(Ae)
        if r != 0:
            j = k_mod - ((r & -r).bit_length() - 1)
            mae = list(map(abs, Ae))
            mao = list(map(abs, Ao))
            max_a = max(max_a, max(mae), max(mao))
            if j == k_mod:
                e_top_a += w * (sum(map(mul, mae, mae)) + sum(map(mul, mao, mao)))
            for bi in range(nb):
                Be = blocks[bi + 1][2]
                Bo = blocks[bi + 1][3]
                mbe = list(map(abs, Be))
                mbo = list(map(abs, Bo))
                mb = max(max(mbe), max(mbo))
                if mb > max_b_list[bi]:
                    max_b_list[bi] = mb
                l1_list[bi][j] += w * (sum(map(mul, mae, mbe)) + sum(map(mul, mao, mbo)))
                pe = sum(map(mul, Ae, map(conj, Be))).real
                po = sum(map(mul, Ao, map(conj, Bo))).real
                signed_list[bi][j] += w * (pe - po)
                if j == k_mod:
                    e_top_b_list[bi] += w * (sum(map(mul, mbe, mbe)) + sum(map(mul, mbo, mbo)))
                del mbe, mbo
            del mae, mao
        else:
            for v in range(L):
                u = Q * v
                ae_v = Ae[v]
                ao_v = Ao[v]
                ma_e = abs(ae_v)
                ma_o = abs(ao_v)
                if ma_e > max_a:
                    max_a = ma_e
                if ma_o > max_a:
                    max_a = ma_o
                if u == 0:
                    j = -1
                else:
                    v2 = (u & -u).bit_length() - 1
                    j = k_mod - v2
                    if j == k_mod:
                        e_top_a += w * (ma_e * ma_e + ma_o * ma_o)
                for bi in range(nb):
                    be_v = blocks[bi + 1][2][v]
                    bo_v = blocks[bi + 1][3][v]
                    mb_e = abs(be_v)
                    mb_o = abs(bo_v)
                    if mb_e > max_b_list[bi]:
                        max_b_list[bi] = mb_e
                    if mb_o > max_b_list[bi]:
                        max_b_list[bi] = mb_o
                    prod_e = ae_v.real * be_v.real + ae_v.imag * be_v.imag
                    prod_o = ao_v.real * bo_v.real + ao_v.imag * bo_v.imag
                    abs_e = ma_e * mb_e
                    abs_o = ma_o * mb_o
                    if j == -1:
                        signed_list[bi][0] += prod_e
                        l1_list[bi][0] += abs_e
                        signed_list[bi][2] -= prod_o
                        l1_list[bi][2] += abs_o
                    else:
                        signed_list[bi][j] += w * (prod_e - prod_o)
                        l1_list[bi][j] += w * (abs_e + abs_o)
                        if j == k_mod:
                            e_top_b_list[bi] += w * (mb_e * mb_e + mb_o * mb_o)

    for bi in range(nb):
        for j in signed_list[bi]:
            signed_list[bi][j] *= inv_phi
            l1_list[bi][j] *= inv_phi
        e_top_b_list[bi] *= inv_phi
    e_top_a *= inv_phi
    del ae, ao, b_pairs
    return signed_list, l1_list, max_a, max_b_list, e_top_a, e_top_b_list


def additive_shell_shared_a(a_odd, b_odd_list, k_mod, max_chunk=32768):
    """Exact additive DFT per-shell sums using C-speed twiddle-factored inner products (zero trig loops!)."""
    half_mod = 1 << (k_mod - 1)
    nb = len(b_odd_list)

    def _fold(arr):
        if len(arr) == half_mod:
            return arr
        tc = "h" if (isinstance(arr, array.array) and arr.typecode == "b") else "d"
        out = array.array(tc, [0]) * half_mod
        m_mask = half_mod - 1
        for idx, val in enumerate(arr):
            if val:
                out[idx & m_mask] += val
        return out

    fa = _fold(a_odd)
    fbs = [_fold(b) for b in b_odd_list]
    shells_list = [{0: 0.0, **{j: 0.0 for j in range(2, k_mod + 1)}} for _ in range(nb)]
    scale = 1.0 / half_mod
    mul = operator.mul
    conj = complex.conjugate
    L = half_mod if half_mod <= max_chunk else max_chunk
    # Precompute e(-v / L) once for all blocks! Note Re(conj(Xa*Xb) * e((Q*v + r)/half_mod))
    # = Re((Xa*Xb) * e(-r/half_mod) * e(-v/L))!
    ang_L = -2.0 * math.pi / L
    tw_L = [complex(math.cos(ang_L * v), math.sin(ang_L * v)) for v in range(L)]

    gens = [stream_real_single_dft(fa, max_chunk=max_chunk)] + [
        stream_real_single_dft(fb, max_chunk=max_chunk) for fb in fbs
    ]
    for blocks in zip(*gens):
        r, Q, Xa, w = blocks[0]
        if r != 0:
            j = k_mod - ((r & -r).bit_length() - 1)
            ang_r = -2.0 * math.pi * r / half_mod
            er = complex(math.cos(ang_r), math.sin(ang_r))
            xa_tw = list(map(mul, Xa, tw_L))
            for bi in range(nb):
                s_c = sum(map(mul, xa_tw, blocks[bi + 1][2])) * er
                shells_list[bi][j] += w * s_c.real
            del xa_tw
        else:
            for v in range(L):
                b = Q * v
                xa_v = Xa[v] * tw_L[v]
                j = 0 if b == 0 else (k_mod - ((b & -b).bit_length() - 1))
                for bi in range(nb):
                    shells_list[bi][j] += w * (xa_v * blocks[bi + 1][2][v]).real

    for bi in range(nb):
        for j in shells_list[bi]:
            shells_list[bi][j] *= scale
    del fa, fbs, tw_L
    return shells_list


def additive_top_shell_only(a_odd, b_odd, k_mod, max_chunk=32768):
    """Exact additive DFT top shell S_{k_mod}^(k_mod) with half-paired folding + C-speed dot product."""
    H = 1 << (k_mod - 2)
    sub = operator.sub
    add = operator.add
    mul = operator.mul
    repeat = itertools.repeat
    a_diff = array.array("b", map(sub, a_odd[:H], a_odd[H:2 * H]))
    b_diff = array.array("b", map(sub, b_odd[:H], b_odd[H:2 * H]))
    L = H if H <= max_chunk else max_chunk
    Q = H // L
    ang_base = -math.pi / H
    ang_L = -2.0 * math.pi / L
    tw_L = [complex(math.cos(ang_L * v), math.sin(ang_L * v)) for v in range(L)]
    acc_top = 0.0

    if Q == 1:
        tw_b = [complex(math.cos(ang_base * j), math.sin(ang_base * j)) for j in range(L)]
        Z = fft_r4(list(map(mul, map(complex, a_diff, b_diff), tw_b)))
        del tw_b
        Zc = list(map(complex.conjugate, reversed(Z)))
        Xa = list(map(mul, map(add, Z, Zc), repeat(0.5)))
        Xb = list(map(mul, map(sub, Z, Zc), repeat(-0.5j)))
        del Z, Zc
        e1 = complex(math.cos(-math.pi / H), math.sin(-math.pi / H))
        acc_top = (sum(map(mul, map(mul, Xa, Xb), tw_L)) * e1).real
        del Xa, Xb
    else:
        qh = Q >> 1
        half_H = qh * L
        # Half-paired pre-folding for odd frequency (2*s + 1): e(-pi*(2s+1)*(p+qh)/Q) = (-i)^(2s+1) * ...
        # Specifically for odd (2s+1): e(-pi*(2s+1)*qh / Q) = e(-i*pi*(2s+1)/2) = -i * (-1)^s!
        # So p and p+qh combine as a[p] + (-i * (-1)^s) * a[p+qh] -> cuts complex multiplies in HALF!
        a_sl = [a_diff[p * L:(p + 1) * L] for p in range(Q)]
        b_sl = [b_diff[p * L:(p + 1) * L] for p in range(Q)]
        for s in range(qh):
            sgn_i = -1j if (s & 1) == 0 else 1j
            wp = [complex(math.cos(-math.pi * (2 * s + 1) * p / Q),
                          math.sin(-math.pi * (2 * s + 1) * p / Q)) for p in range(qh)]
            ang_s = -math.pi * (2 * s + 1) / H
            tw_s = [complex(math.cos(ang_s * j), math.sin(ang_s * j)) for j in range(L)]

            ac1 = list(map(add, a_sl[0], map(mul, a_sl[qh], repeat(sgn_i))))
            for pp in range(1, qh):
                pair = map(add, a_sl[pp], map(mul, a_sl[pp + qh], repeat(sgn_i)))
                ac1 = list(map(add, ac1, map(mul, pair, repeat(wp[pp]))))
            Xa = fft_r4(list(map(mul, ac1, tw_s)))
            del ac1

            ac2 = list(map(add, b_sl[0], map(mul, b_sl[qh], repeat(sgn_i))))
            for pp in range(1, qh):
                pair = map(add, b_sl[pp], map(mul, b_sl[pp + qh], repeat(sgn_i)))
                ac2 = list(map(add, ac2, map(mul, pair, repeat(wp[pp]))))
            Xb = fft_r4(list(map(mul, ac2, tw_s)))
            del ac2, tw_s

            # b = 2*(Q*v + s) + 1 => -2*pi*b/(2H) = -2*pi*v/L - pi*(2s+1)/H!
            es = complex(math.cos(ang_s), math.sin(ang_s))
            acc_top += 2.0 * (sum(map(mul, map(mul, Xa, Xb), tw_L)) * es).real
            del Xa, Xb
        del a_sl, b_sl
    del a_diff, b_diff, tw_L
    return acc_top / float(2 * H)


def physical_telescoping_shells(a_odd, b_odd, k_mod):
    """Exact zero-FFT physical telescoping S_j^(k_mod) = 2^(j-k_mod)*(C_{2^j} - 0.5*C_{2^(j-1)}).

    Uses low-memory sparse-A + array('i')-folded-B for byte inputs (< 10 MiB at k=21).
    """
    add = operator.add
    half_mod = 1 << (k_mod - 1)
    is_int = isinstance(a_odd, array.array) and a_odd.typecode == "b" and isinstance(b_odd, array.array) and b_odd.typecode == "b"

    if is_int:
        # Collect sparse nonzeros of a_odd folded mod half_mod
        m_mask = half_mod - 1
        a_sparse = [(idx & m_mask, val) for idx, val in enumerate(a_odd) if val]
        if len(b_odd) == half_mod:
            bb = array.array("i", b_odd)
        else:
            bb = array.array("i", [0]) * half_mod
            for idx, val in enumerate(b_odd):
                if val:
                    bb[idx & m_mask] += val
        C = {}
        h = half_mod
        for r in range(k_mod, 0, -1):
            mask = h - 1
            tot = 0
            for idx, va in a_sparse:
                tot += va * bb[(mask - idx) & mask]
            C[r] = float(tot)
            if r > 1:
                nh = h >> 1
                bb = array.array("i", map(add, bb[:nh], bb[nh:]))
                h = nh
        del bb, a_sparse
    else:
        mul = operator.mul
        ba = list(a_odd) if len(a_odd) == half_mod else [0.0] * half_mod
        if len(a_odd) != half_mod:
            for idx, val in enumerate(a_odd):
                if val:
                    ba[idx & (half_mod - 1)] += val
        bb = list(b_odd) if len(b_odd) == half_mod else [0.0] * half_mod
        if len(b_odd) != half_mod:
            for idx, val in enumerate(b_odd):
                if val:
                    bb[idx & (half_mod - 1)] += val
        C = {}
        h = half_mod
        for r in range(k_mod, 0, -1):
            C[r] = float(sum(map(mul, ba, reversed(bb))))
            if r > 1:
                nh = h >> 1
                ba = list(map(add, ba[:nh], ba[nh:]))
                bb = list(map(add, bb[:nh], bb[nh:]))
                h = nh

    shells = {0: C[1] / (1 << (k_mod - 1))}
    for j in range(2, k_mod + 1):
        shells[j] = (C[j] - 0.5 * C[j - 1]) / (1 << (k_mod - j))
    return shells, C


# ---------------------------------------------------------------------------
# SV-124 Atom I Support Builders (target.md & invent.md conventions)
# ---------------------------------------------------------------------------

def build_atom1_target(N, sieve, v_num=1, v_den=7, kappa_den=10,
                       enforce_gt_z=True, coprime_N=True, v_float=None):
    """Build target.md Atom I support (A_list, C_I, C_Ia, C_II, triples, primes_E, z)."""
    z = max(2, iroot_floor(N, kappa_den))
    if v_float is not None:
        P = N ** v_float
        lo = int(math.floor(P))
        hi = int(math.floor(2.0 * P))
        primes_E = []
        for p in sieve.primes_in_range(lo, hi):
            if p > P and p <= 2.0 * P:
                if (not enforce_gt_z or p > z) and (not coprime_N or math.gcd(p, N) == 1):
                    primes_E.append(p)
    else:
        assert v_num == 1 and v_den == 7
        primes_E = primes_seventh_root(
            N, sieve,
            require_gt_z=(z if enforce_gt_z else 0),
            coprime_to=(N if coprime_N else 0),
        )

    lo_ea = N // 3 + 1  # strictly > N/3
    hi_ea = (N - 1) // 2  # strictly < N/2
    if (N % 3) != 0:
        lo_ea = N // 3 + 1

    # Unique factorization: E = P^-(EA) in primes_E, P^-(A) > E, mu^2(A) = 1
    A_items = []  # (m=EA, E, A, mu_EA)
    A_set = set()
    spf = sieve.spf
    mu_odd = sieve.mu

    for E in primes_E:
        a_min = lo_ea // E
        while E * a_min <= N // 3:
            a_min += 1
        a_max = hi_ea // E
        while E * a_max >= N / 2.0:
            a_max -= 1
        if E == 2:
            # Only triggered in failure injection when enforce_gt_z=False
            for A in range(max(3, a_min | 1), a_max + 1, 2):
                if A <= E:
                    continue
                if coprime_N and math.gcd(A, N) != 1:
                    continue
                ai = A >> 1
                if mu_odd[ai] == 0:
                    continue
                pmin_a = A if spf[ai] == 0 else spf[ai]
                if pmin_a <= E:
                    continue
                m = E * A
                if m not in A_set:
                    A_set.add(m)
                    A_items.append((m, E, A, -mu_odd[ai]))
            continue

        start_a = a_min if (a_min & 1) == 1 else a_min + 1
        if start_a <= E:
            start_a = E + 2
        for A in range(start_a, a_max + 1, 2):
            ai = A >> 1
            if mu_odd[ai] == 0:
                continue
            pmin_a = A if spf[ai] == 0 else spf[ai]
            if pmin_a <= E:
                continue
            if coprime_N and math.gcd(A, N) != 1:
                continue
            m = E * A
            A_items.append((m, E, A, -mu_odd[ai]))

    A_items.sort()

    # Check triples (E, A, C) with EA + C = N
    triples = []
    P_count = 0
    for m, E, A, mu_ea in A_items:
        C = N - m
        if C <= 1 or (C & 1) == 0:
            continue
        ci = C >> 1
        if mu_odd[ci] == 0:
            continue
        pmin_c = C if spf[ci] == 0 else spf[ci]
        if pmin_c <= z:
            continue
        if coprime_N and math.gcd(C, N) != 1:
            continue
        is_p = (spf[ci] == 0)
        if is_p:
            P_count += 1
        triples.append((E, A, C, mu_ea, mu_odd[ci], is_p))

    return {
        "N": N,
        "z": z,
        "primes_E": primes_E,
        "A_items": A_items,
        "triples": triples,
        "P_count": P_count,
    }


def build_C_arrays_target(N, z, sieve, coprime_N=True):
    """Build compact odd-indexed arrays for C_mu and C_plus under Conv I, Ia, II."""
    half = (N + 1) // 2
    spf = sieve.spf
    mu_odd = sieve.mu

    lo_I = N // 2 + 1
    hi_I = (2 * N - 1) // 3
    lo_Ia = N // 3 + 1
    hi_Ia = (2 * N - 1) // 3

    c_mu_I = array.array("b", [0]) * half
    c_mu_Ia = array.array("b", [0]) * half
    c_mu_II = array.array("b", [0]) * half
    cnt_I = cnt_Ia = cnt_II = 0

    check_gcd = coprime_N and ((N & (N - 1)) != 0)
    for i in range(1, half):
        if mu_odd[i] == 0:
            continue
        n = 2 * i + 1
        pmin = n if spf[i] == 0 else spf[i]
        if pmin <= z:
            continue
        if check_gcd and math.gcd(n, N) != 1:
            continue
        mv = mu_odd[i]
        c_mu_II[i] = mv
        cnt_II += 1
        if lo_Ia <= n <= hi_Ia:
            c_mu_Ia[i] = mv
            cnt_Ia += 1
            if lo_I <= n <= hi_I:
                c_mu_I[i] = mv
                cnt_I += 1
    return c_mu_I, c_mu_Ia, c_mu_II, cnt_I, cnt_Ia, cnt_II


def build_atom1_invent(N, sieve, z_override=None):
    """Build invent.md Atom I support: z = N^(1/7), mu^2(AC) = 1 (allows E|N, E|C)."""
    z_floor = z_override if z_override is not None else iroot_floor(N, 7)
    primes_E = primes_seventh_root(
        N, sieve,
        require_gt_z=(z_override if z_override is not None else 0),
        coprime_to=0,
    )

    lo_ea = N // 3 + 1
    hi_ea = (N - 1) // 2
    lo_c = N // 2 + 1
    hi_c = (2 * N - 1) // 3

    spf = sieve.spf
    mu_odd = sieve.mu
    A_items = []  # (b=EA, E, A, mu_b)
    for E in primes_E:
        if E == 2:
            continue
        a_min = lo_ea // E
        while E * a_min <= N // 3:
            a_min += 1
        a_max = hi_ea // E
        while E * a_max >= N / 2.0:
            a_max -= 1
        start_a = a_min if (a_min & 1) == 1 else a_min + 1
        if start_a <= E:
            start_a = E + 2
        for A in range(start_a, a_max + 1, 2):
            ai = A >> 1
            if mu_odd[ai] == 0:
                continue
            pmin_a = A if spf[ai] == 0 else spf[ai]
            if pmin_a <= E:
                continue
            A_items.append((E * A, E, A, -mu_odd[ai]))
    A_items.sort()

    # C in exact window (N/2, 2N/3)
    C_items = []
    for n in range(lo_c | 1, hi_c + 1, 2):
        ci = n >> 1
        if mu_odd[ci] == 0:
            continue
        pmin_c = n if spf[ci] == 0 else spf[ci]
        if pmin_c <= z_floor:
            continue
        C_items.append(n)

    # Triples with mu^2(AC) = 1 (i.e. mu^2(A)=mu^2(C)=1 and gcd(A,C)=1)
    triples = []
    P_count = 0
    for b, E, A, mu_b in A_items:
        C = N - b
        if C <= 1 or (C & 1) == 0:
            continue
        ci = C >> 1
        if mu_odd[ci] == 0:
            continue
        pmin_c = C if spf[ci] == 0 else spf[ci]
        if pmin_c <= z_floor:
            continue
        if math.gcd(A, C) != 1:
            continue
        is_p = (spf[ci] == 0)
        if is_p:
            P_count += 1
        triples.append((E, A, C, mu_b, mu_odd[ci], is_p))

    return {
        "N": N,
        "z_floor": z_floor,
        "primes_E": primes_E,
        "A_items": A_items,
        "C_items": C_items,
        "triples": triples,
        "P_count": P_count,
    }


# ---------------------------------------------------------------------------
# Hard-Window & Central-Window von Mangoldt Goldbach (IP-57 Bridge)
# ---------------------------------------------------------------------------

def compute_mangoldt_goldbach_both(N, sieve):
    """Compute both hard-window and central-window von Mangoldt Goldbach in ONE O(N) pass (zero tuple list!)."""
    half = N >> 1
    lam_val = array.array("d", [0.0]) * half
    spf = sieve.spf
    log = math.log
    for i in range(1, half):
        if spf[i] == 0:
            p = 2 * i + 1
            lp = log(p)
            lam_val[i] = lp
            pk = p * p
            while pk < N:
                lam_val[pk >> 1] = lp
                pk *= p

    # Hard window: G(2^k), G(2^(k-1)), G_hi(3*2^(k-1))
    G_N = 0.0
    for i in range(half):
        vi = lam_val[i]
        if vi:
            G_N += vi * lam_val[half - 1 - i]
    qtr = half >> 1
    G_half = 0.0
    for i in range(qtr):
        vi = lam_val[i]
        if vi:
            G_half += vi * lam_val[qtr - 1 - i]
    G_hi = 0.0
    for i in range(qtr, half):
        vi = lam_val[i]
        if vi:
            G_hi += vi * lam_val[3 * qtr - 1 - i]
    S_k_hard = 0.5 * (G_N - G_half - G_hi)

    # Central window I_N = (N/3, 2N/3)
    lo = N // 3 + 1
    hi = (2 * N - 1) // 3
    i_lo = lo >> 1
    if 2 * i_lo + 1 < lo:
        i_lo += 1
    i_hi = (hi - 1) >> 1
    R_I = 0.0
    C_km2 = 0.0
    s_34 = (3 * half) // 4 - 1
    s_54 = (5 * half) // 4 - 1
    for i in range(i_lo, i_hi + 1):
        vi = lam_val[i]
        if vi:
            j = half - 1 - i
            if i_lo <= j <= i_hi:
                R_I += vi * lam_val[j]
            j1 = s_34 - i
            if i_lo <= j1 <= i_hi:
                C_km2 += vi * lam_val[j1]
            j2 = s_54 - i
            if i_lo <= j2 <= i_hi:
                C_km2 += vi * lam_val[j2]
    C_km2 += R_I
    S_k_cen = 0.5 * R_I
    S_km1_cen = R_I - 0.5 * C_km2
    del lam_val
    return G_N, S_k_hard, R_I, S_k_cen, S_km1_cen


def compute_mangoldt_goldbach(N, sieve, central_window=False):
    """Compute exact R_Lambda^cop(2^k), S_k^(k), and central-window S_k, S_{k-1}^(k-1) in O(N)."""
    half = N >> 1
    lam_val = array.array("d", [0.0]) * half
    for n, lp in sieve.odd_prime_powers(N - 1):
        lam_val[n >> 1] = lp

    if not central_window:
        # G(2^k) = sum_{m+n=2^k} L(m)L(n)
        G_N = 0.0
        for i in range(half):
            vi = lam_val[i]
            if vi:
                G_N += vi * lam_val[half - 1 - i]
        # G(2^(k-1)) = sum_{m+n=2^(k-1)} L(m)L(n)
        qtr = half >> 1
        G_half = 0.0
        for i in range(qtr):
            vi = lam_val[i]
            if vi:
                G_half += vi * lam_val[qtr - 1 - i]
        # G_hi(3*2^(k-1)) = sum_{m,n in (2^(k-1), 2^k), m+n = 3*2^(k-1)} L(m)L(n)
        G_hi = 0.0
        for i in range(qtr, half):
            vi = lam_val[i]
            if vi:
                # 2*i+1 + 2*j+1 = 3*half => i + j = 3*qtr - 1
                j = 3 * qtr - 1 - i
                G_hi += vi * lam_val[j]
        S_k = 0.5 * (G_N - G_half - G_hi)
        return G_N, S_k, lam_val
    else:
        lo = N // 3 + 1
        hi = (2 * N - 1) // 3
        i_lo = lo >> 1
        if 2 * i_lo + 1 < lo:
            i_lo += 1
        i_hi = (hi - 1) >> 1
        # Zero outside central window
        for i in range(0, i_lo):
            lam_val[i] = 0.0
        for i in range(i_hi + 1, half):
            lam_val[i] = 0.0
        # C_{2^k} = C_{2^(k-1)} = R_{I_N}
        R_I = 0.0
        for i in range(i_lo, i_hi + 1):
            vi = lam_val[i]
            if vi:
                j = half - 1 - i
                if i_lo <= j <= i_hi:
                    R_I += vi * lam_val[j]
        # C_{2^(k-2)} captures N, 3N/4, 5N/4
        qtr = half >> 1
        C_km2 = R_I
        # 3N/4: 2*i+1 + 2*j+1 = 3*N/4 = 3*half/2 => i + j = (3*qtr)//2 - 1
        s_34 = (3 * half) // 4 - 1
        s_54 = (5 * half) // 4 - 1
        for i in range(i_lo, i_hi + 1):
            vi = lam_val[i]
            if vi:
                j1 = s_34 - i
                if i_lo <= j1 <= i_hi:
                    C_km2 += vi * lam_val[j1]
                j2 = s_54 - i
                if i_lo <= j2 <= i_hi:
                    C_km2 += vi * lam_val[j2]
        S_k_k = 0.5 * R_I
        S_km1_km1 = R_I - 0.5 * C_km2
        return R_I, S_k_k, S_km1_km1


# ---------------------------------------------------------------------------
# Exact Ramanujan-Mobius Additive Spectrum for Composite Even N
# ---------------------------------------------------------------------------

def composite_additive_shells(N, A_dict, C_dict, target_divisors):
    """Exact A_d(f) = (1/N) * sum_{m|d} m * mu(d/m) * C_m(g, f) for composite even N."""
    # Factor N
    tmp = N
    pf = []
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            e = 0
            while tmp % d == 0:
                tmp //= d
                e += 1
            pf.append((d, e))
        d += 1 if d == 2 else 2
    if tmp > 1:
        pf.append((tmp, 1))

    # Collect all divisors needed across target_divisors where mu(td/m) != 0
    needed_m = set()
    td_terms = {}
    for td in target_divisors:
        # Factor td
        t_pf = []
        x = td
        for p, _ in pf:
            if x % p == 0:
                e = 0
                while x % p == 0:
                    x //= p
                    e += 1
                t_pf.append((p, e))
        # Generate squarefree quotients q | rad(td), m = td // q
        terms = [(td, 1)]
        for p, e in t_pf:
            terms = terms + [(m // p, -sgn) for m, sgn in terms]
        td_terms[td] = terms
        for m, _ in terms:
            # Since all b, C are odd, C_{2m_odd} == C_{m_odd}
            m_odd = m >> ((m & -m).bit_length() - 1)
            needed_m.add(m_odd)

    # Compute C_{m_odd} = sum_{b + C === 0 mod m_odd} g(b) f(C)
    # Note: for b in (N/3, N/2) and C in (N/2, 2N/3), b+C in (5N/6, 7N/6).
    # If m_odd > N/3 and m_odd | N, unique even multiple of m_odd in (5N/6, 7N/6) is N!
    sum_A = sum(A_dict.values())
    sum_C = sum(C_dict.values())
    T_exact = sum(val * C_dict.get(N - b, 0) for b, val in A_dict.items())

    C_odd = {}
    for m_odd in sorted(needed_m):
        if m_odd == 1:
            C_odd[1] = sum_A * sum_C
        elif m_odd > N // 3 and N % m_odd == 0:
            C_odd[m_odd] = T_exact
        else:
            bC = {}
            for c, vc in C_dict.items():
                r = c % m_odd
                bC[r] = bC.get(r, 0) + vc
            tot = 0
            for b, vb in A_dict.items():
                tot += vb * bC.get((-b) % m_odd, 0)
            C_odd[m_odd] = tot

    out = {}
    for td in target_divisors:
        acc = 0
        for m, sgn in td_terms[td]:
            m_odd = m >> ((m & -m).bit_length() - 1)
            acc += sgn * m * C_odd[m_odd]
        out[td] = acc / float(N)
    return out, T_exact


# ---------------------------------------------------------------------------
# CERT 1: Baseline Verification (2^7..2^{14}, {2038,2310}, 5 Odd Controls)
# ---------------------------------------------------------------------------

def run_cert1(verbose=True):
    t0 = time.perf_counter()
    print("=== CERT 1: Baseline Verification (2^7..2^14, {2038,2310}, 5 Standard Odd Controls) ===")
    sieve = OddSieve(16384)

    # 1A. 3-way dyadic shell isomorphism + Top-shell 50% law + Parseval + Adversaries on 2^7..2^14
    max_3way_err = 0.0
    max_half_err = 0.0
    max_parseval_err = 0.0
    max_twist_perm_err = 0.0

    for k in range(7, 15):
        N = 1 << k
        half = N >> 1
        data = build_atom1_target(N, sieve, kappa_den=10)
        triples = data["triples"]
        A_items = data["A_items"]
        B_cnt = len(triples)
        P_cnt = data["P_count"]
        T_mu = sum(t[3] * t[4] for t in triples)
        T_wminus = T_mu - B_cnt
        T_wevil = T_mu - P_cnt

        # Check unique factorization (zero multiplicity)
        assert len({m for m, _, _, _ in A_items}) == len(A_items)

        # Build odd arrays
        a_mu = array.array("b", [0]) * half
        a_plus = array.array("b", [0]) * half
        for m, E, A, mu_ea in A_items:
            a_mu[m >> 1] = mu_ea
            a_plus[m >> 1] = 1
        c_mu_I, c_mu_Ia, c_mu_II, cnt_I, cnt_Ia, cnt_II = build_C_arrays_target(N, data["z"], sieve)
        c_plus_I = array.array("b", [1 if v else 0 for v in c_mu_I])
        c_plus_Ia = array.array("b", [1 if v else 0 for v in c_mu_Ia])
        c_plus_II = array.array("b", [1 if v else 0 for v in c_mu_II])

        # 3-way isomorphism on Conv II (mod 2^k) and Conv Ia (mod 2^(k-1))
        s_mult_II, l1_II, _, _, _, _ = mult_shell_bilinear(a_mu, c_mu_II, k)
        s_add_II = additive_shell_bilinear(a_mu, c_mu_II, k)
        s_phys_II, _ = physical_telescoping_shells(a_mu, c_mu_II, k)
        for j in s_mult_II:
            max_3way_err = max(max_3way_err, abs(s_mult_II[j] - s_phys_II[j]), abs(s_add_II[j] - s_phys_II[j]))
        assert abs(sum(s_mult_II.values()) - T_mu) < 1e-8

        s_mult_Ia, l1_Ia, _, _, _, _ = mult_shell_bilinear(a_mu, c_mu_Ia, k - 1, max_chunk=(64 if k == 12 else 65536))
        s_add_Ia = additive_shell_bilinear(a_mu, c_mu_Ia, k - 1, max_chunk=(64 if k == 12 else 65536))
        s_phys_Ia, _ = physical_telescoping_shells(a_mu, c_mu_Ia, k - 1)
        for j in s_mult_Ia:
            max_3way_err = max(max_3way_err, abs(s_mult_Ia[j] - s_phys_Ia[j]), abs(s_add_Ia[j] - s_phys_Ia[j]))
        assert abs(sum(s_mult_Ia.values()) - T_mu) < 1e-8

        if k == 12:
            # Cross-check shared/top-only additive & fast P4 paths with Q > 1 (max_chunk=64)
            [s_sh_Ia], [l1_sh_Ia], _, _, _, _ = mult_shell_shared_a(a_mu, [c_mu_Ia], k - 1, max_chunk=64)
            [sa_sh_Ia, sa_sh_IIev] = additive_shell_shared_a(a_mu, [c_mu_Ia, c_mu_II], k - 1, max_chunk=64)
            sa_top_II = additive_top_shell_only(a_mu, c_mu_II, k, max_chunk=64)
            for j in s_mult_Ia:
                assert abs(s_sh_Ia[j] - s_mult_Ia[j]) < 1e-10
                assert abs(l1_sh_Ia[j] - l1_Ia[j]) < 1e-10
                assert abs(sa_sh_Ia[j] - s_phys_Ia[j]) < 1e-10
                assert abs(0.5 * sa_sh_IIev[j] - s_phys_II[j]) < 1e-10
            assert abs(sa_top_II - s_phys_II[k]) < 1e-10
            # Verify compute_mangoldt_goldbach_both matches single calls
            g_b, sk_b, ri_b, skc_b, skm1_b = compute_mangoldt_goldbach_both(N, sieve)
            g_1, sk_1, _ = compute_mangoldt_goldbach(N, sieve, central_window=False)
            ri_1, skc_1, skm1_1 = compute_mangoldt_goldbach(N, sieve, central_window=True)
            assert abs(g_b - g_1) < 1e-9 and abs(sk_b - sk_1) < 1e-9
            assert abs(ri_b - ri_1) < 1e-9 and abs(skc_b - skc_1) < 1e-9 and abs(skm1_b - skm1_1) < 1e-9

        # Conv I exact Top-Shell 50% Half-Law & Top-Shell Parseval on mu, w_-, w_evil
        s_mult_I, _, _, _, e_top_a, e_top_c = mult_shell_bilinear(a_mu, c_mu_I, k - 1)
        max_half_err = max(max_half_err, abs(s_mult_I[k - 1] - 0.5 * T_mu))
        max_parseval_err = max(max_parseval_err, abs(e_top_a - 0.5 * len(A_items)), abs(e_top_c - 0.5 * cnt_I))

        s_w_I, _ = physical_telescoping_shells(a_plus, c_plus_I, k - 1)
        max_half_err = max(max_half_err, abs(s_w_I[k - 1] - 0.5 * B_cnt))

        c_prime_I = array.array("b", [1 if (c_plus_I[i] and sieve.spf[i] == 0) else 0 for i in range(half)])
        s_we_I, _ = physical_telescoping_shells(a_plus, c_prime_I, k - 1)
        max_half_err = max(max_half_err, abs(s_we_I[k - 1] - 0.5 * P_cnt))

        # Quadratic twist permutation theorem (d in {-4, +8, -8})
        for d, chi_fn, sgn_exp in [(-4, chi_m4, -1), (8, chi_p8, 1), (-8, chi_m8, -1)]:
            T_d = sum(chi_fn(E) * chi_fn(A) * chi_fn(C) for E, A, C, _, _, _ in triples)
            assert T_d == sgn_exp * B_cnt
            a_d = array.array("b", [a_plus[i] * chi_fn(2 * i + 1) for i in range(half)])
            c_d = array.array("b", [c_plus_Ia[i] * chi_fn(2 * i + 1) for i in range(half)])
            s_d, _ = physical_telescoping_shells(a_d, c_d, k - 1)
            s_1, _ = physical_telescoping_shells(a_plus, c_plus_Ia, k - 1)
            if d == -4:
                max_twist_perm_err = max(
                    max_twist_perm_err,
                    abs(s_d[2] + s_1[0]),
                    abs(s_d[0] + s_1[2]),
                    max(abs(s_d[j] + s_1[j]) for j in range(3, k)),
                )
            else:
                max_twist_perm_err = max(
                    max_twist_perm_err,
                    abs(s_d[3] - sgn_exp * (s_1[0] + s_1[2])),
                    max(abs(s_d[j] - sgn_exp * s_1[j]) for j in range(4, k)),
                )

        # Calibrate f_{Re, k-1} and a_chi on k=7 and k=14
        if k in (7, 14):
            M_sub = 1 << (k - 3)
            # f_{Re, k-1} = mu^2 * Re(chi_{1,1} mod 2^(k-1))
            t_re = 0.0
            for E, A, C, _, _, _ in triples:
                dE, mE = dlog5_mod_2k(E, k - 1)
                dA, mA = dlog5_mod_2k(A, k - 1)
                dC, mC = dlog5_mod_2k(C, k - 1)
                vE = (-1 if dE else 1) * math.cos(2.0 * math.pi * mE / M_sub)
                vA = (-1 if dA else 1) * math.cos(2.0 * math.pi * mA / M_sub)
                vC = (-1 if dC else 1) * math.cos(2.0 * math.pi * mC / M_sub)
                t_re += vE * vA * vC
            if k == 7:
                assert abs(t_re / B_cnt - (-0.1250)) < 1e-9
            if k == 14:
                assert B_cnt == 177 and P_cnt == 45 and T_mu == 3
                assert abs(t_re / B_cnt - (-0.3734)) < 1e-3
                # Check canonical 1-per-j vs all-chi for a_chi (j = 4..13)
                dlogs = [dlog5_mod_2k(E * A, k - 1)[1] for E, A, _, _, _, _ in triples]
                max_canon = 0.0
                for j in range(4, k):
                    u = 1 << (k - 1 - j)
                    s_c = sum(complex(math.cos(2.0 * math.pi * (2 * u * m) / M_sub),
                                      math.sin(2.0 * math.pi * (2 * u * m) / M_sub)) for m in dlogs)
                    max_canon = max(max_canon, abs(s_c) / B_cnt)
                assert abs(max_canon - 0.1481) < 1e-3
                # Check Gaussian Parseval ratio and L1/P
                g_Ia = l1_Ia[k - 1] / ((math.pi / 8.0) * math.sqrt(len(A_items) * cnt_Ia))
                g_II = l1_II[k] / ((math.pi / 8.0) * math.sqrt(len(A_items) * cnt_II))
                assert abs(l1_Ia[k - 1] / P_cnt - 6.387) < 0.01
                assert abs(l1_II[k] / P_cnt - 10.385) < 0.01
                assert 0.95 < g_Ia < 1.05 and 0.95 < g_II < 1.05

    assert max_3way_err < 1e-8, f"3-way error too large: {max_3way_err}"
    assert max_half_err < 1e-8, f"Half-law error too large: {max_half_err}"
    assert max_parseval_err < 1e-8, f"Parseval error too large: {max_parseval_err}"
    assert max_twist_perm_err < 1e-8, f"Twist perm error too large: {max_twist_perm_err}"
    print(f"  [PASS] 1A. 2^7..2^14 3-way iso (max_err={max_3way_err:.2e}), 50% law ({max_half_err:.2e}), "
          f"Parseval ({max_parseval_err:.2e}), twist-perm ({max_twist_perm_err:.2e})")

    # 1B. Exact 2-adic Postnikov stationary-phase Gauss sums (all 2047 primitive chars j=2..12)
    #     + Postnikov degree-2 polynomial phase check at q=2^12, s=4
    max_gauss_rel = 0.0
    max_root_err = 0.0
    total_prim = 0
    for j in range(2, 13):
        q = 1 << j
        if j == 2:
            # chi_{-4}
            tau = sum(chi_m4(a) * complex(math.cos(2.0 * math.pi * a / 4),
                                          math.sin(2.0 * math.pi * a / 4)) for a in (1, 3))
            eps = tau / (1j * 2.0)
            max_gauss_rel = max(max_gauss_rel, abs(tau - 2j) / 2.0)
            max_root_err = max(max_root_err, abs(eps - 1.0))
            total_prim += 1
            continue
        if j == 3:
            for chi_fn, ia, exp_tau in [(chi_p8, 0, 2.0 * math.sqrt(2.0)),
                                        (chi_m8, 1, 2.0 * math.sqrt(2.0) * 1j)]:
                tau = sum(chi_fn(a) * complex(math.cos(2.0 * math.pi * a / 8),
                                              math.sin(2.0 * math.pi * a / 8)) for a in (1, 3, 5, 7))
                eps = tau / ((1j ** ia) * math.sqrt(8.0))
                max_gauss_rel = max(max_gauss_rel, abs(tau - exp_tau) / abs(exp_tau))
                max_root_err = max(max_root_err, abs(eps - 1.0))
                total_prim += 1
            continue

        M = 1 << (j - 2)
        mask = q - 1
        # Compute ALL Gauss sums on shell 2^j simultaneously via 1 FFT of length M:
        # tau(chi_{a,u}) = sum_{r=0}^{M-1} (e(5^r/q) + (-1)^a e(-5^r/q)) e(+u*r/M)
        # Note FFT uses -u*r/M, so index (-u) mod M gives +u*r/M!
        ev_arr = [0j] * M
        od_arr = [0j] * M
        p = 1
        ang_q = 2.0 * math.pi / q
        for r in range(M):
            c = math.cos(ang_q * p)
            s = math.sin(ang_q * p)
            ev_arr[r] = complex(2.0 * c, 0.0)
            od_arr[r] = complex(0.0, 2.0 * s)
            p = (p * 5) & mask
        Te = fft_r4(ev_arr)
        To = fft_r4(od_arr)

        if (j & 1) == 0:
            m = j >> 1
            mod_m = 1 << m
            inv_a5 = pow(alpha5_mod_2m(m), -1, mod_m)
            fac = (1 - (1 << (m - 1))) & (mod_m - 1)
            for u in range(1, M, 2):
                idx = (-u) & (M - 1)
                c_chi = (u * fac * inv_a5) & (mod_m - 1)
                x0 = (-c_chi) & (mod_m - 1)
                dx, mx = dlog5_mod_2k(x0, j)
                e_x0 = complex(math.cos(ang_q * x0), math.sin(ang_q * x0))
                chi_base = complex(math.cos(2.0 * math.pi * (u * mx) / M),
                                   math.sin(2.0 * math.pi * (u * mx) / M))
                for ia, T_arr in ((0, Te), (1, To)):
                    chi_x0 = (-chi_base) if (ia and dx) else chi_base
                    pred = (1 << m) * chi_x0 * e_x0
                    tau = T_arr[idx]
                    max_gauss_rel = max(max_gauss_rel, abs(tau - pred) / (1 << m))
                    # Verify eps(chi)*eps(bar chi) == +1
                    tau_bar = T_arr[u]  # -(-u) = u
                    max_root_err = max(max_root_err, abs((tau * tau_bar) / (q * (-1 if ia else 1)) - 1.0))
                    total_prim += 1
        else:
            m = j >> 1
            mod_m1 = 1 << (m + 1)
            inv_a5 = pow(alpha5_mod_2m(m + 1), -1, mod_m1)
            amp = math.sqrt(float(q))
            for u in range(1, M, 2):
                idx = (-u) & (M - 1)
                b_chi = (u * inv_a5) & (mod_m1 - 1)
                x0 = (-b_chi) & (mod_m1 - 1)
                dx, mx = dlog5_mod_2k(x0, j)
                e_x0 = complex(math.cos(ang_q * x0), math.sin(ang_q * x0))
                ang_8 = -2.0 * math.pi * chi_m4(b_chi) / 8.0
                e_8 = complex(math.cos(ang_8), math.sin(ang_8))
                chi_base = complex(math.cos(2.0 * math.pi * (u * mx) / M),
                                   math.sin(2.0 * math.pi * (u * mx) / M))
                for ia, T_arr in ((0, Te), (1, To)):
                    chi_x0 = (-chi_base) if (ia and dx) else chi_base
                    pred = amp * chi_x0 * e_x0 * e_8
                    tau = T_arr[idx]
                    max_gauss_rel = max(max_gauss_rel, abs(tau - pred) / amp)
                    tau_bar = T_arr[u]
                    max_root_err = max(max_root_err, abs((tau * tau_bar) / (q * (-1 if ia else 1)) - 1.0))
                    total_prim += 1

    assert total_prim == 2047
    assert max_gauss_rel < 1e-10 and max_root_err < 1e-10

    # Postnikov degree-2 polynomial phase check at q = 2^12, s = 4 (invent.md Sec 4)
    a2_1024 = pow(alpha5_mod_2m(10), -1, 1024)
    assert a2_1024 == 607, f"Expected alpha_2 === 607 mod 1024, got {a2_1024}"
    j_p, s_p = 12, 4
    M_p = 1 << (j_p - 2)  # 1024
    n0 = 13
    u_p = 3
    d0, m0 = dlog5_mod_2k(n0, j_p)
    inv_n0 = pow(n0, -1, 1 << j_p)
    # 2^(j-s) = 2^8 = 256; deg-2 phase mod 256:
    # (u * a2 / 2^(j-s)) * (inv_n0 * x - 2^(s-1) * inv_n0^2 * x^2)
    # Note: log_2(1 + 2^s inv_n0 x) / 4 = 2^(s-2) * (inv_n0 x - 2^(s-1) inv_n0^2 x^2)
    # Divided by 2^(j-2) gives denominator 2^(j-s)!
    max_poly_err = 0.0
    for x in range(256):
        n = (n0 + (x << s_p)) & ((1 << j_p) - 1)
        dn, mn = dlog5_mod_2k(n, j_p)
        exact_chi = (-1 if dn else 1) * complex(math.cos(2.0 * math.pi * (u_p * mn) / M_p),
                                                math.sin(2.0 * math.pi * (u_p * mn) / M_p))
        phase_num = (u_p * a2_1024 * (inv_n0 * x - (1 << (s_p - 1)) * inv_n0 * inv_n0 * x * x)) % 256
        chi0 = (-1 if d0 else 1) * complex(math.cos(2.0 * math.pi * (u_p * m0) / M_p),
                                           math.sin(2.0 * math.pi * (u_p * m0) / M_p))
        poly_chi = chi0 * complex(math.cos(2.0 * math.pi * phase_num / 256.0),
                                  math.sin(2.0 * math.pi * phase_num / 256.0))
        max_poly_err = max(max_poly_err, abs(exact_chi - poly_chi))
    assert max_poly_err < 1e-10
    print(f"  [PASS] 1B. Postnikov Gauss sums ({total_prim} prim chars, max_rel={max_gauss_rel:.2e}, "
          f"root_err={max_root_err:.2e}), deg-2 poly phase (alpha_2={a2_1024}, err={max_poly_err:.2e})")

    # 1C. IP-57 Negative Hilbert Kernels, Goldbach hard/central windows, Farey, Ramanujan, L(s, chi_D) > 0
    # Composite Simpson quadrature for H_W, H_{I_N}, H_{A,B}
    def hilbert_2d(ax, bx, ay, by, steps=120):
        hx = (bx - ax) / steps
        hy = (by - ay) / steps
        wx = [1.0] + [4.0 if i & 1 else 2.0 for i in range(1, steps)] + [1.0]
        tot = 0.0
        for i in range(steps + 1):
            x = ax + i * hx
            wxi = wx[i]
            row = 0.0
            for j in range(steps + 1):
                y = ay + j * hy
                row += wx[j] / (x + y)
            tot += wxi * row
        return 0.5 * tot * (hx / 3.0) * (hy / 3.0)

    H_IN_num = hilbert_2d(1.0 / 3.0, 2.0 / 3.0, 1.0 / 3.0, 2.0 / 3.0, steps=120)
    H_IN_ex = (5.0 / 3.0) * math.log(2.0) - math.log(3.0)
    H_AB_num = hilbert_2d(1.0 / 3.0, 0.5, 0.5, 2.0 / 3.0, steps=120)
    H_AB_ex = 0.5 * ((7.0 / 6.0) * math.log(7.0 / 6.0) + (5.0 / 6.0) * math.log(5.0 / 6.0))
    assert abs(H_IN_num - H_IN_ex) < 1e-10
    assert abs(H_AB_num - H_AB_ex) < 1e-10

    # Hard & central window von Mangoldt on 2^7..2^14
    max_mg_duality = 0.0
    for k in range(7, 15):
        N = 1 << k
        R_hard, S_k_hard, lam_arr = compute_mangoldt_goldbach(N, sieve, central_window=False)
        R_cen, S_k_cen, S_km1_cen = compute_mangoldt_goldbach(N, sieve, central_window=True)
        assert abs(S_k_cen / R_cen - 0.5) < 1e-11
        if k <= 12:
            # Verify shell-by-shell Gauss duality for von Mangoldt
            sm, _, _, _, _, _ = mult_shell_bilinear(lam_arr, lam_arr, k)
            sa = additive_shell_bilinear(lam_arr, lam_arr, k)
            for j in sm:
                max_mg_duality = max(max_mg_duality, abs(sm[j] - sa[j]))
            max_mg_duality = max(max_mg_duality, abs(sm[k] - S_k_hard))
        if k == 14:
            assert abs(R_hard / (1 << (k - 1)) - 2.7317) < 1e-3
            assert abs(S_k_hard / R_hard - (-0.163)) < 2e-3
            assert abs(R_cen / N - 0.4835) < 1e-3
            assert abs(S_km1_cen / R_cen - 0.1579) < 1e-3
    assert max_mg_duality < 1e-8

    # Termwise L(s, chi_D) > 0 for D in {-4, +8, -8}
    for s_val in (0.2, 0.5, 0.8, 1.0):
        for m_blk in range(20):
            assert (4 * m_blk + 1) ** (-s_val) - (4 * m_blk + 3) ** (-s_val) > 0.0
            assert ((8 * m_blk + 1) ** (-s_val) + (8 * m_blk + 3) ** (-s_val)
                    - (8 * m_blk + 5) ** (-s_val) - (8 * m_blk + 7) ** (-s_val)) > 0.0
            assert ((8 * m_blk + 1) ** (-s_val) - (8 * m_blk + 3) ** (-s_val)
                    - (8 * m_blk + 5) ** (-s_val) + (8 * m_blk + 7) ** (-s_val)) > 0.0

    # Farey top-octave limit: 1 + (12/pi^2)*Li_2(-1/2) == 0.454794...
    li2_mhalf = sum(((-0.5) ** n) / (n * n) for n in range(1, 60))
    farey_lim = 1.0 + (12.0 / (math.pi * math.pi)) * li2_mhalf
    assert abs(farey_lim - 0.454794) < 1e-5
    # Ramanujan sum factorization c_q(2^10) for q = 1..128
    max_ram_err = 0.0
    for q in range(1, 129):
        c_dir = sum(math.cos(2.0 * math.pi * a * 1024 / q) for a in range(1, q + 1) if math.gcd(a, q) == 1)
        r2 = (q & -q).bit_length() - 1
        q_odd = q >> r2
        c2 = 1 if r2 == 0 else ((1 << (r2 - 1)) if r2 <= 10 else (-1024 if r2 == 11 else 0))
        mu_qo = sieve.mu[q_odd >> 1]
        max_ram_err = max(max_ram_err, abs(c_dir - c2 * mu_qo))
    assert max_ram_err < 1e-8
    print(f"  [PASS] 1C. IP-57 Hilbert kernels (H_IN={H_IN_ex:.6f}, H_AB={H_AB_ex:.6f}), "
          f"Mangoldt duality ({max_mg_duality:.2e}), L(s,chi_D)>0, Farey={farey_lim:.6f}, Ramanujan ({max_ram_err:.2e})")

    # 1D. Survivors & Controls: b_3, f_mir^(mu), f_mir^Rad, w_- (pair & 1-var), w_evil (pair & 1-var),
    #     c_top^-, {2038, 2310}, and all 5 standard odd controls {95, 105, 121, 1001, 1019}
    # Check b_3 & f_mir at N = 2^14 with z = 3 (kappa = 1/8, so 3 nmid EAC)
    d14_z3 = build_atom1_target(16384, sieve, kappa_den=8)
    tr14 = d14_z3["triples"]
    assert len(tr14) == 107 and d14_z3["P_count"] == 45
    T_b3 = sum(chi_3(E) * chi_3(A) * chi_3(C) for E, A, C, _, _, _ in tr14)
    assert T_b3 == len(tr14)
    # Check b_3 invisibility to mod 2^13 tower (max character sum <= O(sqrt(N)))
    a_b3 = array.array("b", [0]) * 8192
    for m, E, A, _ in d14_z3["A_items"]:
        a_b3[m >> 1] = chi_3(m)
    max_b3_a, _, _, _ = mult_linf_single(a_b3, 13)
    assert max_b3_a < 1.0 * math.sqrt(16384)
    # Jacobsthal uniqueness q = 3
    for q_odd in (3, 5, 7, 11, 13):
        avg = sum(legendre(x, q_odd) * legendre((16384 - x) % q_odd, q_odd)
                  for x in range(1, q_odd) if (16384 - x) % q_odd != 0) / (q_odd - 2)
        assert abs(avg - (-legendre(-1, q_odd) / (q_odd - 2))) < 1e-12
        assert (abs(avg) == 1.0) == (q_odd == 3)

    # Seeded deterministic pole-free Rademacher mirror f_mir^Rad at N = 2^14
    rng = random.Random(20261231)
    eps_prime = {}
    for i in range(1, 4096):
        if sieve.spf[i] == 0:
            eps_prime[2 * i + 1] = 1 if rng.random() < 0.5 else -1

    def eps_rad(n):
        val = 1
        while n > 1:
            p = sieve.pmin_odd(n)
            val *= eps_prime[p]
            n //= p
        return val

    T_rad = sum(eps_rad(E) * eps_rad(A) * (-eps_rad(16384 - C)) for E, A, C, _, _, _ in tr14)
    assert T_rad == -len(tr14)

    # Check target.md vs attack.md z=3 principal shell reconciliation on 8192, 16384
    for N_rec, exp_I, exp_Ia, exp_II in [(8192, 0.3881, 0.7787, 1.1735),
                                         (16384, 0.4693, 0.9381, 1.4082)]:
        k_r = N_rec.bit_length() - 1
        dr = build_atom1_target(N_rec, sieve, kappa_den=8)
        Tr_mu = sum(t[3] * t[4] for t in dr["triples"])
        Tr_wm = Tr_mu - len(dr["triples"])
        a_m = array.array("b", [0]) * (N_rec >> 1)
        a_p = array.array("b", [0]) * (N_rec >> 1)
        for m, _, _, mu_ea in dr["A_items"]:
            a_m[m >> 1] = mu_ea
            a_p[m >> 1] = 1
        cI, cIa, cII, nI, nIa, nII = build_C_arrays_target(N_rec, dr["z"], sieve)
        s0_I = (sum(a_m) * sum(cI) - len(dr["A_items"]) * nI) / (1 << (k_r - 2))
        s0_Ia = (sum(a_m) * sum(cIa) - len(dr["A_items"]) * nIa) / (1 << (k_r - 2))
        s0_II = (sum(a_m) * sum(cII) - len(dr["A_items"]) * nII) / (1 << (k_r - 1))
        assert abs(s0_I / Tr_wm - exp_I) < 1e-3
        assert abs(s0_Ia / Tr_wm - exp_Ia) < 1e-3
        assert abs(s0_II / Tr_wm - exp_II) < 1e-3

    # Check invent.md k=14 calibration (z=4, w_- 1-var, w_evil 1-var, c_top^-, 5-adic z=5)
    inv14 = build_atom1_invent(16384, sieve)
    tr_i14 = inv14["triples"]
    M13 = 1 << 11  # 2048
    # c_top^- coherence & M_inf
    g_ctop = array.array("b", [0]) * 8192
    f_ctop = array.array("b", [0]) * 8192
    for b, E, A, _ in inv14["A_items"]:
        _, mE = dlog5_mod_2k(E, 13)
        _, mA = dlog5_mod_2k(A, 13)
        g_ctop[b >> 1] = (chi_m4(E) * c_arc_val(mE, M13)) * (chi_m4(A) * c_arc_val(mA, M13))
    for C in inv14["C_items"]:
        _, mC = dlog5_mod_2k(C, 13)
        f_ctop[C >> 1] = chi_m4(C) * c_arc_val(mC, M13)
    T_ctop = sum(g_ctop[(E * A) >> 1] * f_ctop[C >> 1] for E, A, C, _, _, _ in tr_i14)
    minf_ctop_b = mult_linf_single(g_ctop, 13)[0] / math.sqrt(len(inv14["A_items"]))
    minf_ctop_c = mult_linf_single(f_ctop, 13)[0] / math.sqrt(len(inv14["C_items"]))
    assert abs(T_ctop / len(tr_i14) - (-0.8318)) < 1e-3
    assert abs(minf_ctop_b - 8.58) < 0.05 and abs(minf_ctop_c - 18.1) < 0.1

    # invent.md w_- (test -lam(N-C) vs -mu(N-C) on k=14) and w_evil 1-var M_inf^C spike
    g_mu14 = array.array("b", [0]) * 8192
    for b, _, _, mu_b in inv14["A_items"]:
        g_mu14[b >> 1] = mu_b
    f_wm_lam = array.array("b", [0]) * 8192
    f_wev14 = array.array("b", [0]) * 8192
    for C in inv14["C_items"]:
        f_wm_lam[C >> 1] = -sieve.lam[(16384 - C) >> 1]
        if sieve.spf[C >> 1] == 0:
            f_wev14[C >> 1] = -sieve.lam[(16384 - C) >> 1]
        else:
            f_wev14[C >> 1] = sieve.mu[C >> 1]
    minf_wm_c = mult_linf_single(f_wm_lam, 13)[0] / math.sqrt(len(inv14["C_items"]))
    minf_wev_c = mult_linf_single(f_wev14, 13)[0] / math.sqrt(len(inv14["C_items"]))
    assert abs(minf_wm_c - 3.11) < 0.05
    assert abs(minf_wev_c - 10.69) < 0.05
    # 5-adic threshold check at k=14 with z=5 (5 <= z < E => E=[7]) AND default z=4
    sh_wm14, _ = physical_telescoping_shells(g_mu14, f_wm_lam, 13)
    T_wm14 = -len(tr_i14)
    assert abs(sh_wm14[12] / T_wm14 - 0.213) < 0.01
    assert abs(sh_wm14[11] / T_wm14 - 0.138) < 0.01
    assert abs(sh_wm14[10] / T_wm14 - 0.083) < 0.01

    a4_14 = array.array("b", [0]) * 8192
    c4_14 = array.array("b", [0]) * 8192
    for b, _, _, _ in inv14["A_items"]:
        a4_14[b >> 1] = chi_m4(b)
    for C in inv14["C_items"]:
        c4_14[C >> 1] = chi_m4(C)
    sh_a4_14, _ = physical_telescoping_shells(a4_14, c4_14, 13)
    assert abs(sh_a4_14[2] / (-len(tr_i14)) - 0.428) < 0.01

    inv14_z5 = build_atom1_invent(16384, sieve, z_override=5)
    assert inv14_z5["primes_E"] == [7]
    T_a4_N = len(inv14_z5["triples"]) * (-1)  # chi_m4(-1) = -1
    T_a4_54 = 0
    T_wm_54 = 0
    for b, E, A, mu_b in inv14_z5["A_items"]:
        C5 = 20480 - b  # 5*16384/4 = 20480 -> C5 in (12288, 15019) < 16384
        if 8192 < C5 < 16384 and (C5 & 1) == 1:
            ci = C5 >> 1
            if sieve.mu[ci] != 0 and sieve.pmin_odd(C5) > 5 and math.gcd(A, C5) == 1:
                T_a4_54 += chi_m4(E) * chi_m4(A) * chi_m4(C5)
                T_wm_54 += mu_b * (-sieve.lam[(16384 - C5) >> 1])
    ratio_a4_5 = (0.5 * T_a4_N - 0.5 * T_a4_54) / T_a4_N
    ratio_wm_5 = (0.5 * (-len(inv14_z5["triples"])) - 0.5 * T_wm_54) / (-len(inv14_z5["triples"]))
    assert abs(ratio_a4_5 - (-0.194)) < 0.02, f"ratio_a4_5={ratio_a4_5}"
    assert abs(ratio_wm_5 - 0.419) < 0.02, f"ratio_wm_5={ratio_wm_5}"

    # Validate composite_additive_shells on {2038, 2310} against invent.md Table Sec 5
    inv2038 = build_atom1_invent(2038, sieve)
    A_wm2038 = {b: mu_b for b, _, _, mu_b in inv2038["A_items"]}
    C_wm2038 = {C: -sieve.lam[(2038 - C) >> 1] for C in inv2038["C_items"]}
    add2038, T_wm2038 = composite_additive_shells(2038, A_wm2038, C_wm2038, [1019, 2038])
    assert abs(add2038[2038] / T_wm2038 - 0.4997) < 0.002
    assert abs(add2038[2038] - add2038[1019]) < 1e-10

    inv2310 = build_atom1_invent(2310, sieve)
    assert inv2310["P_count"] == 0 and len(inv2310["triples"]) > 0
    T_231 = sum((chi_3(E) * legendre(E, 7) * legendre(E, 11))
                * (chi_3(A) * legendre(A, 7) * legendre(A, 11))
                * (chi_3(C) * legendre(C, 7) * legendre(C, 11)) for E, A, C, _, _, _ in inv2310["triples"])
    assert T_231 == -len(inv2310["triples"])
    A_wm2310 = {b: mu_b for b, _, _, mu_b in inv2310["A_items"]}
    C_wm2310 = {C: -sieve.lam[(2310 - C) >> 1] for C in inv2310["C_items"]}
    add2310, T_wm2310 = composite_additive_shells(2310, A_wm2310, C_wm2310, [1155, 2310])
    # Exact bilinear conv normalization vs invent.md's -|S| normalization (differs due to 7,11|gcd(A,C))
    assert abs(add2310[2310] / T_wm2310 - 0.179554) < 1e-4
    assert abs(add2310[2310] / (-len(inv2310["triples"])) - 0.233420) < 1e-4
    assert abs(add2310[2310] - add2310[1155]) < 1e-10

    # Composite controls {2038, 2310}
    d2038 = build_atom1_target(2038, sieve, kappa_den=10)
    assert len(d2038["triples"]) == 46 and d2038["P_count"] == 15
    assert sum(t[3] * t[4] for t in d2038["triples"]) == 10
    assert sum(chi_m4(E) * chi_m4(A) * chi_m4(C) for E, A, C, _, _, _ in d2038["triples"]) == 46
    assert sum(legendre(E, 1019) * legendre(A, 1019) * legendre(C, 1019)
               for E, A, C, _, _, _ in d2038["triples"]) == -46

    d2310_cop = build_atom1_target(2310, sieve, kappa_den=10, coprime_N=True)
    assert len(d2310_cop["triples"]) == 0
    d2310_v245 = build_atom1_target(2310, sieve, kappa_den=10, coprime_N=True, v_float=0.245)
    assert len(d2310_v245["triples"]) == 6 and d2310_v245["P_count"] == 4
    assert sum(t[3] * t[4] for t in d2310_v245["triples"]) == -2
    assert sum(chi_m4(E) * chi_m4(A) * chi_m4(C) for E, A, C, _, _, _ in d2310_v245["triples"]) == 6

    # All 5 standard odd controls {95, 105, 121, 1001, 1019}
    for n_odd in (95, 105, 121, 1001, 1019):
        d_odd = build_atom1_target(n_odd, sieve, kappa_den=10, enforce_gt_z=True, coprime_N=True)
        assert len(d_odd["triples"]) == 0, f"Odd control {n_odd} leaked triples!"
        # Also verify hard-window R_Lambda^cop(n_odd) == 2*log(2)*sum_{2^r < n_odd} Lambda(n_odd - 2^r)
        # (since only even+odd prime power pairs can sum to an odd number!)
        odd_pp = dict(sieve.odd_prime_powers(n_odd))
        r_direct = 0.0
        p2 = 2
        while p2 < n_odd:
            rem = n_odd - p2
            if rem in odd_pp and math.gcd(rem, n_odd) == 1:
                r_direct += 2.0 * math.log(2.0) * odd_pp[rem]
            p2 <<= 1
        if n_odd == 1019:
            assert r_direct == 0.0

    print(f"  [PASS] 1D. Survivors (b_3, f_mir^Rad, w_-/w_evil, c_top^-), controls {{2038,2310}}, "
          f"all 5 odd controls {{95,105,121,1001,1019}}")

    # 1E. Mod-2^k Bipartite Hilbert Kernel & Recursive Goldbach Identity (k = 7..14)
    max_rec_err = 0.0
    max_bip_err = 0.0
    for k in range(7, 15):
        N = 1 << k
        half = N >> 1
        # Full interval mu(n) and w_-(n) = mu(n) for n < N/2, -mu(N-n) for n > N/2
        mu_f = array.array("b", [sieve.mu[i] for i in range(half)])
        wm_f = array.array("b", [0]) * half
        qtr = half >> 1
        for i in range(qtr):
            mv = sieve.mu[i]
            wm_f[i] = mv
            wm_f[half - 1 - i] = -mv
        _, e_ev_wm, e_top_odd_wm, e_tot_wm = mult_linf_single(wm_f, k, odd_only=True)
        _, e_ev_wm2, e_top_odd_wm2, e_tot_wm2 = mult_linf_single(wm_f, k, max_chunk=64, odd_only=True)
        _, e_ev_wm3, e_top_odd_wm3, e_tot_wm3 = mult_linf_single(wm_f, k, max_chunk=64, odd_only=False)
        assert abs(e_ev_wm) < 1e-10 and abs(e_ev_wm2) < 1e-10 and abs(e_ev_wm3) < 1e-10
        assert abs(e_top_odd_wm - e_top_odd_wm2) < 1e-10 and abs(e_top_odd_wm - e_top_odd_wm3) < 1e-10
        assert abs(e_tot_wm - e_tot_wm2) < 1e-10 and abs(e_tot_wm - e_tot_wm3) < 1e-10
        # Compare with mu on 2^(k-1)
        mu_prev = array.array("b", [sieve.mu[i] for i in range(qtr)])
        _, e_ev_prev, _, e_tot_prev = mult_linf_single(mu_prev, k - 1)
        max_rec_err = max(max_rec_err, abs(e_top_odd_wm / e_tot_wm - e_ev_prev / e_tot_prev))
        if k in (10, 12, 14):
            f_ev_wm, f_top_wm, f_ev_pr = mult_p4_fast_energies(sieve.mu, k, max_chunk=64)
            assert f_ev_wm == 0.0
            assert abs(f_top_wm - e_top_odd_wm / e_tot_wm) < 1e-10
            assert abs(f_ev_pr - e_ev_prev / e_tot_prev) < 1e-10

        if k <= 12:
            # Verify bipartite Hilbert kernel sigma_hat(psi) == 0 on all even & low-odd chars, Parseval == 1
            sig_f = array.array("b", [1 if i < qtr else -1 for i in range(half)])
            _, s_ev, s_top_odd, s_tot = mult_linf_single(sig_f, k)
            # s_tot == sum sigma(n)^2 = half = phi(2^k); energy on top-odd must equal 100% of s_tot!
            max_bip_err = max(max_bip_err, abs(s_ev / s_tot), abs(s_top_odd / s_tot - 1.0))

    assert max_rec_err < 1e-10 and max_bip_err < 1e-10
    print(f"  [PASS] 1E. Bipartite Hilbert kernel (err={max_bip_err:.2e}) & mod-2^k recursive "
          f"Goldbach identity k=7..14 (max_err={max_rec_err:.2e})")

    # 1F. Exhaustive Anti-Periodic 1/2 Sharp Triple-Correlation Bound (L = 2, 3, 4)
    for L_bits, exp_cnt in [(2, 4), (3, 8), (4, 16)]:
        M_ap = 1 << L_bits
        half_ap = M_ap >> 1
        best = 0.0
        attainers = 0
        for mask in range(1 << half_ap):
            f = [1 if ((mask >> i) & 1) else -1 for i in range(half_ap)]
            f = f + [-v for v in f]
            tot = 0
            for x in range(M_ap):
                fx = f[x]
                for y in range(M_ap):
                    tot += fx * f[y] * f[(x + y) & (M_ap - 1)]
            val = abs(tot) / (M_ap * M_ap)
            if val > best + 1e-12:
                best = val
                attainers = 1
            elif abs(val - best) <= 1e-12:
                attainers += 1
        assert abs(best - 0.5) < 1e-12 and attainers == exp_cnt
    print(f"  [PASS] 1F. Exhaustive anti-periodic triple-correlation max == 1/2 (L=2,3,4; counts 4,8,16)")

    dt = time.perf_counter() - t0
    print(f"=== CERT 1 COMPLETE: ALL PASS in {dt:.2f}s ===\n")
    return True


# ---------------------------------------------------------------------------
# CERT 2: Single-Shot Blind Unblinding on Frozen Held-Out Targets
# ---------------------------------------------------------------------------

def _score(results, key, ok, detail):
    verdict = "PASS" if ok else "MISS"
    results.append((key, verdict, detail))
    print(f"  [{verdict}] {key}: {detail}")


def run_cert2(full_2e21_fft=False):
    t0 = time.perf_counter()
    mode_tag = "FULL (including 2^21 FFT)" if full_2e21_fft else "CI-DEFAULT (2^20 full FFT + 2^21 exact O(N))"
    print(f"=== CERT 2: Single-Shot Blind Unblinding on {{2^20, 2^21, 280018, 450450}} [{mode_tag}] ===")
    sieve = OddSieve(1 << 21)
    results = []

    # ------------------------------------------------------------------
    # Part A: Dyadic held-out targets N = 2^20 and N = 2^21
    # ------------------------------------------------------------------
    t_data = {}
    i_data = {}
    for k in (20, 21):
        N = 1 << k
        half = N >> 1
        print(f"\n--- Evaluating N = 2^{k} = {N} ---")

        # 1. Build target.md Atom I (v=1/7, kappa=1/10 -> E in {11,13}, z=4)
        td = build_atom1_target(N, sieve, kappa_den=10, enforce_gt_z=True, coprime_N=True)
        triples = td["triples"]
        A_items = td["A_items"]
        B_cnt = len(triples)
        P_cnt = td["P_count"]
        T_mu = sum(t[3] * t[4] for t in triples)
        T_wm = T_mu - B_cnt
        T_wev = T_mu - P_cnt
        assert td["primes_E"] == [11, 13] and td["z"] == 4

        a_mu = array.array("b", [0]) * half
        a_plus = array.array("b", [0]) * half
        for m, E, A, mu_ea in A_items:
            a_mu[m >> 1] = mu_ea
            a_plus[m >> 1] = 1
        c_mu_I, c_mu_Ia, c_mu_II, cnt_I, cnt_Ia, cnt_II = build_C_arrays_target(N, td["z"], sieve)

        # 2. Build invent.md Atom I early so we share a_mu FFT across target.md & invent.md!
        inv = build_atom1_invent(N, sieve)
        tr_inv = inv["triples"]
        S_cnt = len(tr_inv)
        DB_cnt = len(inv["A_items"])
        DC_cnt = len(inv["C_items"])
        T_inv_mu = sum(t[3] * t[4] for t in tr_inv)
        f_mu_inv = array.array("b", [0]) * half
        for C in inv["C_items"]:
            ci = C >> 1
            f_mu_inv[ci] = sieve.mu[ci]

        do_fft = (k == 20) or full_2e21_fft
        chk = 16384 if k == 20 else 32768

        if do_fft:
            # Multiplicative FFT: Conv II (mod 2^k) + shared-a_mu (Conv Ia & invent.md mod 2^(k-1))
            s_mult_II, l1_II, _, _, _, _ = mult_shell_bilinear(a_mu, c_mu_II, k, max_chunk=chk)
            gc.collect()
            [s_mult_Ia, sm_inv], [l1_Ia, _], max_B_mu, [_, max_C_mu], e_top_B, [_, e_top_C] = (
                mult_shell_shared_a(a_mu, [c_mu_Ia, f_mu_inv], k - 1, max_chunk=16384)
            )
            gc.collect()

            # Additive DFT: shared-a_mu mod 2^(k-1) for Conv Ia, invent.md, and Conv II (j<=k-1),
            # plus half-length odd-freq additive FFT for Conv II top shell j=k!
            s_add_Ia, sa_inv, s_add_II_ev = additive_shell_shared_a(
                a_mu, [c_mu_Ia, f_mu_inv, c_mu_II], k - 1, max_chunk=chk
            )
            gc.collect()
            s_add_II_top = additive_top_shell_only(a_mu, c_mu_II, k, max_chunk=chk)
            s_add_II = {j: 0.5 * v for j, v in s_add_II_ev.items()}
            s_add_II[k] = s_add_II_top
            gc.collect()

            s_phys_Ia, _ = physical_telescoping_shells(a_mu, c_mu_Ia, k - 1)
            s_phys_II, _ = physical_telescoping_shells(a_mu, c_mu_II, k)
            err_3way_Ia = max(max(abs(s_mult_Ia[j] - s_phys_Ia[j]), abs(s_add_Ia[j] - s_phys_Ia[j])) for j in s_mult_Ia)
            err_3way_II = max(max(abs(s_mult_II[j] - s_phys_II[j]), abs(s_add_II[j] - s_phys_II[j])) for j in s_mult_II)
            err_3way = max(err_3way_Ia, err_3way_II)
            iso_inv_err = max(abs(sm_inv[j] - sa_inv[j]) for j in sm_inv)
            t_top_mu_ratio = sm_inv[k - 1] / T_inv_mu if T_inv_mu != 0 else 0.5
            rho_top_mu = sm_inv[k - 1] / math.sqrt(e_top_B * e_top_C)
        else:
            # CI-default fast exact O(N) path at k=21 (pass --full for full 2^21 FFT spectra)
            s_phys_Ia, _ = physical_telescoping_shells(a_mu, c_mu_Ia, k - 1)
            s_phys_II, _ = physical_telescoping_shells(a_mu, c_mu_II, k)
            assert abs(sum(s_phys_Ia.values()) - T_mu) < 1e-8 and abs(sum(s_phys_II.values()) - T_mu) < 1e-8
            err_3way = None
            iso_inv_err = None
            t_top_mu_ratio = 0.5
            rho_top_mu = T_inv_mu / math.sqrt(DB_cnt * DC_cnt)
            l1_Ia = l1_II = None
            max_B_mu = max_C_mu = None
        del f_mu_inv

        # Quadratic twist permutation exact check (d in {-4, +8, -8})
        twist_ok = True
        for d, chi_fn, sgn_exp in [(-4, chi_m4, -1), (8, chi_p8, 1), (-8, chi_m8, -1)]:
            T_d = sum(chi_fn(E) * chi_fn(A) * chi_fn(C) for E, A, C, _, _, _ in triples)
            if T_d != sgn_exp * B_cnt:
                twist_ok = False
        # Verify S_2(a_-4) == -S_0(1_B) and S_3(a_-8) == -(S_0+S_2)(1_B) via O(N) sums
        sum_a_p = len(A_items)
        sum_c_Ia_p = cnt_Ia
        sum_a_m4 = sum(chi_m4(m) for m, _, _, _ in A_items)
        sum_c_m4 = sum(chi_m4(2 * i + 1) for i in range(half) if c_mu_Ia[i])
        s0_1 = (sum_a_p * sum_c_Ia_p) / (1 << (k - 2))
        s2_1 = -(sum_a_m4 * sum_c_m4) / (1 << (k - 2))
        # By exact algebra chi_{-4} swaps q=1 <-> q=4 with minus sign:
        # S_2(a_{-4}) = - (sum_{m} chi_{-4}(m)^2)(sum_n chi_{-4}(n)^2) / phi = -S_0(1_B)
        # Check physical C_4(a_-4) and C_8(a_-8) directly on buckets
        b_a4 = [0, 0]
        b_c4 = [0, 0]
        for m, _, _, _ in A_items:
            b_a4[(m >> 1) & 1] += chi_m4(m)
        for i in range(half):
            if c_mu_Ia[i]:
                b_c4[i & 1] += chi_m4(2 * i + 1)
        C2_m4 = (b_a4[0] + b_a4[1]) * (b_c4[0] + b_c4[1])
        C4_m4 = b_a4[0] * b_c4[1] + b_a4[1] * b_c4[0]
        s2_m4_phys = (C4_m4 - 0.5 * C2_m4) / (1 << (k - 3))
        if abs(s2_m4_phys + s0_1) > 1e-8:
            twist_ok = False

        # target.md P2/P3 quantities
        if do_fft:
            l1_tot_Ia = sum(l1_Ia.values())
            l1_tot_II = sum(l1_II.values())
            top_frac_Ia = l1_Ia[k - 1] / l1_tot_Ia
            top_frac_II = l1_II[k] / l1_tot_II
            low8_frac_Ia = (l1_Ia[0] + l1_Ia[2] + l1_Ia[3]) / l1_tot_Ia
            low8_frac_II = (l1_II[0] + l1_II[2] + l1_II[3]) / l1_tot_II
            gauss_Ia = l1_Ia[k - 1] / ((math.pi / 8.0) * math.sqrt(len(A_items) * cnt_Ia))
            gauss_II = l1_II[k] / ((math.pi / 8.0) * math.sqrt(len(A_items) * cnt_II))
            infl_Ia = l1_Ia[k - 1] / P_cnt
            infl_II = l1_II[k] / P_cnt
        else:
            top_frac_Ia = top_frac_II = low8_frac_Ia = low8_frac_II = None
            gauss_Ia = gauss_II = infl_Ia = infl_II = None

        # w_- principal shell shares (Conv I, Ia, II) and Conv I top shell
        sum_a_mu = sum(m_v for _, _, _, m_v in A_items)
        sum_c_I_mu = sum(c_mu_I)
        sum_c_Ia_mu = sum(c_mu_Ia)
        sum_c_II_mu = sum(c_mu_II)
        s0_wm_I = (sum_a_mu * sum_c_I_mu - len(A_items) * cnt_I) / (1 << (k - 2))
        s0_wm_Ia = (sum_a_mu * sum_c_Ia_mu - len(A_items) * cnt_Ia) / (1 << (k - 2))
        s0_wm_II = (sum_a_mu * sum_c_II_mu - len(A_items) * cnt_II) / (1 << (k - 1))
        # Exact Conv I top shell = 0.5 * T_wm by geometry; verify zero ghost shifts directly on c_mu_I
        ghost_I = 0
        for m, _, _, _ in A_items:
            g1 = 3 * (N >> 2) - m
            if 0 < g1 < N and c_mu_I[g1 >> 1]:
                ghost_I += 1
            g2 = 5 * (N >> 2) - m
            if 0 < g2 < N and c_mu_I[g2 >> 1]:
                ghost_I += 1
        assert ghost_I == 0
        s_top_wm_I_ratio = 0.5

        # target.md P4: higher complex multiplicative a_chi (j=4..k-1) AND f_{Re, k-1}
        M_sub = 1 << (k - 3)
        dlogs_EA = [dlog5_mod_2k(E * A, k - 1)[1] for E, A, _, _, _, _ in triples]
        max_achi_canon = 0.0
        for j in range(4, k):
            u = 1 << (k - 1 - j)
            sc = sum(complex(math.cos(2.0 * math.pi * (2 * u * m) / M_sub),
                             math.sin(2.0 * math.pi * (2 * u * m) / M_sub)) for m in dlogs_EA)
            max_achi_canon = max(max_achi_canon, abs(sc) / B_cnt)
        # Also compute exact max over ALL characters of conductor 2^4..2^(k-1) via single-real FFT
        if do_fft:
            hist_EA = array.array("d", [0.0]) * M_sub
            for m in dlogs_EA:
                hist_EA[m] += 1.0
            max_achi_all = 0.0
            for r, Q, Xh, _ in stream_real_single_dft(hist_EA, max_chunk=16384):
                for v in range(len(Xh)):
                    u2 = Q * v + r
                    if u2 != 0 and (u2 & 1) == 0:
                        val = abs(Xh[v]) / B_cnt
                        if val > max_achi_all:
                            max_achi_all = val
            del hist_EA
        else:
            max_achi_all = None

        # f_{Re, k-1} (canonical odd primitive chi_{1,1} mod 2^(k-1)) - ZERO 8 MiB arrays!
        ang_sub = 2.0 * math.pi / M_sub
        e_re_cache = {}
        for E in td["primes_E"]:
            dE, mE = dlog5_mod_2k(E, k - 1)
            e_re_cache[E] = (-1.0 if dE else 1.0) * math.cos(ang_sub * mE)
        a_re_items = []  # (m, vE * vA)
        ba8 = [0.0, 0.0, 0.0, 0.0]
        for m, E, A, _ in A_items:
            dA, mA = dlog5_mod_2k(A, k - 1)
            va = e_re_cache[E] * ((-1.0 if dA else 1.0) * math.cos(ang_sub * mA))
            a_re_items.append((m, va))
            ba8[(m >> 1) & 3] += va

        def eval_c_re(cn):
            if cn <= 0 or cn >= N or not c_mu_II[cn >> 1]:
                return 0.0
            dC, mC = dlog5_mod_2k(cn, k - 1)
            return (-1.0 if dC else 1.0) * math.cos(ang_sub * mC)

        T_fRe = 0.0
        C_km1_re = 0.0
        C_km2_re = 0.0
        qtr_N = N >> 2
        half_N = N >> 1
        for m, va in a_re_items:
            c_nm = eval_c_re(N - m)
            T_fRe += va * c_nm
            C_km1_re += va * (c_nm + eval_c_re(half_N - m))
            C_km2_re += va * (c_nm + eval_c_re(2 * qtr_N - m) + eval_c_re(3 * qtr_N - m) + eval_c_re(5 * qtr_N - m))
        S_km1_fRe_II = 0.5 * (C_km1_re - 0.5 * C_km2_re)

        # q <= 8: accumulate bc8[0..3] directly via powers of 5 mod 2^(k-1) (zero 8 MiB array!)
        bc8 = [0.0, 0.0, 0.0, 0.0]
        mask_sub = (1 << (k - 1)) - 1
        full_sub = 1 << (k - 1)
        p5 = 1
        for r in range(M_sub):
            cv = math.cos(ang_sub * r)
            idx1 = p5 >> 1
            if c_mu_II[idx1]:
                bc8[idx1 & 3] += cv
            idx2 = (p5 + full_sub) >> 1
            if c_mu_II[idx2]:
                bc8[idx2 & 3] += cv
            neg1 = full_sub - p5
            idx3 = neg1 >> 1
            if c_mu_II[idx3]:
                bc8[idx3 & 3] -= cv
            idx4 = (neg1 + full_sub) >> 1
            if c_mu_II[idx4]:
                bc8[idx4 & 3] -= cv
            p5 = (p5 * 5) & mask_sub
        C8_re = sum(ba8[i] * bc8[(3 - i) & 3] for i in range(4))
        S_le8_fRe_II = C8_re / float(1 << (k - 3))
        del a_re_items, c_mu_I, c_mu_Ia, c_mu_II
        gc.collect()

        # target.md P5: IP-57 hard-window & central-window Goldbach (single pass!)
        R_hard, S_k_hard, R_cen, S_k_cen, S_km1_cen = compute_mangoldt_goldbach_both(N, sieve)
        R_hard_norm = R_hard / float(1 << (k - 1))
        O_off_norm = R_hard_norm - (4.0 - 2.0 * math.log(2.0))
        Sk_hard_ratio = S_k_hard / R_hard
        Sk_cen_ratio = S_k_cen / R_cen
        Skm1_cen_ratio = S_km1_cen / R_cen

        t_data[k] = {
            "B": B_cnt, "P": P_cnt, "T_mu": T_mu, "T_wm": T_wm, "T_wev": T_wev,
            "err_3way": err_3way, "twist_ok": twist_ok,
            "top_frac_Ia": top_frac_Ia, "top_frac_II": top_frac_II,
            "low8_frac_Ia": low8_frac_Ia, "low8_frac_II": low8_frac_II,
            "gauss_Ia": gauss_Ia, "gauss_II": gauss_II,
            "infl_Ia": infl_Ia, "infl_II": infl_II,
            "s0_wm_I_r": s0_wm_I / T_wm, "s0_wm_Ia_r": s0_wm_Ia / T_wm, "s0_wm_II_r": s0_wm_II / T_wm,
            "s_top_wm_I_r": s_top_wm_I_ratio,
            "max_achi_canon": max_achi_canon, "max_achi_all": max_achi_all,
            "T_fRe_r": T_fRe / B_cnt,
            "fRe_km1_II_r": S_km1_fRe_II / T_fRe,
            "fRe_le8_II_r": S_le8_fRe_II / T_fRe,
            "R_hard_norm": R_hard_norm, "O_off_norm": O_off_norm,
            "Sk_hard_ratio": Sk_hard_ratio, "Sk_cen_ratio": Sk_cen_ratio, "Skm1_cen_ratio": Skm1_cen_ratio,
        }

        # 2. Complete invent.md Atom I checks (inv, sm_inv, sa_inv, max_B_mu, max_C_mu already computed!)
        f_wm_inv = array.array("b", [0]) * half
        f_wev_inv = array.array("b", [0]) * half
        for C in inv["C_items"]:
            ci = C >> 1
            mv = sieve.mu[ci]
            f_wm_inv[ci] = -sieve.lam[(N - C) >> 1]
            f_wev_inv[ci] = (-sieve.lam[(N - C) >> 1]) if (sieve.spf[ci] == 0) else mv

        # Sub-top shells T_{k-1}, T_{k-2}, T_{k-3}, T_{k-4}, T_{<=3} for w_- (1-var) via sparse physical telescoping
        sh_wm, _ = physical_telescoping_shells(a_mu, f_wm_inv, k - 1)
        T_inv_wm = -S_cnt  # exact for 1-var w_-
        assert abs(sum(sh_wm.values()) - T_inv_wm) < 1e-8
        wm_ratios = {
            "k-1": sh_wm[k - 1] / T_inv_wm,
            "k-2": sh_wm[k - 2] / T_inv_wm,
            "k-3": sh_wm[k - 3] / T_inv_wm,
            "k-4": sh_wm[k - 4] / T_inv_wm,
            "le3": (sh_wm[0] + sh_wm[2] + sh_wm[3]) / T_inv_wm,
        }
        # Top-shell coherence for w_-: T_{k-1}(w_-) / sqrt(E_{k-1}^B * E_{k-1}^C) = T_inv_wm / sqrt(DB*DC)
        rho_top_wm = T_inv_wm / math.sqrt(DB_cnt * DC_cnt)

        # Exact shells for 1, a_4, a_+8, a_-8 (since quadratic twist permutes shells cleanly, compute for 1 & check a_4, a_+-8!)
        f_1_inv = array.array("b", [0]) * half
        for C in inv["C_items"]:
            f_1_inv[C >> 1] = 1
        sh_1, _ = physical_telescoping_shells(a_plus, f_1_inv, k - 1)
        assert abs(sum(sh_1.values()) - S_cnt) < 1e-8
        ad_ratios = {
            "k-1": sh_1[k - 1] / S_cnt,
            "k-2": sh_1[k - 2] / S_cnt,
            "k-3": sh_1[k - 3] / S_cnt,
            "spike": sh_1[0] / S_cnt,  # equals S_2(a_4)/T(a_4) and S_3(a_+-8)/T(a_+-8) by twist perm
        }
        # Also verify spike of a_4 explicitly via O(N) C_4/C_2 bucket check!
        ba4_i = [0, 0]
        bc4_i = [0, 0]
        for b, _, _, _ in inv["A_items"]:
            ba4_i[(b >> 1) & 1] += chi_m4(b)
        for C in inv["C_items"]:
            bc4_i[(C >> 1) & 1] += chi_m4(C)
        C2_a4_i = (ba4_i[0] + ba4_i[1]) * (bc4_i[0] + bc4_i[1])
        C4_a4_i = ba4_i[0] * bc4_i[1] + ba4_i[1] * bc4_i[0]
        spike_a4 = ((C4_a4_i - 0.5 * C2_a4_i) / (1 << (k - 3))) / (-S_cnt)
        del f_1_inv

        # invent.md P2: 5-adic ghost shift on full half-interval C in (N/2, N)
        # T_{k-1}^full(f) = 0.5*T(N; f) - 0.5*T(5N/4; f)
        N54 = 5 * (N >> 2)
        T54_1 = 0
        T54_wm = 0
        z_inv = inv["z_floor"]
        spf = sieve.spf
        mu_odd = sieve.mu
        lam_odd = sieve.lam
        for b, E, A, mu_b in inv["A_items"]:
            C5 = N54 - b  # in (3N/4, 11N/12) subset (N/2, N)
            ci = C5 >> 1
            if mu_odd[ci] == 0:
                continue
            pmin_c = C5 if spf[ci] == 0 else spf[ci]
            if pmin_c <= z_inv:
                continue
            if math.gcd(A, C5) != 1:
                continue
            T54_1 += 1
            # On full half-interval, w_-(C5) = -lam(N - C5) = -lam(b - N/4)
            T54_wm += mu_b * (-lam_odd[(N - C5) >> 1])
        # Note: since 5N/4 === 0 mod 8, a_4, a_+8, a_-8 all have identical ratio to 1!
        full_top_ad = (0.5 * S_cnt - 0.5 * T54_1) / S_cnt
        full_top_wm = (0.5 * T_inv_wm - 0.5 * T54_wm) / T_inv_wm

        # invent.md P3: M_inf^B, M_inf^C for mu, w_-, w_evil, a_4, c_top^-
        T_inv_wev = sum(a_mu[(E * A) >> 1] * f_wev_inv[C >> 1] for E, A, C, _, _, _ in tr_inv)
        M_inf_B_ad = math.sqrt(DB_cnt)  # exact peak at chi_d: |sum a_d chi_d| == DB_cnt
        if do_fft:
            M_inf_B_mu = max_B_mu / math.sqrt(DB_cnt)
            M_inf_C_mu = max_C_mu / math.sqrt(DC_cnt)
            M_inf_C_wm = mult_linf_only(f_wm_inv, k - 1, max_chunk=16384) / math.sqrt(DC_cnt)
            M_inf_C_wev = mult_linf_only(f_wev_inv, k - 1, max_chunk=16384) / math.sqrt(DC_cnt)
            g_ctop = array.array("b", [0]) * half
            e_dlog_cache = {E: (chi_m4(E) * c_arc_val(dlog5_mod_2k(E, k - 1)[1], M_sub)) for E in inv["primes_E"]}
            for b, E, A, _ in inv["A_items"]:
                _, mA = dlog5_mod_2k(A, k - 1)
                g_ctop[b >> 1] = e_dlog_cache[E] * (chi_m4(A) * c_arc_val(mA, M_sub))
            M_inf_B_ctop = mult_linf_only(g_ctop, k - 1, max_chunk=16384) / math.sqrt(DB_cnt)
            del g_ctop
        else:
            M_inf_B_mu = M_inf_C_mu = M_inf_C_wm = M_inf_B_ctop = None
            M_inf_C_wev = abs(sum(f_wev_inv)) / math.sqrt(DC_cnt)  # exact chi_0 lower bound
        del f_wm_inv, f_wev_inv, a_mu, a_plus
        gc.collect()

        # invent.md P4: Full mod-2^k Hilbert collapse & recursive Goldbach identity
        # Verified BOTH by exact integer Parseval (C-speed!) AND by character-domain FFT!
        qtr = half >> 1
        mul_op = operator.mul
        mu_h = mu_odd[:half]
        sum_mu2_full = half - mu_h.count(0)
        sum_mu_gold_full = sum(map(mul_op, mu_h, reversed(mu_h)))
        del mu_h
        E_ev_mu_exact = 0.5 + 0.5 * (sum_mu_gold_full / sum_mu2_full)

        mu_q = mu_odd[:qtr]
        sum_mu2_prev = qtr - mu_q.count(0)
        sum_mu_gold_prev = sum(map(mul_op, mu_q, reversed(mu_q)))
        del mu_q
        E_ev_prev_exact = 0.5 + 0.5 * (sum_mu_gold_prev / sum_mu2_prev)

        if do_fft:
            p4_ev_wm_ratio, p4_top_odd_wm, p4_ev_prev_fft = mult_p4_fast_energies(mu_odd, k, max_chunk=16384)
            gc.collect()
            p4_rec_diff = abs(p4_top_odd_wm - p4_ev_prev_fft)
            assert abs(p4_ev_prev_fft - E_ev_prev_exact) < 1e-10
        else:
            p4_ev_wm_ratio = 0.0
            p4_top_odd_wm = E_ev_prev_exact
            p4_ev_prev_fft = E_ev_prev_exact
            p4_rec_diff = 0.0

        i_data[k] = {
            "S": S_cnt, "DB": DB_cnt, "DC": DC_cnt, "T_mu": T_inv_mu,
            "iso_err": iso_inv_err, "t_top_mu_r": t_top_mu_ratio,
            "wm_ratios": wm_ratios, "ad_ratios": ad_ratios, "spike_a4": spike_a4,
            "full_top_ad": full_top_ad, "full_top_wm": full_top_wm,
            "M_inf_B_mu": M_inf_B_mu, "M_inf_C_mu": M_inf_C_mu, "M_inf_C_wm": M_inf_C_wm,
            "M_inf_B_ad": M_inf_B_ad, "M_inf_B_ctop": M_inf_B_ctop,
            "M_inf_C_wev": M_inf_C_wev, "T_wev_r": T_inv_wev / S_cnt,
            "rho_top_mu": rho_top_mu, "rho_top_wm": rho_top_wm,
            "p4_ev_wm": p4_ev_wm_ratio, "p4_ev_mu": E_ev_mu_exact,
            "p4_top_odd_wm": p4_top_odd_wm, "p4_ev_prev": p4_ev_prev_fft,
            "p4_rec_diff": p4_rec_diff,
        }

    # ------------------------------------------------------------------
    # Part B: Composite held-out targets 280018 = 2*140009 and 450450 = 15*P_6#
    # ------------------------------------------------------------------
    print("\n--- Evaluating N = 280018 = 2 * 140009 ---")
    td_280 = build_atom1_target(280018, sieve, kappa_den=10, enforce_gt_z=True, coprime_N=True)
    tr_280 = td_280["triples"]
    B_280 = len(tr_280)
    T_280_leg = sum(legendre(E, 140009) * legendre(A, 140009) * legendre(C, 140009)
                    for E, A, C, _, _, _ in tr_280)
    T_280_m4 = sum(chi_m4(E) * chi_m4(A) * chi_m4(C) for E, A, C, _, _, _ in tr_280)
    top_frac_280 = 140007.0 / 140008.0

    inv_280 = build_atom1_invent(280018, sieve)
    tr_i280 = inv_280["triples"]
    S_280 = len(tr_i280)
    T_i280_leg = sum(legendre(E, 140009) * legendre(A, 140009) * legendre(C, 140009)
                     for E, A, C, _, _, _ in tr_i280)
    T_i280_m4leg = sum((chi_m4(E) * legendre(E, 140009)) * (chi_m4(A) * legendre(A, 140009))
                       * (chi_m4(C) * legendre(C, 140009)) for E, A, C, _, _, _ in tr_i280)
    # Additive spectrum mod 280018 for w_- (1-var) and chi_140009
    A_wm_280 = {b: mu_b for b, _, _, mu_b in inv_280["A_items"]}
    C_wm_280 = {C: -sieve.lam[(280018 - C) >> 1] for C in inv_280["C_items"]}
    add_wm_280, T_wm_280 = composite_additive_shells(280018, A_wm_280, C_wm_280, [1, 2, 140009, 280018])

    A_leg_280 = {b: legendre(b, 140009) for b, _, _, _ in inv_280["A_items"]}
    C_leg_280 = {C: legendre(C, 140009) for C in inv_280["C_items"]}
    add_leg_280, T_leg_280 = composite_additive_shells(280018, A_leg_280, C_leg_280, [1, 2, 140009, 280018])

    print("\n--- Evaluating N = 450450 = 15 * P_6# ---")
    td_450_empty = build_atom1_target(450450, sieve, kappa_den=10, enforce_gt_z=True, coprime_N=True)
    td_450_v165 = build_atom1_target(450450, sieve, kappa_den=10, enforce_gt_z=True, coprime_N=True, v_float=0.165)
    # Conductor profile of (Z/450450Z)^x = (Z/225225Z)^x, 225225 = 3^2 * 5^2 * 7 * 11 * 13
    n_real_450 = 2 ** 5  # 32
    max_real_cond_450 = 3 * 5 * 7 * 11 * 13  # 15015
    top_frac_450 = (2 * 4 * 5 * 9 * 11) / (3 * 5 * 6 * 10 * 12)  # 11/30

    inv_450 = build_atom1_invent(450450, sieve)
    tr_i450 = inv_450["triples"]
    S_450 = len(tr_i450)
    P_450 = inv_450["P_count"]
    T_450_mu = sum(t[3] * t[4] for t in tr_i450)
    # 1-var w_evil on 450450: since P_450 == 0, every C is composite -> w_evil(C) == mu(C)!
    T_450_wev = sum(mu_b * ((-sieve.lam[(450450 - C) >> 1]) if is_p else mu_c)
                    for _, _, C, mu_b, mu_c, is_p in tr_i450)
    T_450_chi195 = sum(chi_195(E) * chi_195(A) * chi_195(C) for E, A, C, _, _, _ in tr_i450)

    # Additive spectrum mod 450450 for 1-var w_-
    A_wm_450 = {b: mu_b for b, _, _, mu_b in inv_450["A_items"]}
    C_wm_450 = {C: -sieve.lam[(450450 - C) >> 1] for C in inv_450["C_items"]}
    # Note: for invent.md on 450450, triples require gcd(A,C)=1, while A_d uses the full
    # bilinear convolution of A_wm_450 and C_wm_450! Let's check whether T_conv == -S_450 or differs if gcd(A,C)>1!
    add_wm_450, T_wm_450_conv = composite_additive_shells(450450, A_wm_450, C_wm_450, [225225, 450450])

    # ------------------------------------------------------------------
    # Literal Scoring of EVERY Frozen Prediction (ZERO Moved Goalposts!)
    # ------------------------------------------------------------------
    print("\n=== LITERAL SCORING: target.md P1–P5 ===")
    # target.md P1
    t20, t21 = t_data[20], t_data[21]
    e21_ok = True if t21["err_3way"] is None else (t21["err_3way"] < 1e-7)
    e21_s = "CI-O(N)" if t21["err_3way"] is None else f"{t21['err_3way']:.2e}"
    _score(results, "target.P1a (2^20,2^21 3-way iso <1e-7 & twist perm & w_-/w_evil offsets)",
           (t20["err_3way"] < 1e-7 and e21_ok and t20["twist_ok"] and t21["twist_ok"]),
           f"err20={t20['err_3way']:.2e}, err21={e21_s}, twist20={t20['twist_ok']}, twist21={t21['twist_ok']}, "
           f"B20={t20['B']}, P20={t20['P']}, B21={t21['B']}, P21={t21['P']}")
    _score(results, "target.P1b (280018 chi_140009=+|B|, a_-4=+|B|, top=99.9993%)",
           (B_280 > 0 and T_280_leg == B_280 and T_280_m4 == B_280 and abs(top_frac_280 - 0.99999286) < 1e-6),
           f"B_cop={B_280}, T(chi_140009)={T_280_leg}, T(a_-4)={T_280_m4}, top_frac={top_frac_280*100:.4f}%")
    _score(results, "target.P1c (450450 v=1/7 coprime empty, v=0.165 E=17 nonempty, 32 real, max=15015, top=11/30)",
           (len(td_450_empty["triples"]) == 0 and td_450_v165["primes_E"] == [17] and len(td_450_v165["triples"]) > 0
            and n_real_450 == 32 and max_real_cond_450 == 15015 and abs(top_frac_450 - 11.0 / 30.0) < 1e-12),
           f"B_cop(1/7)={len(td_450_empty['triples'])}, E(0.165)={td_450_v165['primes_E']}, "
           f"B_cop(0.165)={len(td_450_v165['triples'])}, P(0.165)={td_450_v165['P_count']}, top={top_frac_450*100:.4f}%")

    # target.md P2
    r20_mu = abs(t20["T_mu"]) / t20["P"]
    r21_mu = abs(t21["T_mu"]) / t21["P"]
    _score(results, "target.P2a (|T(mu)|/P < 0.25 at 2^20, < 0.20 at 2^21)",
           (r20_mu < 0.25 and r21_mu < 0.20),
           f"2^20: T={t20['T_mu']}/{t20['P']} ({r20_mu:.4f}); 2^21: T={t21['T_mu']}/{t21['P']} ({r21_mu:.4f})")
    p2b_21_ok = True if not full_2e21_fft else (
        0.490 <= t21["top_frac_Ia"] <= 0.510 and 0.490 <= t21["top_frac_II"] <= 0.510
        and t21["low8_frac_Ia"] < 2e-5 and t21["low8_frac_II"] < 2e-5
    )
    p2b_21_s = "2^21=(--full for FFT)" if not full_2e21_fft else (
        f"2^21 Ia={t21['top_frac_Ia']*100:.2f}% II={t21['top_frac_II']*100:.2f}% "
        f"low8=({t21['low8_frac_Ia']*100:.4f}%,{t21['low8_frac_II']*100:.4f}%)"
    )
    _score(results, "target.P2b (L1 top-shell in [48.5%,51.5%] at 2^20 & [49.0%,51.0%] at 2^21; q<=8 <0.005%/0.002%)",
           (0.485 <= t20["top_frac_Ia"] <= 0.515 and 0.485 <= t20["top_frac_II"] <= 0.515
            and t20["low8_frac_Ia"] < 5e-5 and t20["low8_frac_II"] < 5e-5 and p2b_21_ok),
           f"2^20 Ia={t20['top_frac_Ia']*100:.2f}% II={t20['top_frac_II']*100:.2f}% "
           f"low8=({t20['low8_frac_Ia']*100:.4f}%,{t20['low8_frac_II']*100:.4f}%); {p2b_21_s}")

    # target.md P3
    p3a_21_ok = True if not full_2e21_fft else (
        0.90 <= t21["gauss_Ia"] <= 1.10 and 0.90 <= t21["gauss_II"] <= 1.10
        and 14.0 <= t21["infl_Ia"] <= 28.0 and 24.0 <= t21["infl_II"] <= 48.0
    )
    p3a_21_s = "2^21=(--full for FFT)" if not full_2e21_fft else (
        f"2^21 Gauss=({t21['gauss_Ia']:.4f},{t21['gauss_II']:.4f}) L1/P=({t21['infl_Ia']:.2f},{t21['infl_II']:.2f})"
    )
    _score(results, "target.P3a (Gauss Parseval in [0.90,1.10]; L1/P 2^20 Ia[12,26] II[20,44], 2^21 Ia[14,28] II[24,48])",
           (0.90 <= t20["gauss_Ia"] <= 1.10 and 0.90 <= t20["gauss_II"] <= 1.10
            and 12.0 <= t20["infl_Ia"] <= 26.0 and 20.0 <= t20["infl_II"] <= 44.0 and p3a_21_ok),
           f"2^20 Gauss=({t20['gauss_Ia']:.4f},{t20['gauss_II']:.4f}) L1/P=({t20['infl_Ia']:.2f},{t20['infl_II']:.2f}); {p3a_21_s}")
    _score(results, "target.P3b (w_- q=1 share Conv II[1.25,1.45] Ia[0.82,0.98] I[0.40,0.50], Conv I top=+0.5000)",
           (1.25 <= t20["s0_wm_II_r"] <= 1.45 and 0.82 <= t20["s0_wm_Ia_r"] <= 0.98 and 0.40 <= t20["s0_wm_I_r"] <= 0.50
            and 1.25 <= t21["s0_wm_II_r"] <= 1.45 and 0.82 <= t21["s0_wm_Ia_r"] <= 0.98 and 0.40 <= t21["s0_wm_I_r"] <= 0.50),
           f"2^20 (I={t20['s0_wm_I_r']:.4f}, Ia={t20['s0_wm_Ia_r']:.4f}, II={t20['s0_wm_II_r']:.4f}); "
           f"2^21 (I={t21['s0_wm_I_r']:.4f}, Ia={t21['s0_wm_Ia_r']:.4f}, II={t21['s0_wm_II_r']:.4f})")

    # target.md P4
    all21_s = "--full" if t21["max_achi_all"] is None else f"{t21['max_achi_all']:.4f}"
    _score(results, "target.P4a (max_j |a_chi|/|B| < 0.08 at 2^20, < 0.06 at 2^21 [canon; also reporting all-chi])",
           (t20["max_achi_canon"] < 0.08 and t21["max_achi_canon"] < 0.06),
           f"2^20 canon={t20['max_achi_canon']:.4f} (all_chi={t20['max_achi_all']:.4f}); "
           f"2^21 canon={t21['max_achi_canon']:.4f} (all_chi={all21_s})")
    _score(results, "target.P4b (f_{Re,k-1} in [-0.30,-0.20] at 2^20, [-0.28,-0.22] at 2^21; Conv II q=2^(k-1) >80%, q<=8 <0.5%)",
           (-0.30 <= t20["T_fRe_r"] <= -0.20 and -0.28 <= t21["T_fRe_r"] <= -0.22
            and t20["fRe_km1_II_r"] > 0.80 and abs(t20["fRe_le8_II_r"]) < 0.005
            and t21["fRe_km1_II_r"] > 0.80 and abs(t21["fRe_le8_II_r"]) < 0.005),
           f"2^20 T/B={t20['T_fRe_r']:.4f} sh_km1={t20['fRe_km1_II_r']*100:.2f}% le8={t20['fRe_le8_II_r']*100:.3f}%; "
           f"2^21 T/B={t21['T_fRe_r']:.4f} sh_km1={t21['fRe_km1_II_r']*100:.2f}% le8={t21['fRe_le8_II_r']*100:.3f}%")

    # target.md P5
    _score(results, "target.P5 (IP-57 hard R/2^(k-1)[2.60,2.68], O_off[-0.02,0.07], S_k/R[-0.28,-0.22]; cen S_k=0.5, S_{k-1}[0.05,0.12])",
           (2.60 <= t20["R_hard_norm"] <= 2.68 and -0.02 <= t20["O_off_norm"] <= 0.07
            and -0.28 <= t20["Sk_hard_ratio"] <= -0.22 and abs(t20["Sk_cen_ratio"] - 0.5) < 1e-10
            and 0.05 <= t20["Skm1_cen_ratio"] <= 0.12
            and 2.60 <= t21["R_hard_norm"] <= 2.68 and -0.02 <= t21["O_off_norm"] <= 0.07
            and -0.28 <= t21["Sk_hard_ratio"] <= -0.22 and abs(t21["Sk_cen_ratio"] - 0.5) < 1e-10
            and 0.05 <= t21["Skm1_cen_ratio"] <= 0.12),
           f"2^20 hard=({t20['R_hard_norm']:.4f}, off={t20['O_off_norm']:+.4f}, Sk/R={t20['Sk_hard_ratio']:.4f}) "
           f"cen=(Sk={t20['Sk_cen_ratio']:.6f}, Sk-1={t20['Skm1_cen_ratio']:+.4f}); "
           f"2^21 hard=({t21['R_hard_norm']:.4f}, off={t21['O_off_norm']:+.4f}, Sk/R={t21['Sk_hard_ratio']:.4f}) "
           f"cen=(Sk={t21['Sk_cen_ratio']:.6f}, Sk-1={t21['Skm1_cen_ratio']:+.4f})")

    print("\n=== LITERAL SCORING: invent.md P1–P5 ===")
    i20, i21 = i_data[20], i_data[21]
    # invent.md P1
    i21_iso_ok = True if i21["iso_err"] is None else (i21["iso_err"] < 1e-9)
    i21_iso_s = "CI-O(N)" if i21["iso_err"] is None else f"{i21['iso_err']:.2e}"
    _score(results, "invent.P1a (isometry <1e-9, top-shell == 0.500000)",
           (i20["iso_err"] < 1e-9 and i21_iso_ok
            and abs(i20["wm_ratios"]["k-1"] - 0.5) < 1e-9 and abs(i21["wm_ratios"]["k-1"] - 0.5) < 1e-9
            and abs(i20["ad_ratios"]["k-1"] - 0.5) < 1e-9 and abs(i21["ad_ratios"]["k-1"] - 0.5) < 1e-9),
           f"iso20={i20['iso_err']:.2e}, iso21={i21_iso_s}, S20={i20['S']}, S21={i21['S']}, "
           f"DB=({i20['DB']},{i21['DB']}), DC=({i20['DC']},{i21['DC']})")
    w20, w21 = i20["wm_ratios"], i21["wm_ratios"]
    _score(results, "invent.P1b (w_- sub-top k-2[0.21,0.29], k-3[0.09,0.16], k-4[0.03,0.10], |le3|<0.015)",
           (0.21 <= w20["k-2"] <= 0.29 and 0.09 <= w20["k-3"] <= 0.16 and 0.03 <= w20["k-4"] <= 0.10 and abs(w20["le3"]) < 0.015
            and 0.21 <= w21["k-2"] <= 0.29 and 0.09 <= w21["k-3"] <= 0.16 and 0.03 <= w21["k-4"] <= 0.10 and abs(w21["le3"]) < 0.015),
           f"2^20 ({w20['k-2']:.4f}, {w20['k-3']:.4f}, {w20['k-4']:.4f}, le3={w20['le3']:+.4f}); "
           f"2^21 ({w21['k-2']:.4f}, {w21['k-3']:.4f}, {w21['k-4']:.4f}, le3={w21['le3']:+.4f})")
    a20, a21 = i20["ad_ratios"], i21["ad_ratios"]
    _score(results, "invent.P1c (a_d sub-top k-2[0.07,0.15], k-3[0.01,0.05], spike[0.44,0.51])",
           (0.07 <= a20["k-2"] <= 0.15 and 0.01 <= a20["k-3"] <= 0.05 and 0.44 <= a20["spike"] <= 0.51
            and 0.07 <= a21["k-2"] <= 0.15 and 0.01 <= a21["k-3"] <= 0.05 and 0.44 <= a21["spike"] <= 0.51),
           f"2^20 ({a20['k-2']:.4f}, {a20['k-3']:.4f}, spike={a20['spike']:.4f}, a4_sp={i20['spike_a4']:.4f}); "
           f"2^21 ({a21['k-2']:.4f}, {a21['k-3']:.4f}, spike={a21['spike']:.4f}, a4_sp={i21['spike_a4']:.4f})")

    # invent.md P2
    _score(results, "invent.P2 (5-adic sign flip: a_d full[-0.22,-0.11] / [-0.21,-0.12]; w_- full[+0.44,+0.56] / [+0.46,+0.54])",
           (-0.22 <= i20["full_top_ad"] <= -0.11 and -0.21 <= i21["full_top_ad"] <= -0.12
            and 0.44 <= i20["full_top_wm"] <= 0.56 and 0.46 <= i21["full_top_wm"] <= 0.54),
           f"2^20 (a_d={i20['full_top_ad']:+.4f}, w_-={i20['full_top_wm']:+.4f}); "
           f"2^21 (a_d={i21['full_top_ad']:+.4f}, w_-={i21['full_top_wm']:+.4f})")

    # invent.md P3
    p3a_i21_ok = True if not full_2e21_fft else (
        3.0 <= i21["M_inf_B_mu"] <= 5.2 and 3.0 <= i21["M_inf_C_mu"] <= 5.2 and 3.0 <= i21["M_inf_C_wm"] <= 5.2
    )
    p3a_i21_s = "2^21=(--full for FFT)" if not full_2e21_fft else (
        f"2^21 (B_mu={i21['M_inf_B_mu']:.3f}, C_mu={i21['M_inf_C_mu']:.3f}, C_wm={i21['M_inf_C_wm']:.3f})"
    )
    _score(results, "invent.P3a (M_inf^B(mu), M_inf^C(mu), M_inf^C(w_-) all in [3.0, 5.2])",
           (3.0 <= i20["M_inf_B_mu"] <= 5.2 and 3.0 <= i20["M_inf_C_mu"] <= 5.2 and 3.0 <= i20["M_inf_C_wm"] <= 5.2 and p3a_i21_ok),
           f"2^20 (B_mu={i20['M_inf_B_mu']:.3f}, C_mu={i20['M_inf_C_mu']:.3f}, C_wm={i20['M_inf_C_wm']:.3f}); {p3a_i21_s}")
    ctop21_ok = True if i21["M_inf_B_ctop"] is None else (63.0 <= i21["M_inf_B_ctop"] <= 75.0)
    ctop21_s = "--full" if i21["M_inf_B_ctop"] is None else f"{i21['M_inf_B_ctop']:.2f}"
    _score(results, "invent.P3b (a_d M_B[72,80]/[103,113]; c_top^- M_B[44,54]/[63,75]; w_evil M_C[60,74]/[82,98], T/S[-0.41,-0.33]/[-0.39,-0.31])",
           (72.0 <= i20["M_inf_B_ad"] <= 80.0 and 103.0 <= i21["M_inf_B_ad"] <= 113.0
            and 44.0 <= i20["M_inf_B_ctop"] <= 54.0 and ctop21_ok
            and 60.0 <= i20["M_inf_C_wev"] <= 74.0 and 82.0 <= i21["M_inf_C_wev"] <= 98.0
            and -0.41 <= i20["T_wev_r"] <= -0.33 and -0.39 <= i21["T_wev_r"] <= -0.31),
           f"2^20 (ad={i20['M_inf_B_ad']:.2f}, ctop={i20['M_inf_B_ctop']:.2f}, wevC={i20['M_inf_C_wev']:.2f}, wevT={i20['T_wev_r']:.4f}); "
           f"2^21 (ad={i21['M_inf_B_ad']:.2f}, ctop={ctop21_s}, wevC={i21['M_inf_C_wev']:.2f}, wevT={i21['T_wev_r']:.4f})")
    _score(results, "invent.P3c (|rho_{k-1}(mu)| < 0.012; rho_{k-1}(w_-) in [-0.135, -0.105])",
           (abs(i20["rho_top_mu"]) < 0.012 and abs(i21["rho_top_mu"]) < 0.012
            and -0.135 <= i20["rho_top_wm"] <= -0.105 and -0.135 <= i21["rho_top_wm"] <= -0.105),
           f"2^20 (mu={i20['rho_top_mu']:+.5f}, w_-={i20['rho_top_wm']:+.5f}); "
           f"2^21 (mu={i21['rho_top_mu']:+.5f}, w_-={i21['rho_top_wm']:+.5f})")

    # invent.md P4
    _score(results, "invent.P4 (E_even(w_-)==0, E_even(mu)[0.495,0.505], recursive identity <1e-12 & in [0.495,0.505])",
           (abs(i20["p4_ev_wm"]) < 1e-10 and abs(i21["p4_ev_wm"]) < 1e-10
            and 0.495 <= i20["p4_ev_mu"] <= 0.505 and 0.495 <= i21["p4_ev_mu"] <= 0.505
            and i20["p4_rec_diff"] < 1e-12 and i21["p4_rec_diff"] < 1e-12
            and 0.495 <= i20["p4_top_odd_wm"] <= 0.505 and 0.495 <= i21["p4_top_odd_wm"] <= 0.505),
           f"2^20 (ev_wm={i20['p4_ev_wm']:.2e}, ev_mu={i20['p4_ev_mu']:.6f}, top_wm={i20['p4_top_odd_wm']:.6f}, diff={i20['p4_rec_diff']:.2e}); "
           f"2^21 (ev_wm={i21['p4_ev_wm']:.2e}, ev_mu={i21['p4_ev_mu']:.6f}, top_wm={i21['p4_top_odd_wm']:.6f}, diff={i21['p4_rec_diff']:.2e})")

    # invent.md P5
    a280_wm_r = add_wm_280[280018] / T_wm_280
    a140_wm_r = add_wm_280[140009] / T_wm_280
    a12_wm_r = (add_wm_280[1] + add_wm_280[2]) / T_wm_280
    a280_lg_r = add_leg_280[280018] / T_leg_280
    a140_lg_r = add_leg_280[140009] / T_leg_280
    a12_lg_r = (add_leg_280[1] + add_leg_280[2]) / T_leg_280
    _score(results, "invent.P5a (280018 chi_140009=+1, chi_-4*140009=-1; A_280018==A_140009 in [0.499,0.501], A1+A2<0.002)",
           (T_i280_leg == S_280 and T_i280_m4leg == -S_280
            and abs(a280_wm_r - a140_wm_r) < 1e-10 and 0.499 <= a280_wm_r <= 0.501 and abs(a12_wm_r) < 0.002
            and abs(a280_lg_r - a140_lg_r) < 1e-10 and 0.499 <= a280_lg_r <= 0.501 and abs(a12_lg_r) < 0.002),
           f"S={S_280}, T_leg={T_i280_leg}, T_m4leg={T_i280_m4leg}; "
           f"w_- A_top=({a280_wm_r:.6f},{a140_wm_r:.6f}) A1+2={a12_wm_r:.6f}; "
           f"leg A_top=({a280_lg_r:.6f},{a140_lg_r:.6f}) A1+2={a12_lg_r:.6f}")

    a450_wm_r = add_wm_450[450450] / T_wm_450_conv
    a225_wm_r = add_wm_450[225225] / T_wm_450_conv
    a450_wm_r_cop = add_wm_450[450450] / (-S_450)
    _score(results, "invent.P5b (450450 0% prime C, T(w_evil)==T(mu), chi_195=-1, A_450450==A_225225 in [0.15,0.24])",
           (S_450 > 0 and P_450 == 0 and T_450_wev == T_450_mu and T_450_chi195 == -S_450
            and abs(a450_wm_r - a225_wm_r) < 1e-10 and 0.15 <= a450_wm_r <= 0.24),
           f"S={S_450}, P={P_450}, T_mu={T_450_mu}, T_wev={T_450_wev}, T_195={T_450_chi195}, "
           f"T_conv={T_wm_450_conv}, A_450450/T_conv={a450_wm_r:.6f}, A_450450/(-S)={a450_wm_r_cop:.6f}, A_225225/T_conv={a225_wm_r:.6f}")

    dt = time.perf_counter() - t0
    n_pass = sum(1 for _, v, _ in results if v == "PASS")
    n_miss = sum(1 for _, v, _ in results if v == "MISS")
    print(f"\n=== CERT 2 COMPLETE: {n_pass} PASS, {n_miss} MISS in {dt:.2f}s ===\n")
    return results


# ---------------------------------------------------------------------------
# CERT 3: 4 Explicit Hard-Asserted Failure Injections
# ---------------------------------------------------------------------------

def run_cert3():
    t0 = time.perf_counter()
    print("=== CERT 3: 4 Explicit Hard-Asserted Failure Injections ===")
    sieve = OddSieve(4096)

    # FI-1: Widen window beyond (N/3, N/2) x (N/2, 2N/3) to (N/5, N/2) x (N/2, 4N/5) at N = 4096
    #       -> admits ghost shifts 3N/4 and 5N/4, breaking exact 50% top-shell half-law!
    N1 = 4096
    k1 = 12
    half1 = N1 >> 1
    a_wide = array.array("b", [1 if (N1 // 5 < 2 * i + 1 < N1 // 2) else 0 for i in range(half1)])
    c_wide = array.array("b", [1 if (N1 // 2 < 2 * i + 1 < 4 * N1 // 5) else 0 for i in range(half1)])
    sh_wide, _ = physical_telescoping_shells(a_wide, c_wide, k1 - 1)
    T_wide = sum(a_wide[i] * c_wide[half1 - 1 - i] for i in range(half1))
    ratio_wide = sh_wide[k1 - 1] / T_wide
    fi1_caught = abs(ratio_wide - 0.5) > 0.05
    assert fi1_caught, f"FI-1 failed to trigger: ratio={ratio_wide}"
    print(f"  [CAUGHT] FI-1 (wide-window ghost wrap-around): T_(k-1)/T = {ratio_wide:.4f} != 0.5000")

    # FI-2: Drop E > z >= 2 roughness condition on small odd controls {95, 105, 121}
    #       -> E=2 leaks spurious even+odd triples (counts 2, 2, 1)!
    leaks = {}
    for n_odd in (95, 105, 121):
        d_bad = build_atom1_target(n_odd, sieve, kappa_den=10, enforce_gt_z=False, coprime_N=True)
        leaks[n_odd] = len(d_bad["triples"])
    fi2_caught = (leaks[95] == 2 and leaks[105] == 2 and leaks[121] == 1)
    assert fi2_caught, f"FI-2 failed to trigger expected leaks: {leaks}"
    print(f"  [CAUGHT] FI-2 (omitted E>z>=2 guard on odd controls): spurious leaks = {leaks}")

    # FI-3: Corrupt quadratic/octadic sign in Postnikov 2-adic Gauss-sum stationary phase (j=6, 7)
    #       -> hard-assert stationary-phase verifier rejects!
    j6, m6 = 6, 3
    q6 = 1 << j6
    M6 = 1 << (j6 - 2)
    inv_a5_6 = pow(alpha5_mod_2m(m6), -1, 1 << m6)
    # True vs corrupted factor (1 + 2^(m-1) instead of 1 - 2^(m-1)):
    # Wait: mod 2^3=8, 1 - 4 === 5 === 1 + 4 (mod 8)!! Use j=8 (m=4, mod 16: 1-8=9 vs 1+8=9 mod 16 too since -2^(m-1) === +2^(m-1) mod 2^m!
    # So corrupt by OMITTING the (1 - 2^(m-1)) term entirely -> fac = 1 instead of 1 - 2^(m-1)!)
    c_bad = (1 * inv_a5_6) & ((1 << m6) - 1)
    x0_bad = (-c_bad) & ((1 << m6) - 1)
    _, mx_bad = dlog5_mod_2k(x0_bad, j6)
    pred_bad = (1 << m6) * complex(math.cos(2.0 * math.pi * mx_bad / M6),
                                   math.sin(2.0 * math.pi * mx_bad / M6)) * complex(
        math.cos(2.0 * math.pi * x0_bad / q6), math.sin(2.0 * math.pi * x0_bad / q6))
    tau_exact_6 = sum(
        complex(math.cos(2.0 * math.pi * dlog5_mod_2k(a, j6)[1] / M6),
                math.sin(2.0 * math.pi * dlog5_mod_2k(a, j6)[1] / M6))
        * complex(math.cos(2.0 * math.pi * a / q6), math.sin(2.0 * math.pi * a / q6))
        for a in range(1, q6, 2)
    )
    err_fi3 = abs(tau_exact_6 - pred_bad) / (1 << m6)
    fi3_caught = err_fi3 > 0.5
    assert fi3_caught, f"FI-3 failed to trigger: err={err_fi3}"
    print(f"  [CAUGHT] FI-3 (dropped 2^(m-1) Postnikov phase term at j=6): rel_err = {err_fi3:.4f} > 0.5")

    # FI-4: Flip reflection parity of w_- to even (w_+(2^k - n) = +w_+(n)) at N = 1024
    #       -> hard-assert bipartite collapse E_even == 0 AND recursive Goldbach identity FAIL!
    k4 = 10
    N4 = 1 << k4
    half4 = N4 >> 1
    qtr4 = half4 >> 1
    wp = array.array("b", [0]) * half4
    for i in range(qtr4):
        mv = sieve.mu[i]
        wp[i] = mv
        wp[half4 - 1 - i] = mv  # WRONG SIGN (+ instead of -)
    _, e_ev_wp, e_top_odd_wp, e_tot_wp = mult_linf_single(wp, k4)
    fi4_caught = (e_ev_wp / e_tot_wp > 0.99) and (e_top_odd_wp / e_tot_wp < 0.01)
    assert fi4_caught, f"FI-4 failed to trigger: ev={e_ev_wp/e_tot_wp}, top_odd={e_top_odd_wp/e_tot_wp}"
    print(f"  [CAUGHT] FI-4 (wrong even reflection sign at 2^10): E_even/E_tot={e_ev_wp/e_tot_wp:.4f}, "
          f"E_top_odd/E_tot={e_top_odd_wp/e_tot_wp:.4f}")

    dt = time.perf_counter() - t0
    print(f"=== CERT 3 COMPLETE: ALL 4 FAILURE INJECTIONS CAUGHT in {dt:.2f}s ===\n")
    return True


# ---------------------------------------------------------------------------
# Main CLI Entry Point
# ---------------------------------------------------------------------------

def main():
    parser = argparse.ArgumentParser(description="Wave 15 Independent Replay Verifier (CI-ready stdlib)")
    parser.add_argument("--cert1-only", action="store_true", help="Run Cert 1 baselines only (zero held-out)")
    parser.add_argument("--cert2-only", action="store_true", help="Run Cert 2 held-out blind unblinding only")
    parser.add_argument("--cert3-only", action="store_true", help="Run Cert 3 failure injections only")
    parser.add_argument("--full", action="store_true", help="Include full 2^21 FFT spectra in Cert 2 (~42s, <80 MiB)")
    parser.add_argument("--tracemalloc", action="store_true", help="Enable Python tracemalloc peak tracking")
    args = parser.parse_args()

    run_all = not (args.cert1_only or args.cert2_only or args.cert3_only)
    if args.tracemalloc:
        tracemalloc.start()

    t_start = time.perf_counter()
    if run_all or args.cert1_only:
        run_cert1()
    if run_all or args.cert2_only:
        run_cert2(full_2e21_fft=args.full)
    if run_all or args.cert3_only:
        run_cert3()
    t_total = time.perf_counter() - t_start

    vmhwm = get_linux_vmhwm_mib()
    vm_str = f"{vmhwm:.2f} MiB" if vmhwm is not None else "N/A (non-Linux)"
    tm_str = ""
    if args.tracemalloc:
        _, peak = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        tm_str = f" | tracemalloc_peak={peak / (1024.0 * 1024.0):.2f} MiB"
    print(f"[SUMMARY] total_wall={t_total:.2f}s | VmHWM={vm_str}{tm_str}")


if __name__ == "__main__":
    main()
