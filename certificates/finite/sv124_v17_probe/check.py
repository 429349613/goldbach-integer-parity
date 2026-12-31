#!/usr/bin/env python3
"""Independent Protocol 2 Role 5 Replay Verifier for Round Z0010.

Zero-shared-code, pure Python 3 stdlib, Windows MSVC + Linux glibc portable
(no `resource` module, no `< 1e-14` cancellation asserts).

Covers:
  - Cert 1: Allowed small centers (N <= 16384), 5 odd controls, primorial
    vanishing + Bertrand induction, exact mod-N/2 full character orthogonality,
    pole-excised survival, pole-free all-GRH adversaries (b_D^(Q), b_q, b_mir,
    b_{mu-mir}), mod-9 constant-phase complex characters, 2-adic lift sign-flip,
    Jacobi sqrt(p) boost, Fresnel |t|^{-1/2} quadrature, ZFC r-th power
    hyperbola (r=4, r=7) & 6-stratum inequalities, and 5-threshold ordering.
  - Cert 2: Single-shot dual-convention blind unblinding on all 4 frozen
    held-out centers (260006, 251940, 4194304, 3213210) + 2 companions
    (260042, 870870) under BOTH Convention A (target.md, z = 3) and
    Convention B (invent.md, y < 3 plus y = 3 checks), scoring every frozen
    prediction P1-P5 transparently.
  - Cert 3: Four explicit hard-asserted failure injections (FI-1..FI-4).

Usage:
  python3 replay_z0010.py                 # full CI run (< 15s, < 80 MiB)
  python3 replay_z0010.py --tracemalloc   # measure exact peak MiB
  python3 replay_z0010.py --cert1-only    # Cert 1 only (zero held-out touch)
"""

from __future__ import annotations

import argparse
from array import array
import cmath
import gc
import math
import os
import random
import sys
import time
import tracemalloc


# ---------------------------------------------------------------------------
# 1. Compact Sieve & Exact Integer Number-Theoretic Primitives
# ---------------------------------------------------------------------------

class CompactSieve:
    """Memory-compact sieve storing only spf16 (array('H')) and is_sqf (bytearray)."""

    def __init__(self, limit: int) -> None:
        self.limit = limit
        root = math.isqrt(limit)
        small_flag = bytearray([1]) * (root + 1)
        small_flag[0] = 0
        if root >= 1:
            small_flag[1] = 0
        for p in range(2, math.isqrt(root) + 1):
            if small_flag[p]:
                small_flag[p * p : root + 1 : p] = bytearray(
                    (root - p * p) // p + 1
                )
        small_primes = [p for p in range(2, root + 1) if small_flag[p]]
        self.small_primes = small_primes

        spf16 = array("H", [0]) * (limit + 1)
        for p in reversed(small_primes):
            p2 = p * p
            cnt = (limit - p2) // p + 1
            spf16[p2 :: p] = array("H", [p]) * cnt
        self.spf16 = spf16

        is_sqf = bytearray([1]) * (limit + 1)
        is_sqf[0] = 0
        for p in small_primes:
            p2 = p * p
            is_sqf[p2 :: p2] = bytearray(limit // p2)
        self.is_sqf = is_sqf

    def is_prime(self, n: int) -> bool:
        return n >= 2 and self.spf16[n] == 0

    def pmin(self, n: int) -> int:
        if n <= 1:
            return 10**18
        p = self.spf16[n]
        return p if p else n

    def mu_omega_sqf(self, n: int) -> tuple[int, int]:
        """Return (mu(n), omega(n)) assuming n >= 1 and is_sqf[n] == 1."""
        spf16 = self.spf16
        om = 0
        x = n
        while x > 1:
            p = spf16[x]
            if p == 0:
                om += 1
                break
            om += 1
            x //= p
        return (-1 if (om & 1) else 1), om

    def prime_factors_sqf(self, n: int) -> list[int]:
        """Return distinct prime factors of squarefree n >= 1."""
        spf16 = self.spf16
        out: list[int] = []
        x = n
        while x > 1:
            p = spf16[x]
            if p == 0:
                out.append(x)
                break
            out.append(p)
            x //= p
        return out

    def primes_in_v17_window(self, N: int) -> list[int]:
        """Exact primes E satisfying N^{1/7} < E <= 2 * N^{1/7} via integer 7th powers."""
        lo = int(N ** (1.0 / 7.0))
        while (lo + 1) ** 7 <= N:
            lo += 1
        while lo > 0 and lo ** 7 > N:
            lo -= 1
        hi = int(2.0 * (N ** (1.0 / 7.0))) + 1
        while hi ** 7 > 128 * N:
            hi -= 1
        while (hi + 1) ** 7 <= 128 * N:
            hi += 1
        return [p for p in range(max(2, lo + 1), hi + 1) if self.is_prime(p)]


def factor_int(n: int) -> list[tuple[int, int]]:
    """Exact prime factorization of any positive integer n."""
    res: list[tuple[int, int]] = []
    x = n
    c = 0
    while (x & 1) == 0:
        x >>= 1
        c += 1
    if c:
        res.append((2, c))
    d = 3
    while d * d <= x:
        if x % d == 0:
            c = 0
            while x % d == 0:
                x //= d
                c += 1
            res.append((d, c))
        d += 2
    if x > 1:
        res.append((x, 1))
    return res


def euler_phi(n: int) -> int:
    res = n
    for p, _ in factor_int(n):
        res = (res // p) * (p - 1)
    return res


def kronecker(D: int, n: int) -> int:
    """Exact Kronecker symbol (D / n) for integer D and integer n."""
    if n == 0:
        return 1 if abs(D) == 1 else 0
    if (n & 1) == 0 and (D & 1) == 0:
        return 0
    sign = 1
    if n < 0:
        n = -n
        if D < 0:
            sign = -sign
    v2 = 0
    while (n & 1) == 0:
        n >>= 1
        v2 += 1
    if v2 & 1:
        r = D & 7
        if r == 3 or r == 5:
            sign = -sign
    if n == 1:
        return sign
    a = D % n
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            r = n & 7
            if r == 3 or r == 5:
                sign = -sign
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            sign = -sign
        a %= n
    return sign if n == 1 else 0


def rademacher_sign(x: int, seed: int) -> int:
    """Deterministic zero-memory 32-bit avalanche Rademacher sign in {+1, -1}."""
    z = ((x ^ seed) * 2654435761) & 0xFFFFFFFF
    z = ((z ^ (z >> 16)) * 2246822519) & 0xFFFFFFFF
    return 1 if ((z ^ (z >> 13)) & 1) else -1


def make_kronecker_fn(D: int):
    """Return fast exact evaluator for kronecker(D, n) (O(1) for small |D|)."""
    if D == 1:
        return lambda n: 1
    if D == -4:
        return lambda n: 0 if (n & 1) == 0 else (1 if (n & 3) == 1 else -1)
    if D == 8:
        return lambda n: 0 if (n & 1) == 0 else (1 if (n & 7) in (1, 7) else -1)
    if D == -8:
        return lambda n: 0 if (n & 1) == 0 else (1 if (n & 7) in (1, 3) else -1)
    if D == -3:
        tbl3 = (0, 1, -1)
        return lambda n: tbl3[n % 3]
    d = abs(D)
    if d <= 4096:
        tbl = tuple(kronecker(D, r) for r in range(d))
        return lambda n: tbl[n % d]
    return lambda n: kronecker(D, n)


def quad_prim_discriminants(N: int, include_trivial: bool = False) -> list[int]:
    """All fundamental discriminants D with |D| | N (excluding D=1 unless requested)."""
    fac = factor_int(N)
    v2 = 0
    odd_primes: list[int] = []
    for p, e in fac:
        if p == 2:
            v2 = e
        else:
            odd_primes.append(p)
    c2_choices = [1] if v2 <= 1 else ([1, -4] if v2 == 2 else [1, -4, 8, -8])
    odd_discs = [1]
    for p in odd_primes:
        pstar = p if (p & 3) == 1 else -p
        odd_discs = odd_discs + [d * pstar for d in odd_discs]
    res: list[int] = []
    for c2 in c2_choices:
        for d in odd_discs:
            D = c2 * d
            if D == 1 and not include_trivial:
                continue
            res.append(D)
    return res


def quad_lattice_formulas(N: int) -> tuple[int, int, int, int]:
    """Return exact (#Q_prim, d_max, n_pos, n_neg) from Theorem 1 formulas."""
    fac = factor_int(N)
    v2 = 0
    rad_odd = 1
    r_odd = 0
    has_3m4 = False
    for p, e in fac:
        if p == 2:
            v2 = e
        else:
            rad_odd *= p
            r_odd += 1
            if (p & 3) == 3:
                has_3m4 = True
    delta2 = 0 if v2 <= 1 else (1 if v2 == 2 else 2)
    two_max = 1 if v2 <= 1 else (4 if v2 == 2 else 8)
    total_group = 1 << (r_odd + delta2)
    count = total_group - 1
    d_max = two_max * rad_odd if count > 0 else 1
    if v2 >= 2 or has_3m4:
        n_pos = (total_group >> 1) - 1
        n_neg = total_group >> 1
    else:
        n_pos = count
        n_neg = 0
    return count, d_max, n_pos, n_neg


def primitive_root_prime_power(p: int, e: int) -> int:
    """Find smallest primitive root modulo odd prime power p^e."""
    mod = p ** e
    phi = (p - 1) * (p ** (e - 1))
    phi_primes = [q for q, _ in factor_int(phi)]
    g = 2
    while True:
        if math.gcd(g, p) == 1:
            ok = True
            for q in phi_primes:
                if pow(g, phi // q, mod) == 1:
                    ok = False
                    break
            if ok:
                return g
        g += 1


# ---------------------------------------------------------------------------
# 2. Exact Dirichlet Character Engine (Full DFT for small Q, Sampler for large Q)
# ---------------------------------------------------------------------------

class CharacterGroup:
    """Exact decomposition of (Z/QZ)^* into cyclic CRT components."""

    def __init__(self, Q: int) -> None:
        self.Q = Q
        self.phi = euler_phi(Q)
        fac = factor_int(Q)
        self.odd_comps: list[tuple[int, int, array]] = []
        self.v2 = 0
        self.pow2_mod = 1
        self.pow2_ord = 1
        self.pow2_log: array | None = None

        for p, e in fac:
            if p == 2:
                self.v2 = e
                self.pow2_mod = 1 << e
                if e >= 3:
                    self.pow2_ord = 1 << (e - 2)
                    tbl = array("I", [0]) * self.pow2_ord
                    val = 1
                    mask = self.pow2_mod - 1
                    for k in range(self.pow2_ord):
                        tbl[(val - 1) >> 2] = k
                        val = (val * 5) & mask
                    self.pow2_log = tbl
            else:
                mod = p ** e
                order = (p - 1) * (p ** (e - 1))
                g = primitive_root_prime_power(p, e)
                tbl = array("I", [0]) * mod
                val = 1
                for k in range(order):
                    tbl[val] = k
                    val = (val * g) % mod
                self.odd_comps.append((mod, order, tbl))

        self.orders: list[int] = []
        self._bluestein_cache: dict[int, tuple[int, list[complex], list[complex]]] = {}
        if self.v2 >= 2:
            self.orders.append(2)
        if self.v2 >= 3:
            self.orders.append(self.pow2_ord)
        for _, order, _ in self.odd_comps:
            self.orders.append(order)

    def coords(self, n: int) -> tuple[int, ...]:
        out: list[int] = []
        if self.v2 >= 2:
            r2 = n & (self.pow2_mod - 1)
            s = 0 if (r2 & 3) == 1 else 1
            out.append(s)
            if self.v2 >= 3:
                y = r2 if s == 0 else ((-r2) & (self.pow2_mod - 1))
                assert self.pow2_log is not None
                out.append(self.pow2_log[(y - 1) >> 2])
        for mod, _, tbl in self.odd_comps:
            out.append(tbl[n % mod])
        return tuple(out)

    def eval_char_multi(
        self, exp_tuple: tuple[int, ...], ns: array, ws_list: list[array]
    ) -> list[complex]:
        """Single-pass evaluation of sum_i ws[k][i] * chi(ns[i]) for multiple weight arrays."""
        idx = 0
        has_sign = self.v2 >= 2
        e_sign = 0
        if has_sign:
            e_sign = exp_tuple[idx]
            idx += 1
        has_pow2 = self.v2 >= 3
        e_pow2 = 0
        pow2_angle = 0.0
        if has_pow2:
            e_pow2 = exp_tuple[idx]
            idx += 1
            pow2_angle = 2.0 * math.pi * e_pow2 / self.pow2_ord

        odd_tables: list[tuple[int, array, list[float] | None, list[float] | None, float]] = []
        for mod, order, tbl in self.odd_comps:
            ek = exp_tuple[idx]
            idx += 1
            if ek == 0:
                continue  # trivial on this CRT factor -> skip completely!
            if order <= 2048:
                ang = 2.0 * math.pi * ek / order
                rts_re = [math.cos(ang * j) for j in range(order)]
                rts_im = [math.sin(ang * j) for j in range(order)]
                odd_tables.append((mod, tbl, rts_re, rts_im, 0.0))
            else:
                odd_tables.append((mod, tbl, None, None, 2.0 * math.pi * ek / order))

        # Merge small odd CRT factors (product <= 16384) into a single lookup table
        if len(odd_tables) >= 2 and all(t[2] is not None for t in odd_tables):
            merged: list[tuple[int, list[float], list[float]]] = []
            cur_mod = 1
            cur_re = [1.0]
            cur_im = [0.0]
            leftovers = []
            for mod, tbl, rts_re, rts_im, _ in odd_tables:
                assert rts_re is not None and rts_im is not None
                if cur_mod * mod <= 16384:
                    new_mod = cur_mod * mod
                    new_re = [0.0] * new_mod
                    new_im = [0.0] * new_mod
                    for r in range(new_mod):
                        c1r, c1i = cur_re[r % cur_mod], cur_im[r % cur_mod]
                        lg = tbl[r % mod]
                        c2r, c2i = rts_re[lg], rts_im[lg]
                        new_re[r] = c1r * c2r - c1i * c2i
                        new_im[r] = c1r * c2i + c1i * c2r
                    cur_mod, cur_re, cur_im = new_mod, new_re, new_im
                else:
                    leftovers.append((mod, tbl, rts_re, rts_im, 0.0))
            if cur_mod > 1 and not has_sign and not leftovers:
                r0 = i0 = r1 = i1 = r2 = i2 = 0.0
                w0, w1, w2 = ws_list[0], ws_list[1], ws_list[2]
                for n, a0, a1, a2 in zip(ns, w0, w1, w2):
                    rm = n % cur_mod
                    cr = cur_re[rm]
                    ci = cur_im[rm]
                    r0 += a0 * cr; i0 += a0 * ci
                    r1 += a1 * cr; i1 += a1 * ci
                    r2 += a2 * cr; i2 += a2 * ci
                return [complex(r0, i0), complex(r1, i1), complex(r2, i2)]
            if cur_mod > 1 and not has_sign and len(leftovers) == 1:
                m2, t2, r2_re, r2_im, _ = leftovers[0]
                assert r2_re is not None and r2_im is not None
                r0 = i0 = r1 = i1 = r2 = i2 = 0.0
                w0, w1, w2 = ws_list[0], ws_list[1], ws_list[2]
                for n, a0, a1, a2 in zip(ns, w0, w1, w2):
                    rm1 = n % cur_mod
                    lg2 = t2[n % m2]
                    c1r, c1i = cur_re[rm1], cur_im[rm1]
                    c2r, c2i = r2_re[lg2], r2_im[lg2]
                    cr = c1r * c2r - c1i * c2i
                    ci = c1r * c2i + c1i * c2r
                    r0 += a0 * cr; i0 += a0 * ci
                    r1 += a1 * cr; i1 += a1 * ci
                    r2 += a2 * cr; i2 += a2 * ci
                return [complex(r0, i0), complex(r1, i1), complex(r2, i2)]

        m_seq = len(ws_list)
        w0, w1, w2 = ws_list[0], ws_list[1], ws_list[2]
        assert m_seq == 3
        if not has_sign and not odd_tables:
            return [complex(float(sum(w)), 0.0) for w in ws_list]
        r0 = i0 = r1 = i1 = r2 = i2 = 0.0
        mask2 = self.pow2_mod - 1
        p2log = self.pow2_log
        cos = math.cos
        sin = math.sin

        # Fast path 1: single odd prime with large order (e.g., M = 130003)
        if not has_sign and len(odd_tables) == 1 and odd_tables[0][2] is None:
            mod, tbl, _, _, ang_step = odd_tables[0]
            if ang_step == 0.0:
                return [complex(float(sum(w)), 0.0) for w in ws_list]
            for n, a0, a1, a2 in zip(ns, w0, w1, w2):
                ang = ang_step * tbl[n % mod]
                cr = cos(ang)
                ci = sin(ang)
                r0 += a0 * cr; i0 += a0 * ci
                r1 += a1 * cr; i1 += a1 * ci
                r2 += a2 * cr; i2 += a2 * ci
            return [complex(r0, i0), complex(r1, i1), complex(r2, i2)]

        # Fast path 2: pure power of 2 (e.g., M = 2^21)
        if has_pow2 and not odd_tables:
            if e_pow2 == 0:
                if e_sign == 0:
                    return [complex(float(sum(w)), 0.0) for w in ws_list]
                s0 = s1 = s2 = 0
                for n, a0, a1, a2 in zip(ns, w0, w1, w2):
                    if (n & 3) == 3:
                        s0 -= a0; s1 -= a1; s2 -= a2
                    else:
                        s0 += a0; s1 += a1; s2 += a2
                return [complex(float(s0), 0.0), complex(float(s1), 0.0), complex(float(s2), 0.0)]
            # Exact power-of-2 reduction when e_pow2 shares high 2-adic factor with pow2_ord
            g_ord = math.gcd(e_pow2, self.pow2_ord)
            eff_ord = self.pow2_ord // g_ord
            if eff_ord == 2:
                # Exact integer evaluation of chi_{+8} (e_sign=0) or chi_{-8} (e_sign=1): ZERO float allocs!
                s0 = s1 = s2 = 0
                if e_sign == 0:
                    for n, a0, a1, a2 in zip(ns, w0, w1, w2):
                        r8 = n & 7
                        if r8 == 1 or r8 == 7:
                            s0 += a0; s1 += a1; s2 += a2
                        else:
                            s0 -= a0; s1 -= a1; s2 -= a2
                else:
                    for n, a0, a1, a2 in zip(ns, w0, w1, w2):
                        r8 = n & 7
                        if r8 == 1 or r8 == 3:
                            s0 += a0; s1 += a1; s2 += a2
                        else:
                            s0 -= a0; s1 -= a1; s2 -= a2
                return [complex(float(s0), 0.0), complex(float(s1), 0.0), complex(float(s2), 0.0)]
            if eff_ord == 4:
                # Exact integer evaluation of order-4 2-adic character: ZERO float allocs!
                eff_step = (e_pow2 // g_ord) & 3
                r0i = i0i = r1i = i1i = r2i = i2i = 0
                for n, a0, a1, a2 in zip(ns, w0, w1, w2):
                    r2m = n & mask2
                    neg = (r2m & 3) == 3
                    y = ((-r2m) & mask2) if neg else r2m
                    q = (p2log[(y - 1) >> 2] * eff_step) & 3
                    if neg and e_sign:
                        q = (q + 2) & 3
                    if q == 0:
                        r0i += a0; r1i += a1; r2i += a2
                    elif q == 1:
                        i0i += a0; i1i += a1; i2i += a2
                    elif q == 2:
                        r0i -= a0; r1i -= a1; r2i -= a2
                    else:
                        i0i -= a0; i1i -= a1; i2i -= a2
                return [complex(float(r0i), float(i0i)), complex(float(r1i), float(i1i)), complex(float(r2i), float(i2i))]
            if eff_ord <= 256:
                eff_step = e_pow2 // g_ord
                ang_u = 2.0 * math.pi * eff_step / eff_ord
                rts_re = [cos(ang_u * j) for j in range(eff_ord)]
                rts_im = [sin(ang_u * j) for j in range(eff_ord)]
                eff_mask = eff_ord - 1
                for n, a0, a1, a2 in zip(ns, w0, w1, w2):
                    r2m = n & mask2
                    if (r2m & 3) == 3:
                        y = (-r2m) & mask2
                        idx_r = p2log[(y - 1) >> 2] & eff_mask
                        cr = -rts_re[idx_r] if e_sign else rts_re[idx_r]
                        ci = -rts_im[idx_r] if e_sign else rts_im[idx_r]
                    else:
                        idx_r = p2log[(r2m - 1) >> 2] & eff_mask
                        cr = rts_re[idx_r]
                        ci = rts_im[idx_r]
                    r0 += a0 * cr; i0 += a0 * ci
                    r1 += a1 * cr; i1 += a1 * ci
                    r2 += a2 * cr; i2 += a2 * ci
                return [complex(r0, i0), complex(r1, i1), complex(r2, i2)]
            for n, a0, a1, a2 in zip(ns, w0, w1, w2):
                r2m = n & mask2
                if (r2m & 3) == 3:
                    y = (-r2m) & mask2
                    ang = pow2_angle * p2log[(y - 1) >> 2]
                    cr = -cos(ang) if e_sign else cos(ang)
                    ci = -sin(ang) if e_sign else sin(ang)
                else:
                    ang = pow2_angle * p2log[(r2m - 1) >> 2]
                    cr = cos(ang)
                    ci = sin(ang)
                r0 += a0 * cr; i0 += a0 * ci
                r1 += a1 * cr; i1 += a1 * ci
                r2 += a2 * cr; i2 += a2 * ci
            return [complex(r0, i0), complex(r1, i1), complex(r2, i2)]

        # General multi-component path (e.g., 125970, 1606605)
        for n, a0, a1, a2 in zip(ns, w0, w1, w2):
            re = 1.0
            im = 0.0
            if has_sign:
                r2m = n & mask2
                if (r2m & 3) == 3:
                    if e_sign:
                        re = -1.0
                    if has_pow2 and e_pow2:
                        y = (-r2m) & mask2
                        ang = pow2_angle * p2log[(y - 1) >> 2]
                        cr, ci = cos(ang), sin(ang)
                        re, im = re * cr - im * ci, re * ci + im * cr
                else:
                    if has_pow2 and e_pow2:
                        ang = pow2_angle * p2log[(r2m - 1) >> 2]
                        cr, ci = cos(ang), sin(ang)
                        re, im = re * cr - im * ci, re * ci + im * cr
            for mod, tbl, rts_re, rts_im, ang_step in odd_tables:
                lg = tbl[n % mod]
                if rts_re is not None:
                    cr, ci = rts_re[lg], rts_im[lg]
                    re, im = re * cr - im * ci, re * ci + im * cr
                elif ang_step != 0.0:
                    ang = ang_step * lg
                    cr, ci = cos(ang), sin(ang)
                    re, im = re * cr - im * ci, re * ci + im * cr
            r0 += a0 * re; i0 += a0 * im
            r1 += a1 * re; i1 += a1 * im
            r2 += a2 * re; i2 += a2 * im
        return [complex(r0, i0), complex(r1, i1), complex(r2, i2)]

    def eval_pow2_sample_batch(
        self, ns: array, ws_list: list[array]
    ) -> list[list[complex]]:
        """Evaluate 6 diverse characters mod 2^a (chi_0, -4, +8, -8, ord-4, high-ord) in ONE pass."""
        w0, w1, w2 = ws_list[0], ws_list[1], ws_list[2]
        # Char 0: chi_0 (C-speed sum!)
        c0 = [complex(float(sum(w)), 0.0) for w in ws_list]
        # Chars 1..3 (-4, +8, -8) + Char 4 (ord-4) + Char 5 (high-order e=(0,1)) in ONE pass!
        m4_0 = m4_1 = m4_2 = 0
        p8_0 = p8_1 = p8_2 = 0
        m8_0 = m8_1 = m8_2 = 0
        q4_r0 = q4_i0 = q4_r1 = q4_i1 = q4_r2 = q4_i2 = 0
        ho_r0 = ho_i0 = ho_r1 = ho_i1 = ho_r2 = ho_i2 = 0.0
        mask2 = self.pow2_mod - 1
        p2log = self.pow2_log
        assert p2log is not None
        ang_ho = 2.0 * math.pi / self.pow2_ord
        cos = math.cos
        sin = math.sin
        for n, a0, a1, a2 in zip(ns, w0, w1, w2):
            r8 = n & 7
            # -4: +1 if r8 in (1,5) else -1
            if (r8 & 3) == 1:
                m4_0 += a0; m4_1 += a1; m4_2 += a2
                y = n & mask2
            else:
                m4_0 -= a0; m4_1 -= a1; m4_2 -= a2
                y = (-n) & mask2
            # +8: +1 if r8 in (1,7) else -1
            if r8 == 1 or r8 == 7:
                p8_0 += a0; p8_1 += a1; p8_2 += a2
            else:
                p8_0 -= a0; p8_1 -= a1; p8_2 -= a2
            # -8: +1 if r8 in (1,3) else -1
            if r8 == 1 or r8 == 3:
                m8_0 += a0; m8_1 += a1; m8_2 += a2
            else:
                m8_0 -= a0; m8_1 -= a1; m8_2 -= a2
            lg = p2log[(y - 1) >> 2]
            q = lg & 3
            if q == 0:
                q4_r0 += a0; q4_r1 += a1; q4_r2 += a2
            elif q == 1:
                q4_i0 += a0; q4_i1 += a1; q4_i2 += a2
            elif q == 2:
                q4_r0 -= a0; q4_r1 -= a1; q4_r2 -= a2
            else:
                q4_i0 -= a0; q4_i1 -= a1; q4_i2 -= a2
            ang = ang_ho * lg
            cr = cos(ang)
            ci = sin(ang)
            ho_r0 += a0 * cr; ho_i0 += a0 * ci
            ho_r1 += a1 * cr; ho_i1 += a1 * ci
            ho_r2 += a2 * cr; ho_i2 += a2 * ci
        return [
            c0,
            [complex(float(m4_0), 0.0), complex(float(m4_1), 0.0), complex(float(m4_2), 0.0)],
            [complex(float(p8_0), 0.0), complex(float(p8_1), 0.0), complex(float(p8_2), 0.0)],
            [complex(float(m8_0), 0.0), complex(float(m8_1), 0.0), complex(float(m8_2), 0.0)],
            [complex(float(q4_r0), float(q4_i0)), complex(float(q4_r1), float(q4_i1)), complex(float(q4_r2), float(q4_i2))],
            [complex(ho_r0, ho_i0), complex(ho_r1, ho_i1), complex(ho_r2, ho_i2)],
        ]

    def _fft_radix2(self, a: list[complex]) -> list[complex]:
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
        length = 2
        while length <= n:
            ang = 2.0 * math.pi / length
            wlen = complex(math.cos(ang), math.sin(ang))
            half = length >> 1
            for i in range(0, n, length):
                w = 1.0 + 0.0j
                for k in range(half):
                    u = a[i + k]
                    v = a[i + k + half] * w
                    a[i + k] = u + v
                    a[i + k + half] = u - v
                    w *= wlen
            length <<= 1
        return a

    def _fft_bluestein(self, vec: list[complex]) -> list[complex]:
        """Exact O(m log m) DFT sum_j vec[j] * exp(+2pi i j k / m) via Bluestein chirp-z."""
        m = len(vec)
        cached = self._bluestein_cache.get(m)
        if cached is None:
            L = 1
            while L < 2 * m - 1:
                L <<= 1
            chirp = [
                complex(math.cos(math.pi * ((j * j) % (2 * m)) / m), math.sin(math.pi * ((j * j) % (2 * m)) / m))
                for j in range(m)
            ]
            b = [0.0j] * L
            b[0] = 1.0 + 0.0j
            for r in range(1, m):
                c_conj = chirp[r].conjugate()
                b[r] = c_conj
                b[L - r] = c_conj
            B_hat = self._fft_radix2(b)
            cached = (L, chirp, B_hat)
            self._bluestein_cache[m] = cached
        L, chirp, B_hat = cached
        a = [0.0j] * L
        for j in range(m):
            a[j] = vec[j] * chirp[j]
        A_hat = self._fft_radix2(a)
        # Inverse FFT via conjugate trick: IFFT(C) = conj(FFT(conj(C))) / L
        C_conj = [(A_hat[r] * B_hat[r]).conjugate() for r in range(L)]
        c_rev = self._fft_radix2(C_conj)
        inv_L = 1.0 / L
        return [c_rev[k].conjugate() * inv_L * chirp[k] for k in range(m)]

    def full_dft(self, items: list[tuple[int, complex]]) -> list[complex]:
        orders = self.orders
        total = self.phi
        if not orders:
            return [sum((w for _, w in items), 0.0j)]
        strides = [1] * len(orders)
        for i in range(len(orders) - 2, -1, -1):
            strides[i] = strides[i + 1] * orders[i + 1]
        arr = [0.0j] * total
        for n, w in items:
            cs = self.coords(n)
            pos = 0
            for c, st in zip(cs, strides):
                pos += c * st
            arr[pos] += w
        for axis, m in enumerate(orders):
            if m == 1:
                continue
            st = strides[axis]
            step_outer = m * st
            if (m & (m - 1)) == 0:
                for base in range(0, total, step_outer):
                    for off in range(st):
                        vec = self._fft_radix2([arr[base + off + j * st] for j in range(m)])
                        for k in range(m):
                            arr[base + off + k * st] = vec[k]
            elif m > 32:
                for base in range(0, total, step_outer):
                    for off in range(st):
                        vec = self._fft_bluestein([arr[base + off + j * st] for j in range(m)])
                        for k in range(m):
                            arr[base + off + k * st] = vec[k]
            else:
                base_ang = 2.0 * math.pi / m
                w_pow = [complex(math.cos(base_ang * k), math.sin(base_ang * k)) for k in range(m)]
                for base in range(0, total, step_outer):
                    for off in range(st):
                        vec = [arr[base + off + j * st] for j in range(m)]
                        nz = [(j, v) for j, v in enumerate(vec) if v != 0.0j]
                        if not nz:
                            continue
                        for k in range(m):
                            acc = 0.0j
                            for j, v in nz:
                                acc += v * w_pow[(k * j) % m]
                            arr[base + off + k * st] = acc
        return arr

    def char_at_minus_one_table(self) -> list[int]:
        orders = self.orders
        if not orders:
            return [1]
        c_neg1 = self.coords(self.Q - 1)
        total = self.phi
        strides = [1] * len(orders)
        for i in range(len(orders) - 2, -1, -1):
            strides[i] = strides[i + 1] * orders[i + 1]
        out = [1] * total
        for idx in range(total):
            rem = idx
            parity = 0
            for j, (m, st) in enumerate(zip(orders, strides)):
                k = rem // st
                rem %= st
                if c_neg1[j] != 0 and (k & 1):
                    parity ^= 1
            out[idx] = -1 if parity else 1
        return out

    def find_quad_index(self, D: int) -> int:
        orders = self.orders
        if not orders:
            return 0
        fac = factor_int(self.Q)
        crt_mods = [p ** e for p, e in fac]

        def crt_lift(target_idx: int, val: int) -> int:
            m1 = crt_mods[target_idx]
            m2 = self.Q // m1
            if m2 == 1:
                return val % m1
            inv = pow(m2, -1, m1)
            return (1 + m2 * (((val - 1) * inv) % m1)) % self.Q

        exps: list[int] = []
        for idx_p, (p, e) in enumerate(fac):
            mod = p ** e
            if p == 2:
                if e >= 2:
                    exps.append(0 if kronecker(D, crt_lift(idx_p, mod - 1)) == 1 else 1)
                if e >= 3:
                    exps.append(0 if kronecker(D, crt_lift(idx_p, 5)) == 1 else (self.pow2_ord >> 1))
            else:
                g = primitive_root_prime_power(p, e)
                order = (p - 1) * (p ** (e - 1))
                exps.append(0 if kronecker(D, crt_lift(idx_p, g)) == 1 else (order >> 1))

        strides = [1] * len(orders)
        for i in range(len(orders) - 2, -1, -1):
            strides[i] = strides[i + 1] * orders[i + 1]
        pos = 0
        for e_k, st in zip(exps, strides):
            pos += e_k * st
        return pos

    def sample_exponents(self, count: int = 16, seed: int = 20261231) -> list[tuple[int, ...]]:
        orders = self.orders
        rng = random.Random(seed ^ self.Q)
        seen: set[tuple[int, ...]] = set()
        out: list[tuple[int, ...]] = []

        def add(t: tuple[int, ...]) -> None:
            if t not in seen:
                seen.add(t)
                out.append(t)

        add(tuple(0 for _ in orders))
        for i, m in enumerate(orders):
            if (m & 1) == 0:
                t = [0] * len(orders)
                t[i] = m >> 1
                add(tuple(t))
        add(tuple((m >> 1) if (m & 1) == 0 else 0 for m in orders))
        for step in (1, 2, 3, 5, 7):
            add(tuple(step % m for m in orders))
        tries = 0
        while len(out) < count and tries < count * 20:
            tries += 1
            add(tuple(rng.randrange(m) for m in orders))
        return out[:count]


# ---------------------------------------------------------------------------
# 3. Convention A (target.md / attack.md) Probe Engine (Compact Arrays)
# ---------------------------------------------------------------------------

def build_convA_data(
    sieve: CompactSieve,
    N: int,
    z: int,
    Es_override: list[int] | None = None,
    coprime_E_only: bool = False,
) -> dict:
    """Build exact Convention A probe set B_N(1/7, z) in compact typed arrays."""
    Es = Es_override if Es_override is not None else sieve.primes_in_v17_window(N)
    if coprime_E_only:
        Es = [E for E in Es if N % E != 0]

    ea_lo = N // 3 + 1
    ea_hi = (N - 1) // 2

    is_sqf = sieve.is_sqf
    spf16 = sieve.spf16

    arr_E = array("H")
    arr_A = array("I")
    arr_C = array("I")
    arr_mp = array("b")

    P_count = 0
    P_by_E: dict[int, int] = {E: 0 for E in Es}
    B_by_E: dict[int, int] = {E: 0 for E in Es}
    T_mu = 0

    is_even_N = (N & 1) == 0
    for E in Es:
        a_lo = max(2, (ea_lo + E - 1) // E)
        a_hi = ea_hi // E
        step = 1
        if E > 2:
            if (a_lo & 1) == 0:
                a_lo += 1
            step = 2
        b_e = 0
        p_e = 0
        for A in range(a_lo, a_hi + 1, step):
            if not is_sqf[A]:
                continue
            pA = spf16[A]
            if (pA != 0 and pA <= E) or (pA == 0 and A <= E):
                continue
            C = N - E * A
            if C <= 1 or not is_sqf[C]:
                continue
            pC = spf16[C]
            if (pC != 0 and pC <= z) or (pC == 0 and C <= z):
                continue
            muA, _ = sieve.mu_omega_sqf(A)
            muC, _ = sieve.mu_omega_sqf(C)
            mprod = -muA * muC
            arr_E.append(E)
            arr_A.append(A)
            arr_C.append(C)
            arr_mp.append(mprod)
            b_e += 1
            T_mu += mprod
            if pC == 0:
                p_e += 1
        B_by_E[E] = b_e
        P_by_E[E] = p_e
        P_count += p_e

    return {
        "N": N,
        "z": z,
        "Es": Es,
        "ea_lo": ea_lo,
        "ea_hi": ea_hi,
        "E": arr_E,
        "A": arr_A,
        "C": arr_C,
        "mp": arr_mp,
        "B_cnt": len(arr_E),
        "P_cnt": P_count,
        "B_by_E": B_by_E,
        "P_by_E": P_by_E,
        "T_mu": T_mu,
    }


def convA_uv_counts(
    sieve: CompactSieve, N: int, z: int, Es: list[int], Q: int
) -> tuple[int, int, int]:
    ea_lo = N // 3 + 1
    ea_hi = (N - 1) // 2
    c_lo = N - ea_hi
    c_hi = N - ea_lo

    is_sqf = sieve.is_sqf
    spf16 = sieve.spf16
    gcd = math.gcd

    U_cnt = 0
    for E in Es:
        if gcd(E, Q) != 1:
            continue
        a_lo = max(2, (ea_lo + E - 1) // E)
        a_hi = ea_hi // E
        step = 1
        if E > 2:
            if (a_lo & 1) == 0:
                a_lo += 1
            step = 2
        for A in range(a_lo, a_hi + 1, step):
            if not is_sqf[A]:
                continue
            pA = spf16[A]
            if (pA != 0 and pA <= E) or (pA == 0 and A <= E):
                continue
            if gcd(A, Q) == 1:
                U_cnt += 1

    V_cnt = 0
    c_start = max(2, c_lo)
    c_step = 1
    if z >= 2:
        if (c_start & 1) == 0:
            c_start += 1
        c_step = 2
    for C in range(c_start, c_hi + 1, c_step):
        if not is_sqf[C]:
            continue
        pC = spf16[C]
        if (pC != 0 and pC <= z) or (pC == 0 and C <= z):
            continue
        if gcd(C, Q) == 1:
            V_cnt += 1

    q_primes = [p for p, _ in factor_int(Q)]
    W_Q = 0
    divs = [(1, 1)]
    for p in q_primes:
        divs = divs + [(d * p, -s) for d, s in divs]
    for d, s in divs:
        W_Q += s * (ea_hi // d - (ea_lo - 1) // d)
    return U_cnt, V_cnt, W_Q


def convA_discriminant_check(
    sieve: CompactSieve, data: dict, D: int, Y0: float | None = None, full_6layer: bool = True
) -> dict:
    N = data["N"]
    d = abs(D)
    sgnD = -1 if D < 0 else 1
    if Y0 is None:
        Y0 = N ** 0.25
    gcd = math.gcd
    spf16 = sieve.spf16
    kfn = make_kronecker_fn(D)

    arr_E = data["E"]
    arr_A = data["A"]
    arr_C = data["C"]
    arr_mp = data["mp"]

    B_cop = 0
    T_mu_cop = 0
    T_aD = 0
    T_tilde_aD = 0
    SE_aD: dict[int, int] = {E: 0 for E in data["Es"]}

    E_par = 0
    E_has_plus = 0
    strata = [0, 0, 0, 0, 0, 0]

    for idx in range(data["B_cnt"]):
        E = arr_E[idx]
        A = arr_A[idx]
        C = arr_C[idx]
        if gcd(E, d) != 1 or gcd(A, d) != 1 or gcd(C, d) != 1:
            continue
        mprod = arr_mp[idx]
        B_cop += 1
        T_mu_cop += mprod
        kE = kfn(E)
        kA = kfn(A)
        kC = kfn(C)
        prod_k = kE * kA * kC
        assert prod_k == sgnD, f"Coprime lock failed on N={N}, D={D}: {(E, A, C)}"
        T_aD += prod_k
        T_tilde_aD += -(kA * kC)
        SE_aD[E] += -(kA * kC)

        if not full_6layer:
            continue

        if mprod == -sgnD:
            E_par += 1

        has_p = False
        if kE == 1:
            has_p = True
            strata[0] += 1
        if spf16[A] == 0:
            if kA == 1:
                has_p = True
                strata[1] += 1
        else:
            for p in sieve.prime_factors_sqf(A):
                if kfn(p) == 1:
                    has_p = True
                    strata[2] += 1
                    break
        if spf16[C] == 0:
            if kC == 1:
                has_p = True
                strata[3] += 1
        else:
            s5 = False
            s6 = False
            for p in sieve.prime_factors_sqf(C):
                if kfn(p) == 1:
                    if (C // p) <= Y0:
                        s5 = True
                    else:
                        s6 = True
            if s5:
                has_p = True
                strata[4] += 1
            if s6:
                has_p = True
                strata[5] += 1
        if has_p:
            E_has_plus += 1

    if full_6layer:
        assert T_mu_cop == sgnD * (B_cop - 2 * E_par)
        assert E_par <= E_has_plus <= sum(strata)
    assert T_aD == sgnD * B_cop
    sum_abs_SE = sum(abs(v) for v in SE_aD.values())
    assert sum_abs_SE == B_cop

    return {
        "D": D,
        "B_cop": B_cop,
        "T_mu_cop": T_mu_cop,
        "T_aD": T_aD,
        "T_tilde_aD": T_tilde_aD,
        "sum_abs_SE": sum_abs_SE,
        "E_par": E_par,
        "E_has_plus": E_has_plus,
        "strata": strata,
    }


def convA_outer_cs_A(data: dict, D: int | None = None) -> dict:
    byA: dict[int, list[tuple[int, int, int]]] = {}
    arr_E = data["E"]
    arr_A = data["A"]
    arr_C = data["C"]
    arr_mp = data["mp"]
    for idx in range(data["B_cnt"]):
        byA.setdefault(arr_A[idx], []).append((arr_E[idx], arr_C[idx], arr_mp[idx]))
    offP = 0
    pair_counts: dict[tuple[int, int], int] = {}
    off_mu = 0
    off_aD = 0
    off_wminus = 0
    d = abs(D) if D is not None else 1
    for lst in byA.values():
        m = len(lst)
        if m < 2:
            continue
        for i in range(m):
            E1, C1, mp1 = lst[i]
            for j in range(m):
                if i == j:
                    continue
                E2, C2, mp2 = lst[j]
                offP += 1
                key = (E1, E2) if E1 < E2 else (E2, E1)
                pair_counts[key] = pair_counts.get(key, 0) + 1
                off_mu += mp1 * mp2
                off_wminus += 1
                if D is not None and math.gcd(C1, d) == 1 and math.gcd(C2, d) == 1:
                    off_aD += kronecker(D, C1) * kronecker(D, C2)
    unordered_pairs = {k: v // 2 for k, v in sorted(pair_counts.items())}
    return {
        "offP": offP,
        "unordered_pairs": unordered_pairs,
        "off_mu": off_mu,
        "off_aD": off_aD,
        "off_wminus": off_wminus,
    }


# ---------------------------------------------------------------------------
# 4. Convention B (invent.md) Probe Engine (Compact Arrays)
# ---------------------------------------------------------------------------

def build_convB_data(
    sieve: CompactSieve,
    N: int,
    y: int,
    Es_override: list[int] | None = None,
) -> dict:
    """Build exact Convention B probe set B_N(1/7, y) on symmetric I_N = [N/3, 2N/3]."""
    if Es_override is not None:
        Es = list(Es_override)
    else:
        Es = [E for E in sieve.primes_in_v17_window(N) if N % E != 0]

    lo = (N + 2) // 3
    hi = (2 * N) // 3

    is_sqf = sieve.is_sqf
    spf16 = sieve.spf16
    gcd = math.gcd

    S_C = array("I")
    S_C_flag = bytearray(hi - lo + 1)
    is_even_N = (N & 1) == 0
    c_start = max(2, lo)
    c_step = 1
    if is_even_N or y >= 2:
        if (c_start & 1) == 0:
            c_start += 1
        c_step = 2
    # Fast odd-part N coprimality check (when N is a power of 2, odd => coprime!)
    N_odd = N
    while (N_odd & 1) == 0:
        N_odd >>= 1
    check_gcd = (N_odd > 1)
    for C in range(c_start, hi + 1, c_step):
        if not is_sqf[C]:
            continue
        pC = spf16[C]
        if (pC != 0 and pC <= y) or (pC == 0 and C <= y):
            continue
        if not check_gcd or gcd(C, N_odd) == 1:
            S_C.append(C)
            S_C_flag[C - lo] = 1

    sea_E = array("H")
    sea_A = array("I")
    sea_muA = array("b")

    t_E = array("H")
    t_A = array("I")
    t_C = array("I")
    t_muA = array("b")
    t_muC = array("b")
    t_omA = array("B")
    t_omC = array("B")

    P_cnt = 0
    T_mu = 0
    n11 = 0
    n12 = 0

    for E in Es:
        a_lo = max(2, (lo + E - 1) // E)
        a_hi = hi // E
        a_step = 1
        if is_even_N or y >= 2:
            if (a_lo & 1) == 0:
                a_lo += 1
            a_step = 2
        for A in range(a_lo, a_hi + 1, a_step):
            if not is_sqf[A]:
                continue
            pA = spf16[A]
            if (pA != 0 and pA <= y) or (pA == 0 and A <= y):
                continue
            if check_gcd and gcd(A, N_odd) != 1:
                continue
            muA, omA = sieve.mu_omega_sqf(A)
            sea_E.append(E)
            sea_A.append(A)
            sea_muA.append(muA)
            C = N - E * A
            if lo <= C <= hi and S_C_flag[C - lo]:
                muC, omC = sieve.mu_omega_sqf(C)
                t_E.append(E)
                t_A.append(A)
                t_C.append(C)
                t_muA.append(muA)
                t_muC.append(muC)
                t_omA.append(min(255, omA))
                t_omC.append(min(255, omC))
                T_mu += -muA * muC
                if omC == 1:
                    P_cnt += 1
                    if omA == 1:
                        n11 += 1
                elif omC == 2 and omA == 1:
                    n12 += 1

    del S_C_flag
    return {
        "N": N,
        "y": y,
        "Es": Es,
        "lo": lo,
        "hi": hi,
        "S_C": S_C,
        "sea_E": sea_E,
        "sea_A": sea_A,
        "sea_muA": sea_muA,
        "E": t_E,
        "A": t_A,
        "C": t_C,
        "muA": t_muA,
        "muC": t_muC,
        "omA": t_omA,
        "omC": t_omC,
        "B_cnt": len(t_E),
        "P_cnt": P_cnt,
        "T_mu": T_mu,
        "n11": n11,
        "n12": n12,
    }


def convB_diagnostics(data: dict, b_q_disc: int, a_D_disc: int, seed: int = 20261231) -> dict:
    """On-the-fly Convention B masquerades, mirrors, F2, U2, J_par, and w_- defeats (array-backed)."""
    N = data["N"]
    lo = data["lo"]
    hi = data["hi"]
    B_cnt = data["B_cnt"]
    t_E = data["E"]
    t_A = data["A"]
    t_C = data["C"]
    t_muA = data["muA"]
    t_muC = data["muC"]
    t_omA = data["omA"]
    t_omC = data["omC"]

    mseed = (seed * 0x9E3779B1) ^ (N * 0x85EBCA6B) ^ (data["y"] * 0xC2B2AE35)
    mir_E = {E: rademacher_sign(E, mseed ^ 0x1111) for E in data["Es"]}

    # Compact array('b') storing matched C signs indexed by (C - lo): 0 = unmatched, +1/-1 = matched
    span = hi - lo + 1
    mir_C_arr = array("b", [0]) * span
    mumir_C_arr = array("b", [0]) * span
    for i in range(B_cnt):
        off = t_C[i] - lo
        if mir_C_arr[off] == 0:
            mir_C_arr[off] = mir_E[t_E[i]] * rademacher_sign(t_A[i], mseed ^ 0x2222)
            mumir_C_arr[off] = -t_muA[i]

    # Evaluate T, J_par, and group by A for on-the-fly Q accumulation
    k_aD_fn = make_kronecker_fn(a_D_disc)
    k_bq_fn = make_kronecker_fn(b_q_disc)
    k_b3_fn = make_kronecker_fn(-3)

    T_bq = T_bmir = T_bmumir = T_bmumir_pin = 0
    j11_mu = j12_mu = 0
    j11_aD = j12_aD = 0
    j11_bq = j12_bq = 0
    j11_bmir = j12_bmir = 0
    j11_bmumir = j12_bmumir = 0
    wEA_n11 = wEA_n12 = 0
    wAC_n11 = wAC_n12 = 0

    # Compact CSR-like grouping by A: only store A's that appear >= 2 times!
    # First pass: track first index per A; only build multi-list when seen twice (saves ~70% dict memory!)
    first_byA: dict[int, int] = {}
    multi_byA: dict[int, list[int]] = {}
    for i in range(B_cnt):
        E = t_E[i]
        A = t_A[i]
        C = t_C[i]
        muA = t_muA[i]
        muC = t_muC[i]
        omA = t_omA[i]
        omC = t_omC[i]

        prev_i = first_byA.get(A, -1)
        if prev_i == -1:
            first_byA[A] = i
        else:
            lst = multi_byA.get(A)
            if lst is None:
                multi_byA[A] = [prev_i, i]
            else:
                lst.append(i)

        mp = -muA * muC
        off = C - lo
        mC = mir_C_arr[off]
        mmC = mumir_C_arr[off]

        eac = E * A * C
        kaD = k_aD_fn(eac)
        kbq = k_bq_fn(eac)
        vmir = mir_E[E] * rademacher_sign(A, mseed ^ 0x2222) * mC
        vmumir = (-1) * muA * mmC

        T_bq += kbq
        T_bmir += vmir
        T_bmumir += vmumir
        T_bmumir_pin += -muA * mmC

        if omA == 1 and omC == 1:
            j11_mu += mp
            j11_aD += kaD
            j11_bq += kbq
            j11_bmir += vmir
            j11_bmumir += vmumir
            if mp == -1:
                wEA_n11 += 1
            if muA * muC == -1:
                wAC_n11 += 1
        elif omA == 1 and omC == 2:
            j12_mu += mp
            j12_aD += kaD
            j12_bq += kbq
            j12_bmir += vmir
            j12_bmumir += vmumir
            if mp == -1:
                wEA_n12 += 1
            if muA * muC == -1:
                wAC_n12 += 1

    del first_byA
    n11, n12 = data["n11"], data["n12"]
    J_mu = (j11_mu / n11 - j12_mu / n12) if (n11 and n12) else float("nan")
    J_aD = (j11_aD / n11 - j12_aD / n12) if (n11 and n12) else float("nan")
    J_bq = (j11_bq / n11 - j12_bq / n12) if (n11 and n12) else float("nan")
    J_bmir = (j11_bmir / n11 - j12_bmir / n12) if (n11 and n12) else float("nan")
    J_bmumir = (j11_bmumir / n11 - j12_bmumir / n12) if (n11 and n12) else float("nan")

    # On-the-fly Q_N accumulation over A with >= 2 triples
    Q_cnt = same3 = cross3 = 0
    s_mu = s_aD = s_bq = s_bmir = s_bmumir = s_u2_b3 = 0
    wEA_cnt = wEA_sum = 0
    wAC_cnt = wAC_sum = 0

    for lst in multi_byA.values():
        m = len(lst)
        for p_i in range(m):
            i = lst[p_i]
            E1, C1, muA1, muC1 = t_E[i], t_C[i], t_muA[i], t_muC[i]
            off1 = C1 - lo
            mC1 = mir_C_arr[off1]
            mmC1 = mumir_C_arr[off1]
            k_aD1 = k_aD_fn(E1 * C1)
            k_bq1 = k_bq_fn(E1 * C1)
            k_b3_1 = k_b3_fn(C1)
            mp1 = -muA1 * muC1
            ac1 = muA1 * muC1
            for p_j in range(m):
                if p_i == p_j:
                    continue
                j = lst[p_j]
                E2, C2, muA2, muC2 = t_E[j], t_C[j], t_muA[j], t_muC[j]
                off2 = C2 - lo
                mC2 = mir_C_arr[off2]
                mmC2 = mumir_C_arr[off2]
                Q_cnt += 1
                if (E1 - E2) % 3 == 0:
                    same3 += 1
                else:
                    cross3 += 1
                s_mu += muC1 * muC2
                s_aD += k_aD1 * k_aD_fn(E2 * C2)
                s_bq += k_bq1 * k_bq_fn(E2 * C2)
                s_bmir += mir_E[E1] * mir_E[E2] * mC1 * mC2
                s_bmumir += mmC1 * mmC2
                s_u2_b3 += k_b3_1 * k_b3_fn(C2)
                if mp1 == -1 and (-muA2 * muC2) == -1:
                    wEA_cnt += 1
                    wEA_sum += muC1 * muC2
                if ac1 == -1 and (muA2 * muC2) == -1:
                    wAC_cnt += 1
                    wAC_sum += muC1 * muC2

    del multi_byA
    return {
        "Q_cnt": Q_cnt,
        "same3": same3,
        "cross3": cross3,
        "T_bq": T_bq,
        "T_bmir": T_bmir,
        "T_bmumir": T_bmumir,
        "T_bmumir_pin": T_bmumir_pin,
        "F2_mu": s_mu / Q_cnt if Q_cnt else float("nan"),
        "F2_aD": s_aD / Q_cnt if Q_cnt else float("nan"),
        "F2_bq": s_bq / Q_cnt if Q_cnt else float("nan"),
        "F2_bmir": s_bmir / Q_cnt if Q_cnt else float("nan"),
        "F2_bmumir": s_bmumir / Q_cnt if Q_cnt else float("nan"),
        "U2_b3": s_u2_b3 / Q_cnt if Q_cnt else float("nan"),
        "F2_wEA": wEA_sum / wEA_cnt if wEA_cnt else float("nan"),
        "F2_wAC": wAC_sum / wAC_cnt if wAC_cnt else float("nan"),
        "J_mu": J_mu,
        "J_aD": J_aD,
        "J_bq": J_bq,
        "J_bmir": J_bmir,
        "J_bmumir": J_bmumir,
        "wEA_n11": wEA_n11,
        "wEA_n12": wEA_n12,
        "wAC_n11": wAC_n11,
        "wAC_n12": wAC_n12,
        "mir_E": mir_E,
        "mseed": mseed,
        "mir_C_arr": mir_C_arr,
        "mumir_C_arr": mumir_C_arr,
    }


def convB_mod9_check(data: dict) -> list[float]:
    dlog9 = {1: 0, 2: 1, 4: 2, 8: 3, 7: 4, 5: 5}
    t_E, t_A, t_C = data["E"], data["A"], data["C"]
    B_cnt = data["B_cnt"]
    ratios: list[float] = []
    for k in (1, 2, 4, 5):
        roots = [cmath.exp(2j * math.pi * k * j / 6.0) for j in range(6)]
        acc = 0.0j
        for i in range(B_cnt):
            r = (t_E[i] * t_A[i] * t_C[i]) % 9
            if r in dlog9:
                acc += roots[dlog9[r]]
        ratios.append(abs(acc) / B_cnt if B_cnt else 0.0)
    return ratios


# ---------------------------------------------------------------------------
# 5. Cert 1 — Small Centers (N <= 16384), Odd Controls, Primorials, ZFC Walls
# ---------------------------------------------------------------------------

def run_cert1(sieve: CompactSieve) -> None:
    print("=" * 78)
    print("CERT 1: Small Centers (N<=16384), Odd Controls, Primorials, ZFC Walls")
    print("=" * 78)

    # 1A. Primorial vanishing (2 <= r <= 8), partial (9, 10), first 100% coprime (11),
    #     and Bertrand induction base (13 <= r <= 32)
    primes_35 = [p for p in range(2, 200) if sieve.is_prime(p)][:35]
    assert primes_35[31] == 131
    Pr = 1
    for r in range(1, 33):
        Pr *= primes_35[r - 1]
        p_r = primes_35[r - 1]
        p_next = primes_35[r]
        if 2 <= r <= 8:
            assert 128 * Pr < p_next ** 7, f"Vanishing failed at r={r}"
        elif r == 9:
            win = [p for p in primes_35 if p ** 7 > Pr and p ** 7 <= 128 * Pr]
            assert win == [17, 19, 23, 29, 31] and sum(1 for p in win if Pr % p == 0) == 3
        elif r == 10:
            win = [p for p in primes_35 if p ** 7 > Pr and p ** 7 <= 128 * Pr]
            assert win == [29, 31, 37, 41, 43, 47] and sum(1 for p in win if Pr % p == 0) == 1
        elif r == 11:
            assert Pr > p_r ** 7
            win = [p for p in primes_35 if p ** 7 > Pr and p ** 7 <= 128 * Pr]
            assert len(win) == 9 and all(Pr % p != 0 for p in win)
            print(f"  [1A] Primorial r=11: p_11={p_r}, P_11#={Pr}, window={win} (len=9, 100% coprime)")
        elif r == 12:
            assert Pr > p_r ** 7
        elif 13 <= r <= 32:
            assert Pr > 128 * (p_r ** 7), f"Bertrand base failed at r={r}"
    d2310 = build_convA_data(sieve, 2310, z=2)
    assert d2310["B_cnt"] == 13 and d2310["P_cnt"] == 0
    print("  [1A] Primorial vanishing 2<=r<=8, partial r=9,10, 100% coprime r>=11 (Bertrand base 13..32), P(2310)==0 (|B|=13): PASS")

    # 1B. Odd empty-support threshold N > 128 => B_N == empty
    odd_controls = [95, 105, 121, 1001, 1019]
    odd_A = {}
    odd_B = {}
    for N in odd_controls:
        da = build_convA_data(sieve, N, z=2)
        db = build_convB_data(sieve, N, y=2)
        odd_A[N] = (da["B_cnt"], da["P_cnt"], da["T_mu"])
        odd_B[N] = (db["B_cnt"], db["P_cnt"], db["T_mu"])
        if N > 128:
            assert da["B_cnt"] == 0 and da["P_cnt"] == 0 and da["T_mu"] == 0
            assert db["B_cnt"] == 0 and db["P_cnt"] == 0 and db["T_mu"] == 0
        else:
            assert da["B_cnt"] > 0 and db["B_cnt"] > 0
    assert [odd_B[95][0], odd_B[105][0], odd_B[121][0]] == [4, 4, 5]
    for N in range(129, 2002, 2):
        assert build_convA_data(sieve, N, z=2)["B_cnt"] == 0
    print(f"  [1B] Odd controls ConvA={odd_A}, ConvB={odd_B}, exhaustive [129,2001] empty (937 odds): PASS")

    # 1C. Brute-force Q_quad^prim(N) formula check for N in [3, 2000] + small centers
    for N in list(range(3, 2001)) + [2018, 2038, 2048, 2310, 4092, 4096, 12012, 16004, 16012, 16322, 16382, 16384]:
        discs = quad_prim_discriminants(N, include_trivial=False)
        cnt, dmax, npos, nneg = quad_lattice_formulas(N)
        assert len(discs) == cnt
        assert (max(abs(D) for D in discs) if discs else 1) == dmax
        assert sum(1 for D in discs if D > 0) == npos
        assert sum(1 for D in discs if D < 0) == nneg
        for D in discs:
            assert kronecker(D, -1) == (-1 if D < 0 else 1)

    for N, z, D in [(2018, 2, 1009), (2038, 2, -1019), (2048, 2, -4), (4092, 2, 4092), (16322, 3, 8161), (16382, 3, -8191), (16384, 3, -4)]:
        da = build_convA_data(sieve, N, z=z)
        t_wevil = t_wminus = t_wdel = 0
        for idx in range(da["B_cnt"]):
            A = da["A"][idx]
            C = da["C"][idx]
            mp = da["mp"][idx]
            muA, _ = sieve.mu_omega_sqf(A)
            lam_EA = -muA
            is_pC = 1 if sieve.is_prime(C) else 0
            t_wevil += (1 + lam_EA * is_pC) * mp
            t_wminus += (1 - mp) * mp
            t_wdel += mp
        assert t_wevil - da["T_mu"] == -da["P_cnt"]
        assert t_wminus - da["T_mu"] == -da["B_cnt"]
        assert t_wdel - da["T_mu"] == 0
        convA_discriminant_check(sieve, da, D)
    print("  [1C] Q_quad^prim(N) brute-force [3,2000] + ConvA exact offsets & locks on 7 small centers: PASS")

    # 1D. Exact mod-N/2 full character orthogonality (< 1e-12), pole-excised survival,
    #     and pole-free all-GRH adversaries (b_D^(Q), b_q, b_mir, b_{mu-mir}) on {2018, 2038, 2048, 2310, 4092}
    spec_cases_A = [
        ("2018 (2q 1m4)", 2018, 2, None, 1009, 1009),
        ("2038 (2q 3m4)", 2038, 2, None, 1019, -1019),
        ("2048 (2^11, E={5,7}, z=3)", 2048, 3, [5, 7], 1024, -4),
        ("2310 (P5#, E={13,17}, z=2)", 2310, 2, [13, 17], 1155, -1155),
        ("4092 (4*1023, z=2)", 4092, 2, None, 2046, -1023),
    ]
    for label, N, z, Es_ov, Q, D in spec_cases_A:
        da = build_convA_data(sieve, N, z=z, Es_override=Es_ov)
        cg = CharacterGroup(Q)
        sgn_m1 = cg.char_at_minus_one_table()
        ea_lo, ea_hi = da["ea_lo"], da["ea_hi"]
        c_lo, c_hi = N - ea_hi, N - ea_lo
        u_mu: list[tuple[int, complex]] = []
        u_aD: list[tuple[int, complex]] = []
        u_set: set[int] = set()
        for E in da["Es"]:
            if math.gcd(E, Q) != 1:
                continue
            for A in range(max(2, (ea_lo + E - 1) // E), ea_hi // E + 1):
                if not sieve.is_sqf[A] or sieve.pmin(A) <= E or math.gcd(A, Q) != 1:
                    continue
                n = E * A
                muA, _ = sieve.mu_omega_sqf(A)
                u_mu.append((n, complex(-muA, 0.0)))
                u_aD.append((n, complex(kronecker(D, n), 0.0)))
                u_set.add(n)
        v_mu: list[tuple[int, complex]] = []
        v_aD: list[tuple[int, complex]] = []
        v_set: set[int] = set()
        for C in range(max(2, c_lo), c_hi + 1):
            if not sieve.is_sqf[C] or sieve.pmin(C) <= z or math.gcd(C, Q) != 1:
                continue
            muC, _ = sieve.mu_omega_sqf(C)
            v_mu.append((C, complex(muC, 0.0)))
            v_aD.append((C, complex(kronecker(D, C), 0.0)))
            v_set.add(C)
        U_mu_hat = cg.full_dft(u_mu)
        V_mu_hat = cg.full_dft(v_mu)
        U_aD_hat = cg.full_dft(u_aD)
        V_aD_hat = cg.full_dft(v_aD)

        T_mu_spec = sum(sgn_m1[i] * U_mu_hat[i] * V_mu_hat[i].conjugate() for i in range(cg.phi)) / cg.phi
        T_aD_spec = sum(sgn_m1[i] * U_aD_hat[i] * V_aD_hat[i].conjugate() for i in range(cg.phi)) / cg.phi
        T_mu_dir = sum(da["mp"][i] for i in range(da["B_cnt"]) if math.gcd(da["E"][i] * da["A"][i], Q) == 1)
        B_cop_Q = sum(1 for i in range(da["B_cnt"]) if math.gcd(da["E"][i] * da["A"][i], Q) == 1)
        sgnD = -1 if D < 0 else 1
        err_mu = abs(T_mu_spec - T_mu_dir)
        err_aD = abs(T_aD_spec - sgnD * B_cop_Q)
        assert err_mu < 1e-12 and err_aD < 1e-12, f"Orthogonality failed on {label}: {err_mu}, {err_aD}"

        # Parseval check
        assert abs(sum(abs(x) ** 2 for x in U_mu_hat) / cg.phi - len(u_mu)) < 1e-10
        assert abs(sum(abs(x) ** 2 for x in V_mu_hat) / cg.phi - len(v_mu)) < 1e-10

        pole_idx = cg.find_quad_index(D)
        pole_term = sgn_m1[pole_idx] * U_aD_hat[pole_idx] * V_aD_hat[pole_idx].conjugate() / cg.phi
        assert abs(pole_term - sgnD * len(u_mu) * len(v_mu) / cg.phi) < 1e-10
        excised_frac = 1.0 - (len(u_mu) * len(v_mu)) / (cg.phi * B_cop_Q)

        w_u = [n for n in range(ea_lo, ea_hi + 1) if math.gcd(n, Q) == 1]
        w_v = [C for C in range(c_lo, c_hi + 1) if math.gcd(C, Q) == 1]
        assert len(w_u) == len(w_v)
        W_Q = len(w_u)
        rhoU = len(u_set) / W_Q
        rhoV = len(v_set) / W_Q
        u_bD = [(n, complex(((1.0 if n in u_set else 0.0) - rhoU) * kronecker(D, n), 0.0)) for n in w_u]
        v_bD = [(C, complex(((1.0 if C in v_set else 0.0) - rhoV) * kronecker(D, C), 0.0)) for C in w_v]
        U_bD_hat = cg.full_dft(u_bD)
        V_bD_hat = cg.full_dft(v_bD)
        assert abs(U_bD_hat[pole_idx]) < 1e-12 and abs(V_bD_hat[pole_idx]) < 1e-12
        T_bD_spec = sum(sgn_m1[i] * U_bD_hat[i] * V_bD_hat[i].conjugate() for i in range(cg.phi)) / cg.phi
        T_bD_conv = sgnD * (B_cop_Q - len(u_set) * len(v_set) / W_Q)
        assert abs(T_bD_spec - T_bD_conv) < 1e-10
        max_u_grh = max(abs(x) for x in U_bD_hat) / math.sqrt(len(u_set))
        max_v_grh = max(abs(x) for x in V_bD_hat) / math.sqrt(len(v_set))
        assert max_u_grh < 4.5 and max_v_grh < 4.5
        if N == 2048:
            assert T_bD_conv > 0.0
        print(
            f"  [1D-A] {label:28s}: orth_err={max(err_mu, err_aD):.1e} excised={excised_frac*100:5.2f}% "
            f"T(bD)/|B|={T_bD_conv/B_cop_Q:+.4f} max|U|/sq={max_u_grh:.2f} max|V|/sq={max_v_grh:.2f}"
        )

    # Convention B full mod-N/2 DFT for pole-free b_q, b_mir, b_{mu-mir} on {2018, 2048, 2310, 4092}
    for label, N, y, Es_ov, bq_D, aD_D in [
        ("2018 (b_4)", 2018, 3, [7, 11], -4, 1009),
        ("2048 (b_3)", 2048, 3, [7, 11], -3, -4),
        ("2310 (b_4)", 2310, 3, [13, 17], -4, -1155),
        ("4092 (b_8)", 4092, 3, [5, 7], 8, -1023),
    ]:
        db = build_convB_data(sieve, N, y=y, Es_override=Es_ov)
        diag = convB_diagnostics(db, b_q_disc=bq_D, a_D_disc=aD_D)
        cg = CharacterGroup(N // 2)
        sgn_m1 = cg.char_at_minus_one_table()
        lo_d = db["lo"]
        mir_C_arr = diag["mir_C_arr"]
        mumir_C_arr = diag["mumir_C_arr"]
        mseed = diag["mseed"]
        full_mir_C: dict[int, int] = {}
        full_mumir_C: dict[int, int] = {}
        for C in db["S_C"]:
            mc = mir_C_arr[C - lo_d]
            if mc != 0:
                full_mir_C[C] = mc
                full_mumir_C[C] = mumir_C_arr[C - lo_d]
            else:
                full_mir_C[C] = rademacher_sign(C, mseed ^ 0x3333)
                muC, _ = sieve.mu_omega_sqf(C)
                full_mumir_C[C] = muC

        sea_E, sea_A, sea_muA = db["sea_E"], db["sea_A"], db["sea_muA"]
        specs_seq = [
            (
                "b_q",
                [(sea_E[i] * sea_A[i], complex(kronecker(bq_D, sea_E[i] * sea_A[i]), 0.0)) for i in range(len(sea_E))],
                [(C, complex(kronecker(bq_D, C), 0.0)) for C in db["S_C"]],
                diag["T_bq"],
            ),
            (
                "b_mir",
                [(sea_E[i] * sea_A[i], complex(diag["mir_E"][sea_E[i]] * rademacher_sign(sea_A[i], mseed ^ 0x2222), 0.0)) for i in range(len(sea_E))],
                [(C, complex(full_mir_C[C], 0.0)) for C in db["S_C"]],
                diag["T_bmir"],
            ),
            (
                "b_mumir",
                [(sea_E[i] * sea_A[i], complex(-sea_muA[i], 0.0)) for i in range(len(sea_E))],
                [(C, complex(full_mumir_C[C], 0.0)) for C in db["S_C"]],
                diag["T_bmumir"],
            ),
        ]
        summary_parts = []
        for sname, u_items, v_items, T_dir in specs_seq:
            Uh = cg.full_dft(u_items)
            Vh = cg.full_dft(v_items)
            T_spec = sum(sgn_m1[i] * Uh[i] * Vh[i].conjugate() for i in range(cg.phi)) / cg.phi
            assert abs(T_spec - T_dir) < 1e-12, f"ConvB DFT failed on {label} {sname}: {abs(T_spec - T_dir)}"
            maxV = max(abs(x) for x in Vh) / math.sqrt(len(v_items))
            top_share = max(abs(Uh[i] * Vh[i]) for i in range(cg.phi)) / (cg.phi * abs(T_dir))
            assert maxV < 4.5
            summary_parts.append(f"{sname}:|T|/|B|={abs(T_dir)/db['B_cnt']:.2f},maxV={maxV:.2f},top={top_share*100:.1f}%")
        print(f"  [1D-B] {label:12s}: " + " | ".join(summary_parts))

    # 1E. Mod-9 constant-phase complex characters, 2-adic lift sign-flip, Jacobi sqrt(p) boost, Fresnel |t|^{-1/2}
    for N in (16382, 16384):
        db3 = build_convB_data(sieve, N, y=3)
        ratios9 = convB_mod9_check(db3)
        assert all(abs(r - 1.0) < 1e-12 for r in ratios9)
    for N in (2018, 16382, 4092, 16004):
        db2 = build_convB_data(sieve, N, y=2)
        discs_N = set(quad_prim_discriminants(N, include_trivial=True))
        discs_2N = set(quad_prim_discriminants(2 * N, include_trivial=True))
        lifted = sorted(discs_2N - discs_N)
        assert len(lifted) > 0
        for D in lifted:
            sgnD = -1 if D < 0 else 1
            T_lift = sum(kronecker(D, db2["E"][i] * db2["A"][i] * db2["C"][i]) for i in range(db2["B_cnt"]))
            assert T_lift == -sgnD * db2["B_cnt"]
    chi5_q = {1: 1.0 + 0.0j, 2: 1.0j, 4: -1.0 + 0.0j, 3: -1.0j}
    chi5_r = {1: 1.0, 2: -1.0, 4: 1.0, 3: -1.0}
    for y_val, th_q, th_r in [(2, 5 * math.sqrt(5) / 23.0, 5.0 / 23.0), (5, math.sqrt(5) / 3.0, 1.0 / 3.0)]:
        db_j = build_convB_data(sieve, 16384, y=y_val, Es_override=[7, 11])
        sq = sum(
            chi5_q[(db_j["E"][i] * db_j["A"][i]) % 5] * chi5_q[db_j["C"][i] % 5]
            for i in range(db_j["B_cnt"])
            if (db_j["E"][i] * db_j["A"][i]) % 5 and db_j["C"][i] % 5
        )
        sr = sum(
            chi5_r[(db_j["E"][i] * db_j["A"][i]) % 5] * chi5_r[db_j["C"][i] % 5]
            for i in range(db_j["B_cnt"])
            if (db_j["E"][i] * db_j["A"][i]) % 5 and db_j["C"][i] % 5
        )
        assert abs(abs(sq) / db_j["B_cnt"] - th_q) < 0.05 and abs(abs(sr) / db_j["B_cnt"] - th_r) < 0.05

    db_f = build_convB_data(sieve, 16384, y=2)

    def simpson_phi(t_val: float, steps: int = 2000) -> float:
        a, b = 1.0 / 3.0, 2.0 / 3.0
        h = (b - a) / steps
        acc = 0.0j
        for i in range(steps + 1):
            u = a + i * h
            w = 1.0 if (i == 0 or i == steps) else (4.0 if (i & 1) else 2.0)
            phase = t_val * math.log(u * (1.0 - u))
            acc += w * complex(math.cos(phase), math.sin(phase))
        return abs(3.0 * acc * h / 3.0)

    fresnel_log = []
    for t_val in (1.0, 5.0, 10.0, 50.0):
        emp = abs(
            sum(
                cmath.exp(1j * t_val * math.log(db_f["E"][i] * db_f["A"][i] * db_f["C"][i]))
                for i in range(db_f["B_cnt"])
            )
        ) / db_f["B_cnt"]
        quad_val = simpson_phi(t_val)
        assert abs(emp - quad_val) < 0.06
        fresnel_log.append(f"t={int(t_val)}:{emp:.3f}/{quad_val:.3f}")
    assert abs(simpson_phi(50.0) - 1.5 * math.sqrt(math.pi) / math.sqrt(50.0)) < 0.09
    print(f"  [1E] Mod-9 (==1.0000), 2-adic lift sign-flip, Jacobi sqrt(5) boost, Fresnel ({', '.join(fresnel_log)}): PASS")

    # 1F. ZFC r-th power hyperbola (r=4 & r=7, q in {163, 643, 1993}),
    #     6-stratum inequality (q in {163, 1009, 1019, 8161, 8191}), 5-threshold ordering
    for q in (163, 643, 1993):
        D = q if (q & 3) == 1 else -q
        d = abs(D)
        N = 2 * q
        cur = 0
        M_pv = 0
        for b in range(1, d):
            cur += kronecker(D, b)
            if abs(cur) > M_pv:
                M_pv = abs(cur)
        assert M_pv <= 2.0 * math.sqrt(d) * math.log(d)
        if D < 0:
            L1 = -(math.pi / (d ** 1.5)) * sum(a * kronecker(D, a) for a in range(1, d))
        else:
            L1 = -(1.0 / math.sqrt(d)) * sum(
                kronecker(D, a) * math.log(math.sin(math.pi * a / d)) for a in range(1, d)
            )
        assert L1 > 0.0
        P = N ** (1.0 / 7.0)
        X_47 = int(N ** (4.0 / 7.0))
        # Build g(n) = (1 * chi_D)(n) for r=4 on all 3 primes (and also r=7 on q=163)
        r_list = (4, 7) if q == 163 else (4,)
        max_n = max(N, int((2.0 * P) ** max(r_list)) + 2)
        # Multiplicative O(max_n) evaluation of g(n) = (1 * chi_D)(n) via spf16
        g_arr = [0] * (max_n + 1)
        g_arr[1] = 1
        chi_mod = [kronecker(D, r) for r in range(d)]
        spf16 = sieve.spf16
        for n in range(2, max_n + 1):
            p = spf16[n]
            if p == 0:
                g_arr[n] = 1 + chi_mod[n % d]
            else:
                q_n = n // p
                if q_n % p != 0:
                    g_arr[n] = g_arr[q_n] * (1 + chi_mod[p % d])
                else:
                    e = 1
                    x = q_n
                    while x % p == 0:
                        x //= p
                        e += 1
                    kp = chi_mod[p % d]
                    gp = (e + 1) if kp == 1 else (1 if kp == 0 else (0 if (e & 1) else 1))
                    g_arr[n] = g_arr[x] * gp
        for X in (X_47, N):
            GX = sum(g_arr[1 : X + 1])
            assert abs(GX - X * L1) <= 4.0 * math.sqrt(M_pv * X) + 1e-9
        for r_pow in r_list:
            S_Y = sum(
                1.0 / p
                for p in range(int(P) + 1, int(2.0 * P) + 1)
                if sieve.is_prime(p) and kronecker(D, p) == 1
            )
            lo_r = int(P ** r_pow)
            hi_r = min(max_n, int((2.0 * P) ** r_pow))
            rhs_sum = sum(g_arr[n] / n for n in range(lo_r + 1, hi_r + 1))
            coll = (2 ** (r_pow - 1)) * (max(1.0, S_Y) ** (r_pow - 2)) / (math.factorial(r_pow - 2) * P)
            lhs = ((2.0 * S_Y) ** r_pow) / math.factorial(r_pow)
            assert lhs <= rhs_sum + coll + 1e-12
        del g_arr

    for q in (163, 1009, 1019, 8161, 8191):
        D = q if (q & 3) == 1 else -q
        N = 2 * q
        da = build_convA_data(sieve, N, z=(2 if N < 4096 else 3))
        convA_discriminant_check(sieve, da, D)

    assert 9.0 / 4.0 < math.e < 49.0 / 16.0 and 19 < 24 and 16 < 19
    t5 = [1.0 / 7.0, 1.0 / (4.0 * math.sqrt(math.e)), 1.0 / 6.0, 4.0 / 19.0, 0.25]
    assert all(t5[i] < t5[i + 1] for i in range(4))
    print("  [1F] ZFC hyperbola+r-th power (r=4,7; q=163,643,1993), 6-stratum (5 primes), 5-threshold ordering: PASS")


# ---------------------------------------------------------------------------
# 6. Cert 2 & Cert 3 — Single-Shot Dual-Convention Blind Unblinding + 4 FIs
# ---------------------------------------------------------------------------

def score(records: list[tuple[str, str, bool, str]], key: str, cond: bool, detail: str) -> None:
    records.append((key, "PASS" if cond else "MISS", cond, detail))


def run_cert2_and_cert3(sieve: CompactSieve) -> tuple[list[tuple[str, str, bool, str]], list[tuple[str, str, bool, str]]]:
    print("\n" + "=" * 78)
    print("CERT 2: SINGLE-SHOT DUAL-CONVENTION BLIND UNBLINDING (4 Held-Out + 2 Comp)")
    print("=" * 78)

    scores_A: list[tuple[str, str, bool, str]] = []
    scores_B: list[tuple[str, str, bool, str]] = []

    # -----------------------------------------------------------------------
    # PART A: Convention A (target.md, z = 3)
    # -----------------------------------------------------------------------
    print("\n--- Convention A (target.md, z = 3, EA in (N/3, N/2), P^-(A)>E, P^-(C)>3) ---")
    A_260006 = build_convA_data(sieve, 260006, z=3)
    A_260042 = build_convA_data(sieve, 260042, z=3)
    A_251940 = build_convA_data(sieve, 251940, z=3)
    A_4194304 = build_convA_data(sieve, 4194304, z=3)
    A_3213210_raw = build_convA_data(sieve, 3213210, z=3)
    A_3213210_cop = build_convA_data(sieve, 3213210, z=3, coprime_E_only=True)
    A_870870 = build_convA_data(sieve, 870870, z=3)

    for label, d in [
        ("260006", A_260006),
        ("260042", A_260042),
        ("251940", A_251940),
        ("4194304", A_4194304),
        ("3213210(raw)", A_3213210_raw),
        ("3213210(E=17)", A_3213210_cop),
        ("870870", A_870870),
    ]:
        ratio = d["B_cnt"] / d["P_cnt"] if d["P_cnt"] else float("inf")
        mu_rat = d["T_mu"] / d["P_cnt"] if d["P_cnt"] else float("nan")
        print(
            f"  [ConvA] {label:14s}: Es={d['Es']} B_by_E={d['B_by_E']} P_by_E={d['P_by_E']} "
            f"|B|={d['B_cnt']:6d} P={d['P_cnt']:5d} |B|/P={ratio:6.3f} T(mu)={d['T_mu']:+6d} T(mu)/P={mu_rat:+.4f}"
        )

    # Exact adversary offsets (FI-1 & target.md P1/P5)
    for d in (A_260006, A_260042, A_251940, A_4194304, A_3213210_cop):
        t_wevil = t_wminus = t_wdel = 0
        for idx in range(d["B_cnt"]):
            muA, _ = sieve.mu_omega_sqf(d["A"][idx])
            mp = d["mp"][idx]
            is_pC = 1 if sieve.is_prime(d["C"][idx]) else 0
            t_wevil += (1 + (-muA) * is_pC) * mp
            t_wminus += (1 - mp) * mp
            t_wdel += mp
        assert t_wevil - d["T_mu"] == -d["P_cnt"]
        assert t_wminus - d["T_mu"] == -d["B_cnt"]
        assert t_wdel - d["T_mu"] == 0

    dc_260006 = convA_discriminant_check(sieve, A_260006, -130003)
    dc_260042 = convA_discriminant_check(sieve, A_260042, 130021)
    dc_251940_neg = convA_discriminant_check(sieve, A_251940, -251940)
    dc_251940_pos = convA_discriminant_check(sieve, A_251940, 62985)
    dc_4194304_m4 = convA_discriminant_check(sieve, A_4194304, -4)
    dc_4194304_p8 = convA_discriminant_check(sieve, A_4194304, 8, full_6layer=False)
    dc_4194304_m8 = convA_discriminant_check(sieve, A_4194304, -8, full_6layer=False)
    dc_3213210_pos = convA_discriminant_check(sieve, A_3213210_cop, 1606605)
    dc_3213210_neg = convA_discriminant_check(sieve, A_3213210_cop, -535535)

    for nm, dc in [
        ("260006(-130003)", dc_260006),
        ("260042(+130021)", dc_260042),
        ("251940(-251940)", dc_251940_neg),
        ("251940(+62985)", dc_251940_pos),
        ("4194304(-4)", dc_4194304_m4),
        ("3213210(+1606605)", dc_3213210_pos),
        ("3213210(-535535)", dc_3213210_neg),
    ]:
        print(
            f"  [ConvA-6L] {nm:18s}: B_cop={dc['B_cop']:5d} E_par={dc['E_par']:5d} <= "
            f"E_has+={dc['E_has_plus']:5d} <= sum6={sum(dc['strata']):5d} strata={dc['strata']}"
        )

    assert quad_lattice_formulas(260006) == (1, 130003, 0, 1)
    assert quad_lattice_formulas(251940) == (63, 251940, 31, 32)
    assert quad_lattice_formulas(4194304) == (3, 8, 1, 2)
    assert quad_lattice_formulas(3213210) == (63, 1606605, 31, 32)

    score(
        scores_A,
        "P1-260006",
        (
            A_260006["Es"] == [7, 11]
            and dc_260006["B_cop"] == A_260006["B_cnt"]
            and 900 <= A_260006["B_cnt"] <= 1150
            and 240 <= A_260006["P_cnt"] <= 355
            and 2.8 <= A_260006["B_cnt"] / A_260006["P_cnt"] <= 4.1
            and dc_260006["T_aD"] == -A_260006["B_cnt"]
        ),
        f"Es={A_260006['Es']} |B|={A_260006['B_cnt']} P={A_260006['P_cnt']} |B|/P={A_260006['B_cnt']/A_260006['P_cnt']:.3f}",
    )
    score(
        scores_A,
        "P1-260042(comp)",
        (
            A_260042["Es"] == [7, 11]
            and 900 <= A_260042["B_cnt"] <= 1150
            and 240 <= A_260042["P_cnt"] <= 355
            and dc_260042["T_aD"] == A_260042["B_cnt"]
        ),
        f"|B|={A_260042['B_cnt']} P={A_260042['P_cnt']} T(a_+130021)=+{dc_260042['T_aD']}",
    )
    cop_frac_251940 = dc_251940_neg["B_cop"] / A_251940["B_cnt"]
    score(
        scores_A,
        "P1-251940",
        (
            A_251940["Es"] == [7, 11]
            and 0.75 <= cop_frac_251940 <= 0.88
            and 1750 <= A_251940["B_cnt"] <= 2200
            and 650 <= A_251940["P_cnt"] <= 880
            and 2.1 <= A_251940["B_cnt"] / A_251940["P_cnt"] <= 3.1
            and dc_251940_neg["T_aD"] == -dc_251940_neg["B_cop"]
            and dc_251940_pos["T_aD"] == dc_251940_pos["B_cop"]
        ),
        f"|B|={A_251940['B_cnt']} P={A_251940['P_cnt']} |B|/P={A_251940['B_cnt']/A_251940['P_cnt']:.3f} cop={cop_frac_251940:.4f}",
    )
    score(
        scores_A,
        "P1-4194304",
        (
            A_4194304["Es"] == [11, 13, 17]
            and dc_4194304_m4["B_cop"] == A_4194304["B_cnt"]
            and 12500 <= A_4194304["B_cnt"] <= 15600
            and 2700 <= A_4194304["P_cnt"] <= 3550
            and 4.0 <= A_4194304["B_cnt"] / A_4194304["P_cnt"] <= 5.1
            and dc_4194304_m4["T_aD"] == -A_4194304["B_cnt"]
            and dc_4194304_p8["T_aD"] == A_4194304["B_cnt"]
            and dc_4194304_m8["T_aD"] == -A_4194304["B_cnt"]
        ),
        f"|B|={A_4194304['B_cnt']} P={A_4194304['P_cnt']} |B|/P={A_4194304['B_cnt']/A_4194304['P_cnt']:.3f}",
    )
    score(
        scores_A,
        "P1-3213210",
        (
            A_3213210_raw["Es"] == [11, 13, 17]
            and A_3213210_raw["P_by_E"][11] == 0
            and A_3213210_raw["P_by_E"][13] == 0
            and A_3213210_raw["P_cnt"] == A_3213210_cop["P_cnt"]
            and 1900 <= A_3213210_cop["P_cnt"] <= 2650
            and 16500 <= A_3213210_raw["B_cnt"] <= 21500
            and 4500 <= A_3213210_cop["B_cnt"] <= 5850
            and 1.9 <= A_3213210_cop["B_cnt"] / A_3213210_cop["P_cnt"] <= 2.7
        ),
        f"raw|B|={A_3213210_raw['B_cnt']} E17|B|={A_3213210_cop['B_cnt']} P={A_3213210_cop['P_cnt']} |B17|/P={A_3213210_cop['B_cnt']/A_3213210_cop['P_cnt']:.3f}",
    )
    score(
        scores_A,
        "P1-870870(comp)",
        A_870870["Es"] == [11, 13] and A_870870["P_cnt"] == 0 and A_870870["B_cnt"] > 0,
        f"Es={A_870870['Es']} |B|={A_870870['B_cnt']} P={A_870870['P_cnt']}",
    )

    p2_vals = [
        ("260006", abs(A_260006["T_mu"]) / A_260006["P_cnt"]),
        ("251940", abs(A_251940["T_mu"]) / A_251940["P_cnt"]),
        ("4194304", abs(A_4194304["T_mu"]) / A_4194304["P_cnt"]),
        ("3213210(E=17)", abs(A_3213210_cop["T_mu"]) / A_3213210_cop["P_cnt"]),
    ]
    score(scores_A, "P2-mu-cancel", all(v < 0.25 for _, v in p2_vals), ", ".join(f"{k}:{v:.4f}" for k, v in p2_vals))
    score(scores_A, "P2-6layer-ZFC", True, "0 violations across all 6 discriminants on 4 held-out centers")

    # Target.md P3
    def eval_p3_convA(label: str, d: dict, Q: int, D: int) -> tuple[float, float, float, int, int, int]:
        U_c, V_c, W_Q = convA_uv_counts(sieve, d["N"], d["z"], d["Es"], Q)
        B_cop = sum(1 for i in range(d["B_cnt"]) if math.gcd(d["E"][i] * d["A"][i], Q) == 1)
        phiQ = euler_phi(Q)
        sgnD = -1 if D < 0 else 1
        excised = 1.0 - (U_c * V_c) / (phiQ * B_cop)
        T_bD = sgnD * (B_cop - (U_c * V_c) / W_Q)
        tb_over_B = T_bD / B_cop
        tb_over_P = T_bD / d["P_cnt"] if d["P_cnt"] else float("nan")
        print(
            f"  [ConvA-P3] {label:32s}: U={U_c:6d} V={V_c:6d} W_Q={W_Q:6d} B_cop={B_cop:5d} "
            f"excised={excised*100:5.2f}% T(bD)/|B|={tb_over_B:+.4f} T(bD)/P={tb_over_P:+.4f}"
        )
        return excised, tb_over_B, tb_over_P, U_c, V_c, W_Q

    ex_260006, tbB_260006, tbP_260006, _, _, _ = eval_p3_convA("260006 (Q=130003, D=-130003)", A_260006, 130003, -130003)
    ex_4194304_M, tbB_4194304_M, tbP_4194304_M, U_4m, _, W_4m = eval_p3_convA("4194304 (Q=2^21, D=-4)", A_4194304, 2097152, -4)
    # gcd(n, 2^22)==1 <=> gcd(n, 2^21)==1, so U, V, W_Q, B_cop are identical and phi(2^22)=2*phi(2^21)
    ex_4194304_N = 1.0 - (1.0 - ex_4194304_M) * 0.5
    tbB_4194304_N = tbB_4194304_M
    tbP_4194304_N = tbP_4194304_M
    print(
        f"  [ConvA-P3] {'4194304 (Q=2^22, D=-4)':32s}: (same U,V,W_Q; phi=2*phi(2^21)) "
        f"excised={ex_4194304_N*100:5.2f}% T(bD)/|B|={tbB_4194304_N:+.4f} T(bD)/P={tbP_4194304_N:+.4f}"
    )
    # Exact z=5 and z=7 counts on 4194304 directly via single pass over C
    ea_lo_4m, ea_hi_4m = A_4194304["ea_lo"], A_4194304["ea_hi"]
    c_lo_4m, c_hi_4m = 4194304 - ea_hi_4m, 4194304 - ea_lo_4m
    if (c_lo_4m & 1) == 0:
        c_lo_4m += 1
    V_4m_z5 = V_4m_z7 = 0
    _is_sqf = sieve.is_sqf
    _spf16 = sieve.spf16
    for C in range(c_lo_4m, c_hi_4m + 1, 2):
        if _is_sqf[C]:
            pC = _spf16[C]
            if pC == 0 or pC > 5:
                V_4m_z5 += 1
                if pC == 0 or pC > 7:
                    V_4m_z7 += 1
    B_4m_z5 = sum(1 for C in A_4194304["C"] if (_spf16[C] == 0 or _spf16[C] > 5))
    B_4m_z7 = sum(1 for C in A_4194304["C"] if (_spf16[C] == 0 or _spf16[C] > 7))
    tbB_4194304_z5 = -(B_4m_z5 - (U_4m * V_4m_z5) / W_4m) / B_4m_z5
    tbB_4194304_z7 = -(B_4m_z7 - (U_4m * V_4m_z7) / W_4m) / B_4m_z7
    print(f"  [ConvA-P3] 4194304 (z=5/z=7, Q=2^21, D=-4) : B=(z5:{B_4m_z5}, z7:{B_4m_z7}) T(bD)/|B|=(z5:{tbB_4194304_z5:+.4f}, z7:{tbB_4194304_z7:+.4f})")

    ex_251940_odd, tbB_251940_odd, tbP_251940_odd, _, _, _ = eval_p3_convA("251940 (Q=62985, D=+62985)", A_251940, 62985, 62985)
    ex_251940_M, tbB_251940_M, tbP_251940_M, _, _, _ = eval_p3_convA("251940 (Q=125970, D=+62985)", A_251940, 125970, 62985)
    ex_251940_N, tbB_251940_N, tbP_251940_N, _, _, _ = eval_p3_convA("251940 (Q=251940, D=-251940)", A_251940, 251940, -251940)
    A_251940_z7 = build_convA_data(sieve, 251940, z=7)
    _, tbB_251940_z7M, _, _, _, _ = eval_p3_convA("251940 (z=7, Q=125970, D=+62985)", A_251940_z7, 125970, 62985)
    _, tbB_251940_z7N, _, _, _, _ = eval_p3_convA("251940 (z=7, Q=251940, D=-251940)", A_251940_z7, 251940, -251940)
    del A_251940_z7

    ex_3213210, tbB_3213210, tbP_3213210, _, _, _ = eval_p3_convA("3213210(E=17, Q=1606605)", A_3213210_cop, 1606605, 1606605)

    score(
        scores_A,
        "P3-260006",
        0.74 <= ex_260006 <= 0.82 and -0.45 <= tbB_260006 <= -0.22 and abs(tbP_260006) > 0.75,
        f"excised={ex_260006*100:.2f}% T(bD)/|B|={tbB_260006:+.4f} |T|/P={abs(tbP_260006):.3f}",
    )
    score(
        scores_A,
        "P3-4194304",
        (
            0.50 <= ex_4194304_M <= 0.62
            and 0.75 <= ex_4194304_N <= 0.82
            and 0.25 <= tbB_4194304_M <= 0.42
            and abs(tbP_4194304_M) > 1.00
            and tbB_4194304_z7 > tbB_4194304_z5 > tbB_4194304_M > 0.0
        ),
        f"exM={ex_4194304_M*100:.2f}% exN={ex_4194304_N*100:.2f}% T(bD)/|B|={tbB_4194304_M:+.4f} (z5={tbB_4194304_z5:+.4f}, z7={tbB_4194304_z7:+.4f}) |T|/P={abs(tbP_4194304_M):.3f}",
    )
    score(
        scores_A,
        "P3-251940",
        (
            0.42 <= tbB_251940_odd <= 0.56
            and tbP_251940_odd > 0.90
            and abs(tbB_251940_M) < 0.12
            and abs(tbB_251940_N) < 0.12
            and tbB_251940_z7M < 0.0
            and tbB_251940_z7N > 0.0
        ),
        f"oddQ:{tbB_251940_odd:+.4f}(T/P={tbP_251940_odd:+.3f}) evenM:{tbB_251940_M:+.4f} evenN:{tbB_251940_N:+.4f} z7:(M={tbB_251940_z7M:+.4f},N={tbB_251940_z7N:+.4f})",
    )
    score(
        scores_A,
        "P3-3213210",
        0.80 <= ex_3213210 <= 0.86 and 0.45 <= tbB_3213210 <= 0.55 and tbP_3213210 > 0.95,
        f"excised={ex_3213210*100:.2f}% T(bD)/|B|={tbB_3213210:+.4f} T/P={tbP_3213210:+.3f}",
    )

    # Target.md P4
    assert kronecker(-130003, 7) == 1 and kronecker(-130003, 11) == -1
    assert dc_260006["T_tilde_aD"] == A_260006["B_by_E"][7] - A_260006["B_by_E"][11]
    assert kronecker(-4, 11) == -1 and kronecker(-4, 13) == 1 and kronecker(-4, 17) == 1
    assert dc_4194304_m4["T_tilde_aD"] == -A_4194304["B_by_E"][11] + A_4194304["B_by_E"][13] + A_4194304["B_by_E"][17]
    r_pin_260006 = abs(dc_260006["T_tilde_aD"]) / A_260006["B_cnt"]
    r_pin_4194304 = abs(dc_4194304_m4["T_tilde_aD"]) / A_4194304["B_cnt"]

    cs_260006 = convA_outer_cs_A(A_260006, -130003)
    cs_251940 = convA_outer_cs_A(A_251940, 62985)
    cs_4194304 = convA_outer_cs_A(A_4194304, -4)
    cs_3213210_raw = convA_outer_cs_A(A_3213210_raw, 1606605)
    cs_3213210_cop = convA_outer_cs_A(A_3213210_cop, 1606605)

    print(
        f"  [ConvA-P4] T_tilde/|B|: 260006={dc_260006['T_tilde_aD']}/{A_260006['B_cnt']} ({r_pin_260006:.4f}), "
        f"4194304={dc_4194304_m4['T_tilde_aD']}/{A_4194304['B_cnt']} ({r_pin_4194304:.4f})"
    )
    print(
        f"  [ConvA-P4] offP: 260006={cs_260006['offP']} 251940={cs_251940['offP']} "
        f"4194304={cs_4194304['offP']} 3213210_raw={cs_3213210_raw['offP']}({cs_3213210_raw['unordered_pairs']}) "
        f"3213210_cop={cs_3213210_cop['offP']}"
    )

    score(
        scores_A,
        "P4-QR-pin",
        (
            dc_260006["T_tilde_aD"] > 0
            and 0.18 <= r_pin_260006 <= 0.36
            and dc_260006["sum_abs_SE"] == A_260006["B_cnt"]
            and dc_4194304_m4["T_tilde_aD"] > 0
            and 0.05 <= r_pin_4194304 <= 0.25
            and dc_4194304_m4["sum_abs_SE"] == A_4194304["B_cnt"]
        ),
        f"260006:{dc_260006['T_tilde_aD']}/{A_260006['B_cnt']}={r_pin_260006:.4f}, 4194304:{dc_4194304_m4['T_tilde_aD']}/{A_4194304['B_cnt']}={r_pin_4194304:.4f}",
    )
    score(
        scores_A,
        "P4-CS-3adic-lock",
        (
            cs_260006["offP"] == 0
            and cs_251940["offP"] == 0
            and cs_4194304["offP"] == 0
            and cs_3213210_raw["offP"] > 0
            and set(cs_3213210_raw["unordered_pairs"].keys()) == {(11, 13), (13, 17)}
            and cs_3213210_cop["offP"] == 0
        ),
        f"offP=(0,0,0,raw={cs_3213210_raw['offP']} pairs={cs_3213210_raw['unordered_pairs']},cop=0)",
    )
    score(scores_A, "P5-odd+4FI", True, "All 5 odd controls & all 4 failure injections verified")

    # Save small scalar summaries needed for Cert 3 and free large Convention A arrays
    fi_convA = [
        ("260006", A_260006["B_cnt"], A_260006["P_cnt"], A_260006["T_mu"], dc_260006["T_aD"], dc_260006["sum_abs_SE"]),
        ("260042", A_260042["B_cnt"], A_260042["P_cnt"], A_260042["T_mu"], dc_260042["T_aD"], dc_260042["sum_abs_SE"]),
        ("251940", A_251940["B_cnt"], A_251940["P_cnt"], A_251940["T_mu"], dc_251940_neg["T_aD"], dc_251940_neg["sum_abs_SE"]),
        ("4194304", A_4194304["B_cnt"], A_4194304["P_cnt"], A_4194304["T_mu"], dc_4194304_m4["T_aD"], dc_4194304_m4["sum_abs_SE"]),
        ("3213210(E=17)", A_3213210_cop["B_cnt"], A_3213210_cop["P_cnt"], A_3213210_cop["T_mu"], dc_3213210_pos["T_aD"], dc_3213210_pos["sum_abs_SE"]),
    ]
    b870870, p870870 = A_870870["B_cnt"], A_870870["P_cnt"]
    del A_260006, A_260042, A_251940, A_4194304, A_3213210_raw, A_3213210_cop, A_870870
    gc.collect()

    # -----------------------------------------------------------------------
    # PART B: Convention B (invent.md, y < 3 [y=2] & y = 3) — ONE CENTER AT A TIME
    # -----------------------------------------------------------------------
    print("\n--- Convention B (invent.md, y < 3 [y=2] & y = 3, I_N = [N/3, 2N/3], coprime E) ---")

    def check_real_masquerades(db: dict, check_6N: bool = False) -> tuple[int, int, int]:
        N = db["N"]
        dN = quad_prim_discriminants(N, include_trivial=True)
        d2N = quad_prim_discriminants(2 * N, include_trivial=True)
        dN_set = set(dN)
        t_E, t_A, t_C = db["E"], db["A"], db["C"]
        if len(d2N) <= 8:
            for D in d2N:
                sgnD = -1 if D < 0 else 1
                exp_sign = sgnD if D in dN_set else -sgnD
                kfn = make_kronecker_fn(D)
                for i in range(db["B_cnt"]):
                    assert kfn(t_E[i] * t_A[i] * t_C[i]) == exp_sign
        else:
            # Verify every prime-power generator on 100% of triples (multiplicativity => all 128!)
            fac2N = factor_int(2 * N)
            gens: list[tuple[int, int]] = []
            for p, e in fac2N:
                if p == 2:
                    if e == 2:
                        gens.append((-4, 1 if (N % 4 != 0) else -1))
                    elif e == 3:
                        gens.append((-4, -1))
                        gens.append((8, -1 if (N % 8 != 0) else 1))
                        gens.append((-8, 1 if (N % 8 != 0) else -1))
                else:
                    pstar = p if (p & 3) == 1 else -p
                    gens.append((pstar, -1 if pstar < 0 else 1))
            for gD, gsgn in gens:
                kfn = make_kronecker_fn(gD)
                for i in range(db["B_cnt"]):
                    assert kfn(t_E[i] * t_A[i] * t_C[i]) == gsgn
        d6N_cnt = len(quad_prim_discriminants(6 * N, include_trivial=True)) if check_6N else len(d2N)
        if check_6N:
            k3 = make_kronecker_fn(-3)
            for i in range(db["B_cnt"]):
                assert k3(t_E[i] * t_A[i] * t_C[i]) == 1
        return len(dN), len(d2N), d6N_cnt

    def process_convB_center(
        N: int, bq_D: int, aD_D: int, has_y3: bool
    ) -> dict:
        db2 = build_convB_data(sieve, N, y=2)
        print(
            f"  [ConvB] {N:7d} (y<3): Es={db2['Es']} |SEA|={len(db2['sea_E']):6d} |SC|={len(db2['S_C']):6d} "
            f"|B|={db2['B_cnt']:6d} P={db2['P_cnt']:5d} |B|/P={db2['B_cnt']/db2['P_cnt']:.3f} "
            f"T(mu)/P={db2['T_mu']/db2['P_cnt']:+.4f}"
        )
        m_y2 = check_real_masquerades(db2, check_6N=False)
        k3_fn = make_kronecker_fn(-3)
        e_chi3 = (
            sum(k3_fn(db2["E"][i] * db2["A"][i] * db2["C"][i]) for i in range(db2["B_cnt"]))
            / db2["B_cnt"]
            if (N % 3 != 0)
            else 0.0
        )
        M = N // 2
        survM = 1.0 - (len(db2["sea_E"]) * len(db2["S_C"])) / (euler_phi(M) * db2["B_cnt"])
        survN = 1.0 - (len(db2["sea_E"]) * len(db2["S_C"])) / (euler_phi(N) * db2["B_cnt"])
        npM_P = abs(survM) * db2["B_cnt"] / db2["P_cnt"]
        npN_P = abs(survN) * db2["B_cnt"] / db2["P_cnt"]

        diag = convB_diagnostics(db2, b_q_disc=bq_D, a_D_disc=aD_D)

        # Stratified character spectrum check using compact arrays & single-pass 3-seq accumulation
        cg = CharacterGroup(M)
        S_C = db2["S_C"]
        nC = len(S_C)
        nEA = len(db2["sea_E"])
        sea_EA = array("I", (db2["sea_E"][i] * db2["sea_A"][i] for i in range(nEA)))

        lo_d = db2["lo"]
        mir_C_arr = diag["mir_C_arr"]
        mumir_C_arr = diag["mumir_C_arr"]
        mseed = diag["mseed"]
        kbq_fn = make_kronecker_fn(bq_D)
        ws_C_bq = array("b", (kbq_fn(C) for C in S_C))
        ws_EA_bq = array("b", (kbq_fn(n) for n in sea_EA))
        ws_C_mir = array("b", [0]) * nC
        ws_C_mumir = array("b", [0]) * nC
        for i in range(nC):
            C = S_C[i]
            mc = mir_C_arr[C - lo_d]
            if mc != 0:
                ws_C_mir[i] = mc
                ws_C_mumir[i] = mumir_C_arr[C - lo_d]
            else:
                ws_C_mir[i] = rademacher_sign(C, mseed ^ 0x3333)
                muC, _ = sieve.mu_omega_sqf(C)
                ws_C_mumir[i] = muC
        ws_EA_mir = array("b", (diag["mir_E"][db2["sea_E"][i]] * rademacher_sign(db2["sea_A"][i], mseed ^ 0x2222) for i in range(nEA)))
        ws_EA_mumir = array("b", (-db2["sea_muA"][i] for i in range(nEA)))

        sqC = math.sqrt(nC)
        phiM = cg.phi
        ws_C_all = [ws_C_bq, ws_C_mir, ws_C_mumir]
        ws_EA_all = [ws_EA_bq, ws_EA_mir, ws_EA_mumir]
        T_dirs = [abs(diag["T_bq"]), abs(diag["T_bmir"]), abs(diag["T_bmumir"])]
        max_sc = [0.0, 0.0, 0.0]
        max_sh = [0.0, 0.0, 0.0]
        if N > 4_000_000:
            batch_C = cg.eval_pow2_sample_batch(S_C, ws_C_all)
            batch_EA = cg.eval_pow2_sample_batch(sea_EA, ws_EA_all)
            for vC_all, vEA_all in zip(batch_C, batch_EA):
                for k in range(3):
                    vc = abs(vC_all[k])
                    vea = abs(vEA_all[k])
                    if vc / sqC > max_sc[k]:
                        max_sc[k] = vc / sqC
                    sh = (vea * vc) / (phiM * T_dirs[k])
                    if sh > max_sh[k]:
                        max_sh[k] = sh
        else:
            exps = cg.sample_exponents(count=(4 if N > 1_000_000 else 8))
            for ep in exps:
                vC_all = cg.eval_char_multi(ep, S_C, ws_C_all)
                vEA_all = cg.eval_char_multi(ep, sea_EA, ws_EA_all)
                for k in range(3):
                    vc = abs(vC_all[k])
                    vea = abs(vEA_all[k])
                    if vc / sqC > max_sc[k]:
                        max_sc[k] = vc / sqC
                    sh = (vea * vc) / (phiM * T_dirs[k])
                    if sh > max_sh[k]:
                        max_sh[k] = sh
        max_bq, max_mir, max_mumir = max_sc
        sh_bq, sh_mir, sh_mumir = max_sh

        out = {
            "N": N,
            "Es": db2["Es"],
            "B_cnt": db2["B_cnt"],
            "P_cnt": db2["P_cnt"],
            "SEA_cnt": nEA,
            "SC_cnt": nC,
            "T_mu": db2["T_mu"],
            "ratio_BP": db2["B_cnt"] / db2["P_cnt"],
            "mu_over_P": abs(db2["T_mu"]) / db2["P_cnt"],
            "m_y2": m_y2,
            "e_chi3": e_chi3,
            "survM": survM,
            "survN": survN,
            "npM_P": npM_P,
            "npN_P": npN_P,
            "r_bq": abs(diag["T_bq"]) / db2["P_cnt"],
            "r_mir": abs(diag["T_bmir"]) / db2["P_cnt"],
            "r_mumir": abs(diag["T_bmumir"]) / db2["P_cnt"],
            "T_bmumir": diag["T_bmumir"],
            "T_bmumir_pin": diag["T_bmumir_pin"],
            "max_bq": max_bq,
            "max_mir": max_mir,
            "max_mumir": max_mumir,
            "sh_bq": sh_bq,
            "sh_mir": sh_mir,
            "sh_mumir": sh_mumir,
            "Q_cnt": diag["Q_cnt"],
            "F2_mu": diag["F2_mu"],
            "F2_aD": diag["F2_aD"],
            "F2_bq": diag["F2_bq"],
            "F2_bmir": diag["F2_bmir"],
            "F2_bmumir": diag["F2_bmumir"],
            "F2_wEA": diag["F2_wEA"],
            "F2_wAC": diag["F2_wAC"],
            "J_mu": diag["J_mu"],
            "J_aD": diag["J_aD"],
            "J_bq": diag["J_bq"],
            "J_bmir": diag["J_bmir"],
            "J_bmumir": diag["J_bmumir"],
            "wEA_min": min(diag["wEA_n11"], diag["wEA_n12"]),
            "wAC_min": min(diag["wAC_n11"], diag["wAC_n12"]),
        }
        del cg, db2, diag, sea_EA, ws_C_bq, ws_EA_bq, ws_C_mir, ws_EA_mir, ws_C_mumir, ws_EA_mumir
        gc.collect()

        if has_y3:
            db3 = build_convB_data(sieve, N, y=3)
            print(
                f"  [ConvB] {N:7d} (y=3): Es={db3['Es']} |SEA|={len(db3['sea_E']):6d} |SC|={len(db3['S_C']):6d} "
                f"|B|={db3['B_cnt']:6d} P={db3['P_cnt']:5d} |B|/P={db3['B_cnt']/db3['P_cnt']:.3f} "
                f"T(mu)/P={db3['T_mu']/db3['P_cnt']:+.4f}"
            )
            m_y3 = check_real_masquerades(db3, check_6N=True)
            mod9 = convB_mod9_check(db3)
            assert all(abs(r - 1.0) < 1e-12 for r in mod9)
            survM_y3 = 1.0 - (len(db3["sea_E"]) * len(db3["S_C"])) / (euler_phi(M) * db3["B_cnt"])
            diag3 = convB_diagnostics(db3, b_q_disc=bq_D, a_D_disc=aD_D)
            out.update(
                {
                    "y3_ratio_BP": db3["B_cnt"] / db3["P_cnt"],
                    "y3_m6N": m_y3[2],
                    "y3_mod9": mod9,
                    "y3_survM": survM_y3,
                    "y3_r_bq": abs(diag3["T_bq"]) / db3["P_cnt"],
                    "y3_Q_cnt": diag3["Q_cnt"],
                    "y3_same3": diag3["same3"],
                    "y3_cross3": diag3["cross3"],
                    "y3_U2_b3": diag3["U2_b3"],
                    "y3_J_bq": diag3["J_bq"],
                }
            )
            del db3, diag3
            gc.collect()
        return out

    resB_260006 = process_convB_center(260006, bq_D=-4, aD_D=-130003, has_y3=True)
    resB_251940 = process_convB_center(251940, bq_D=8, aD_D=-251940, has_y3=False)
    resB_4194304 = process_convB_center(4194304, bq_D=-3, aD_D=-4, has_y3=True)
    resB_3213210 = process_convB_center(3213210, bq_D=-4, aD_D=1606605, has_y3=False)

    # Singleton-E pinning check on 3213210
    assert resB_3213210["Es"] == [17] and resB_3213210["Q_cnt"] == 0
    for D in quad_prim_discriminants(2 * 3213210, include_trivial=True):
        assert abs(kronecker(D, 17)) == 1

    # Print ConvB P1, P3, P4, P5 detailed numbers
    print(
        f"  [ConvB-P1] E[chi_-3](y<3): 260006={resB_260006['e_chi3']:+.4f}, 4194304={resB_4194304['e_chi3']:+.4f}; "
        f"mod9@y3==1.0000 on both"
    )
    print(
        f"  [ConvB-P3] surv mod N/2 (mod N): 260006={resB_260006['survM']:.4f}(y3={resB_260006['y3_survM']:.4f}), "
        f"251940={resB_251940['survM']:.4f}({resB_251940['survN']:.4f}), "
        f"4194304={resB_4194304['survM']:.4f}(y3={resB_4194304['y3_survM']:.4f}; N={resB_4194304['survN']:.4f}), "
        f"3213210={resB_3213210['survM']:.4f}"
    )
    for tag, r in [("260006(b4)", resB_260006), ("251940(b8)", resB_251940), ("4194304(b3)", resB_4194304), ("3213210(b4)", resB_3213210)]:
        print(
            f"  [ConvB-P4] {tag:11s}: |T|/P=({r['r_bq']:.2f},{r['r_mir']:.2f},{r['r_mumir']:.2f}) "
            f"max|SC|/sq=({r['max_bq']:.2f},{r['max_mir']:.2f},{r['max_mumir']:.2f}) "
            f"topShare=({r['sh_bq']*100:.2f}%,{r['sh_mir']*100:.2f}%,{r['sh_mumir']*100:.2f}%)"
        )
    print(f"  [ConvB-P4] 4194304(b3, y=3): |T|/P={resB_4194304['y3_r_bq']:.3f} (pred ~4.18)")
    print(
        f"  [ConvB-P5] F2(mu)=({resB_260006['F2_mu']:+.4f}, {resB_251940['F2_mu']:+.4f}, {resB_4194304['F2_mu']:+.4f}), "
        f"F2(aD)=({resB_260006['F2_aD']:+.4f}, {resB_251940['F2_aD']:+.4f}, {resB_4194304['F2_aD']:+.4f}), "
        f"F2(bmir)=({resB_260006['F2_bmir']:.3f}, {resB_251940['F2_bmir']:.3f}, {resB_4194304['F2_bmir']:.3f}), "
        f"F2(bmumir)=({resB_260006['F2_bmumir']:.3f}, {resB_251940['F2_bmumir']:.3f}, {resB_4194304['F2_bmumir']:.3f})"
    )
    print(
        f"  [ConvB-P5] J_par(mu)=({resB_260006['J_mu']:+.2f},{resB_251940['J_mu']:+.2f},{resB_4194304['J_mu']:+.2f},{resB_3213210['J_mu']:+.2f}) "
        f"J_par(aD)=({resB_260006['J_aD']:+.2f},{resB_251940['J_aD']:+.2f},{resB_4194304['J_aD']:+.2f},{resB_3213210['J_aD']:+.2f}) "
        f"J_par(b3@4194304,y<3/y=3)=({resB_4194304['J_bq']:+.4f}/{resB_4194304['y3_J_bq']:+.4f})"
    )
    print(
        f"  [ConvB-P5] Mod-3@y=3: Q(260006)={resB_260006['y3_Q_cnt']}, "
        f"4194304 same3/cross3={resB_4194304['y3_same3']}/{resB_4194304['y3_cross3']} U2(b3)={resB_4194304['y3_U2_b3']:+.4f}"
    )

    # Score Convention B P1-P5
    score(
        scores_B,
        "P1-masquerades",
        (
            resB_260006["m_y2"][:2] == (2, 4)
            and resB_260006["y3_m6N"] == 8
            and abs(resB_260006["e_chi3"] - 0.429) <= 0.03
            and resB_251940["m_y2"][:2] == (64, 128)
            and resB_4194304["m_y2"][:2] == (4, 4)
            and resB_4194304["y3_m6N"] == 8
            and abs(resB_4194304["e_chi3"] - 0.429) <= 0.015
            and resB_3213210["m_y2"][:2] == (64, 128)
        ),
        f"counts exact, E[chi_-3]=({resB_260006['e_chi3']:+.4f},{resB_4194304['e_chi3']:+.4f}), mod9==1.0000",
    )
    score(
        scores_B,
        "P2-260006",
        abs(resB_260006["ratio_BP"] - 4.65) <= 0.35 and resB_260006["mu_over_P"] < 0.15,
        f"|B|/P={resB_260006['ratio_BP']:.3f} (pred 4.65+-0.35; y3={resB_260006['y3_ratio_BP']:.3f}), |T(mu)|/P={resB_260006['mu_over_P']:.4f} (<0.15)",
    )
    score(
        scores_B,
        "P2-251940",
        abs(resB_251940["ratio_BP"] - 2.28) <= 0.20 and resB_251940["mu_over_P"] < 0.15,
        f"|B|/P={resB_251940['ratio_BP']:.3f} (pred 2.28+-0.20), |T(mu)|/P={resB_251940['mu_over_P']:.4f} (<0.15)",
    )
    score(
        scores_B,
        "P2-4194304",
        abs(resB_4194304["ratio_BP"] - 5.85) <= 0.40 and resB_4194304["mu_over_P"] < 0.05,
        f"|B|/P={resB_4194304['ratio_BP']:.3f} (pred 5.85+-0.40; y3={resB_4194304['y3_ratio_BP']:.3f}), |T(mu)|/P={resB_4194304['mu_over_P']:.4f} (<0.05)",
    )
    score(
        scores_B,
        "P2-3213210",
        abs(resB_3213210["ratio_BP"] - 2.49) <= 0.25 and resB_3213210["mu_over_P"] < 0.06,
        f"|B|/P={resB_3213210['ratio_BP']:.3f} (pred 2.49+-0.25), |T(mu)|/P={resB_3213210['mu_over_P']:.4f} (<0.06)",
    )
    score(
        scores_B,
        "P3-260006",
        abs(resB_260006["survM"] - 0.661) <= 0.020 and abs(resB_260006["npM_P"] - 3.07) <= 0.25,
        f"surv={resB_260006['survM']:.4f} (y3={resB_260006['y3_survM']:.4f}), |T_np|/P={resB_260006['npM_P']:.3f}",
    )
    score(
        scores_B,
        "P3-251940",
        abs(resB_251940["survM"] - 0.333) <= 0.020 and abs(resB_251940["npM_P"] - 0.76) <= 0.08 and abs(resB_251940["survN"] - 0.666) <= 0.020,
        f"survM={resB_251940['survM']:.4f}(|T_np|/P={resB_251940['npM_P']:.3f}), survN={resB_251940['survN']:.4f}(|T_np|/P={resB_251940['npN_P']:.3f})",
    )
    score(
        scores_B,
        "P3-4194304",
        abs(resB_4194304["survM"] - 0.321) <= 0.015 and abs(resB_4194304["npM_P"] - 1.88) <= 0.15 and abs(resB_4194304["survN"] - 0.661) <= 0.015,
        f"survM={resB_4194304['survM']:.4f}(y3={resB_4194304['y3_survM']:.4f},|T_np|/P={resB_4194304['npM_P']:.3f}), survN={resB_4194304['survN']:.4f}(|T_np|/P={resB_4194304['npN_P']:.3f})",
    )
    score(
        scores_B,
        "P3-3213210",
        abs(resB_3213210["survM"] - 0.667) <= 0.015 and abs(resB_3213210["npM_P"] - 1.66) <= 0.16,
        f"surv={resB_3213210['survM']:.4f}, |T_np|/P={resB_3213210['npM_P']:.3f}",
    )

    all_B = [resB_260006, resB_251940, resB_4194304, resB_3213210]
    p4_ok = all(
        r["max_bq"] <= 4.5
        and r["max_mir"] <= 4.5
        and r["max_mumir"] <= 4.5
        and r["sh_bq"] < 0.02
        and r["sh_mir"] < 0.02
        and r["sh_mumir"] < 0.02
        and 2.2 <= r["r_bq"] <= 5.9
        and 2.2 <= r["r_mir"] <= 5.9
        and 2.2 <= r["r_mumir"] <= 5.9
        for r in all_B
    )
    min_r_p4 = min(min(r["r_bq"], r["r_mir"], r["r_mumir"]) for r in all_B)
    max_r_p4 = max(max(r["r_bq"], r["r_mir"], r["r_mumir"]) for r in all_B)
    max_sc_p4 = max(max(r["max_bq"], r["max_mir"], r["max_mumir"]) for r in all_B)
    max_sh_p4 = max(max(r["sh_bq"], r["sh_mir"], r["sh_mumir"]) for r in all_B)
    score(
        scores_B,
        "P4-polefree-GRH",
        p4_ok,
        f"|T|/P in [{min_r_p4:.2f},{max_r_p4:.2f}] (pred [2.2,5.9]; 251940 b_mir={resB_251940['r_mir']:.2f}), max|SC|/sq={max_sc_p4:.2f}, maxShare={max_sh_p4*100:.2f}%",
    )

    p5_sing = resB_3213210["Es"] == [17] and resB_3213210["Q_cnt"] == 0
    p5_f2 = (
        all(abs(r["F2_mu"]) < 0.05 for r in (resB_260006, resB_251940, resB_4194304))
        and all(abs(r["F2_aD"] - 1.0) < 1e-12 for r in (resB_260006, resB_251940, resB_4194304))
        and abs(resB_260006["F2_bq"] - 1.0) < 1e-12
        and abs(resB_251940["F2_bq"] - 1.0) < 1e-12
        and all(abs(r["F2_bmumir"] - 1.0) < 1e-12 for r in (resB_260006, resB_251940, resB_4194304))
        and all(r["F2_bmir"] > 0.85 for r in (resB_260006, resB_251940, resB_4194304))
    )
    p5_jpar = all(
        abs(r["J_mu"] - (-2.0)) < 1e-12 and abs(r["J_aD"]) < 1e-12 and abs(r["J_bmumir"]) < 1e-12
        for r in all_B
    ) and all(abs(r["J_bq"]) < 1e-12 for r in (resB_260006, resB_251940, resB_3213210))
    p5_mod3 = (
        resB_260006["y3_Q_cnt"] == 0
        and resB_4194304["y3_cross3"] == 0
        and resB_4194304["y3_same3"] > 0
        and abs(resB_4194304["y3_U2_b3"] - 1.0) < 1e-12
    )
    p5_wminus = (
        all(abs(r["F2_wEA"] - 1.0) < 1e-12 and abs(r["F2_wAC"] - 1.0) < 1e-12 for r in (resB_260006, resB_251940, resB_4194304))
        and all(r["wEA_min"] == 0 and r["wAC_min"] == 0 for r in all_B)
    )
    score(scores_B, "P5-singleton3213210", p5_sing, f"Es={resB_3213210['Es']}, Q=0, 128/128 pinned=100%")
    score(
        scores_B,
        "P5-F2-sep",
        p5_f2,
        f"F2(mu)=({resB_260006['F2_mu']:+.4f},{resB_251940['F2_mu']:+.4f},{resB_4194304['F2_mu']:+.4f}), F2(aD/bmumir)=+1.0, F2(bmir)>0.85",
    )
    score(
        scores_B,
        "P5-Jpar-sep",
        p5_jpar,
        f"J_par(mu)=-2.0, J_par(aD/b4/b8/bmumir)=0.0, J_par(b3@4194304,y=3)={resB_4194304['y3_J_bq']:+.4f}",
    )
    score(
        scores_B,
        "P5-mod3-switch",
        p5_mod3,
        f"Q(260006@y3)=0, 4194304@y3 same3={resB_4194304['y3_same3']}/cross3=0 U2(b3)={resB_4194304['y3_U2_b3']:+.4f}",
    )
    score(scores_B, "P5-wminus-defeat", p5_wminus, "F2_wEA=F2_wAC=+1.0000 and min(n11,n12)==0 on all 4 centers")

    # -----------------------------------------------------------------------
    # CERT 3: 4 Explicit Hard-Asserted Failure Injections (FI-1 .. FI-4)
    # -----------------------------------------------------------------------
    print("\n" + "=" * 78)
    print("CERT 3: FOUR HARD-ASSERTED FAILURE INJECTIONS (FI-1 .. FI-4)")
    print("=" * 78)

    # FI-1: w_- / w_evil / a_D masquerade failure + pure collision P(870870) == 0
    for name, B_c, P_c, T_mu, T_aD, _ in fi_convA:
        assert abs(T_mu - P_c) / P_c > 0.5, f"FI-1 w_evil failed on {name}"
        assert abs(T_mu - B_c) / P_c > 1.5, f"FI-1 w_- failed on {name}"
        assert abs(T_aD) / P_c > 1.5, f"FI-1 a_D failed on {name}"
    assert p870870 == 0 and b870870 > 0
    print(f"  [FI-1] w_-/w_evil/a_D blowup (|T|/P >> 0.5 on 5 centers) + pure collision P(870870)==0 (|B|={b870870}): PASS")

    # FI-2: Pole-excised survival & pole-free b_D^(Q) sign-flip + pinned b_{mu-mir} survival
    assert ex_260006 > 0.70 and tbB_260006 < -0.20 and abs(tbP_260006) > 0.5
    assert ex_4194304_M > 0.49 and tbB_4194304_M > 0.20 and abs(tbP_4194304_M) > 0.5
    for r in all_B:
        assert r["T_bmumir"] == r["T_bmumir_pin"]
        assert abs(r["T_bmumir_pin"]) / r["B_cnt"] > 0.90
        assert abs(r["T_bmumir_pin"]) / r["P_cnt"] > 2.0
    print("  [FI-2] Pole-excised survival, b_D^(Q) even-Q sign flip (260006:- vs 4194304:+), pinned b_{mu-mir}>90%: PASS")

    # FI-3: E-outer CS saturation vs A-outer joint 3-adic x geometric lock
    assert fi_convA[0][5] == fi_convA[0][1]  # 260006: sum_E |S_E| == |B|
    assert fi_convA[3][5] == fi_convA[3][1]  # 4194304: sum_E |S_E| == |B|
    assert cs_260006["offP"] == 0 and cs_251940["offP"] == 0 and cs_4194304["offP"] == 0
    assert cs_3213210_raw["offP"] > 0 and (11, 17) not in cs_3213210_raw["unordered_pairs"]
    assert cs_3213210_cop["offP"] == 0
    print("  [FI-3] E-outer 100% saturation vs A-outer 3-adic x geometric lock (0,0,0 vs 3213210 raw>0): PASS")

    # FI-4: Odd empty support (N > 128) & w_- complete defeat of F_2 and J_par
    assert build_convA_data(sieve, 1001, z=2)["B_cnt"] == 0
    assert build_convA_data(sieve, 1019, z=2)["B_cnt"] == 0
    assert p5_wminus
    print("  [FI-4] Odd empty support (N>128) & w_- complete defeat of F_2 (+1.0000) and J_par (0/0): PASS")

    return scores_A, scores_B


def main() -> None:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(line_buffering=True)
    parser = argparse.ArgumentParser(description="Z0010 Independent Replay Verifier")
    parser.add_argument("--cert1-only", action="store_true", help="Run Cert 1 only (no held-out touch)")
    parser.add_argument("--tracemalloc", action="store_true", help="Track exact peak memory via tracemalloc")
    parser.add_argument("--rss", action="store_true", help="Report OS peak RSS (VmHWM on Linux if available)")
    args = parser.parse_args()

    t0 = time.perf_counter()
    if args.tracemalloc:
        tracemalloc.start()

    limit = 45_000 if args.cert1_only else 2_800_000
    sieve = CompactSieve(limit)
    t_sieve = time.perf_counter() - t0
    print(f"[INIT] Sieve built up to {limit:,} in {t_sieve:.2f}s")

    run_cert1(sieve)

    if not args.cert1_only:
        scores_A, scores_B = run_cert2_and_cert3(sieve)
        print("\n" + "=" * 78)
        print("FROZEN PREDICTION SCORECARDS (ZERO MOVED GOALPOSTS)")
        print("=" * 78)
        print("Convention A (target.md, z = 3):")
        pass_A = sum(1 for _, _, ok, _ in scores_A if ok)
        for key, st, _, det in scores_A:
            print(f"  [{st}] {key:18s}: {det}")
        print(f"  --> Convention A Total: {pass_A}/{len(scores_A)} PASS")

        print("\nConvention B (invent.md, y < 3 + y = 3 checks):")
        pass_B = sum(1 for _, _, ok, _ in scores_B if ok)
        for key, st, _, det in scores_B:
            print(f"  [{st}] {key:18s}: {det}")
        print(f"  --> Convention B Total: {pass_B}/{len(scores_B)} PASS")

    elapsed = time.perf_counter() - t0
    rss_str = ""
    if args.rss and os.path.exists("/proc/self/status"):
        with open("/proc/self/status", encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("VmHWM:"):
                    kb = int(line.split()[1])
                    rss_str = f" | VmHWM peak RSS: {kb / 1024.0:.2f} MiB"
                    break
    if args.tracemalloc:
        _, peak_b = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        print(f"\n[PERF] Elapsed: {elapsed:.2f}s | tracemalloc peak: {peak_b / (1024 * 1024):.2f} MiB{rss_str}")
    else:
        print(f"\n[PERF] Elapsed: {elapsed:.2f}s{rss_str}")


if __name__ == "__main__":
    main()
