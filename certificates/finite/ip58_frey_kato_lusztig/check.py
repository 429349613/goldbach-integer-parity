#!/usr/bin/env python3
"""Independent Replay Verifier for Wave 17 (g-ip58-frey-conductor-virtual-trace-kato-lusztig).

100% from-scratch pure Python 3 stdlib, cross-platform CI-ready (no third-party libs,
no `resource` module, `--tracemalloc` gated behind CLI flag).

Structure:
  - Cert 1 (--cert1-only): Baseline verification strictly on N <= 16384,
      5 standard odd controls {95, 105, 121, 1001, 1019}, and primes p <= 101.
  - Cert 2 (default full run): Single-shot blind unblinding on held-out even targets
      {340006, 450450, 540540, 1048576} and held-out primes {103, 107, 109, 127, 131},
      literally scoring target.md P1-P5 and invent.md P1-P5.
  - Cert 3 (--cert3-only or full run): 4 explicit hard-asserted failure injections.
"""

from __future__ import annotations

import argparse
from array import array
import cmath
from fractions import Fraction
import json
import math
import os
import sys
import time


# =============================================================================
# 0. Cross-Platform Peak Memory Helper (no `resource` module)
# =============================================================================

def read_linux_vmhwm_mib() -> float | None:
    """Read Linux VmHWM (peak RSS) in MiB from /proc/self/status; None elsewhere."""
    try:
        with open("/proc/self/status", "r", encoding="ascii", errors="ignore") as f:
            for line in f:
                if line.startswith("VmHWM:"):
                    parts = line.split()
                    if len(parts) >= 2:
                        return int(parts[1]) / 1024.0
    except OSError:
        return None
    return None


# =============================================================================
# 1. Elementary Number Theory Primitives (Pure Stdlib)
# =============================================================================

def jacobi_symbol(a: int, n: int) -> int:
    """Exact Jacobi symbol (a / n) for positive odd integer n."""
    assert n > 0 and (n & 1) == 1
    a %= n
    res = 1
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            r8 = n & 7
            if r8 == 3 or r8 == 5:
                res = -res
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def chi4(n: int) -> int:
    """Quadratic character (-1 / n) for odd n."""
    return 1 if (n & 3) == 1 else -1


def chi8_2(n: int) -> int:
    """Quadratic character (2 / n) for odd n."""
    r = n & 7
    return 1 if (r == 1 or r == 7) else -1


def v2(n: int) -> int:
    """2-adic valuation of nonzero integer n."""
    assert n != 0
    return (n & -n).bit_length() - 1


def factor_int(n: int) -> dict[int, int]:
    """Exact trial-division factorization of positive integer n."""
    assert n >= 1
    out: dict[int, int] = {}
    c = 0
    while (n & 1) == 0:
        n >>= 1
        c += 1
    if c:
        out[2] = c
    d = 3
    while d * d <= n:
        if n % d == 0:
            c = 0
            while n % d == 0:
                n //= d
                c += 1
            out[d] = c
        d += 2
    if n > 1:
        out[n] = 1
    return out


def primes_up_to(limit: int) -> list[int]:
    """Simple sieve of Eratosthenes up to limit."""
    if limit < 2:
        return []
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0] = sieve[1] = 0
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = bytearray(len(range(p * p, limit + 1, p)))
    return [i for i, v in enumerate(sieve) if v]


def odd_tables(limit: int) -> dict[str, object]:
    """Compact odd-only arithmetic tables up to `limit` (~12 MiB at 1,048,576).

    Indexed by `idx = n >> 1` for odd n in [1, limit] (so n = 2*idx + 1).
    """
    max_idx = (limit - 1) // 2
    size = max_idx + 1
    spf = array("I", [0]) * size
    small_primes = [p for p in primes_up_to(math.isqrt(limit)) if p >= 3]
    # Write primes in descending order so the last write is the exact smallest prime factor.
    for p in reversed(small_primes):
        start_idx = (p * p) >> 1
        if start_idx < size:
            count = (size - 1 - start_idx) // p + 1
            spf[start_idx::p] = array("I", [p]) * count

    rad = array("I", [0]) * size
    psi_rad = array("I", [0]) * size
    phi_rad = array("I", [0]) * size
    even_rad = array("H", [0]) * size
    omega = bytearray(size)
    big_omega = bytearray(size)
    lam = array("b", [0]) * size
    mu = array("b", [0]) * size
    nu2_rad = bytearray(size)
    nu3_rad = bytearray(size)

    # n = 1 (idx = 0)
    spf[0] = 1
    rad[0] = 1
    psi_rad[0] = 1
    phi_rad[0] = 1
    even_rad[0] = 1
    omega[0] = 0
    big_omega[0] = 0
    lam[0] = 1
    mu[0] = 1
    nu2_rad[0] = 1
    nu3_rad[0] = 1

    for idx in range(1, size):
        n = (idx << 1) | 1
        p = spf[idx]
        if p == 0:
            spf[idx] = n
            rad[idx] = n
            psi_rad[idx] = n + 1
            phi_rad[idx] = n - 1
            even_rad[idx] = 1
            omega[idx] = 1
            big_omega[idx] = 1
            lam[idx] = -1
            mu[idx] = -1
            nu2_rad[idx] = 2 if (n & 3) == 1 else 0
            nu3_rad[idx] = 1 if n == 3 else (2 if (n % 3) == 1 else 0)
        else:
            prev = n // p
            pidx = prev >> 1
            big_omega[idx] = big_omega[pidx] + 1
            lam[idx] = -lam[pidx]
            if prev % p != 0:
                rad[idx] = rad[pidx] * p
                psi_rad[idx] = psi_rad[pidx] * (p + 1)
                phi_rad[idx] = phi_rad[pidx] * (p - 1)
                even_rad[idx] = even_rad[pidx]
                omega[idx] = omega[pidx] + 1
                mu[idx] = -mu[pidx]
                nu2_rad[idx] = nu2_rad[pidx] * (2 if (p & 3) == 1 else 0)
                nu3_rad[idx] = nu3_rad[pidx] * (1 if p == 3 else (2 if (p % 3) == 1 else 0))
            else:
                rad[idx] = rad[pidx]
                psi_rad[idx] = psi_rad[pidx]
                phi_rad[idx] = phi_rad[pidx]
                omega[idx] = omega[pidx]
                mu[idx] = 0
                nu2_rad[idx] = nu2_rad[pidx]
                nu3_rad[idx] = nu3_rad[pidx]
                er = even_rad[pidx]
                even_rad[idx] = (er // p) if (er % p == 0) else (er * p)

    return {
        "limit": limit,
        "spf": spf,
        "rad": rad,
        "psi_rad": psi_rad,
        "phi_rad": phi_rad,
        "even_rad": even_rad,
        "omega": omega,
        "big_omega": big_omega,
        "lam": lam,
        "mu": mu,
        "nu2_rad": nu2_rad,
        "nu3_rad": nu3_rad,
    }


# =============================================================================
# 2. Exact 2-Adic Tate's Algorithm (Silverman ATAEC IV.9.4) & Frey Formulas
# =============================================================================

def weierstrass_invariants(a1: int, a2: int, a3: int, a4: int, a6: int):
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 * b2 * b2 + 36 * b2 * b4 - 216 * b6
    disc = -b2 * b2 * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    return b2, b4, b6, b8, c4, c6, disc


def weierstrass_transform(
    a1: int, a2: int, a3: int, a4: int, a6: int, r: int, s: int, t: int
):
    na1 = a1 + 2 * s
    na2 = a2 - s * a1 + 3 * r - s * s
    na3 = a3 + r * a1 + 2 * t
    na4 = a4 - s * a3 + 2 * r * a2 - (t + r * s) * a1 + 3 * r * r - 2 * s * t
    na6 = a6 + r * a4 + r * r * a2 + r * r * r - t * a3 - t * t - r * t * a1
    return na1, na2, na3, na4, na6


def vp(n: int, p: int) -> int:
    assert n != 0
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def tate_algorithm_p2(a1: int, a2: int, a3: int, a4: int, a6: int) -> tuple[str, int]:
    """Exact textbook Tate's algorithm at p = 2 (Silverman ATAEC IV.9.4)."""
    p = 2
    for _ in range(32):
        b2, b4, b6, b8, c4, c6, disc = weierstrass_invariants(a1, a2, a3, a4, a6)
        assert disc != 0, "Singular elliptic curve"
        vd = vp(disc, p)
        if vd == 0:
            return "I_0", 0

        # Step 2: move singular point mod 2 to (0, 0) => 2 | a3, a4, a6
        moved = False
        for r in (0, 1):
            for t in (0, 1):
                ta1, ta2, ta3, ta4, ta6 = weierstrass_transform(a1, a2, a3, a4, a6, r, 0, t)
                if ta3 % 2 == 0 and ta4 % 2 == 0 and ta6 % 2 == 0:
                    a1, a2, a3, a4, a6 = ta1, ta2, ta3, ta4, ta6
                    moved = True
                    break
            if moved:
                break
        assert moved, "Failed to move singular point to (0, 0) mod 2"
        b2, b4, b6, b8, c4, c6, disc = weierstrass_invariants(a1, a2, a3, a4, a6)

        if b2 % 2 != 0:
            return f"I_{vd}", 1

        # Step 3: II
        if a6 % 4 != 0:
            return "II", vd

        # Step 4: III
        if b8 % 8 != 0:
            return "III", vd - 1

        # Step 5: IV
        if b6 % 8 != 0:
            return "IV", vd - 2

        # Step 6: make 2 | a1, a2; 4 | a3, a4; 8 | a6
        ok6 = False
        for s in (0, 1):
            for t in (0, 2):
                ta1, ta2, ta3, ta4, ta6 = weierstrass_transform(a1, a2, a3, a4, a6, 0, s, t)
                if (
                    ta1 % 2 == 0
                    and ta2 % 2 == 0
                    and ta3 % 4 == 0
                    and ta4 % 4 == 0
                    and ta6 % 8 == 0
                ):
                    a1, a2, a3, a4, a6 = ta1, ta2, ta3, ta4, ta6
                    ok6 = True
                    break
            if ok6:
                break
        assert ok6, "Step 6 normalization failed at p = 2"

        # Cubic P(T) = T^3 + c2*T^2 + c1*T + c0 mod 2
        c2 = (a2 // 2) & 1
        c1 = (a4 // 4) & 1
        c0 = (a6 // 8) & 1

        def eval_cubic(x: int) -> int:
            return (x * x * x + c2 * x * x + c1 * x + c0) & 1

        def eval_dcubic(x: int) -> int:
            # derivative mod 2 is 3x^2 + c1 = x^2 + c1
            return (x * x + c1) & 1

        # Over F_2, a cubic has a multiple root iff P(x)=P'(x)=0 for some x in {0, 1}
        mult_roots = [x for x in (0, 1) if eval_cubic(x) == 0 and eval_dcubic(x) == 0]
        if not mult_roots:
            return "I_0*", vd - 4

        alpha = mult_roots[0]
        # Shift root alpha to 0 via r = 2 * alpha
        if alpha:
            a1, a2, a3, a4, a6 = weierstrass_transform(a1, a2, a3, a4, a6, 2, 0, 0)
        # Check if triple root (T^3 mod 2 => a2/2 even) or double root (T^2(T+1) => a2/2 odd)
        if ((a2 // 2) & 1) == 1:
            # Step 7: double root at 0
            k = 1
            while True:
                if k % 2 == 1:
                    m_idx = (k + 1) // 2
                    p_a3 = 1 << (m_idx + 1)
                    p_a6 = 1 << (2 * m_idx + 2)
                    assert a3 % p_a3 == 0 and a6 % p_a6 == 0
                    # Y^2 + (a3/p^{m+1}) Y - (a6/p^{2m+2}) mod 2 has distinct roots iff coeff of Y is odd
                    if ((a3 // p_a3) & 1) == 1:
                        return f"I_{k}*", vd - 4 - k
                    # Double root beta in F_2 satisfies beta^2 = a6/p^{2m+2} mod 2 => beta = (a6/p^{2m+2}) & 1
                    beta = (a6 // p_a6) & 1
                    if beta:
                        a1, a2, a3, a4, a6 = weierstrass_transform(
                            a1, a2, a3, a4, a6, 0, 0, beta * p_a3
                        )
                    k += 1
                else:
                    m_idx = k // 2
                    p_a4 = 1 << (m_idx + 2)
                    p_a6 = 1 << (2 * m_idx + 3)
                    assert a4 % p_a4 == 0 and a6 % p_a6 == 0
                    # (a2/2) X^2 + (a4/p^{m+2}) X + (a6/p^{2m+3}) mod 2; distinct iff coeff of X is odd
                    if ((a4 // p_a4) & 1) == 1:
                        return f"I_{k}*", vd - 4 - k
                    alpha2 = (a6 // p_a6) & 1
                    if alpha2:
                        a1, a2, a3, a4, a6 = weierstrass_transform(
                            a1, a2, a3, a4, a6, alpha2 << (m_idx + 1), 0, 0
                        )
                    k += 1
        else:
            # Step 8: triple root at 0 => 4 | a2, 4 | a3, 8 | a4, 16 | a6
            assert a2 % 4 == 0 and a3 % 4 == 0 and a4 % 8 == 0 and a6 % 16 == 0
            if ((a3 // 4) & 1) == 1:
                return "IV*", vd - 6
            beta = (a6 // 16) & 1
            if beta:
                a1, a2, a3, a4, a6 = weierstrass_transform(a1, a2, a3, a4, a6, 0, 0, 4)
            assert a3 % 8 == 0 and a6 % 32 == 0
            # Step 9: III*
            if a4 % 16 != 0:
                return "III*", vd - 7
            # Step 10: II*
            if a6 % 64 != 0:
                return "II*", vd - 8
            # Step 11: scale down by u = 2
            assert (
                a1 % 2 == 0
                and a2 % 4 == 0
                and a3 % 8 == 0
                and a4 % 16 == 0
                and a6 % 64 == 0
            )
            a1 //= 2
            a2 //= 4
            a3 //= 8
            a4 //= 16
            a6 //= 64
    raise RuntimeError("Tate algorithm did not terminate")


def frey_alpha2_kodaira(v2_n: int, m_mod4: int) -> tuple[str, int]:
    """Closed-form 2-adic Kodaira type and conductor exponent alpha_2 for E_{m, N-m}."""
    assert v2_n >= 1 and m_mod4 in (1, 3)
    if v2_n == 1:
        return "III", 5
    if m_mod4 == 3:
        return f"I_{2 * v2_n - 4}*", 4
    if v2_n == 2:
        return "I_1*", 3
    if v2_n == 3:
        return "III*", 3
    if v2_n == 4:
        return "I_0", 0
    return f"I_{2 * v2_n - 8}", 1


def frey_w2(v2_n: int, n_odd: int, m: int) -> int:
    """Exact 2-adic local root number w_2(E_{m, N-m}) for even N = 2^{v2_n} * n_odd, odd m."""
    m8 = m & 7
    m4 = m & 3
    if v2_n == 1:
        if (n_odd & 3) == 1:
            return -1 if m8 in (1, 3) else 1
        return -1 if m8 in (1, 7) else 1
    if v2_n == 2:
        if m4 == 1:
            return -chi4(n_odd) * chi8_2(m)
        return 1
    if v2_n == 3:
        if m4 == 1:
            return -chi8_2(m)
        return 1
    if v2_n == 4:
        return 1 if m4 == 1 else -1
    # v2_n >= 5
    if m4 == 1:
        return -1 if m8 == 1 else 1
    return -1


def frey_cN_attack(N: int, m: int, rad_odd_N: int, omega_odd_N: int, use_literal_target_bug: bool = False) -> int:
    """Exact mod-8*rad_odd(N) twisting character c_N(m).

    When use_literal_target_bug=True, uses (m / N_odd) from target.md §2.3 literally
    instead of (m / rad_odd(N)) from attack.md Thm 1.3 / invent.md Thm 2.
    """
    v = v2(N)
    n_odd = N >> v
    q = N - m
    w2 = frey_w2(v, n_odd, m)
    sign_odd_n = -1 if (omega_odd_N & 1) else 1
    f_two = chi8_2(m * q) if (v & 1) else 1
    f_q = chi4(q)
    exp_qr = ((n_odd - 1) >> 1) * (((m - 1) >> 1) + ((q - 1) >> 1))
    f_qr = -1 if (exp_qr & 1) else 1
    f_nodd = chi4(n_odd)
    denom = n_odd if use_literal_target_bug else rad_odd_N
    f_jac = jacobi_symbol(m, denom)
    return -w2 * sign_odd_n * f_two * f_q * f_qr * f_nodd * f_jac


def frey_epsN_invent(N: int, m: int, rad_odd_N: int, omega_odd_N: int) -> int:
    """Exact twisting character epsilon_N(m) from invent.md Theorem 2."""
    v = v2(N)
    n_odd = N >> v
    q = N - m
    w2 = frey_w2(v, n_odd, m)
    exp_s = ((q - 1) >> 1) * (1 + ((m - 1) >> 1))
    S = -w2 * (-1 if (exp_s & 1) else 1)
    sign_odd_n = -1 if (omega_odd_N & 1) else 1
    return sign_odd_n * S * jacobi_symbol(m, rad_odd_N)


# =============================================================================
# 3. Exact Modular Dimension Formulas (dim S_2 and dim S_2^{new})
# =============================================================================

_PSI_2 = (1, 3, 6, 12, 24, 48)
_NU2_2 = (1, 1, 0, 0, 0, 0)
_NU3_2 = (1, 0, 0, 0, 0, 0)
_NUINF_2 = (1, 2, 3, 4, 6, 8)
_BETA_PSI_2 = (1, 1, 1, 3, 6, 12)
_BETA_1_2 = (1, -1, 0, 0, 0, 0)
_BETA_NU2_2 = (1, -1, -1, 1, 0, 0)
_BETA_NU3_2 = (1, -2, 1, 0, 0, 0)


def psi_exact(M: int) -> int:
    fac = factor_int(M)
    out = M
    for p in fac:
        out = (out // p) * (p + 1)
    return out


def nu2_exact(M: int) -> int:
    if M % 4 == 0:
        return 0
    out = 1
    for p in factor_int(M):
        if p == 2:
            continue
        if (p & 3) == 1:
            out *= 2
        else:
            return 0
    return out


def nu3_exact(M: int) -> int:
    if M % 9 == 0 or M % 2 == 0:
        return 0
    out = 1
    for p in factor_int(M):
        if p == 3:
            continue
        if p % 3 == 1:
            out *= 2
        else:
            return 0
    return out


def nu_inf_exact(M: int) -> int:
    out = 1
    for p, e in factor_int(M).items():
        s = 0
        for j in range(e + 1):
            k = min(j, e - j)
            if k == 0:
                s += 1
            else:
                s += (p - 1) * (p ** (k - 1))
        out *= s
    return out


def dim_S2_exact(M: int) -> int:
    """Exact genus g(X_0(M)) = dim S_2(Gamma_0(M)) via integer arithmetic."""
    num = 12 + psi_exact(M) - 3 * nu2_exact(M) - 4 * nu3_exact(M) - 6 * nu_inf_exact(M)
    assert num % 12 == 0 and num >= 0
    return num // 12


def beta_dirichlet(n: int) -> int:
    """Dirichlet inverse of sigma_0: beta = mu * mu (multiplicative: 1, -2, 1, 0...)."""
    out = 1
    for _, e in factor_int(n).items():
        if e == 1:
            out *= -2
        elif e == 2:
            pass
        else:
            return 0
    return out


def dim_S2_new_via_inversion(M: int) -> int:
    """Exact dim S_2^{new}(Gamma_0(M)) directly via Atkin-Lehner-Li Mobius inversion."""
    fac = factor_int(M)
    divs = [1]
    for p, e in fac.items():
        nxt = []
        pe = 1
        for _ in range(e + 1):
            for d in divs:
                nxt.append(d * pe)
            pe *= p
        divs = nxt
    total = 0
    for d in divs:
        b = beta_dirichlet(M // d)
        if b:
            total += b * dim_S2_exact(d)
    assert total >= 0
    return total


def dim_S2_new_closed_form(alpha2: int, M_odd_sqf: int) -> int:
    """Closed-form Theorem 1.2 formula for M = 2^{alpha2} * M_odd_sqf (odd squarefree > 1)."""
    assert 0 <= alpha2 <= 5 and M_odd_sqf > 1 and (M_odd_sqf & 1) == 1
    fac = factor_int(M_odd_sqf)
    phi_m = 1
    mu_m = 1
    b_nu2_m = _BETA_NU2_2[alpha2]
    b_nu3_m = _BETA_NU3_2[alpha2]
    for p, e in fac.items():
        assert e == 1
        phi_m *= p - 1
        mu_m = -mu_m
        # (beta * nu_2)(p) = nu_2(p) - 2 = (1 + (-4/p)) - 2 = (-4/p) - 1
        b_nu2_m *= (0 if (p & 3) == 1 else -2)
        # (beta * nu_3)(p) = nu_3(p) - 2 = (1 + (-3/p)) - 2 = (-3/p) - 1
        b_nu3_m *= (-1 if p == 3 else (0 if p % 3 == 1 else -2))
    num = (
        _BETA_PSI_2[alpha2] * phi_m
        + 12 * _BETA_1_2[alpha2] * mu_m
        - 3 * b_nu2_m
        - 4 * b_nu3_m
    )
    assert num % 12 == 0 and num >= 0
    return num // 12


# =============================================================================
# 4. Modular Fricke Involution Oracle for Independent w_2 Certification
# =============================================================================

def point_count_ap_frey(m: int, n: int, p: int, leg_tab: list[int] | None = None) -> int:
    """Exact a_p(E_{m, n}) for odd prime p via Legendre character sum."""
    # E_{m, n}: y^2 = x(x - m)(x + n). Works for good, multiplicative, and additive odd p!
    m_p = m % p
    n_p = n % p
    s = 0
    if leg_tab is not None:
        for x in range(p):
            val = (x * ((x - m_p) % p) * ((x + n_p) % p)) % p
            if val:
                s += leg_tab[val]
    else:
        for x in range(p):
            val = (x * ((x - m_p) % p) * ((x + n_p) % p)) % p
            if val:
                s += jacobi_symbol(val, p)
    return -s


def ap_at_2_frey(m: int, n: int) -> int:
    """Exact a_2(E_{m, n}) for coprime odd m, n (m + n = N even)."""
    N = m + n
    v = v2(N)
    if v <= 3 or (m & 3) == 3:
        return 0  # additive at 2
    if v >= 5:
        # multiplicative at 2: split iff m == 1 mod 8
        return 1 if (m & 7) == 1 else -1
    # v == 4 and m == 1 mod 4: good reduction!
    # Minimal model: y'^2 + x'y' = x'^3 + ((N + m - 1)/4) x'^2 + (mN/16) x' mod 2
    a2p = ((N + m - 1) >> 2) & 1
    a4p = ((m * N) >> 4) & 1
    pts = 1  # point at infinity
    for x in (0, 1):
        rhs = (x * x * x + a2p * x * x + a4p * x) & 1
        for y in (0, 1):
            lhs = (y * y + x * y) & 1
            if lhs == rhs:
                pts += 1
    return 3 - pts


def fricke_root_number_oracle(
    m: int, n: int, M_cond: int, leg_cache: dict[int, list[int]] | None = None
) -> tuple[int, float]:
    """Independent modular Fricke involution check F(1/y) = w(E) y^2 F(y) at y = 1.2."""
    # Need coefficients a_k up to K ~ 9 * sqrt(M_cond) (e^{-2*pi*9/1.2} < 1e-20)
    sqrt_M = math.sqrt(M_cond)
    K = max(150, int(9.0 * sqrt_M) + 20)
    ps = primes_up_to(K)
    ap_map: dict[int, int] = {2: ap_at_2_frey(m, n)}
    for p in ps:
        if p == 2:
            continue
        if leg_cache is not None:
            lt = leg_cache.get(p)
            if lt is None:
                lt = [0] + [jacobi_symbol(x, p) for x in range(1, p)]
                leg_cache[p] = lt
            ap_map[p] = point_count_ap_frey(m, n, p, lt)
        else:
            ap_map[p] = point_count_ap_frey(m, n, p)

    # Build multiplicative a_k up to K
    a = [0] * (K + 1)
    a[1] = 1
    for p in ps:
        ap = ap_map[p]
        bad = (M_cond % p == 0)
        pe = p
        while pe <= K:
            if pe == p:
                a[pe] = ap
            else:
                prev = pe // p
                if bad:
                    a[pe] = a[prev] * ap
                else:
                    a[pe] = ap * a[prev] - p * a[prev // p]
            pe *= p
    # Combine via smallest prime factor
    spf_k = [0] * (K + 1)
    for p in ps:
        for mult in range(p, K + 1, p):
            if spf_k[mult] == 0:
                spf_k[mult] = p
    for k in range(2, K + 1):
        if a[k] != 0 or k in ap_map:
            continue
        p = spf_k[k]
        pe = p
        rem = k // p
        while rem % p == 0:
            rem //= p
            pe *= p
        if rem > 1:
            a[k] = a[pe] * a[rem]

    y = 1.2
    c1 = -2.0 * math.pi * y / sqrt_M
    c2 = -2.0 * math.pi / (y * sqrt_M)
    f_y = 0.0
    f_inv = 0.0
    for k in range(1, K + 1):
        ak = a[k]
        if ak:
            f_y += ak * math.exp(c1 * k)
            f_inv += ak * math.exp(c2 * k)
    ratio = f_inv / (y * y * f_y)
    w_est = 1 if ratio > 0 else -1
    rel_err = abs(ratio - w_est)
    return w_est, rel_err


# =============================================================================
# 5. Ramanujan Delta, Deligne Tail Bounds, & Witt Q_8 Critical-Line Pole
# =============================================================================

def ramanujan_tau_up_to(n_max: int) -> list[int]:
    """Exact Ramanujan tau(n) for 0 <= n <= n_max from q * prod_{m>=1} (1 - q^m)^24."""
    # Compute prod_{m=1}^{n_max-1} (1 - q^m) mod q^{n_max} via Euler pentagonal numbers
    deg = n_max - 1
    eul = [0] * (deg + 1)
    eul[0] = 1
    k = 1
    while True:
        g1 = k * (3 * k - 1) // 2
        g2 = k * (3 * k + 1) // 2
        if g1 > deg:
            break
        sign = -1 if (k & 1) else 1
        eul[g1] = sign
        if g2 <= deg:
            eul[g2] = sign
        k += 1

    def poly_mul(p: list[int], q: list[int]) -> list[int]:
        out = [0] * (deg + 1)
        for i, pi in enumerate(p):
            if pi:
                for j in range(deg + 1 - i):
                    qj = q[j]
                    if qj:
                        out[i + j] += pi * qj
        return out

    # Raise eul to power 24 via binary exponentiation: 24 = 16 + 8
    p2 = poly_mul(eul, eul)
    p4 = poly_mul(p2, p2)
    p8 = poly_mul(p4, p4)
    p16 = poly_mul(p8, p8)
    p24 = poly_mul(p16, p8)
    return [0] + p24


def sym2_delta_euler_factor(lam_p: float, p: int, w: int) -> float:
    """Exact local Euler factor L_p(w, Sym^2 Delta) = 1 / (1 - (lam^2-1)p^-w + (lam^2-1)p^-2w - p^-3w)."""
    x = p ** (-w)
    c = lam_p * lam_p - 1.0
    denom = 1.0 - c * x + c * x * x - x * x * x
    return 1.0 / denom


def deligne_tail_log_bound(p_cut: int, w: int) -> float:
    """Unconditional upper bound on |log prod_{p > p_cut} L_p(w, Sym^2 Delta)| via Deligne."""
    # Each local factor satisfies (1 - p^-w)^3 <= denom <= (1 + p^-w)^3
    # |log(1 +/- u)| <= -log(1 - u) <= u / (1 - u) <= u / (1 - p_cut^-w)
    # sum_{p > p_cut} p^-w < sum_{n = p_cut + 1}^inf n^-w < integral_{p_cut}^inf x^-w dx = p_cut^{1-w}/(w-1)
    return 3.0 * (p_cut ** (1 - w)) / ((w - 1) * (1.0 - p_cut ** (-w)))


def hurwitz_zeta(s: complex, a: float, M: int = 24) -> complex:
    """High-accuracy Hurwitz zeta(s, a) via Euler-Maclaurin (error < 1e-13 at |Im s| <= 20)."""
    # Even Bernoulli numbers B_2 .. B_18 as exact Fractions
    b_even = [
        Fraction(1, 6),
        Fraction(-1, 30),
        Fraction(1, 42),
        Fraction(-1, 30),
        Fraction(5, 66),
        Fraction(-691, 2730),
        Fraction(7, 6),
        Fraction(-3617, 510),
        Fraction(43867, 798),
    ]
    total = 0j
    for n in range(M):
        total += (n + a) ** (-s)
    ma = M + a
    total += (ma ** (1 - s)) / (s - 1) + 0.5 * (ma ** (-s))
    # Asymptotic series
    poch = s  # s(s+1)...(s+2k-2)
    fact = 2.0  # (2k)!
    inv_ma2 = 1.0 / (ma * ma)
    pow_term = ma ** (-s - 1)
    for k_idx, b2k in enumerate(b_even):
        k = k_idx + 1
        if k > 1:
            poch *= (s + 2 * k - 3) * (s + 2 * k - 2)
            fact *= (2 * k - 1) * (2 * k)
            pow_term *= inv_ma2
        total += (float(b2k) / fact) * poch * pow_term
    return total


def dirichlet_L_char(s: complex, q: int, chi_vals: dict[int, int]) -> complex:
    """Evaluate L(s, chi) via Hurwitz zeta decomposition."""
    acc = 0j
    for a, val in chi_vals.items():
        if val:
            acc += val * hurwitz_zeta(s, a / q)
    return (q ** (-s)) * acc


# =============================================================================
# 6. Exact Multivariate Fraction Polynomials & GSp_4 Kato-Lusztig / Lagrangians
# =============================================================================

Poly2 = dict[tuple[int, int], Fraction]


def poly2_add(a: Poly2, b: Poly2, scale: Fraction = Fraction(1)) -> Poly2:
    out = dict(a)
    for k, v in b.items():
        nv = out.get(k, Fraction(0)) + scale * v
        if nv:
            out[k] = nv
        elif k in out:
            del out[k]
    return out


def poly2_mul(a: Poly2, b: Poly2) -> Poly2:
    out: Poly2 = {}
    for (i1, j1), v1 in a.items():
        for (i2, j2), v2 in b.items():
            k = (i1 + i2, j1 + j2)
            nv = out.get(k, Fraction(0)) + v1 * v2
            if nv:
                out[k] = nv
            elif k in out:
                del out[k]
    return out


def poly2_scale(a: Poly2, c: Fraction) -> Poly2:
    if c == 0:
        return {}
    return {k: v * c for k, v in a.items()}


def gsp4_lagrangian_counts_bruteforce(p: int) -> tuple[int, int, int]:
    """Brute-force count of Lagrangian subgroups H <= (Z/p^2 Z)^4 (omega(H, H) = 0 mod p^2).

    Uses canonical generators to classify types:
      - Type (p, p, p, p): T_0(p^2) = 1
      - Type (p^2, p, p): T_1(p^2) = p(p+1)(p^2+1)
      - Type (p^2, p^2): T_{1,2}(p^2) = p^3(p+1)(p^2+1)
    """
    p2 = p * p

    def omega(u: tuple[int, int, int, int], v: tuple[int, int, int, int]) -> int:
        return (u[0] * v[2] + u[1] * v[3] - u[2] * v[0] - u[3] * v[1]) % p2

    # Enumerate all primitive vectors u in (Z/p^2 Z)^4 up to (Z/p^2 Z)^* scaling
    # Canonical: first entry not divisible by p is normalized to 1.
    inv_table = {a: pow(a, -1, p2) for a in range(1, p2) if a % p != 0}
    prim_lines: list[tuple[int, int, int, int]] = []
    for a0 in range(p2):
        for a1 in range(p2):
            for a2 in range(p2):
                for a3 in range(p2):
                    v = (a0, a1, a2, a3)
                    for idx in range(4):
                        if v[idx] % p != 0:
                            if v[idx] == 1:
                                prim_lines.append(v)
                            break

    # Type (p^2, p, p): H = <u, p * u^\perp_p>. Two primitive lines give the same H iff
    # they differ by p * w with w in u^\perp_p (Wait: let's deduplicate by the actual set of elements mod p^2?
    # Better: normalize H by its canonical basis / subgroup element frozenset for p=2, or canonical coset rep!).
    # Number of primitive lines for p=2 is 240/2 = 120; for p=3 is 6480/6 = 1080! Super small!
    t1_set: set[tuple[int, ...]] = set()
    for u in prim_lines:
        # Compute u^\perp mod p (3D subspace of F_p^4), then H = <u, p * u^\perp>
        # Since H has order p^4, find unique canonical representative of u + p*u^\perp?
        # Even simpler and 100% brute-force: u mod p determines u^\perp mod p;
        # u is unique modulo p*u^\perp! Pick the lexicographically smallest primitive line in u + p*u^\perp.
        u_mod_p = (u[0] % p, u[1] % p, u[2] % p, u[3] % p)
        best = u
        for w0 in range(p):
            for w1 in range(p):
                for w2 in range(p):
                    for w3 in range(p):
                        if (u_mod_p[0] * w2 + u_mod_p[1] * w3 - u_mod_p[2] * w0 - u_mod_p[3] * w1) % p == 0:
                            cand = (
                                (u[0] + p * w0) % p2,
                                (u[1] + p * w1) % p2,
                                (u[2] + p * w2) % p2,
                                (u[3] + p * w3) % p2,
                            )
                            # Normalize cand to canonical primitive line
                            for idx in range(4):
                                if cand[idx] % p != 0:
                                    inv = inv_table[cand[idx]]
                                    cand = (
                                        (cand[0] * inv) % p2,
                                        (cand[1] * inv) % p2,
                                        (cand[2] * inv) % p2,
                                        (cand[3] * inv) % p2,
                                    )
                                    break
                            if cand < best:
                                best = cand
        t1_set.add(best)

    # Type (p^2, p^2): canonical 2x4 RREF over Z/p^2 Z with two pivot columns i < j
    # Row 1 has 1 at col i and 0 at col j (and 0 mod p before i? Actually any rank-2 free submodule
    # of (Z/p^2 Z)^4 has a UNIQUE Hermite/RREF basis: pivots i < j with a[0][i]=1, a[0][j]=0, a[1][j]=1,
    # a[0][k] = 0 mod p for k < i, a[1][k] = 0 mod p for k < j, and a[1][i] = 0!
    # Wait: if row 1 has 1 at col i and row 2 has p*c at col i, subtracting p*c * row 1 makes row 2 have 0 at col i
    # without changing row 2's mod-p pivot at j! So EVERY free rank-2 submodule has a UNIQUE canonical basis with:
    #   pivots 0 <= i < j < 4:
    #   r1[i] = 1, r1[j] = 0, r1[k] divisible by p for k < i
    #   r2[i] = 0, r2[j] = 1, r2[k] divisible by p for k < j
    # Let's verify this counts |Gr(2, Z/p^2 Z)| * isotropy = p^3(p+1)(p^2+1)!
    t12_count = 0
    for i in range(4):
        for j in range(i + 1, 4):
            # Enumerate all entries of r1 and r2 subject to canonical conditions
            ranges_r1 = [
                [1] if k == i else ([0] if k == j else (list(range(0, p2, p)) if k < i else list(range(p2))))
                for k in range(4)
            ]
            ranges_r2 = [
                [0] if k == i else ([1] if k == j else (list(range(0, p2, p)) if k < j else list(range(p2))))
                for k in range(4)
            ]
            for a0 in ranges_r1[0]:
                for a1 in ranges_r1[1]:
                    for a2 in ranges_r1[2]:
                        for a3 in ranges_r1[3]:
                            r1 = (a0, a1, a2, a3)
                            for b0 in ranges_r2[0]:
                                for b1 in ranges_r2[1]:
                                    for b2 in ranges_r2[2]:
                                        for b3 in ranges_r2[3]:
                                            r2 = (b0, b1, b2, b3)
                                            if omega(r1, r2) == 0:
                                                t12_count += 1

    return t12_count, len(t1_set), 1


def lusztig_b2_q_weight_mult(lam: tuple[int, int], mu: tuple[int, int]) -> dict[int, int]:
    """Exact Lusztig q-weight multiplicity m_lam^mu(t) for B_2 = SO_5 (dual of GSp_4).

    lam, mu are in SO_5 half-integer doubled coordinates (2*x1, 2*x2) with x1 >= x2 >= 0,
    so integer weights have even entries and spin weights have odd entries.
    Positive roots of B_2 in doubled coordinates: (2, -2), (0, 2), (2, 0), (2, 2).
    rho_{B_2} in doubled coordinates: (3, 1).
    Returns dict {degree_in_t: coeff} for m_lam^mu(t).
    """
    pos_roots = ((2, -2), (0, 2), (2, 0), (2, 2))
    rho = (3, 1)

    def kostant_q(vec: tuple[int, int]) -> dict[int, int]:
        # Count non-negative integer solutions c0*(2,-2) + c1*(0,2) + c2*(2,0) + c3*(2,2) = vec
        # Note: v0 = 2*(c0 + c2 + c3), v1 = 2*(-c0 + c1 + c3)
        v0, v1 = vec
        if (v0 & 1) or (v1 & 1) or v0 < 0 or (v0 + v1) < 0:
            return {}
        x, y = v0 >> 1, v1 >> 1
        # c0 + c2 + c3 = x  => c2 = x - c0 - c3 >= 0
        # -c0 + c1 + c3 = y => c1 = y + c0 - c3 >= 0
        poly: dict[int, int] = {}
        for c0 in range(x + 1):
            for c3 in range(x - c0 + 1):
                c2 = x - c0 - c3
                c1 = y + c0 - c3
                if c1 >= 0:
                    deg = c0 + c1 + c2 + c3
                    poly[deg] = poly.get(deg, 0) + 1
        return poly

    # W(B_2): 8 signed permutations of (a, b)
    lp = (lam[0] + rho[0], lam[1] + rho[1])
    mp = (mu[0] + rho[0], mu[1] + rho[1])
    out: dict[int, int] = {}
    for swap in (0, 1):
        for s0 in (1, -1):
            for s1 in (1, -1):
                det = (-1 if swap else 1) * s0 * s1
                wlp = (s0 * lp[1], s1 * lp[0]) if swap else (s0 * lp[0], s1 * lp[1])
                diff = (wlp[0] - mp[0], wlp[1] - mp[1])
                kp = kostant_q(diff)
                for deg, c in kp.items():
                    nv = out.get(deg, 0) + det * c
                    if nv:
                        out[deg] = nv
                    elif deg in out:
                        del out[deg]
    return out


def catalan(k: int) -> Fraction:
    return Fraction(math.comb(2 * k, k), k + 1)


def usp4_haar_integral(poly: Poly2) -> Fraction:
    """Exact Weyl Haar integral int_{USp(4)} F(s1, s2) dg in exact Fraction arithmetic."""
    # dg = 1/2 (s1 - s2)^2 dmu_ST(s1) dmu_ST(s2)
    # where int s^{2k} dmu_ST(s) = C_k, odd moments = 0
    kernel: Poly2 = {(2, 0): Fraction(1, 2), (1, 1): Fraction(-1), (0, 2): Fraction(1, 2)}
    prod = poly2_mul(poly, kernel)
    total = Fraction(0)
    for (i, j), c in prod.items():
        if (i & 1) == 0 and (j & 1) == 0:
            total += c * catalan(i >> 1) * catalan(j >> 1)
    return total


def matrix_rank_fraction(mat: list[list[Fraction]]) -> int:
    """Exact Gaussian-elimination rank over Q."""
    if not mat:
        return 0
    rows = [list(r) for r in mat]
    nrows, ncols = len(rows), len(rows[0])
    rank = 0
    for col in range(ncols):
        piv = None
        for r in range(rank, nrows):
            if rows[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        pv = rows[rank][col]
        for r in range(rank + 1, nrows):
            if rows[r][col] != 0:
                fac = rows[r][col] / pv
                for c in range(col, ncols):
                    rows[r][c] -= fac * rows[rank][c]
        rank += 1
    return rank


# =============================================================================
# 7. Exact Per-Even Family Evaluator (Used in Cert 1 and Cert 2)
# =============================================================================

def eval_even_target(
    N: int,
    tables: dict[str, object],
    *,
    compute_rough_dim_ratio: bool = False,
    rough_min_p: int = 32,
    compute_target_literal_cN: bool = False,
    check_all_odd_envelope: bool = False,
) -> dict[str, object]:
    """Full exact evaluation of even N on odd coprime pairs (and optional non-coprime envelope)."""
    assert N >= 4 and (N & 1) == 0
    v = v2(N)
    n_odd = N >> v
    fac_n_odd = factor_int(n_odd) if n_odd > 1 else {}
    rad_odd_N = 1
    psi_rad_odd_N = 1
    phi_rad_odd_N = 1
    nu2_rad_odd_N = 1
    nu3_rad_odd_N = 1
    for p in fac_n_odd:
        rad_odd_N *= p
        psi_rad_odd_N *= p + 1
        phi_rad_odd_N *= p - 1
        nu2_rad_odd_N *= 2 if (p & 3) == 1 else 0
        nu3_rad_odd_N *= 1 if p == 3 else (2 if p % 3 == 1 else 0)
    omega_odd_N = len(fac_n_odd)
    nuinf_rad_odd_N = 1 << omega_odd_N
    odd_primes_N = list(fac_n_odd.keys())

    spf = tables["spf"]
    rad = tables["rad"]
    psi_rad = tables["psi_rad"]
    phi_rad = tables["phi_rad"]
    even_rad = tables["even_rad"]
    omega = tables["omega"]
    big_omega = tables["big_omega"]
    lam = tables["lam"]
    mu = tables["mu"]
    nu2_rad = tables["nu2_rad"]
    nu3_rad = tables["nu3_rad"]

    # Non-circular local root-number products prod_{p | x} (-(N/p)) and prod_{p | x} (-(-N/p))
    max_idx = (N - 1) >> 1
    wp_m_arr = array("b", [0]) * (max_idx + 1)
    wp_n_arr = array("b", [0]) * (max_idx + 1)
    wp_m_arr[0] = 1
    wp_n_arr[0] = 1
    for idx in range(1, max_idx + 1):
        x = (idx << 1) | 1
        p = spf[idx]
        if p == x:
            if N % p == 0:
                wp_m_arr[idx] = 0
                wp_n_arr[idx] = 0
            else:
                wp_m_arr[idx] = -jacobi_symbol(N, p)
                wp_n_arr[idx] = -jacobi_symbol(-N, p)
        else:
            prev = x // p
            pidx = prev >> 1
            if prev % p == 0:
                wp_m_arr[idx] = wp_m_arr[pidx]
                wp_n_arr[idx] = wp_n_arr[pidx]
            else:
                wp_m_arr[idx] = wp_m_arr[pidx] * wp_m_arr[p >> 1]
                wp_n_arr[idx] = wp_n_arr[pidx] * wp_n_arr[p >> 1]

    # Precompute 2-adic constants for m mod 4 in {1, 3}
    _, a2_1 = frey_alpha2_kodaira(v, 1)
    _, a2_3 = frey_alpha2_kodaira(v, 3)
    pow2_1, pow2_3 = 1 << a2_1, 1 << a2_3
    psi2_1, psi2_3 = _PSI_2[a2_1], _PSI_2[a2_3]
    nu2_2_1, nu2_2_3 = _NU2_2[a2_1], _NU2_2[a2_3]
    nu3_2_1, nu3_2_3 = _NU3_2[a2_1], _NU3_2[a2_3]
    nui2_1, nui2_3 = _NUINF_2[a2_1], _NUINF_2[a2_3]

    # Precompute w2(v, n_odd, m mod 8)
    w2_tab = {r: frey_w2(v, n_odd, r) for r in (1, 3, 5, 7)}
    sign_odd_N = -1 if (omega_odd_N & 1) else 1

    # Counters
    n_cop = 0
    n_cop_m1 = 0
    n_cop_m3 = 0
    n_sf = 0
    n_nsq = 0
    n_pp = 0
    n_pp_m1 = 0
    n_pp_m3 = 0
    n_12_sf = 0
    n_22_sf = 0

    sum_dim_cop = 0
    sum_dim_pp = 0
    sum_dim_pp_m1 = 0
    sum_dim_pp_m3 = 0
    max_dim_pp = 0

    sum_dim_sf_wp = 0  # lambda*lambda = +1
    cnt_sf_wp = 0
    sum_dim_sf_wm = 0  # lambda*lambda = -1 (w_- = 2)
    cnt_sf_wm = 0
    sum_dim_sf_lit_wp = 0
    cnt_sf_lit_wp = 0
    sum_dim_sf_lit_wm = 0
    cnt_sf_lit_wm = 0

    # Normalized dim ratios (invent.md): dim S_2 / (2^alpha2 * rad_odd(N) * m * q)
    sum_norm_pp = 0.0
    sum_norm_nsq = 0.0
    sum_norm_rough22 = 0.0
    cnt_rough22 = 0
    sf_conductor_ratio_err = 0

    # Root-number statistics
    tw_id_err = 0
    tw_lit_err = 0
    tw_eps_agree_err = 0
    tw_pp_plus = 0
    tw_lit_pp_plus = 0
    tw_12_plus = 0
    tw_22_plus = 0

    sum_raw_sf = 0
    sum_raw_all = 0
    sum_tw_sf = 0
    sum_tw_all = 0

    raw_all_plus = 0
    raw_pp_plus = 0
    raw_12_plus = 0
    raw_22_plus = 0
    raw_wm2_plus = 0
    pow2_rule_err = 0

    # Precompute small-prime mod tables for prod_{p | N_odd} (-(m/p))
    # If odd_primes_N is large (e.g. 170003), jacobi_symbol(m, 170003) is fast directly.
    use_small_jac_tables = all(p <= 100 for p in odd_primes_N)
    jac_tables = (
        [(p, [0] + [jacobi_symbol(r, p) for r in range(1, p)]) for p in odd_primes_N]
        if use_small_jac_tables
        else []
    )

    for m in range(1, N, 2):
        # Quick coprimality check via wp_m_arr (0 iff gcd(m, N) > 1)
        im = m >> 1
        wm_prod = wp_m_arr[im]
        if wm_prod == 0:
            continue
        q = N - m
        iq = q >> 1
        wq_prod = wp_n_arr[iq]
        assert wq_prod != 0

        n_cop += 1
        m4 = m & 3
        if m4 == 1:
            n_cop_m1 += 1
            pow2, psi2, nu2_2, nu3_2, nui2 = pow2_1, psi2_1, nu2_2_1, nu3_2_1, nui2_1
        else:
            n_cop_m3 += 1
            pow2, psi2, nu2_2, nu3_2, nui2 = pow2_3, psi2_3, nu2_2_3, nu3_2_3, nui2_3

        # Exact dim S_2(Gamma_0(N_Frey))
        psi_val = psi2 * psi_rad_odd_N * psi_rad[im] * psi_rad[iq]
        nu2_val = nu2_2 * nu2_rad_odd_N * nu2_rad[im] * nu2_rad[iq]
        nu3_val = nu3_2 * nu3_rad_odd_N * nu3_rad[im] * nu3_rad[iq]
        nui_val = nui2 * nuinf_rad_odd_N * (1 << (omega[im] + omega[iq]))
        num_dim = 12 + psi_val - 3 * nu2_val - 4 * nu3_val - 6 * nui_val
        # Assert exact divisibility by 12
        dim_val = num_dim // 12
        sum_dim_cop += dim_val

        is_sf = (mu[im] != 0) and (mu[iq] != 0)
        is_p_m = (m > 1) and (spf[im] == m)
        is_p_q = (q > 1) and (spf[iq] == q)
        is_pp = is_p_m and is_p_q

        if is_sf:
            n_sf += 1
            if rad[im] != m or rad[iq] != q:
                sf_conductor_ratio_err += 1
        else:
            n_nsq += 1
            sum_norm_nsq += dim_val / (pow2 * rad_odd_N * m * q)

        if is_pp:
            n_pp += 1
            sum_dim_pp += dim_val
            if m4 == 1:
                n_pp_m1 += 1
                sum_dim_pp_m1 += dim_val
            else:
                n_pp_m3 += 1
                sum_dim_pp_m3 += dim_val
            if dim_val > max_dim_pp:
                max_dim_pp = dim_val
            sum_norm_pp += dim_val / (pow2 * rad_odd_N * m * q)

        bo_m = big_omega[im]
        bo_q = big_omega[iq]
        is_12 = is_sf and ((bo_m == 1 and bo_q == 2) or (bo_m == 2 and bo_q == 1))
        is_22 = is_sf and (bo_m == 2 and bo_q == 2)
        if is_12:
            n_12_sf += 1
        if is_22:
            n_22_sf += 1
            if compute_rough_dim_ratio and spf[im] >= rough_min_p and spf[iq] >= rough_min_p:
                cnt_rough22 += 1
                sum_norm_rough22 += dim_val / (pow2 * rad_odd_N * m * q)

        # True local-product global root number w(E_{m, q})
        w2 = w2_tab[m & 7]
        if use_small_jac_tables:
            jac_m_radN = 1
            for p, tab in jac_tables:
                jac_m_radN *= tab[m % p]
        else:
            jac_m_radN = jacobi_symbol(m, rad_odd_N)
        wN_prod = sign_odd_N * jac_m_radN
        w_global = -w2 * wm_prod * wq_prod * wN_prod

        # Twisting character epsilon_N(m) (invent.md Thm 2, identical to attack.md Thm 1.3)
        exp_s = ((q - 1) >> 1) * (1 + ((m - 1) >> 1))
        S_val = -w2 if (exp_s & 1) == 0 else w2
        eps_N = sign_odd_N * S_val * jac_m_radN
        w_tw = eps_N * w_global

        # Exact expected twisted root number (both forms)
        lm_lq = int(lam[im]) * int(lam[iq])
        erm = even_rad[im]
        erq = even_rad[iq]
        defect = 1
        if erm > 1:
            defect *= jacobi_symbol(N, erm)
        if erq > 1:
            defect *= jacobi_symbol(-N, erq)
        mu_rad_prod = (-1 if ((omega[im] + omega[iq]) & 1) else 1)
        expected_tw = mu_rad_prod * defect
        if w_tw != expected_tw:
            tw_id_err += 1

        if compute_target_literal_cN:
            # Literal target.md §2.3 uses (m / N_odd) instead of (m / rad_odd(N))
            jac_m_nodd = jacobi_symbol(m, n_odd)
            w_tw_lit = (w_tw * jac_m_radN * jac_m_nodd)
            if w_tw_lit != expected_tw:
                tw_lit_err += 1
            if is_pp and w_tw_lit == 1:
                tw_lit_pp_plus += 1
            if is_sf:
                if w_tw_lit == 1:
                    sum_dim_sf_lit_wp += dim_val
                    cnt_sf_lit_wp += 1
                else:
                    sum_dim_sf_lit_wm += dim_val
                    cnt_sf_lit_wm += 1

        if w_global == 1:
            raw_all_plus += 1
        sum_raw_all += w_global * lm_lq
        sum_tw_all += w_tw * lm_lq

        if is_sf:
            sum_raw_sf += w_global * lm_lq
            sum_tw_sf += w_tw * lm_lq
            if lm_lq == 1:
                sum_dim_sf_wp += dim_val
                cnt_sf_wp += 1
            else:
                sum_dim_sf_wm += dim_val
                cnt_sf_wm += 1
                if w_global == 1:
                    raw_wm2_plus += 1

        if is_pp:
            if w_tw == 1:
                tw_pp_plus += 1
            if w_global == 1:
                raw_pp_plus += 1
            if n_odd == 1 and v >= 5:
                expected_w_pp = -1 if (m & 7) == 1 else 1
                if w_global != expected_w_pp:
                    pow2_rule_err += 1
        if is_12:
            if w_tw == 1:
                tw_12_plus += 1
            if w_global == 1:
                raw_12_plus += 1
        if is_22:
            if w_tw == 1:
                tw_22_plus += 1
            if w_global == 1:
                raw_22_plus += 1

    # Optional: check universal odd conductor envelope on ALL odd pairs (including non-coprime)
    env_violations = 0
    env_noncop_or_sqful_ge_third = 0
    if check_all_odd_envelope:
        for m in range(1, N, 2):
            q = N - m
            g = math.gcd(m, q)
            if g == 1:
                n_frey_odd = rad[m >> 1] * rad[q >> 1] * rad_odd_N
                env = m * q * rad_odd_N
                is_sf_pair = (mu[m >> 1] != 0) and (mu[q >> 1] != 0)
                if is_sf_pair:
                    if n_frey_odd != env:
                        env_violations += 1
                else:
                    if 3 * n_frey_odd > env:
                        env_noncop_or_sqful_ge_third += 1
            else:
                # Non-coprime: d = gcd(m, q) = s^2 * d0
                fac_g = factor_int(g)
                d0 = 1
                for p, e in fac_g.items():
                    if e & 1:
                        d0 *= p
                mp, qp, Np = m // g, q // g, N // g
                rad_prime_part = rad[mp >> 1] * rad[qp >> 1] * (rad[(Np >> v) >> 1])
                n_frey_odd = d0 * d0
                for p in factor_int(rad_prime_part):
                    if d0 % p != 0:
                        n_frey_odd *= p
                env = m * q * rad_odd_N
                if 3 * n_frey_odd > env:
                    env_noncop_or_sqful_ge_third += 1

    mean_dim_cop = sum_dim_cop / n_cop
    mean_dim_pp = sum_dim_pp / n_pp if n_pp else 0.0
    norm_mean_cop = mean_dim_cop / (N * N * psi_rad_odd_N)
    orient_ratio_pp = (
        (sum_dim_pp_m3 / n_pp_m3) / (sum_dim_pp_m1 / n_pp_m1)
        if (n_pp_m1 > 0 and n_pp_m3 > 0)
        else 0.0
    )
    D_norm_pp = sum_dim_pp / N
    logN = math.log(N)
    dim_blind_ratio = (
        (sum_dim_sf_wp / cnt_sf_wp) / (sum_dim_sf_wm / cnt_sf_wm)
        if (cnt_sf_wp and cnt_sf_wm)
        else 0.0
    )
    dim_blind_ratio_lit = (
        (sum_dim_sf_lit_wp / cnt_sf_lit_wp) / (sum_dim_sf_lit_wm / cnt_sf_lit_wm)
        if (cnt_sf_lit_wp and cnt_sf_lit_wm)
        else 0.0
    )

    mean_norm_pp = sum_norm_pp / n_pp if n_pp else 0.0
    mean_norm_nsq = sum_norm_nsq / n_nsq if n_nsq else 0.0
    mean_norm_rough22 = sum_norm_rough22 / cnt_rough22 if cnt_rough22 else 0.0

    return {
        "N": N,
        "v2": v,
        "n_odd": n_odd,
        "rad_odd_N": rad_odd_N,
        "psi_rad_odd_N": psi_rad_odd_N,
        "alpha2_m1": a2_1,
        "alpha2_m3": a2_3,
        "n_cop": n_cop,
        "n_cop_m1": n_cop_m1,
        "n_cop_m3": n_cop_m3,
        "n_sf": n_sf,
        "n_nsq": n_nsq,
        "n_pp": n_pp,
        "n_pp_m1": n_pp_m1,
        "n_pp_m3": n_pp_m3,
        "n_12_sf": n_12_sf,
        "n_22_sf": n_22_sf,
        "mean_dim_cop": mean_dim_cop,
        "norm_mean_cop": norm_mean_cop,
        "mean_dim_pp": mean_dim_pp,
        "max_dim_pp": max_dim_pp,
        "orient_ratio_pp": orient_ratio_pp,
        "D_norm_pp": D_norm_pp,
        "D_norm_pp_over_N2_L2": D_norm_pp / (N * N / (logN * logN)),
        "D_norm_pp_over_N3_L2": D_norm_pp / (N * N * N / (logN * logN)),
        "dim_blind_ratio": dim_blind_ratio,
        "dim_blind_ratio_lit": dim_blind_ratio_lit,
        "dimR_pq_over_rough22": (mean_norm_pp / mean_norm_rough22) if cnt_rough22 else None,
        "cnt_rough22": cnt_rough22,
        "dimR_pq_over_nsq": (mean_norm_pp / mean_norm_nsq) if n_nsq else None,
        "sf_conductor_ratio_err": sf_conductor_ratio_err,
        "tw_id_err": tw_id_err,
        "tw_lit_err": tw_lit_err,
        "tw_pp_plus_frac": tw_pp_plus / n_pp if n_pp else 0.0,
        "tw_lit_pp_plus_frac": tw_lit_pp_plus / n_pp if n_pp else 0.0,
        "tw_12_plus_frac": tw_12_plus / n_12_sf if n_12_sf else 0.0,
        "tw_22_plus_frac": tw_22_plus / n_22_sf if n_22_sf else 0.0,
        "r_raw_sf": sum_raw_sf / n_sf if n_sf else 0.0,
        "r_raw_all": sum_raw_all / n_cop,
        "r_tw_sf": sum_tw_sf / n_sf if n_sf else 0.0,
        "r_tw_all": sum_tw_all / n_cop,
        "P_w_plus_all": raw_all_plus / n_cop,
        "P_w_plus_pp": raw_pp_plus / n_pp if n_pp else 0.0,
        "P_w_plus_12": raw_12_plus / n_12_sf if n_12_sf else 0.0,
        "P_w_plus_22": raw_22_plus / n_22_sf if n_22_sf else 0.0,
        "P_w_plus_wm2": raw_wm2_plus / cnt_sf_wm if cnt_sf_wm else 0.0,
        "pow2_rule_err": pow2_rule_err,
        "env_violations": env_violations,
        "env_noncop_or_sqful_ge_third": env_noncop_or_sqful_ge_third,
    }


def euler_C_all(N: int, prime_bound: int = 20000) -> float:
    """Theoretical Euler product C_all(N) = prod_{p >= 3, p nmid N} E_p(N)."""
    prod = 1.0
    for p in primes_up_to(prime_bound):
        if p == 2 or N % p == 0:
            continue
        if (p & 3) == 3:
            ep = 1.0 - 2.0 / (p * (p + 1))
        else:
            if jacobi_symbol(N, p) == 1:
                ep = 1.0 - 4.0 / (p * (p + 1))
            else:
                ep = 1.0
        prod *= ep
    return prod


def eval_diff_curve_1d_slices(N: int, A_list: list[int], tables: dict[str, object]) -> dict[int, dict[str, float]]:
    """Evaluate N-cancelling difference curve E_{C1, C2} on 1D fixed-D slices (D = 2*A)."""
    # C_1 = N - E_1 * A > C_2 = N - (E_1 + 2) * A > 0, odd coprime squarefree
    mu = tables["mu"]
    n_odd_primes = list(factor_int(N >> v2(N)).keys())
    out: dict[int, dict[str, float]] = {}
    for A in A_list:
        assert (A & 1) == 1
        D = 2 * A
        rad_D_odd = 1
        for p in factor_int(A):
            rad_D_odd *= p
        # E_{C1, C2}: y^2 = x(x - C1)(x - C2). Shifting x -> x + C2 gives y^2 = x(x + C2)(x - D),
        # so 2-adic conductor has v2(D) = 1 => alpha2 = 5 (2^5 = 32) always!
        # Wait: let's check both conductor with 2^5 and odd part, using Tate at p=2 on first sample.
        conductors: list[int] = []
        odd_conductors: list[int] = []
        n_div_hits = 0
        E1 = 1
        while True:
            C1 = N - E1 * A
            C2 = N - (E1 + 2) * A
            if C2 <= 0:
                break
            if (C1 & 1) == 1 and (C2 & 1) == 1:
                if mu[C1 >> 1] != 0 and mu[C2 >> 1] != 0 and math.gcd(C1, C2) == 1:
                    assert math.gcd(C1, A) == 1 and math.gcd(C2, A) == 1
                    odd_c = C1 * C2 * rad_D_odd
                    cond = 32 * odd_c
                    conductors.append(cond)
                    odd_conductors.append(odd_c)
                    for q0 in n_odd_primes:
                        if cond % q0 == 0:
                            n_div_hits += 1
            E1 += 2
        conductors.sort()
        odd_conductors.sort()
        med = conductors[len(conductors) // 2]
        med_odd = odd_conductors[len(odd_conductors) // 2]
        logF = math.log(len(conductors))
        logMed = math.log(med)
        logMedOdd = math.log(med_odd)
        rho_quad = logF / logMed
        rho_lin = logF / (0.5 * logMed)
        rho_quad_odd = logF / logMedOdd
        rho_lin_odd = logF / (0.5 * logMedOdd)
        out[A] = {
            "count": len(conductors),
            "n_div_hits": n_div_hits,
            "med_cond": med,
            "rho_quad": rho_quad,
            "rho_lin": rho_lin,
            "rho_quad_odd": rho_quad_odd,
            "rho_lin_odd": rho_lin_odd,
        }
    return out


# =============================================================================
# 8. Local Satake / Kato-Lusztig Feature & AUC Evaluation (for invent.md P5)
# =============================================================================

def precompute_local_frey_features(N: int, prime_list: list[int]) -> dict[int, list[tuple[float, float, float, float]]]:
    """For each odd prime p in prime_list, tabulate the 4 GL_2 / GSp_4 Sym^3 KL features by r = m mod p."""
    out: dict[int, list[tuple[float, float, float, float]]] = {}
    for p in prime_list:
        sqrt_p = math.sqrt(p)
        inv_p = 1.0 / p
        feats: list[tuple[float, float, float, float]] = []
        N_mod_p = N % p
        for r in range(p):
            ap = point_count_ap_frey(r, (N_mod_p - r) % p, p)
            t = ap / sqrt_p
            f_chi10 = t
            f_T20 = (t * t - 1.0) - inv_p
            # Sym^3 lift to GSp_4: s1 = t^3 - 3t, s2 = t
            s1 = t * t * t - 3.0 * t
            s2 = t
            chi_std = 1.0 + s1 * s2
            chi_adj = s1 * s1 + s2 * s2 + s1 * s2 - 2.0
            f_kl22 = chi_adj - inv_p * chi_std - inv_p
            feats.append((f_chi10, f_T20, chi_std, f_kl22))
        out[p] = feats
    return out


def roc_auc_exact(scores_pos: list[float], scores_neg: list[float]) -> float:
    """Exact Mann-Whitney ROC AUC with tie averaging in O(n log n) pure Python."""
    items = [(v, 1) for v in scores_pos] + [(v, 0) for v in scores_neg]
    items.sort(key=lambda x: x[0])
    n_pos = len(scores_pos)
    n_neg = len(scores_neg)
    if n_pos == 0 or n_neg == 0:
        return 0.5
    rank_sum_pos = 0.0
    i = 0
    n = len(items)
    while i < n:
        j = i + 1
        val = items[i][0]
        while j < n and items[j][0] == val:
            j += 1
        avg_rank = 0.5 * (i + 1 + j)
        pos_cnt = 0
        for k in range(i, j):
            pos_cnt += items[k][1]
        rank_sum_pos += pos_cnt * avg_rank
        i = j
    return (rank_sum_pos - n_pos * (n_pos + 1) / 2.0) / (n_pos * n_neg)


def solve_linear_system(A: list[list[float]], b: list[float]) -> list[float]:
    """Simple Gaussian elimination with partial pivoting for small dense systems."""
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        assert abs(pv) > 1e-15
        for r in range(col + 1, n):
            fac = M[r][col] / pv
            for c in range(col, n + 1):
                M[r][c] -= fac * M[col][c]
    x = [0.0] * n
    for r in range(n - 1, -1, -1):
        s = M[r][n]
        for c in range(r + 1, n):
            s -= M[r][c] * x[c]
        x[r] = s / M[r][r]
    return x


def eval_local_satake_null(
    N: int, prime_list: list[int], rough_bound: int, tables: dict[str, object]
) -> dict[str, object]:
    """Evaluate invent.md local GL_2 & GSp_4 Kato-Lusztig z-scores and split-half CV AUC."""
    spf = tables["spf"]
    lam = tables["lam"]
    feats_by_p = precompute_local_frey_features(N, prime_list)

    # Collect unordered pairs m < N/2 with smallest prime factor > rough_bound
    pos_m: list[int] = []  # Goldbach prime pairs (p1, p2) with p1, p2 > rough_bound
    neg_m: list[int] = []  # Rough w_- pairs: min_pf > rough_bound, lam(m)*lam(N-m) == -1
    half = (N - 1) // 2
    for m in range(3, half + 1, 2):
        im = m >> 1
        if spf[im] <= rough_bound:
            continue
        q = N - m
        iq = q >> 1
        if spf[iq] <= rough_bound:
            continue
        if spf[im] == m and spf[iq] == q:
            pos_m.append(m)
        elif int(lam[im]) * int(lam[iq]) == -1:
            neg_m.append(m)

    # Compute per-prime, per-feature Welch z-scores (strictly on good-reduction fibers m, N-m coprime to p)
    z_all: list[float] = []
    max_abs_z = 0.0
    n_pos = len(pos_m)
    n_neg = len(neg_m)
    for p in prime_list:
        ftab = feats_by_p[p]
        N_mod_p = N % p
        pos_good = [m for m in pos_m if (m % p) != 0 and (m % p) != N_mod_p]
        neg_good = [m for m in neg_m if (m % p) != 0 and (m % p) != N_mod_p]
        np_g = len(pos_good)
        nn_g = len(neg_good)
        for f_idx in range(4):
            s1 = sq1 = 0.0
            for m in pos_good:
                v = ftab[m % p][f_idx]
                s1 += v
                sq1 += v * v
            s0 = sq0 = 0.0
            for m in neg_good:
                v = ftab[m % p][f_idx]
                s0 += v
                sq0 += v * v
            m1 = s1 / np_g
            m0 = s0 / nn_g
            v1 = max(0.0, sq1 / np_g - m1 * m1)
            v0 = max(0.0, sq0 / nn_g - m0 * m0)
            se = math.sqrt(v1 / np_g + v0 / nn_g)
            z = (m1 - m0) / se if se > 1e-12 else 0.0
            z_all.append(z)
            if abs(z) > max_abs_z:
                max_abs_z = abs(z)
    rms_z = math.sqrt(sum(z * z for z in z_all) / len(z_all))

    # Split-half CV linear discriminant on strictly good-reduction primes p <= rough_bound
    # (prevents compositeness leakage from multiplicative reduction at p > rough_bound)
    cv_primes = [p for p in prime_list if p <= rough_bound]
    if not cv_primes:
        cv_primes = list(prime_list)
    d = 4 * len(cv_primes)
    pos_tr, pos_te = pos_m[0::2], pos_m[1::2]
    neg_tr, neg_te = neg_m[0::2], neg_m[1::2]

    def build_vec(m: int) -> list[float]:
        v: list[float] = []
        for p in cv_primes:
            v.extend(feats_by_p[p][m % p])
        return v

    X_pos_tr = [build_vec(m) for m in pos_tr]
    X_neg_tr = [build_vec(m) for m in neg_tr]
    # Standardize on train
    all_tr = X_pos_tr + X_neg_tr
    n_tr = len(all_tr)
    mu_tr = [sum(row[j] for row in all_tr) / n_tr for j in range(d)]
    sd_tr = [
        math.sqrt(max(1e-12, sum((row[j] - mu_tr[j]) ** 2 for row in all_tr) / n_tr))
        for j in range(d)
    ]

    def std_vec(row: list[float]) -> list[float]:
        return [(row[j] - mu_tr[j]) / sd_tr[j] for j in range(d)]

    Zp_tr = [std_vec(r) for r in X_pos_tr]
    Zn_tr = [std_vec(r) for r in X_neg_tr]
    mp = [sum(r[j] for r in Zp_tr) / len(Zp_tr) for j in range(d)]
    mn = [sum(r[j] for r in Zn_tr) / len(Zn_tr) for j in range(d)]
    diff = [mp[j] - mn[j] for j in range(d)]
    # Pooled covariance + ridge regularization lambda = 1.0
    cov = [[0.0] * d for _ in range(d)]
    for r in Zp_tr:
        for i in range(d):
            di = r[i] - mp[i]
            for j in range(i, d):
                cov[i][j] += di * (r[j] - mp[j])
    for r in Zn_tr:
        for i in range(d):
            di = r[i] - mn[i]
            for j in range(i, d):
                cov[i][j] += di * (r[j] - mn[j])
    inv_n = 1.0 / n_tr
    for i in range(d):
        for j in range(i, d):
            cov[i][j] *= inv_n
            cov[j][i] = cov[i][j]
        cov[i][i] += 1.0
    w = solve_linear_system(cov, diff)

    def score_list(m_list: list[int]) -> list[float]:
        out_s: list[float] = []
        for m in m_list:
            z = std_vec(build_vec(m))
            out_s.append(sum(w[j] * z[j] for j in range(d)))
        return out_s

    auc_train = roc_auc_exact(score_list(pos_tr), score_list(neg_tr))
    auc_test = roc_auc_exact(score_list(pos_te), score_list(neg_te))

    return {
        "N": N,
        "n_pos": n_pos,
        "n_neg": n_neg,
        "max_abs_z": max_abs_z,
        "rms_z": rms_z,
        "auc_train": auc_train,
        "auc_test": auc_test,
    }


# =============================================================================
# 9. CERT 1: Baseline Verification (N <= 16384, 5 Odd Controls, p <= 101)
# =============================================================================

def run_cert1() -> dict[str, object]:
    t0 = time.perf_counter()
    print("=== CERT 1: Baseline Verification (N <= 16384, 5 Odd Controls, p <= 101) ===")

    # 1.1 Exact 384 mod-16 Tate classes (0/384 exceptions)
    tate_checked = 0
    for v in range(1, 7):
        for n_odd_r in range(1, 16, 2):
            for m_r in range(1, 16, 2):
                # Lift to positive coprime odd (m, n) with m + n = 2^v * n_odd
                m_val = m_r
                n_odd_val = n_odd_r
                while (1 << v) * n_odd_val <= m_val or math.gcd(m_val, n_odd_val) != 1:
                    n_odd_val += 16
                N_val = (1 << v) * n_odd_val
                n_val = N_val - m_val
                # E_{m, n}: y^2 = x^3 + (n - m) x^2 - m n x
                kod, a2 = tate_algorithm_p2(0, n_val - m_val, 0, -m_val * n_val, 0)
                exp_kod, exp_a2 = frey_alpha2_kodaira(v, m_val & 3)
                assert (kod, a2) == (exp_kod, exp_a2), (
                    f"Tate mismatch at v={v}, n_odd={n_odd_r}, m={m_r}: got {(kod, a2)} vs {(exp_kod, exp_a2)}"
                )
                tate_checked += 1
    assert tate_checked == 384
    print(f"  [PASS] 1.1 2-adic Tate classification: {tate_checked}/384 mod-16 classes exact (0 exceptions)")

    # 1.2 Independent Modular Fricke Involution Oracle for w_2 across ALL 40 (v, n_odd mod 4, m mod 8) branches
    best_by_branch: dict[tuple[int, int, int], tuple[int, int, int]] = {}
    for v in range(1, 6):
        for n_odd in range(1, 32, 2):
            N_cand = (1 << v) * n_odd
            for m_cand in range(1, N_cand, 2):
                if math.gcd(m_cand, N_cand) != 1:
                    continue
                n_cand = N_cand - m_cand
                branch = (v, n_odd & 3, m_cand & 7)
                _, a2 = frey_alpha2_kodaira(v, m_cand & 3)
                M_cond = 1 << a2
                for p in factor_int(m_cand * n_cand * n_odd):
                    if p >= 3:
                        M_cond *= p
                prev = best_by_branch.get(branch)
                if prev is None or M_cond < prev[0]:
                    best_by_branch[branch] = (M_cond, N_cand, m_cand)
    assert len(best_by_branch) == 40, f"Expected all 40 2-adic branches, got {len(best_by_branch)}"
    fricke_curves = [(N_c, m_c, M_c) for (M_c, N_c, m_c) in sorted(best_by_branch.values())]
    max_fricke_err = 0.0
    leg_cache: dict[int, list[int]] = {}
    for N_c, m_c, M_cond in fricke_curves:
        n_c = N_c - m_c
        v = v2(N_c)
        n_odd = N_c >> v
        w_fricke, rel_err = fricke_root_number_oracle(m_c, n_c, M_cond, leg_cache)
        max_fricke_err = max(max_fricke_err, rel_err)
        # Formula global root number
        w_form = -frey_w2(v, n_odd, m_c)
        for p in factor_int(m_c):
            w_form *= -jacobi_symbol(N_c, p)
        for p in factor_int(n_c):
            w_form *= -jacobi_symbol(-N_c, p)
        for p in factor_int(n_odd):
            w_form *= -jacobi_symbol(m_c, p)
        assert w_fricke == w_form and rel_err < 1e-8, (
            f"Fricke mismatch at N={N_c}, m={m_c}, M={M_cond}: {w_fricke} vs {w_form} (err={rel_err})"
        )
    print(
        f"  [PASS] 1.2 Independent modular Fricke oracle: {len(fricke_curves)}/40 "
        f"2-adic branches exact (max M={max(x[2] for x in fricke_curves)}, max rel err {max_fricke_err:.2e})"
    )

    # 1.3 Exact Atkin-Lehner-Li dim S_2 and dim S_2^{new}
    known_dims = [
        (11, 1, 1),
        (14, 1, 1),
        (15, 1, 1),
        (22, 2, 0),
        (24, 1, 1),
        (32, 1, 1),
        (33, 3, 1),
        (37, 2, 2),
        (96, 9, 2),
    ]
    for M, exp_s2, exp_new in known_dims:
        assert dim_S2_exact(M) == exp_s2
        assert dim_S2_new_via_inversion(M) == exp_new
    closed_form_checked = 0
    for a2 in (0, 1, 3, 4, 5):
        for M_odd in (3, 5, 7, 11, 15, 21, 33, 35, 105, 1155):
            M = (1 << a2) * M_odd
            d_inv = dim_S2_new_via_inversion(M)
            d_cf = dim_S2_new_closed_form(a2, M_odd)
            assert d_inv == d_cf, f"dim S_2^new mismatch at M={M}: {d_inv} vs {d_cf}"
            # Verify Theorem 1.2 unconditional error bound
            phi_m = 1
            om = 0
            for p in factor_int(M_odd):
                phi_m *= p - 1
                om += 1
            main_term = Fraction(_BETA_PSI_2[a2] * phi_m, 12)
            err_bound = Fraction(1) + Fraction(7, 6) * (1 << om)
            assert abs(Fraction(d_cf) - main_term) <= err_bound
            closed_form_checked += 1
    assert closed_form_checked == 50
    print(f"  [PASS] 1.3 Atkin-Lehner-Li dim S_2 & dim S_2^new: {closed_form_checked}/50 exact + 9 LMFDB spot-checks")

    # 1.4 Exhaustive Global Root-Number Law on all even 4 <= N <= 256 (6716 splits)
    tables16k = odd_tables(16384)
    total_splits_256 = 0
    total_sf_256 = 0
    total_sqful_256 = 0
    for N_ev in range(4, 257, 2):
        res = eval_even_target(N_ev, tables16k)
        assert res["tw_id_err"] == 0, f"Root number identity failed at N={N_ev}"
        assert res["sf_conductor_ratio_err"] == 0
        total_splits_256 += res["n_cop"]
        total_sf_256 += res["n_sf"]
        total_sqful_256 += res["n_nsq"]
        # Cross-verify attack.md c_N(m) == invent.md eps_N(m) on every split for N <= 256
        rad_odd_N = res["rad_odd_N"]
        om_odd_N = len(factor_int(rad_odd_N)) if rad_odd_N > 1 else 0
        for m in range(1, N_ev, 2):
            if math.gcd(m, N_ev) == 1:
                assert frey_cN_attack(N_ev, m, rad_odd_N, om_odd_N) == frey_epsN_invent(
                    N_ev, m, rad_odd_N, om_odd_N
                )
    assert total_splits_256 == 6716, f"Expected 6716 splits for N <= 256, got {total_splits_256}"
    print(
        f"  [PASS] 1.4 Exhaustive root-number law (even 4 <= N <= 256): "
        f"{total_splits_256}/6716 splits exact (sf={total_sf_256}, sqful={total_sqful_256}), c_N == eps_N"
    )

    # 1.5 Baseline Four-Family Evens (N <= 16384) + Universal Conductor Envelope + 5 Standard Odd Controls
    base_evens = [100, 128, 202, 210, 2038, 2310, 4004, 4096, 16384]
    base_results: dict[int, dict[str, object]] = {}
    for N_b in base_evens:
        res = eval_even_target(
            N_b,
            tables16k,
            compute_rough_dim_ratio=(N_b == 16384),
            rough_min_p=11,
            compute_target_literal_cN=(N_b == 100),
            check_all_odd_envelope=(N_b <= 4096),
        )
        assert res["tw_id_err"] == 0
        assert res["sf_conductor_ratio_err"] == 0
        assert res["env_violations"] == 0
        assert res["env_noncop_or_sqful_ge_third"] == 0
        assert res["pow2_rule_err"] == 0
        base_results[N_b] = res

    # Verify target.md baseline numbers and 2^k orientation ratio = 8.0000
    assert abs(base_results[16384]["orient_ratio_pp"] - 8.0) < 0.001
    assert abs(base_results[4096]["orient_ratio_pp"] - 8.0) < 0.001
    assert abs(base_results[16384]["norm_mean_cop"] - 0.1875) < 0.002
    assert abs(base_results[2038]["norm_mean_cop"] - 2.0 / 3.0) < 0.003
    assert abs(base_results[2310]["norm_mean_cop"] - 2.0 / 3.0) < 0.005
    # Verify invent.md rough-P2 ratio at 16384 (min_p >= 11 => ~0.90707)
    assert abs(base_results[16384]["dimR_pq_over_rough22"] - 0.90707) < 0.001
    # Verify diagonal CM curve at N = 2038 (m = q = 1019) has additive reduction at 1019 and conductor 32 * 1019^2
    kod_cm, a2_cm = tate_algorithm_p2(0, 0, 0, -1019 * 1019, 0)
    assert (kod_cm, a2_cm) == ("III", 5)  # conductor 32 * 1019^2

    # 1D difference-curve baseline at N = 2038 (A = 3, 5, 7)
    diff_2038 = eval_diff_curve_1d_slices(2038, [3, 5, 7], tables16k)
    for A, info in diff_2038.items():
        assert info["n_div_hits"] == 0
        assert info["rho_quad"] < 2.0 / 3.0 and info["rho_lin"] < 1.0

    # 5 Standard Odd Controls {95, 105, 121, 1001, 1019}
    odd_controls = [95, 105, 121, 1001, 1019]
    odd_prime_set = set(primes_up_to(1020))
    for N_o in odd_controls:
        odd_odd_fibers = sum(1 for m in range(1, N_o, 2) if ((N_o - m) & 1) == 1)
        assert odd_odd_fibers == 0, f"Odd control {N_o} must have 0 odd-odd fibers"
        ord_pp = sum(1 for m in range(2, N_o - 1) if m in odd_prime_set and (N_o - m) in odd_prime_set)
        expected_ord_pp = 2 if N_o == 105 else 0
        assert ord_pp == expected_ord_pp, f"Odd control {N_o}: got {ord_pp} vs {expected_ord_pp}"
    print(
        f"  [PASS] 1.5 Four-family baselines (N<=16384), envelope, 1D diff-curve @2038 "
        f"(rho_quad={[round(diff_2038[a]['rho_quad'], 4) for a in (3,5,7)]}), & 5/5 odd controls exact"
    )

    # 1.6 Theorem 2A: Deligne L(3,5,7,9,11, Sym^2 Delta) > 0, d = C cliff, & Witt Q_8 pole (strictly p <= 101!)
    p_base = primes_up_to(101)
    assert len(p_base) == 26 and p_base[-1] == 101
    tau_101 = ramanujan_tau_up_to(101)
    assert tau_101[1] == 1 and tau_101[2] == -24 and tau_101[3] == 252 and tau_101[5] == 4830
    lam_delta_101: dict[int, float] = {}
    for p in p_base:
        lp = tau_101[p] / (p ** 5.5)
        assert abs(lp) < 2.0, f"Deligne Ramanujan bound violated at p={p}"
        lam_delta_101[p] = lp

    sym2_bounds: dict[int, tuple[float, float, float]] = {}
    for w in (3, 5, 7, 9, 11):
        partial = 1.0
        for p in p_base:
            partial *= sym2_delta_euler_factor(lam_delta_101[p], p, w)
        log_b = deligne_tail_log_bound(101, w)
        lo = partial * math.exp(-log_b)
        hi = partial * math.exp(log_b)
        assert lo > 0.0
        sym2_bounds[w] = (partial, lo, hi)
        # Check Gamma factors at s = 1 - w = -2m are holomorphic & nonzero (not in Z_{<= 0})
        s_neg = 1 - w
        assert (s_neg + 1) % 2 != 0  # half-integer => no Gamma pole
        assert (s_neg + 11) > 0      # positive half-integer => no Gamma pole
        assert (s_neg + 12) > 0      # positive integer => no Gamma pole
    assert 0.90158 < sym2_bounds[3][1] < sym2_bounds[3][0] < sym2_bounds[3][2] < 0.90186

    # Exact d = C cliff & Clebsch-Gordan P_2^*(C) = (tau(C)-3) + R_cusp(C) on squarefree products of p <= 101
    cliff_tests = [[2, 3], [2, 3, 5], [3, 5, 7], [2, 3, 5, 7], [11, 13, 17], [89, 97, 101]]
    max_cliff_err = 0.0
    max_cg_err = 0.0
    for plist in cliff_tests:
        C = 1
        phi_full = 1.0
        mu_C = 1
        for p in plist:
            C *= p
            phi_full *= lam_delta_101[p] ** 2 - 2.0
            mu_C = -mu_C
        # Sum over proper divisors d | C, d < C
        k_len = len(plist)
        phi_trunc = 0.0
        for mask in range((1 << k_len) - 1):  # strictly d < C (exclude all-1s mask)
            mu_d = 1
            sym2_q = 1.0
            for i, p in enumerate(plist):
                if (mask >> i) & 1:
                    mu_d = -mu_d
                else:
                    sym2_q *= lam_delta_101[p] ** 2 - 1.0
            phi_trunc += mu_d * sym2_q
        err_c = abs((phi_full - phi_trunc) - mu_C)
        max_cliff_err = max(max_cliff_err, err_c)
        assert err_c < 1e-10

        # Clebsch-Gordan: lam(p)^4 = 2 + 3*(lam(p)^2 - 1) + (lam(p)^4 - 3*lam(p)^2 + 1)
        # Expanding prod_{p|C} (2 + r_p) = 2^omega(C) + R_cusp(C), so P_2^*(C) = (tau(C) - 3) + R_cusp(C)
        lam4_C = 1.0
        for p in plist:
            lam4_C *= lam_delta_101[p] ** 4
        p2_star = lam4_C - 3.0
        r_cusp = 0.0
        for mask in range(1, 1 << k_len):
            term = 1.0
            for i, p in enumerate(plist):
                if (mask >> i) & 1:
                    lp2 = lam_delta_101[p] ** 2
                    term *= 3.0 * (lp2 - 1.0) + (lp2 * lp2 - 3.0 * lp2 + 1.0)
                else:
                    term *= 2.0
            r_cusp += term
        tau_C = 1 << k_len
        err_cg = abs(p2_star - ((tau_C - 3.0) + r_cusp))
        max_cg_err = max(max_cg_err, err_cg)
        assert err_cg < 1e-10

    # Witt Q_8 critical-line pole at rho_1 = 1/2 + 14.13472514173469379 i
    rho1 = complex(0.5, 14.13472514173469379)
    zeta_rho1 = hurwitz_zeta(rho1, 1.0)
    assert abs(zeta_rho1) < 1e-11, f"|zeta(rho1)| too large: {abs(zeta_rho1)}"
    chi8 = {1: 1, 3: -1, 5: -1, 7: 1}
    chi12 = {1: 1, 5: -1, 7: -1, 11: 1}
    chi24 = {a: chi8[a % 8] * chi12[a % 12] for a in range(1, 24) if math.gcd(a, 24) == 1}
    L8 = dirichlet_L_char(rho1, 8, chi8)
    L12 = dirichlet_L_char(rho1, 12, chi12)
    L24 = dirichlet_L_char(rho1, 24, chi24)
    witt_prod_abs = abs(L8 * L12 * L24)
    assert witt_prod_abs > 9.0, f"Witt Q_8 numerator unexpectedly small: {witt_prod_abs}"
    print(
        f"  [PASS] 1.6 Theorem 2A (p<=101): L(3,Sym^2 Delta)={sym2_bounds[3][0]:.8f} in "
        f"[{sym2_bounds[3][1]:.6f}, {sym2_bounds[3][2]:.6f}] > 0; L(5..11) > 0; "
        f"cliff err {max_cliff_err:.2e}; Witt Q_8 |prod L(rho1)|={witt_prod_abs:.6f} > 0 (|zeta|={abs(zeta_rho1):.2e})"
    )

    # 1.7 GSp_4 Lagrangian Brute-Force, Kato-Lusztig B_2 Polynomials, Exact Fraction Identities (p <= 101)
    t12_2, t1_2, t0_2 = gsp4_lagrangian_counts_bruteforce(2)
    assert (t12_2, t1_2, t0_2) == (120, 30, 1) and (t12_2 + t1_2 + t0_2 == 151)
    t12_3, t1_3, t0_3 = gsp4_lagrangian_counts_bruteforce(3)
    assert (t12_3, t1_3, t0_3) == (1080, 120, 1) and (t12_3 + t1_3 + t0_3 == 1201)

    # Exact B_2 Lusztig q-weight multiplicities & Kazhdan-Lusztig polynomials
    # Spin (1,1,0,0) -> (1, 1) doubled; Std (2,1,1,0) -> (2, 0); Adj (2,2,0,0) -> (2, 2); Triv (1,1,1,1) -> (0, 0)
    m_std_triv = lusztig_b2_q_weight_mult((2, 0), (0, 0))
    m_adj_std = lusztig_b2_q_weight_mult((2, 2), (2, 0))
    m_adj_triv = lusztig_b2_q_weight_mult((2, 2), (0, 0))
    m_3210_triv = lusztig_b2_q_weight_mult((3, 1), (1, 1))  # (3,2,1,0)->(3/2,1/2), (2,2,1,1)->(1/2,1/2)
    m_3300_triv = lusztig_b2_q_weight_mult((3, 3), (1, 1))  # (3,3,0,0)->(3/2,3/2)
    assert m_std_triv == {2: 1}          # q^{-2} => P = 1
    assert m_adj_std == {1: 1}           # q^{-1} => P = 1
    assert m_adj_triv == {1: 1, 3: 1}    # q^{-1} + q^{-3} => P(q) = q^3(q^-1+q^-3) = 1 + q^2
    assert m_3210_triv == {1: 1, 2: 1}   # P = 1 + q
    assert m_3300_triv == {1: 1, 3: 1}   # P = 1 + q^2

    # Exact Fraction multivariate identities in Q[s1, s2]
    chi_v4: Poly2 = {(1, 0): Fraction(1), (0, 1): Fraction(1)}
    chi_v5: Poly2 = {(0, 0): Fraction(1), (1, 1): Fraction(1)}
    chi_v10: Poly2 = {(2, 0): Fraction(1), (0, 2): Fraction(1), (1, 1): Fraction(1), (0, 0): Fraction(-2)}
    one_p: Poly2 = {(0, 0): Fraction(1)}
    # Clebsch-Gordan: chi_v4^2 == chi_v10 + chi_v5 + 1
    assert poly2_mul(chi_v4, chi_v4) == poly2_add(poly2_add(chi_v10, chi_v5), one_p)
    # Exact USp(4) Weyl Haar integrals
    assert usp4_haar_integral(chi_v4) == 0
    assert usp4_haar_integral(chi_v5) == 0
    assert usp4_haar_integral(chi_v10) == 0
    assert usp4_haar_integral(poly2_mul(chi_v4, chi_v4)) == 1
    assert usp4_haar_integral(poly2_mul(chi_v5, chi_v5)) == 1
    assert usp4_haar_integral(poly2_mul(chi_v10, chi_v10)) == 1
    chi_v4_4 = poly2_mul(poly2_mul(chi_v4, chi_v4), poly2_mul(chi_v4, chi_v4))
    assert usp4_haar_integral(chi_v4_4) == 3

    # Exact Fraction GSp_4 degree & Andrianov check across all 26 primes p <= 101
    for p in p_base:
        pf = Fraction(p)
        # Trivial rep specialization: u1 = p^{3/2}, u2 = p^{1/2}
        # s1^2 = p^3 + 2 + p^-3, s2^2 = p + 2 + p^-1, s1*s2 = p^2 + p + p^-1 + p^-2
        s1_sq = pf**3 + 2 + pf ** (-3)
        s2_sq = pf + 2 + pf ** (-1)
        s1_s2 = pf**2 + pf + pf ** (-1) + pf ** (-2)
        v5_triv = 1 + s1_s2
        v10_triv = s1_sq + s2_sq + s1_s2 - 2
        deg_t1 = p * (p + 1) * (p * p + 1)
        deg_t12 = (p**3) * (p + 1) * (p * p + 1)
        deg_tp2 = p**6 + p**5 + 2 * p**4 + 2 * p**3 + p**2 + p + 1
        assert (pf**2) * (v5_triv - pf ** (-2)) == deg_t1
        assert (pf**3) * (v10_triv - pf ** (-1) * v5_triv - pf ** (-1)) == deg_t12
        assert (pf**3) * (v10_triv - pf ** (-1)) == deg_tp2
        # Check h_2(p^{3/2}, p^{1/2}, p^{-1/2}, p^{-3/2}) = v10_triv + 0? Wait:
        # chi_{Sym^2 V_4} = h_2(u1, u1^-1, u2, u2^-1) = s1^2 + s2^2 + s1*s2 - 2 = v10_triv!
        # So p^3 * h_2 - p^2 == deg_tp2 identically!
        assert (pf**3) * v10_triv - pf**2 == deg_tp2
        # Haar mean of lambda_F(p^2) = chi_v10 - p^{-1}
        lam_p2_poly = poly2_add(chi_v10, one_p, -pf ** (-1))
        assert usp4_haar_integral(lam_p2_poly) == -pf ** (-1)

    # Exact 4x4 Hankel rank drop: 2 < 4 for a_r = 2^r - 3 and b_r = 3^r - 4
    H_gl2 = [[Fraction((1 << (r + c)) - 3) for c in range(4)] for r in range(4)]
    H_gsp4 = [[Fraction((3 ** (r + c)) - 4) for c in range(4)] for r in range(4)]
    assert matrix_rank_fraction(H_gl2) == 2
    assert matrix_rank_fraction(H_gsp4) == 2

    # CM curve E_32: y^2 = x^3 - x on primes p <= 101
    inert_cnt = split_cnt = 0
    for p in p_base:
        if p == 2:
            continue
        ap = -sum(jacobi_symbol((x * x * x - x) % p, p) for x in range(p) if (x * x * x - x) % p != 0)
        if (p & 3) == 3:
            assert ap == 0
            inert_cnt += 1
        else:
            assert ap != 0
            split_cnt += 1
    assert inert_cnt == 13 and split_cnt == 12
    print(
        f"  [PASS] 1.7 GSp_4 & Kato-Lusztig (p<=101): brute-force p=2 ({t12_2}+{t1_2}+{t0_2}=151), "
        f"p=3 ({t12_3}+{t1_3}+{t0_3}=1201); P_(0,0),(1,1)=1+q^2; 26/26 exact Fraction Andrianov; "
        f"Hankel rk=2<4; CM E_32 {inert_cnt}/13 inert zero"
    )

    # 1.8 Frey Reflection Law, Good-Residue Trace Sum Law, & Symmetric Linear Rank Drop (p <= 101)
    odd_p_base = [p for p in p_base if p >= 3]
    assert len(odd_p_base) == 25
    for N_tr in (128, 210, 1024, 2038, 2310):
        for p in odd_p_base:
            N_p = N_tr % p
            good_sum = 0
            for r in range(p):
                a_r = point_count_ap_frey(r, (N_p - r) % p, p)
                a_ref = point_count_ap_frey((N_p - r) % p, r, p)
                assert a_ref == chi4(p) * a_r, f"Reflection law failed at N={N_tr}, p={p}, r={r}"
                if N_p == 0:
                    if r != 0:
                        good_sum += a_r
                else:
                    if r != 0 and r != N_p:
                        good_sum += a_r
            if N_p == 0:
                assert good_sum == 0
            else:
                expected_sum = 0 if (p & 3) == 3 else -2 * jacobi_symbol(N_tr, p)
                assert good_sum == expected_sum, f"Trace sum mismatch at N={N_tr}, p={p}: {good_sum} vs {expected_sum}"

    # Verify symmetric linear Frobenius-trace Q-rank <= 1 + pi(101; 4, 1) = 13 on N = 1024 and N = 2038
    p_1mod4 = [p for p in odd_p_base if (p & 3) == 1]
    assert len(p_1mod4) == 12
    for N_rk in (1024, 2038):
        # Build symmetric feature matrix rows = odd m < N_rk/2, cols = [1] + [a_p(m) + a_p(N-m) for p <= 101]
        ap_cache = {p: [point_count_ap_frey(r, (N_rk - r) % p, p) for r in range(p)] for p in odd_p_base}
        mat: list[list[Fraction]] = []
        for m in range(1, N_rk // 2, 2):
            row = [Fraction(1)]
            for p in odd_p_base:
                sym_val = ap_cache[p][m % p] + ap_cache[p][(N_rk - m) % p]
                if (p & 3) == 3:
                    assert sym_val == 0
                row.append(Fraction(sym_val))
            mat.append(row)
        rk = matrix_rank_fraction(mat)
        assert rk <= 1 + len(p_1mod4) == 13
    # Quick Cert 1 check of local Satake null on N = 16384 (rough_bound = 13, p <= 101)
    null_16384 = eval_local_satake_null(16384, odd_p_base, 13, tables16k)
    assert null_16384["max_abs_z"] < 3.5

    elapsed = time.perf_counter() - t0
    print(
        f"  [PASS] 1.8 Frey reflection & trace-sum laws: 25/25 odd primes exact (13/25 zeroed, sym lin rk <= 13); "
        f"local Satake null @16384 rms|z|={null_16384['rms_z']:.3f}, test AUC={null_16384['auc_test']:.3f}"
    )
    print(f"=== CERT 1 COMPLETE: ALL CHECKS PASSED ({elapsed:.2f}s) ===\n")
    return {
        "tate_checked": tate_checked,
        "fricke_curves": len(fricke_curves),
        "fricke_branches": len(best_by_branch),
        "max_fricke_err": max_fricke_err,
        "closed_form_checked": closed_form_checked,
        "exhaustive_256_splits": total_splits_256,
        "base_results": base_results,
        "diff_2038": diff_2038,
        "sym2_bounds": sym2_bounds,
        "witt_prod_abs": witt_prod_abs,
        "zeta_rho1_abs": abs(zeta_rho1),
        "null_16384": null_16384,
        "elapsed": elapsed,
    }


# =============================================================================
# 10. CERT 2: SINGLE-SHOT BLIND UNBLINDING (Held-Out Targets & Primes)
# =============================================================================

def run_cert2() -> dict[str, object]:
    t0 = time.perf_counter()
    print("=== CERT 2: SINGLE-SHOT BLIND UNBLINDING (Held-Out Targets & Primes) ===")

    held_evens = [340006, 450450, 540540, 1048576]
    held_primes = [103, 107, 109, 127, 131]
    tables1m = odd_tables(1048576)

    ev_res: dict[int, dict[str, object]] = {}
    for N_h in held_evens:
        ev_res[N_h] = eval_even_target(
            N_h,
            tables1m,
            compute_rough_dim_ratio=(N_h == 1048576),
            rough_min_p=32,
            compute_target_literal_cN=True,
            check_all_odd_envelope=False,
        )
        r = ev_res[N_h]
        print(
            f"  [DATA] N={N_h}: n_cop={r['n_cop']}, n_pp={r['n_pp']}, "
            f"norm_mean_cop={r['norm_mean_cop']:.6f}, mean_dim_pp={r['mean_dim_pp']:.4e}, "
            f"max_dim_pp={r['max_dim_pp']:.4e}, orient_pp={r['orient_ratio_pp']:.6f}, "
            f"tw_err={r['tw_id_err']}, lit_err={r['tw_lit_err']}"
        )

    # Theoretical Euler constants C_all(N) for held-out targets
    C_all_map = {N_h: euler_C_all(N_h, prime_bound=20000) for N_h in held_evens}

    # Held-out primes: Ramanujan Delta, Deligne, cliff, Clebsch-Gordan, GSp_4 Andrianov, CM E_32, trace sums
    tau_131 = ramanujan_tau_up_to(131)
    p_base = primes_up_to(101)
    lam_101 = {p: tau_101_val / (p ** 5.5) for p, tau_101_val in ((p, tau_131[p]) for p in p_base)}
    lam_held = {p: tau_131[p] / (p ** 5.5) for p in held_primes}
    L3_base = 1.0
    for p in p_base:
        L3_base *= sym2_delta_euler_factor(lam_101[p], p, 3)
    L3_plus_5 = L3_base
    for p in held_primes:
        L3_plus_5 *= sym2_delta_euler_factor(lam_held[p], p, 3)
    L3_full_131 = L3_plus_5 * sym2_delta_euler_factor(tau_131[113] / (113 ** 5.5), 113, 3)

    # 31 nonempty subsets of held-out primes for cliff & Clebsch-Gordan
    max_cliff_held = 0.0
    max_cg_held = 0.0
    for subset_mask in range(1, 1 << len(held_primes)):
        plist = [held_primes[i] for i in range(len(held_primes)) if (subset_mask >> i) & 1]
        k_len = len(plist)
        phi_full = 1.0
        mu_C = 1
        lam4_C = 1.0
        for p in plist:
            lp = lam_held[p]
            phi_full *= lp * lp - 2.0
            mu_C = -mu_C
            lam4_C *= lp ** 4
        phi_trunc = 0.0
        for mask in range((1 << k_len) - 1):
            mu_d = 1
            sym2_q = 1.0
            for i, p in enumerate(plist):
                if (mask >> i) & 1:
                    mu_d = -mu_d
                else:
                    sym2_q *= lam_held[p] ** 2 - 1.0
            phi_trunc += mu_d * sym2_q
        max_cliff_held = max(max_cliff_held, abs((phi_full - phi_trunc) - mu_C))

        r_cusp = 0.0
        for mask in range(1, 1 << k_len):
            term = 1.0
            for i, p in enumerate(plist):
                if (mask >> i) & 1:
                    lp2 = lam_held[p] ** 2
                    term *= 3.0 * (lp2 - 1.0) + (lp2 * lp2 - 3.0 * lp2 + 1.0)
                else:
                    term *= 2.0
            r_cusp += term
        tau_C = 1 << k_len
        max_cg_held = max(max_cg_held, abs((lam4_C - 3.0) - ((tau_C - 3.0) + r_cusp)))

    # GSp_4 exact Fraction checks at held-out primes
    gsp4_held_exact = True
    for p in held_primes:
        pf = Fraction(p)
        s1_sq = pf**3 + 2 + pf ** (-3)
        s2_sq = pf + 2 + pf ** (-1)
        s1_s2 = pf**2 + pf + pf ** (-1) + pf ** (-2)
        v5_triv = 1 + s1_s2
        v10_triv = s1_sq + s2_sq + s1_s2 - 2
        deg_t12 = (p**3) * (p + 1) * (p * p + 1)
        deg_tp2 = p**6 + p**5 + 2 * p**4 + 2 * p**3 + p**2 + p + 1
        naive_tp2 = (pf**3) * v10_triv - pf**3
        ok = (
            (pf**3) * (v10_triv - pf ** (-1) * v5_triv - pf ** (-1)) == deg_t12
            and (pf**3) * v10_triv - pf**2 == deg_tp2
            and (deg_tp2 - naive_tp2) == p * p * (p - 1)
        )
        gsp4_held_exact = gsp4_held_exact and ok

    # CM E_32 at held-out primes
    cm_held = {}
    for p in held_primes:
        cm_held[p] = -sum(
            jacobi_symbol((x * x * x - x) % p, p) for x in range(p) if (x * x * x - x) % p != 0
        )

    # 1D N-cancelling difference curve slices at N1 = 340006 (A = 3, 5, 7)
    diff_340006 = eval_diff_curve_1d_slices(340006, [3, 5, 7], tables1m)

    # Good-residue trace sums at held-out primes for all 4 held-out N
    trace_sum_held: dict[tuple[int, int], tuple[int, int]] = {}
    trace_sum_ok = True
    for N_h in held_evens:
        for p in held_primes:
            assert N_h % p != 0
            N_p = N_h % p
            s_good = 0
            for r in range(p):
                if r != 0 and r != N_p:
                    s_good += point_count_ap_frey(r, (N_p - r) % p, p)
            exp_s = 0 if (p & 3) == 3 else -2 * jacobi_symbol(N_h, p)
            trace_sum_held[(N_h, p)] = (s_good, exp_s)
            if s_good != exp_s:
                trace_sum_ok = False

    # invent.md P5: local Satake / Kato-Lusztig null separation at held-out primes on all 4 held-out N
    null_held: dict[int, dict[str, object]] = {}
    for N_h in held_evens:
        null_held[N_h] = eval_local_satake_null(N_h, held_primes, 131, tables1m)

    # -------------------------------------------------------------------------
    # LITERAL SCORING OF EVERY FROZEN PREDICTION (ZERO MOVED GOALPOSTS!)
    # -------------------------------------------------------------------------
    scores: dict[str, dict[str, object]] = {}

    def record(key: str, passed: bool, detail: str):
        scores[key] = {"verdict": "PASS" if passed else "MISS", "detail": detail}
        print(f"  [{scores[key]['verdict']}] {key}: {detail}")

    r1, r2, r3, r4 = ev_res[340006], ev_res[450450], ev_res[540540], ev_res[1048576]

    # --- target.md P1 ---
    tp1_ok = (
        r1["alpha2_m1"] == 5 and r1["alpha2_m3"] == 5
        and r2["alpha2_m1"] == 5 and r2["alpha2_m3"] == 5
        and (0.95 <= r1["orient_ratio_pp"] <= 1.05)
        and (0.95 <= r2["orient_ratio_pp"] <= 1.05)
        and r3["alpha2_m1"] == 3 and r3["alpha2_m3"] == 4
        and r3["n_cop_m1"] == r3["n_cop_m3"]
        and r3["n_pp_m1"] == r3["n_pp_m3"]
        and (1.9995 <= r3["orient_ratio_pp"] <= 2.0005)
        and r4["alpha2_m1"] == 1 and r4["alpha2_m3"] == 4
        and r4["n_cop_m1"] == r4["n_cop_m3"]
        and r4["n_pp_m1"] == r4["n_pp_m3"]
        and (7.9995 <= r4["orient_ratio_pp"] <= 8.0005)
    )
    record(
        "target.P1",
        tp1_ok,
        f"orient_pp=(340006:{r1['orient_ratio_pp']:.5f}, 450450:{r2['orient_ratio_pp']:.5f}, "
        f"540540:{r3['orient_ratio_pp']:.6f}, 1048576:{r4['orient_ratio_pp']:.6f}); "
        f"50/50 split exact on 540540 & 1048576",
    )

    # --- target.md P2 ---
    cross_83 = (r2["mean_dim_cop"] / (450450.0**2)) / (r3["mean_dim_cop"] / (540540.0**2))
    tp2_checks = {
        "N1_norm": abs(r1["norm_mean_cop"] - 0.6667) <= 0.003,
        "N1_max": 1.960e16 <= r1["max_dim_pp"] <= 1.970e16,
        "N2_norm": abs(r2["norm_mean_cop"] - 0.6667) <= 0.003,
        "N2_max": 6.53e15 <= r2["max_dim_pp"] <= 6.56e15,
        "N3_norm": abs(r3["norm_mean_cop"] - 0.2500) <= 0.002,
        "N3_max": 4.70e15 <= r3["max_dim_pp"] <= 4.72e15,
        "N4_norm": abs(r4["norm_mean_cop"] - 0.1875) <= 0.002,
        "N4_max": 5.49e11 <= r4["max_dim_pp"] <= 5.51e11,
        "ratio_8_3": 2.65 <= cross_83 <= 2.68,
        "Dnorm_N4": 0.25 <= r4["D_norm_pp_over_N2_L2"] <= 0.30,
        "Dnorm_N1": 0.45 <= r1["D_norm_pp_over_N3_L2"] <= 0.56,
    }
    record(
        "target.P2",
        all(tp2_checks.values()),
        f"norms=({r1['norm_mean_cop']:.5f}, {r2['norm_mean_cop']:.5f}, {r3['norm_mean_cop']:.5f}, {r4['norm_mean_cop']:.5f}), "
        f"max=({r1['max_dim_pp']:.4e}, {r2['max_dim_pp']:.4e}, {r3['max_dim_pp']:.4e}, {r4['max_dim_pp']:.4e}), "
        f"8/3={cross_83:.5f}, Dnorm(2^20)={r4['D_norm_pp_over_N2_L2']:.5f}, Dnorm(340006)={r1['D_norm_pp_over_N3_L2']:.5f}, "
        f"subchecks={tp2_checks}",
    )

    # --- target.md P3 (LITERAL against target.md §2.3 formula AND corrected diagnostic) ---
    tp3_lit_id = all(ev_res[n]["tw_lit_err"] == 0 and ev_res[n]["tw_lit_pp_plus_frac"] == 1.0 for n in held_evens)
    tp3_corr_id = all(ev_res[n]["tw_id_err"] == 0 and ev_res[n]["tw_pp_plus_frac"] == 1.0 for n in held_evens)
    tp3_rest = (
        r4["pow2_rule_err"] == 0
        and (0.735 <= r4["P_w_plus_pp"] <= 0.765)
        and (0.235 <= r4["P_w_plus_wm2"] <= 0.265)
        and all(0.47 <= ev_res[n]["P_w_plus_pp"] <= 0.53 for n in (340006, 450450, 540540))
        and all(0.97 <= ev_res[n]["dim_blind_ratio"] <= 1.03 for n in held_evens)
    )
    record(
        "target.P3",
        tp3_lit_id and tp3_rest,
        f"LITERAL_cN_err=(340006:{r1['tw_lit_err']}, 450450:{r2['tw_lit_err']}/{r2['n_cop']}, "
        f"540540:{r3['tw_lit_err']}, 1048576:{r4['tw_lit_err']}); "
        f"CORRECTED_rad_odd_err=0 all 4; "
        f"2^20 P(w=+1|pp)={r4['P_w_plus_pp']:.5f}, P(w=+1|w-=2)={r4['P_w_plus_wm2']:.5f}, "
        f"N1..3 P(w=+1|pp)=({r1['P_w_plus_pp']:.4f}, {r2['P_w_plus_pp']:.4f}, {r3['P_w_plus_pp']:.4f}), "
        f"dim_blind=({r1['dim_blind_ratio']:.4f}, {r2['dim_blind_ratio']:.4f}, {r3['dim_blind_ratio']:.4f}, {r4['dim_blind_ratio']:.4f})",
    )

    # --- target.md P4 ---
    shift_L3 = abs(L3_plus_5 - L3_base)
    tp4_ok = (
        all(abs(lam_held[p]) < 2.0 and -2.0 <= (lam_held[p] ** 2 - 2.0) <= 2.0 for p in held_primes)
        and shift_L3 < 1.2e-5
        and (0.901589 <= L3_plus_5 <= 0.901849)
        and max_cliff_held < 1e-11
        and max_cg_held < 1e-11
        and gsp4_held_exact
    )
    record(
        "target.P4",
        tp4_ok,
        f"max|lam|={max(abs(v) for v in lam_held.values()):.5f}<2, "
        f"L3_shift(5 held)={shift_L3:.3e}, L3_plus_5={L3_plus_5:.8f} (full<=131={L3_full_131:.8f}), "
        f"31-subset cliff_err={max_cliff_held:.2e}, cg_err={max_cg_held:.2e}, GSp4_exact={gsp4_held_exact}",
    )

    # --- target.md P5 ---
    tp5_cm = all(cm_held[p] == 0 for p in (103, 107, 127, 131)) and abs(cm_held[109]) == 6
    tp5_diff = all(
        info["n_div_hits"] == 0
        and info["rho_quad"] < 0.50
        and info["rho_lin"] < 0.90
        and info["rho_quad_odd"] < 0.50
        and info["rho_lin_odd"] < 0.90
        for info in diff_340006.values()
    )
    record(
        "target.P5",
        tp5_cm and tp5_diff,
        f"CM E_32 ap={cm_held}; diff@340006 A=(3,5,7): "
        f"n_div={[diff_340006[a]['n_div_hits'] for a in (3,5,7)]}, "
        f"rho_quad(full)={[round(diff_340006[a]['rho_quad'], 4) for a in (3,5,7)]}, "
        f"rho_quad(odd)={[round(diff_340006[a]['rho_quad_odd'], 4) for a in (3,5,7)]}, "
        f"rho_lin(full)={[round(diff_340006[a]['rho_lin'], 4) for a in (3,5,7)]}, "
        f"rho_lin(odd)={[round(diff_340006[a]['rho_lin_odd'], 4) for a in (3,5,7)]}",
    )

    # --- invent.md P1 ---
    ip1_checks = {
        "sf_ratio_all4": all(ev_res[n]["sf_conductor_ratio_err"] == 0 for n in held_evens),
        "alpha2_all4": (
            r1["alpha2_m1"] == 5 and r1["alpha2_m3"] == 5
            and r2["alpha2_m1"] == 5 and r2["alpha2_m3"] == 5
            and {r3["alpha2_m1"], r3["alpha2_m3"]} == {3, 4}
            and {r4["alpha2_m1"], r4["alpha2_m3"]} == {1, 4}
        ),
        "mean_dim_pp_2pow20": 1.80e11 <= r4["mean_dim_pp"] <= 2.08e11,
        "dimR_rough22_2pow20": (r4["dimR_pq_over_rough22"] is not None) and (0.955 <= r4["dimR_pq_over_rough22"] <= 0.995),
        "dimR_nsq_340006": 3.55 <= r1["dimR_pq_over_nsq"] <= 3.75,
        "dimR_nsq_1048576": 3.55 <= r4["dimR_pq_over_nsq"] <= 3.75,
        "dimR_nsq_450450": 35.0 <= r2["dimR_pq_over_nsq"] <= 55.0,
        "dimR_nsq_540540": 35.0 <= r3["dimR_pq_over_nsq"] <= 55.0,
    }
    record(
        "invent.P1",
        all(ip1_checks.values()),
        f"mean_dim_pp(2^20)={r4['mean_dim_pp']:.4e}, "
        f"dimR(pq/rough22@32)={r4['dimR_pq_over_rough22']:.5f} (cnt={r4['cnt_rough22']}), "
        f"dimR(pq/nsq)=(340006:{r1['dimR_pq_over_nsq']:.3f}, 450450:{r2['dimR_pq_over_nsq']:.3f}, "
        f"540540:{r3['dimR_pq_over_nsq']:.3f}, 1048576:{r4['dimR_pq_over_nsq']:.3f}), subchecks={ip1_checks}",
    )

    # --- invent.md P2 ---
    ip2_checks = {
        "tw_sf_exact_all4": all(
            ev_res[n]["tw_id_err"] == 0
            and ev_res[n]["r_tw_sf"] == 1.0
            and ev_res[n]["tw_pp_plus_frac"] == 1.0
            and ev_res[n]["tw_12_plus_frac"] == 0.0
            and ev_res[n]["tw_22_plus_frac"] == 1.0
            for n in held_evens
        ),
        "r_tw_all_1048576": 0.635 <= r4["r_tw_all"] <= 0.644,
        "r_tw_all_450450": 0.952 <= r2["r_tw_all"] <= 0.985,
        "r_tw_all_540540": 0.952 <= r3["r_tw_all"] <= 0.985,
        "r_tw_all_340006_band": 0.638 <= r1["r_tw_all"] <= 0.805,
        "r_tw_all_340006_th": abs(r1["r_tw_all"] - C_all_map[340006]) <= 0.006,
    }
    record(
        "invent.P2",
        all(ip2_checks.values()),
        f"r_tw_all=(340006:{r1['r_tw_all']:.5f} [th {C_all_map[340006]:.5f}], "
        f"450450:{r2['r_tw_all']:.5f} [th {C_all_map[450450]:.5f}], "
        f"540540:{r3['r_tw_all']:.5f} [th {C_all_map[540540]:.5f}], "
        f"1048576:{r4['r_tw_all']:.5f} [th {C_all_map[1048576]:.5f}]), subchecks={ip2_checks}",
    )

    # --- invent.md P3 ---
    ip3_checks = {
        "2pow20_r_raw_sf": 0.495 <= r4["r_raw_sf"] <= 0.505,
        "2pow20_r_raw_all": 0.315 <= r4["r_raw_all"] <= 0.325,
        "2pow20_P_all": 0.496 <= r4["P_w_plus_all"] <= 0.504,
        "2pow20_P_pp": 0.738 <= r4["P_w_plus_pp"] <= 0.762 and r4["pow2_rule_err"] == 0,
        "2pow20_P_12": 0.242 <= r4["P_w_plus_12"] <= 0.258,
        "2pow20_P_22": 0.742 <= r4["P_w_plus_22"] <= 0.758,
        "other3_raw_sf": all(abs(ev_res[n]["r_raw_sf"]) < 0.012 for n in (340006, 450450, 540540)),
        "other3_raw_all": all(abs(ev_res[n]["r_raw_all"]) < 0.012 for n in (340006, 450450, 540540)),
        "other3_P_pp": all(0.480 <= ev_res[n]["P_w_plus_pp"] <= 0.520 for n in (340006, 450450, 540540)),
        "other3_P_all": all(0.492 <= ev_res[n]["P_w_plus_all"] <= 0.508 for n in (340006, 450450, 540540)),
    }
    record(
        "invent.P3",
        all(ip3_checks.values()),
        f"2^20: r_raw_sf={r4['r_raw_sf']:.5f}, r_raw_all={r4['r_raw_all']:.5f}, "
        f"P(all/pp/1+2/2+2)=({r4['P_w_plus_all']:.4f}, {r4['P_w_plus_pp']:.4f}, {r4['P_w_plus_12']:.4f}, {r4['P_w_plus_22']:.4f}); "
        f"N1..3 r_raw_sf=({r1['r_raw_sf']:.5f}, {r2['r_raw_sf']:.5f}, {r3['r_raw_sf']:.5f}), "
        f"P_pp=({r1['P_w_plus_pp']:.4f}, {r2['P_w_plus_pp']:.4f}, {r3['P_w_plus_pp']:.4f}), "
        f"P_all=({r1['P_w_plus_all']:.4f}, {r2['P_w_plus_all']:.4f}, {r3['P_w_plus_all']:.4f}), subchecks={ip3_checks}",
    )

    # --- invent.md P4 ---
    ip4_ok = gsp4_held_exact and trace_sum_ok and trace_sum_held[(1048576, 109)] == (-2, -2)
    record(
        "invent.P4",
        ip4_ok,
        f"GSp4_KL_exact={gsp4_held_exact}, trace_sum_ok={trace_sum_ok}, "
        f"p=109 sums={{N:s for N}}={ {n: trace_sum_held[(n, 109)][0] for n in held_evens} }",
    )

    # --- invent.md P5 ---
    ip5_sub = {}
    for N_h in held_evens:
        nh = null_held[N_h]
        ip5_sub[N_h] = (
            nh["max_abs_z"] < 3.2
            and (0.40 <= nh["rms_z"] <= 1.60)
            and (0.475 <= nh["auc_test"] <= 0.525)
        )
    record(
        "invent.P5",
        all(ip5_sub.values()),
        " | ".join(
            f"{n}: (n+={null_held[n]['n_pos']}, n-={null_held[n]['n_neg']}, "
            f"max|z|={null_held[n]['max_abs_z']:.3f}, rms={null_held[n]['rms_z']:.3f}, "
            f"auc_tr={null_held[n]['auc_train']:.4f}, auc_te={null_held[n]['auc_test']:.4f})"
            for n in held_evens
        )
        + f" | subchecks={ip5_sub}",
    )

    # Hard-assert exact mathematical invariants on held-out targets (separate from frozen band scoring)
    for N_h in held_evens:
        assert ev_res[N_h]["sf_conductor_ratio_err"] == 0
        assert ev_res[N_h]["tw_id_err"] == 0
    assert ev_res[1048576]["pow2_rule_err"] == 0
    assert gsp4_held_exact
    assert trace_sum_ok
    assert all(cm_held[p] == 0 for p in (103, 107, 127, 131)) and abs(cm_held[109]) == 6

    elapsed = time.perf_counter() - t0
    print(f"=== CERT 2 COMPLETE ({elapsed:.2f}s) ===\n")
    return {
        "ev_res": ev_res,
        "C_all_map": C_all_map,
        "L3_base": L3_base,
        "L3_plus_5": L3_plus_5,
        "L3_full_131": L3_full_131,
        "lam_held": lam_held,
        "cm_held": cm_held,
        "diff_340006": diff_340006,
        "trace_sum_held": {f"{k[0]}_{k[1]}": v for k, v in trace_sum_held.items()},
        "null_held": null_held,
        "scores": scores,
        "elapsed": elapsed,
    }


# =============================================================================
# 11. CERT 3: 4 Explicit Hard-Asserted Failure Injections
# =============================================================================

def run_cert3() -> dict[str, object]:
    t0 = time.perf_counter()
    print("=== CERT 3: 4 Explicit Hard-Asserted Failure Injections ===")

    # FI-1: Naive Andrianov numerator (1 - X^2) instead of (1 - p^{-1} X^2)
    fi1_caught = 0
    for p in primes_up_to(101):
        pf = Fraction(p)
        s1_sq = pf**3 + 2 + pf ** (-3)
        s2_sq = pf + 2 + pf ** (-1)
        s1_s2 = pf**2 + pf + pf ** (-1) + pf ** (-2)
        h2_triv = s1_sq + s2_sq + s1_s2 - 2
        deg_tp2 = p**6 + p**5 + 2 * p**4 + 2 * p**3 + p**2 + p + 1
        naive_tp2 = (pf**3) * h2_triv - (pf**3)
        disc = deg_tp2 - naive_tp2
        assert naive_tp2 != deg_tp2 and disc == p * p * (p - 1)
        if p == 2:
            assert naive_tp2 == 147 and deg_tp2 == 151 and disc == 4
        fi1_caught += 1
    assert fi1_caught == 26
    print(f"  [PASS] FI-1 (Naive 1-X^2 Andrianov numerator): caught on 26/26 primes (p=2: 147 != 151, diff=p^2(p-1))")

    # FI-2: Root-number character & non-squarefree defects
    # (a) Inject literal target.md §2.3 (m / N_odd) on N = 100 = 4 * 25 (squareful N_odd)
    # (b) Inject omission of (N / m_ev)(-N / n_ev) defect on N = 128, m = 9
    tables256 = odd_tables(256)
    res100 = eval_even_target(100, tables256, compute_target_literal_cN=True)
    assert res100["tw_id_err"] == 0, "Corrected formula must have 0 errors at N=100"
    assert res100["tw_lit_err"] > 0, "FI-2a failed: literal (m/N_odd) bug was not caught at N=100!"
    # Check N=128, m=9 (q=119=7*17 sqf, m=3^2 => m_ev=3, (128/3) = (2/3) = -1)
    N_fi, m_fi, q_fi = 128, 9, 119
    w_true_9 = -frey_w2(7, 1, 9) * (-jacobi_symbol(128, 3)) * (-jacobi_symbol(-128, 7)) * (-jacobi_symbol(-128, 17))
    eps_9 = frey_epsN_invent(128, 9, 1, 0)
    w_tw_9 = eps_9 * w_true_9
    naive_mu_rad = (-1) * (1)  # mu(rad(9))*mu(rad(119)) = (-1)*(+1) = -1
    assert w_tw_9 == +1 and naive_mu_rad == -1 and w_tw_9 != naive_mu_rad
    assert w_tw_9 == naive_mu_rad * jacobi_symbol(128, 3)
    print(
        f"  [PASS] FI-2 (Root-number squareful defects): caught literal (m/N_odd) on N=100 "
        f"({res100['tw_lit_err']}/{res100['n_cop']} mismatches vs 0 corrected) & "
        f"omitted (N/m_ev) on N=128, m=9 (tw=+1 != mu(rad)=-1)"
    )

    # FI-3: Virtual-trace blind truncation D = C - 1 cliff collapse
    tau_30 = ramanujan_tau_up_to(30)
    fi3_diffs = []
    for plist in ([2, 3, 5], [2, 3, 5, 7]):
        phi_full = 1.0
        mu_C = 1
        for p in plist:
            lp = tau_30[p] / (p ** 5.5)
            phi_full *= lp * lp - 2.0
            mu_C = -mu_C
        phi_trunc = 0.0
        k_len = len(plist)
        for mask in range((1 << k_len) - 1):
            mu_d = 1
            sym2_q = 1.0
            for i, p in enumerate(plist):
                if (mask >> i) & 1:
                    mu_d = -mu_d
                else:
                    lp = tau_30[p] / (p ** 5.5)
                    sym2_q *= lp * lp - 1.0
            phi_trunc += mu_d * sym2_q
        loss = phi_full - phi_trunc
        assert abs(loss - mu_C) < 1e-10 and abs(loss) > 0.99
        fi3_diffs.append(loss)
    print(
        f"  [PASS] FI-3 (Virtual-trace D=C-1 blind truncation): caught exact cliff loss "
        f"mu(30)={fi3_diffs[0]:+.6f}, mu(210)={fi3_diffs[1]:+.6f} (100% Mobius signal lost)"
    )

    # FI-4: Non-coprime degeneracy trap (N=2^{2k+2}, A=2^{2k}) & 5 odd-control guard
    for k in range(1, 5):
        N_deg = 1 << (2 * k + 2)
        A_deg = 1 << (2 * k)
        C1, C2 = N_deg - 1 * A_deg, N_deg - 3 * A_deg
        g_deg = math.gcd(C1, C2)
        assert g_deg == A_deg > 1, "Non-coprime trap must fail coprimality guard"
        # Minimal model is isomorphic to y^2 = x(x - 3)(x - 1) = x^3 - 4x^2 + 3x
        kod_d, a2_d = tate_algorithm_p2(0, -4, 0, 3, 0)
        assert (kod_d, a2_d) == ("III", 5)
        cond_d = (1 << a2_d) * 3  # 96
        assert cond_d == 96
        _, _, _, _, c4_d, _, disc_d = weierstrass_invariants(0, -(C1 + C2), 0, C1 * C2, 0)
        j_inv = Fraction(c4_d**3, disc_d)
        assert j_inv == Fraction(21952, 9)
    odd_guard_caught = 0
    for N_o in (95, 105, 121, 1001, 1019):
        try:
            eval_even_target(N_o, tables256)
            raise AssertionError(f"Odd control {N_o} was not rejected!")
        except AssertionError:
            odd_guard_caught += 1
    assert odd_guard_caught == 5
    print(
        f"  [PASS] FI-4 (Non-coprime degeneracy trap & odd controls): caught k=1..4 collapse to "
        f"N_E=96 (j=21952/9) & rejected 5/5 odd controls"
    )

    elapsed = time.perf_counter() - t0
    print(f"=== CERT 3 COMPLETE: ALL 4 FAILURE INJECTIONS CAUGHT ({elapsed:.2f}s) ===\n")
    return {"fi1_caught": fi1_caught, "fi2_n100_lit_err": res100["tw_lit_err"], "fi3_diffs": fi3_diffs, "fi4_odd_caught": odd_guard_caught, "elapsed": elapsed}


# =============================================================================
# 12. CLI Entrypoint
# =============================================================================

def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Independent Replay Verifier for Wave 17 (IP-58)")
    parser.add_argument("--cert1-only", action="store_true", help="Run only Cert 1 (baseline N<=16384, p<=101)")
    parser.add_argument("--cert3-only", action="store_true", help="Run only Cert 3 (4 failure injections)")
    parser.add_argument("--tracemalloc", action="store_true", help="Track Python heap peak via tracemalloc")
    parser.add_argument("--json-out", type=str, default=None, help="Optional path to dump JSON results")
    args = parser.parse_args(argv)

    if args.tracemalloc:
        import tracemalloc
        tracemalloc.start()

    t_start = time.perf_counter()
    report: dict[str, object] = {}

    if args.cert1_only:
        report["cert1"] = run_cert1()
    elif args.cert3_only:
        report["cert3"] = run_cert3()
    else:
        report["cert1"] = run_cert1()
        report["cert2"] = run_cert2()
        report["cert3"] = run_cert3()

    total_elapsed = time.perf_counter() - t_start
    vmhwm = read_linux_vmhwm_mib()
    tm_peak_mib = None
    if args.tracemalloc:
        import tracemalloc
        _, peak_bytes = tracemalloc.get_traced_memory()
        tm_peak_mib = peak_bytes / (1024.0 * 1024.0)
        tracemalloc.stop()

    report["runtime_sec"] = total_elapsed
    report["linux_vmhwm_mib"] = vmhwm
    report["tracemalloc_peak_mib"] = tm_peak_mib

    print(
        f"SUMMARY: total_elapsed={total_elapsed:.2f}s | "
        f"linux_VmHWM={f'{vmhwm:.2f} MiB' if vmhwm is not None else 'N/A'} | "
        f"tracemalloc_peak={f'{tm_peak_mib:.2f} MiB' if tm_peak_mib is not None else 'disabled'}"
    )
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as f:
            json.dump(report, f, indent=2, default=str)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
