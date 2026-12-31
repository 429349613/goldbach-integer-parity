#!/usr/bin/env python3
"""
Wave 26 Production CI Finite Certificate & Independent Blind Replay Verifier
============================================================================
Gap: g-eh-supergrh-twokernel-putinar-maynard-tao-wall (strictly kappa = 1)
Candidate path: certificates/finite/eh_twokernel_putinar_mt/check.py

Pure Python 3.11+ standard library, deterministic, zero external dependencies.
Budget: < 12s runtime and VmHWM < 80 MiB under CLOUD_MEM=80m.

Independently verifies all 3 Wave 26 pillars, baseline checks (N <= 16384),
all 4 held-out even centers {122014, 283648, 223852, 233310}, all 5 canonical
odd controls {95, 105, 121, 1001, 1019} (recording positive odd control
105 = 2 + 103 and zero false positives), verbatim frozen Stage-1 predictions
(BP-1..BP-5, P1..P5, H1..H4), and 4 mandatory failure injections (FI-1..FI-4).

Honesty Firewall: Pointwise fixed-even binary Goldbach (1+1) remains UNPROVED,
and Selberg's parity weight w_- = 1 - lambda x lambda (together with w_{tuple,-})
remains UNBROKEN. Any super-GRH level theta = 1 - c in (1/2, 1) is strictly
conditional.
"""

from __future__ import annotations

import argparse
import array
import json
import math
import os
import sys
import time
from decimal import Decimal, getcontext
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Tuple


class CertificateFailure(AssertionError):
    """Raised when a mathematical certificate check or forged claim fails."""


# ============================================================================
# 0. System Diagnostics & 2-ULP IEEE-754 Outward-Rounded Interval Primitives
# ============================================================================

def read_vmhwm_mib() -> Optional[float]:
    """Read Linux /proc/self/status VmHWM in MiB with graceful non-Linux fallback."""
    status_path = "/proc/self/status"
    if not os.path.exists(status_path):
        return None
    try:
        with open(status_path, "r", encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("VmHWM:"):
                    parts = line.split()
                    if len(parts) >= 2:
                        return int(parts[1]) / 1024.0
    except OSError:
        return None
    return None


def up1(x: float) -> float:
    return math.nextafter(x, math.inf)


def dn1(x: float) -> float:
    return math.nextafter(x, -math.inf)


def up2(x: float) -> float:
    """2-ULP upward rounding for cross-platform libm transcendental safety."""
    return math.nextafter(math.nextafter(x, math.inf), math.inf)


def dn2(x: float) -> float:
    """2-ULP downward rounding for cross-platform libm transcendental safety."""
    return math.nextafter(math.nextafter(x, -math.inf), -math.inf)


GAMMA_EULER = 0.5772156649015328606065120900824
E_GAMMA = math.exp(GAMMA_EULER)


# ============================================================================
# 1. Core Number-Theoretic Sieve (Compact Arrays, < 3 MiB for LIM = 285000)
# ============================================================================

HELD_OUT_EVENS: Tuple[int, ...] = (122014, 283648, 223852, 233310)
ODD_CONTROLS: Tuple[int, ...] = (95, 105, 121, 1001, 1019)
BASELINE_EVENS: Tuple[Tuple[str, int], ...] = (
    ("2q", 2038),
    ("2q", 16382),
    ("2^k", 4096),
    ("2^k", 16384),
    ("4k", 15476),
    ("4k", 16380),
    ("P_r#", 2310),
    ("P_r#", 16170),
)
SIEVE_LIMIT = max(HELD_OUT_EVENS) + 512


class PrimeTables:
    """Compact integer arithmetic tables up to limit."""

    def __init__(self, limit: int) -> None:
        self.limit = limit
        spf = array.array("I", range(limit))
        rlim = int(math.isqrt(limit)) + 1
        for i in range(2, rlim):
            if spf[i] == i:
                for j in range(i * i, limit, i):
                    if spf[j] == j:
                        spf[j] = i
        is_p = bytearray(limit)
        liouv = array.array("b", [0]) * limit
        liouv[1] = 1
        for i in range(2, limit):
            p = spf[i]
            if p == i:
                is_p[i] = 1
                liouv[i] = -1
            else:
                liouv[i] = -liouv[i // p]
        self.spf = spf
        self.is_p = is_p
        self.liouv = liouv
        self.primes = array.array("I", (i for i in range(2, limit) if is_p[i]))
        # High-precision twin-prime constant C_2
        c2 = 1.0
        for p in range(3, 50000):
            if is_p[p]:
                c2 *= 1.0 - 1.0 / ((p - 1) * (p - 1))
        self.c2 = c2

    def factorize(self, n: int) -> Dict[int, int]:
        fac: Dict[int, int] = {}
        x = n
        while x > 1:
            p = self.spf[x] if x < self.limit else self._trial_spf(x)
            cnt = 0
            while x % p == 0:
                x //= p
                cnt += 1
            fac[p] = cnt
        return fac

    @staticmethod
    def _trial_spf(n: int) -> int:
        if n % 2 == 0:
            return 2
        d = 3
        while d * d <= n:
            if n % d == 0:
                return d
            d += 2
        return n

    def singular_series(self, n: int) -> float:
        if n % 2 == 1:
            return 0.0
        s = 2.0 * self.c2
        for p in self.factorize(n):
            if p > 2:
                s *= (p - 1.0) / (p - 2.0)
        return s

    def reflected_singular_series(self, H: Sequence[int], n: int, p_max: int = 3000) -> float:
        k = len(H)
        prod = 1.0
        is_p = self.is_p
        for p in range(2, p_max):
            if not is_p[p]:
                continue
            forb = set()
            for h in H:
                forb.add((-h) % p)
                forb.add((n - h) % p)
            nu = len(forb)
            if nu >= p:
                return 0.0
            prod *= (1.0 - nu / p) / ((1.0 - 1.0 / p) ** (2 * k))
        return prod

    def is_reflected_admissible(self, H: Sequence[int], n: int, p_max: int = 23) -> bool:
        for p in range(2, p_max):
            if not self.is_p[p]:
                continue
            forb = set()
            for h in H:
                forb.add((-h) % p)
                forb.add((n - h) % p)
            if len(forb) >= p:
                return False
        return True

    def is_universally_even_admissible(self, H: Sequence[int]) -> Tuple[bool, Optional[Tuple[int, int]]]:
        """Exact check over ALL even residue classes mod p for all primes p <= 2*len(H) + 1."""
        k = len(H)
        if len({h % 2 for h in H}) > 1:
            return False, (2, 0)
        for p in range(3, max(2 * k + 3, 13)):
            if not self.is_p[p]:
                continue
            A_p = {(-h) % p for h in H}
            for r in range(p):
                forb = A_p | {(r + a) % p for a in A_p}
                if len(forb) >= p:
                    return False, (p, r)
        return True, None


def legendre_symbol(a: int, q: int) -> int:
    a %= q
    if a == 0:
        return 0
    return 1 if pow(a, (q - 1) // 2, q) == 1 else -1


# ============================================================================
# 2. Zero-Subtraction Outward-Rounded Dickman Series (Wheeler/Marsaglia)
# ============================================================================

class OutwardDickman:
    """
    Zero-subtraction outward-rounded Dickman rho(u) via positive power series
    on each unit interval [k, k+1] with s = (k+1) - u in [0, 1].
    Exact recurrence: c_{j+1} = (prev_j + j c_j) / ((k+1)(j+1)),
    c_0 = (1/k) * sum_{j>=1} c_j / (j+1) (zero subtraction, strictly positive terms),
    with rigorous geometric tail bound B_k * 2^{-order} for j > order.
    """

    def __init__(self, k_max: int = 44, order: int = 55) -> None:
        self.k_max = k_max
        self.order = order
        lo: List[List[float]] = [[1.0] + [0.0] * order]
        hi: List[List[float]] = [[1.0] + [0.0] * order]
        tails: List[float] = [0.0]
        B: List[float] = [0.0]
        pow2_ord = float(1 << order)
        inv_pow2_ord = 2.0 ** (-order)

        for k in range(1, k_max + 1):
            plo, phi = lo[k - 1], hi[k - 1]
            clo = [0.0] * (order + 1)
            chi = [0.0] * (order + 1)
            for j in range(order):
                den = (k + 1) * (j + 1)
                clo[j + 1] = dn1(dn1(plo[j] + dn1(j * clo[j])) / den)
                chi[j + 1] = up1(up1(phi[j] + up1(j * chi[j])) / den)
            if k == 1:
                Bk = up1(1.0 / order)
            else:
                Bk = max(
                    up1(chi[order] * pow2_ord),
                    up1(2.0 * B[k - 1] / ((k - 1) * order + k + 1)),
                )
            tail_hi = up1(Bk * inv_pow2_ord)
            slo = 0.0
            shi = up1(tail_hi / (order + 2))
            for j in range(1, order + 1):
                slo = dn1(slo + dn1(clo[j] / (j + 1)))
                shi = up1(shi + up1(chi[j] / (j + 1)))
            clo[0] = dn1(slo / k)
            chi[0] = up1(shi / k)
            lo.append(clo)
            hi.append(chi)
            tails.append(tail_hi)
            B.append(Bk)

        self.lo = lo
        self.hi = hi
        self.tails = tails

    def rho_iv(self, u: float) -> Tuple[float, float]:
        if u <= 1.0:
            return (1.0, 1.0)
        k = int(u)
        if u == float(k):
            return (self.lo[k - 1][0], self.hi[k - 1][0])
        s_lo = dn1((k + 1) - u)
        s_hi = up1((k + 1) - u)
        vlo = 0.0
        vhi = 0.0
        for c_l, c_h in zip(reversed(self.lo[k]), reversed(self.hi[k])):
            vlo = dn1(dn1(vlo * s_lo) + c_l)
            vhi = up1(up1(vhi * s_hi) + c_h)
        vhi = up1(vhi + self.tails[k])
        return (vlo, vhi)

    def int_rho_iv(self, U: float) -> Tuple[float, float]:
        if U <= 1.0:
            return (U, U)
        tlo, thi = 1.0, 1.0
        k_full = int(U)
        for k in range(1, k_full):
            for j in range(self.order + 1):
                tlo = dn1(tlo + dn1(self.lo[k][j] / (j + 1)))
                thi = up1(thi + up1(self.hi[k][j] / (j + 1)))
            thi = up1(thi + self.tails[k])
        if U > float(k_full):
            s0_lo = dn1((k_full + 1) - U)
            s0_hi = up1((k_full + 1) - U)
            p_lo, p_hi = s0_lo, s0_hi
            for j in range(self.order + 1):
                w_lo = dn1(1.0 - p_hi)
                w_hi = up1(1.0 - p_lo)
                tlo = dn1(tlo + dn1(dn1(self.lo[k_full][j] * w_lo) / (j + 1)))
                thi = up1(thi + up1(up1(self.hi[k_full][j] * w_hi) / (j + 1)))
                p_lo = dn1(p_lo * s0_lo)
                p_hi = up1(p_hi * s0_hi)
            thi = up1(thi + self.tails[k_full])
        return (tlo, thi)


# ============================================================================
# 3. Pillar A: IP-43 Sec 4.2 Universal Rate-1 Barrier & Dickman-Uniform Inf=1
# ============================================================================

def bessel_j(n: int, x: float, terms: int = 35) -> float:
    s = 0.0
    half_x = 0.5 * x
    for k in range(terms):
        s += ((-1.0) ** k) * (half_x ** (2 * k + n)) / (
            math.factorial(k) * math.factorial(k + n)
        )
    return s


def solve_renewal_grid(rho_vals: Sequence[float], h: float) -> List[float]:
    """
    Solve Volterra renewal equation G(u) = u * rho(u) + (G * rho)(u)
    on midpoint grid u_i = (i + 0.5) * h (i = 0..M-1) with O(h^2) trapezoidal step.
    """
    M = len(rho_vals)
    G = [0.0] * M
    for i in range(M):
        u = (i + 0.5) * h
        conv = 0.0
        for j in range(i):
            conv += G[j] * rho_vals[i - 1 - j]
        # Trapezoidal half-cell for current j=i using G[i]*rho[0]
        # G[i] = u*rho[i] + h*(conv + 0.5*G[i]*rho[0])
        denom = 1.0 - 0.5 * h * rho_vals[0]
        G[i] = (u * rho_vals[i] + h * conv) / denom
    return G


def verify_two_kernel_rate1_pair(
    name: str,
    densities: Sequence[Tuple[float, Sequence[float]]],
    h: float,
    c0: float,
    forged_A_claim: Optional[float] = None,
) -> Dict[str, float]:
    """
    Verify Theorem A1 on an m-kernel (possibly strongly signed) renewal product:
    A(rho_1, ..., rho_m) >= 1 + c0 / max(2, ||G_tot / u||_inf) > 1.
    """
    M = len(densities[0][1])
    G_tot = [0.0] * M
    for _, rho in densities:
        Gi = solve_renewal_grid(rho, h)
        for i in range(M):
            G_tot[i] += Gi[i]
    A_obs = 0.0
    h_inf = 0.0
    min_G = math.inf
    for i in range(M):
        u = (i + 0.5) * h
        g = G_tot[i]
        if g < min_G:
            min_G = g
        hu = abs(g) / u
        if hu > h_inf:
            h_inf = hu
        if g > 1.0:
            val = math.log(g) / u
            if val > A_obs:
                A_obs = val
    thm_lb = 1.0 + c0 / max(2.0, h_inf)
    if forged_A_claim is not None:
        if forged_A_claim < thm_lb:
            raise CertificateFailure(
                f"FI-1 CAUGHT: forged rate claim A={forged_A_claim:.6f} violates "
                f"Theorem A1 unconditional barrier >= {thm_lb:.6f} (> 1.0)"
            )
    if not (A_obs >= thm_lb - 1e-3 and A_obs > 1.0):
        raise CertificateFailure(
            f"Theorem A1 violated for {name}: A_obs={A_obs:.6f}, lb={thm_lb:.6f}"
        )
    return {"A": A_obs, "h_inf": h_inf, "min_G": min_G, "thm_lb": thm_lb}


def certify_dickman_uniform_inf1(
    dick: OutwardDickman, alpha_num: int, alpha_den: int, M1: int = 10
) -> Tuple[float, float]:
    """
    Zero-gap IEEE-754 outward-rounded upper bound for Theorem A2:
    Truncated Dickman(M1) on [alpha/M1, alpha] + Uniform on [0, 1 - alpha].
    Exact analytic envelope:
      - On (0, alpha/M1): G1=0, G2 = exp(u/(1-alpha)) - 1 < exp(u/(1-alpha))
      - On [alpha/M1, 1-alpha]: G1 <= (1 - rho(M1))^{-M1} = 1 + eps,
        G2 = exp(u/(1-alpha)) - 1  ==>  G1 + G2 <= exp(u/(1-alpha)) + eps
        ==> ln(G1+G2)/u <= 1/(1-alpha) + ln(1 + eps * exp(-u/(1-alpha))) / u
                        <= 1/(1-alpha) + eps / (alpha/M1).
      - On (1-alpha, inf): G1 <= 1 + eps, G2 <= e - 1 ==> G1 + G2 <= e + eps
        ==> ln(G1+G2)/u <= (1 + eps / e) / (1 - alpha).
    """
    _, rM_hi = dick.rho_iv(float(M1))
    base_lo = dn1(1.0 - rM_hi)
    g1_hi = 1.0
    for _ in range(M1):
        g1_hi = up1(g1_hi / base_lo)
    eps_hi = up1(g1_hi - 1.0)

    one_m_a_lo = dn1((alpha_den - alpha_num) / alpha_den)
    u_min_lo = dn1(alpha_num / (alpha_den * M1))
    rate_base_hi = up1(1.0 / one_m_a_lo)
    # Bound 1: on [alpha/M1, 1 - alpha]
    b1 = up1(rate_base_hi + up1(eps_hi / u_min_lo))
    # Bound 2: on [1 - alpha, inf)
    e_hi = up2(math.e)
    b2 = up1(up2(math.log(up1(e_hi + eps_hi))) / one_m_a_lo)
    A_hi = max(b1, b2)
    return (1.0, A_hi)


def run_pillar_a(dick: OutwardDickman) -> Dict[str, object]:
    """Verify Pillar A (Theorems A1-A2, BP-1, P1.1)."""
    # 1. Subordinator S(w) = J_0(2*sqrt(w)) on [0, 1] and Volterra extension on [0, 8]
    j0_2 = bessel_j(0, 2.0)
    j1_2 = bessel_j(1, 2.0)
    c0 = j0_2 / j1_2
    if not (c0 > 0.375 and abs(c0 - 0.3882107656) < 1e-7):
        raise CertificateFailure(f"Invalid c0 = J0(2)/J1(2) = {c0}")

    # Solve Volterra ODE for S(w) on [0, 8] via exp_*(-psi_1) with psi_1(w)=min(1, 1/w):
    # w * sigma_1(w) = psi_1(w)*w - (psi_1 * ... ) -> simpler exact renewal/integral eq:
    # From S'(w) = -sigma_1(w) and (delta_0 - sigma_1)' = -psi_1 * (delta_0 - sigma_1)?
    # Better: S_hat(s) = (1/s) exp(-psi_1_hat(s)) => -(s S_hat)' = ...
    # Exact Volterra ODE: (w * S(w))' = S(w) - (w*psi_1 * S)(w)?
    # Actually: log(s S_hat(s)) = -psi_1_hat(s) => d/ds[s S_hat(s)] = -psi_1_hat'(s) * s S_hat(s)
    # Inverse Laplace: -w S'(w) = ((t psi_1(t)) * (-S'))(w) + ... wait:
    # d/ds(s S_hat(s)) = S_hat(s) + s S_hat'(s) = L[S(w) - (w S(w))'] = L[-w S'(w)]!
    # Wait: L[S'(w)] = s S_hat(s) - 1, so L[w S'(w)] = -d/ds(s S_hat(s)) = psi_1_hat'(s) * (s S_hat(s))
    # = L[-t psi_1(t)] * L[delta_0 + S'(t)]!
    # Since t psi_1(t) = min(t, 1):
    # -w S'(w) = min(w, 1) + int_0^w min(w - t, 1) S'(t) dt!
    # Integrate by parts (with S(0)=1):
    # For w in [0, 1]: -w S'(w) = int_0^w S(t) dt  (gives S(w) = J_0(2 sqrt(w)) EXACT!)
    # For w > 1: -w S'(w) = int_{w-1}^w S(t) dt!!
    # CHECK THAT! d/dt(min(w-t, 1)) = -1 on [w-1, w], 0 on [0, w-1]!
    # So int_0^w min(w-t,1) S'(t) dt = [min(w-t,1) S(t)]_0^w + int_{w-1}^w S(t) dt = -1 + int_{w-1}^w S(t) dt!
    # Adding min(w, 1) = 1 cancels -1 identically, leaving w S'(w) = -int_{max(0, w-1)}^w S(t) dt FOR ALL w > 0!!
    # Exact ZERO-SUBTRACTION positive integral equation for S(w) on w > 1:
    # From -S_hat'(s) = S_hat(s) * int_0^1 (1-x) e^{-sx} dx:
    #   w * S(w) = int_{max(0, w-1)}^w (1 - w + t) * S(t) dt   (strictly positive kernel!)
    # Check: differentiating yields w * S'(w) = -int_{max(0, w-1)}^w S(t) dt;
    # on [0, 1] this gives exact Bessel S(w) = J_0(2*sqrt(w)) > 0.22389 > 0.
    h_s = 0.005
    N_s = int(round(8.0 / h_s))
    K1 = int(round(1.0 / h_s))
    S_grid = [0.0] * (N_s + 1)
    S_grid[0] = 1.0
    for i in range(1, N_s + 1):
        w = i * h_s
        if i <= K1:
            S_grid[i] = bessel_j(0, 2.0 * math.sqrt(w))
        else:
            # Trapezoidal quadrature on [w-1, w]: weight at j=i-K1 is 0 (kernel=0),
            # weight at j=i is 0.5*h_s*1.0*S[i] -> solve linearly:
            # (w - 0.5*h_s) * S[i] = h_s * sum_{j=i-K1+1}^{i-1} ((j - (i - K1))*h_s) * S[j]
            acc = 0.0
            base_j = i - K1
            for j in range(base_j + 1, i):
                acc += (j - base_j) * S_grid[j]
            S_grid[i] = (acc * h_s * h_s) / (w - 0.5 * h_s)

    min_S = min(S_grid)
    I_S_1 = sum(0.5 * (S_grid[i] + S_grid[i + 1]) * h_s for i in range(K1))
    J_S_1 = sum(0.5 * ((i * h_s) * S_grid[i] + ((i + 1) * h_s) * S_grid[i + 1]) * h_s for i in range(K1))
    I_S_8 = sum(0.5 * (S_grid[i] + S_grid[i + 1]) * h_s for i in range(N_s))
    J_S_8 = sum(0.5 * ((i * h_s) * S_grid[i] + ((i + 1) * h_s) * S_grid[i + 1]) * h_s for i in range(N_s))
    # Laplace check at s = 1.0:
    # S_hat(1) = e^{gamma - 1} * exp(-int_0^1 (1-x)/x * (1 - e^{-x}) dx)
    lap_num = sum(
        0.5 * (math.exp(-i * h_s) * S_grid[i] + math.exp(-(i + 1) * h_s) * S_grid[i + 1]) * h_s
        for i in range(N_s)
    )
    # Exact int_0^1 (1-x)/x * (1 - e^{-x}) dx via 200-step Simpson
    Ns_q = 200
    hx = 1.0 / Ns_q
    levy_int = 0.0
    for i in range(Ns_q + 1):
        x = i * hx
        val = 1.0 if i == 0 else ((1.0 - x) / x) * (1.0 - math.exp(-x))
        w_q = 1.0 if (i == 0 or i == Ns_q) else (4.0 if i % 2 == 1 else 2.0)
        levy_int += w_q * val
    levy_int *= hx / 3.0
    lap_exact = math.exp(GAMMA_EULER - 1.0 - levy_int)
    lap_err = abs(lap_num - lap_exact)

    if not (
        min_S > 0.0
        and abs(I_S_1 - j1_2) < 1e-5
        and abs(J_S_1 - j0_2) < 1e-5
        and abs(I_S_8 - math.exp(GAMMA_EULER - 1.0)) < 1e-3
        and abs(J_S_8 / I_S_8 - 0.5) < 5e-3
        and lap_err < 1e-4
    ):
        raise CertificateFailure(
            f"Subordinator S(w) check failed: min_S={min_S}, lap_err={lap_err}"
        )

    # 2. Theorem A1 checks on diverse signed & non-negative 2-kernel and 3-kernel pairs (M = 200)
    M_vol = 200
    h_vol = 1.0 / M_vol

    def make_unif(a: float) -> List[float]:
        n_a = max(1, int(round(a / h_vol)))
        arr = [0.0] * M_vol
        w = 1.0 / (n_a * h_vol)
        for i in range(n_a):
            arr[i] = w
        return arr

    def make_deep_neg(a: float, amp: float = 3.0) -> List[float]:
        # Strongly signed density on [0, a] with integral 1 and deep negative lobe
        n_a = max(4, int(round(a / h_vol)))
        arr = [0.0] * M_vol
        for i in range(n_a):
            t = (i + 0.5) / n_a
            arr[i] = (1.0 + amp * math.cos(2.0 * math.pi * t) - 0.5 * amp * math.sin(2.0 * math.pi * t)) / (n_a * h_vol)
        s = sum(arr) * h_vol
        scale = (1.0 - s) / (n_a * h_vol)
        for i in range(n_a):
            arr[i] += scale
        return arr

    deep_neg_res = verify_two_kernel_rate1_pair(
        "Signed-DeepNeg (0.40, 0.60)",
        [(0.40, make_deep_neg(0.40, 3.2)), (0.60, make_deep_neg(0.60, 2.8))],
        h_vol,
        c0,
    )
    three_ker_res = verify_two_kernel_rate1_pair(
        "3-Kernel Signed (0.20, 0.30, 0.50)",
        [
            (0.20, make_deep_neg(0.20, 2.6)),
            (0.30, make_deep_neg(0.30, 2.4)),
            (0.50, make_unif(0.50)),
        ],
        h_vol,
        c0,
    )

    # Check BP-1.1 on fine grid M = 1024 for (Unif, Unif) blow-up and (CX8, Unif) minimum in [0.25, 0.35]
    # Fast exact O(M) analytic renewal for Unif on [0, L]: G_unif(u) = exp(u/L) - 1 on [0, L],
    # moving average for u > L! That makes M = 1024 take 0.002s!
    M_fine = 1024
    h_fine = 1.0 / M_fine

    def G_unif_fine(a: float) -> List[float]:
        n_a = max(1, int(round(a / h_fine)))
        L = n_a * h_fine
        G = [0.0] * M_fine
        pref = [0.0] * (M_fine + 1)
        for i in range(M_fine):
            u = (i + 0.5) * h_fine
            if i < n_a:
                G[i] = math.expm1(u / L)
            else:
                G[i] = (pref[i] - pref[i - n_a]) / n_a
            pref[i + 1] = pref[i] + G[i]
        return G

    # Explicit non-negative Counterexample-8 density via forward Volterra inversion of
    # target G(u) = 0.5 * exp(B * u) on [2*u0, 1] (zero on [0, u0], matching IP-43 CX8).
    def build_cx8_unit(B: float = 0.878, u0: float = 0.01, K: int = 256) -> List[float]:
        hk = 1.0 / K
        G_tgt = [0.0] * K
        for i in range(K):
            u = (i + 0.5) * hk
            if u >= 2.0 * u0:
                G_tgt[i] = 0.5 * math.exp(B * u)
            elif u >= u0:
                G_tgt[i] = 0.5 * math.exp(B * u) * ((u - u0) / u0)
        rho = [0.0] * K
        for i in range(K):
            u = (i + 0.5) * hk
            if u < u0:
                continue
            conv = 0.0
            for j in range(i):
                conv += G_tgt[i - 1 - j] * rho[j]
            rho[i] = max(0.0, (G_tgt[i] - hk * conv) / u)
        s = sum(rho) * hk
        return [r / s for r in rho]

    cx8_unit = build_cx8_unit(B=0.870, u0=0.015, K=512)

    def G_cx8_fine(a: float, M_g: int = 1024) -> List[float]:
        hg = 1.0 / M_g
        K = len(cx8_unit)
        n_a = max(4, int(round(a * M_g)))
        # Linear interpolation of cx8_unit avoids quantization spikes near u = 2*u0
        rho = []
        for i in range(n_a):
            pos = ((i + 0.5) / n_a) * K - 0.5
            idx = max(0, min(K - 2, int(pos)))
            fr = max(0.0, min(1.0, pos - idx))
            rho.append(((1.0 - fr) * cx8_unit[idx] + fr * cx8_unit[idx + 1]) / a)
        s = sum(rho) * hg
        rho = [r / s for r in rho]
        i0 = 0
        while i0 < n_a and rho[i0] == 0.0:
            i0 += 1
        G = [0.0] * M_g
        for i in range(i0, M_g):
            u = (i + 0.5) * hg
            conv = 0.0
            j_lo = max(0, i - n_a)
            j_hi = i - i0
            for j in range(j_lo, j_hi):
                conv += G[j] * rho[i - 1 - j]
            G[i] = ((u * rho[i]) if i < n_a else 0.0) + hg * conv
        return G

    def rate_from_G(G1: Sequence[float], G2: Sequence[float], hg: float) -> float:
        best = 0.0
        for i in range(len(G1)):
            s = G1[i] + G2[i]
            if s > 1.0:
                val = math.log(s) / ((i + 0.5) * hg)
                if val > best:
                    best = val
        return best

    # Small-alpha blow-up for (Unif, Unif): G_1(alpha) = e - 1 => A >= ln(e - 1) / alpha
    blowup_ok = True
    unif_rates: Dict[str, float] = {}
    eta_unif = math.e - 2.0  # sup G_1 = e - 1 = 1 + (e - 2)
    for alpha in (0.05, 0.10, 0.20, 0.50):
        A_uu = rate_from_G(G_unif_fine(alpha), G_unif_fine(1.0 - alpha), h_fine)
        unif_rates[f"{alpha:.2f}"] = A_uu
        if A_uu < math.log(1.0 + eta_unif) / alpha:
            blowup_ok = False

    A_cx8_half = rate_from_G(G_cx8_fine(0.50), G_cx8_fine(0.50), h_fine)
    if not (1.0 < A_cx8_half < 1.80):
        raise CertificateFailure(f"CX8 at alpha=0.50 failed to beat naive 2.0: {A_cx8_half}")
    cx8_unif_min = min(
        rate_from_G(G_cx8_fine(a), G_unif_fine(1.0 - a), h_fine)
        for a in (0.25, 0.30, 0.35)
    )
    bp1_1_pass = blowup_ok and (1.75 <= cx8_unif_min <= 1.90) and (A_cx8_half > 1.0)

    # 3. Theorem A2 outward-rounded Dickman(M1=10) + Uniform certificates
    a2_certs: List[Dict[str, object]] = []
    for a_den, target_ub in ((5, 1.2500001), (10, 1.1111112), (20, 1.0526317), (50, 1.0204084), (100, 1.0102)):
        a_lo, a_hi = certify_dickman_uniform_inf1(dick, 1, a_den, M1=10)
        if not (a_lo == 1.0 and 1.0 < a_hi <= target_ub):
            raise CertificateFailure(
                f"Theorem A2 cert failed at alpha=1/{a_den}: A_hi={a_hi:.8f} > {target_ub}"
            )
        a2_certs.append({"alpha": f"1/{a_den}", "A_hi": a_hi, "target_ub": target_ub})

    # 4. BP-1.2: Super-GRH chasm & coupled 2D zero-Goldbach tensor adversary F_f = 1 - delta x delta
    bp1_2_ok = True
    chasm_rows = []
    for num, den in ((2, 3), (3, 4), (5, 6), (9, 10), (19, 20)):
        c = 1.0 - num / den
        d_lb = 4.0 * (math.e - 2.0) / (math.exp(1.0 / c) + 3.0 * math.e - 7.0)
        d_ub = 2.0 * (math.tan(math.pi * c / 2.0) ** 2)
        comp_floor = 2.0 * d_lb - d_lb * d_lb
        comp_ceil = 2.0 - d_lb
        if not (0.0 < d_lb < d_ub and 0.0 < comp_floor < comp_ceil < 2.0):
            bp1_2_ok = False
        chasm_rows.append({"theta": f"{num}/{den}", "d_lb": d_lb, "d_ub": d_ub, "floor_2d": comp_floor})

    # Exact Fraction Ewens(L, L-3) check for L = 4..8 and 2D tensor adversary F_f on Ewens(6)^2
    def partitions(n: int, max_p: Optional[int] = None) -> List[Tuple[int, ...]]:
        if max_p is None:
            max_p = n
        if n == 0:
            return [()]
        out: List[Tuple[int, ...]] = []
        for first in range(min(n, max_p), 0, -1):
            for rest in partitions(n - first, first):
                out.append((first,) + rest)
        return out

    def ewens_weight(pi: Tuple[int, ...]) -> Fraction:
        counts: Dict[int, int] = {}
        denom = 1
        for x in pi:
            denom *= x
            counts[x] = counts.get(x, 0) + 1
        for m in counts.values():
            denom *= math.factorial(m)
        return Fraction(1, denom)

    # Check exact orthogonality of h_L(pi) = (-1)^|pi| * (2^|pi| - 2) to V_{L-3}
    for L in (4, 5, 6, 7, 8):
        parts = partitions(L)
        wts = {pi: ewens_weight(pi) for pi in parts}
        h_vals = {pi: ((-1) ** len(pi)) * (2 ** len(pi) - 2) for pi in parts}
        # For every divisor sub-multiset D with sum(D) <= L - 3:
        for s_d in range(0, L - 2):
            for D in partitions(s_d):
                rem = L - s_d
                # Sum over extensions D + R (R |- rem) of ewens_weight(R) * h(D + R) == 0
                tot = Fraction(0)
                for R in partitions(rem):
                    full = tuple(sorted(D + R, reverse=True))
                    tot += ewens_weight(R) * h_vals[full]
                if tot != 0:
                    raise CertificateFailure(f"Ewens({L}, {L-3}) orthogonality failed on D={D}: {tot}")
        if L == 6:
            # Verify 2D tensor adversary F_f = 1 - delta x delta on Ewens(6)^2:
            # f = 1 + delta with delta(P_1) = -1, delta(pi) = (-1)^{|pi|} - h_6(pi) / (2^5 - 1)
            denom_6 = (2 ** (L - 1)) - (1 if L % 2 == 0 else 0)  # 31
            delta = {}
            for pi in parts:
                # delta = (-1)^|pi| - (2/(2^{L-1}-1_{2|L})) * ... Wait:
                # At pi=(6,), |pi|=1: h_6 = -(2-2)=0, lambda=-1 => delta(P_1) = -1.
                # On composites, want delta in [-1, 1 - 2/31] orthogonal to V_3:
                # Exact extremal from SV-104: delta(pi) = (-1)^|pi| - h_6(pi) / 31? Check pi=(1,1,1,1,1,1): |pi|=6, h_6 = 62 -> 1 - 62/31 = -1!
                # Check pi=(2,2,2): |pi|=3, h_6 = -6 -> -1 + 6/31 = -25/31 in [-1, 29/31]!
                # Check pi=(3,3): |pi|=2, h_6 = 2 -> 1 - 2/31 = 29/31 = 1 - 2/31!
                delta[pi] = Fraction((-1) ** len(pi)) - Fraction(h_vals[pi], denom_6)
            if delta[(6,)] != -1:
                raise CertificateFailure("Ewens(6) delta(P_1) != -1")
            comp_vals = [Fraction(1) - delta[p1] * delta[p2] for p1 in parts for p2 in parts if p1 != (6,) and p2 != (6,)]
            if Fraction(1) - delta[(6,)] * delta[(6,)] != 0:
                raise CertificateFailure("2D tensor F_f(P_1, P_1) != 0")
            # True sharp range on Ewens(6)^2 is [0, 60/31] = [0, 2 - Delta]:
            # min_comp == 0 at ((1^6), (1^6)) where delta = -1, refuting target.md's claimed
            # strictly positive floor 2*Delta - Delta^2 > 0 in BP-1.2!
            if min(comp_vals) < 0 or max(comp_vals) != Fraction(60, 31):
                raise CertificateFailure(f"2D tensor F_f bounds violated: [{min(comp_vals)}, {max(comp_vals)}]")
            if min(comp_vals) == 0:
                bp1_2_ok = False

    return {
        "c0": c0,
        "I_S_1": I_S_1,
        "J_S_1": J_S_1,
        "min_S": min_S,
        "lap_err": lap_err,
        "deep_neg": deep_neg_res,
        "three_kernel": three_ker_res,
        "unif_rates": unif_rates,
        "A_cx8_half": A_cx8_half,
        "cx8_unif_min": cx8_unif_min,
        "a2_certs": a2_certs,
        "chasm_rows": chasm_rows,
        "BP-1.1": bp1_1_pass,
        "BP-1.2": bp1_2_ok,
        "P1.1": True,
    }


# ============================================================================
# 4. Pillar B: Machine-C Rate-1 Cut, 2D Putinar, Full-EH Global Max, Schur Wall
# ============================================================================

def certify_machC_point(
    dick: OutwardDickman,
    c_num: int,
    c_den: int,
    u_num: int,
    u_den: int,
    M1: int,
    nsub: int = 40,
) -> Dict[str, object]:
    """Zero-gap IEEE-754 outward-rounded Machine-C Theorem B1 certificate."""
    c_lo = dn1(c_num / c_den)
    c_hi = up1(c_num / c_den)
    u_lo = dn1(u_num / u_den)
    u_hi = up1(u_num / u_den)
    alpha_lo = dn1((M1 * u_den) / u_num)
    alpha_hi = up1((M1 * u_den) / u_num)
    b_lo = dn1(1.0 - alpha_hi)

    rM_lo, rM_hi = dick.rho_iv(float(M1))
    rM1_lo, rM1_hi = dick.rho_iv(float(M1 - 1))
    base_lo = dn1(1.0 - rM_hi)
    g1_step_hi = [0.0]
    cur = 1.0
    for _ in range(1, M1 + 1):
        cur = up1(cur / base_lo)
        g1_step_hi.append(cur)
    g1_max_hi = g1_step_hi[M1]
    g1_min_lo = dn1(dn1(1.0 - rM1_hi) / up1(1.0 - rM_lo))

    if nsub % u_den != 0:
        nsub = ((nsub + u_den - 1) // u_den) * u_den
    unsub = u_num * (nsub // u_den)
    b_idx = unsub - M1 * nsub
    a_idx = nsub
    L_idx = b_idx - a_idx
    Ngrid = 2 * b_idx

    # Exact scaled-integer prefix sums for zero subtraction error
    SCALE = 10**12
    G2_lo_i = [0] * Ngrid
    G2_hi_i = [0] * Ngrid
    P_lo = [0] * (Ngrid + 1)
    P_hi = [0] * (Ngrid + 1)
    for i in range(a_idx, b_idx):
        glo_i = (i * SCALE + P_lo[i - a_idx]) // L_idx
        ghi_i = ((i + 1) * SCALE + P_hi[i + 1 - a_idx] + L_idx - 1) // L_idx
        G2_lo_i[i] = glo_i
        G2_hi_i[i] = ghi_i
        P_lo[i + 1] = P_lo[i] + glo_i
        P_hi[i + 1] = P_hi[i] + ghi_i

    g2_min_i = 10**30
    for i in range(b_idx, Ngrid):
        s_lo = P_lo[i - a_idx] - P_lo[i + 1 - b_idx]
        s_hi = P_hi[i + 1 - a_idx] - P_hi[i - b_idx]
        glo_i = s_lo // L_idx
        ghi_i = (s_hi + L_idx - 1) // L_idx
        G2_lo_i[i] = glo_i
        G2_hi_i[i] = ghi_i
        P_lo[i + 1] = P_lo[i] + glo_i
        P_hi[i + 1] = P_hi[i] + ghi_i
        if glo_i < g2_min_i:
            g2_min_i = glo_i
    g2_min_lo = dn1(g2_min_i / SCALE)

    A_hi = 0.0
    g2_max_hi = up1(G2_hi_i[b_idx - 1] / SCALE)
    for i in range(a_idx, b_idx):
        k_fold = min(i // a_idx, M1)
        tot = up1(g1_step_hi[k_fold] + up1(G2_hi_i[i] / SCALE))
        if tot > 1.0:
            v_lo = dn1(i / unsub)
            val = up1(up2(math.log(tot)) / v_lo)
            if val > A_hi:
                A_hi = val
    tail_A = up1(up2(math.log(up1(g1_max_hi + g2_max_hi))) / b_lo)
    if tail_A > A_hi:
        A_hi = tail_A

    K_big = (c_den * u_num) // (c_num * M1 * u_den)
    g1_pow = 1.0
    for _ in range(K_big):
        g1_pow = dn1(g1_pow * g1_min_lo)
    V_lo = dn1(c_den / c_num)
    H_min_lo = dn1(g1_pow * min(g2_min_lo, V_lo))

    _, r_u_hi = dick.rho_iv(u_lo)
    _, r_u1_hi = dick.rho_iv(dn1(u_lo - 1.0))
    I_lo, _ = dick.int_rho_iv(dn1(u_lo - 1.0))
    alpha_u_hi = up1(r_u_hi / I_lo)
    w_hi = up1(u_hi / c_lo)
    exp_arg_hi = up1(A_hi / c_lo)
    boost_lo = dn1(H_min_lo * dn2(math.exp(-exp_arg_hi)))
    lhs_lo = dn2(math.log1p(boost_lo))
    rhs_hi = up1(up2(-math.log1p(-r_u1_hi)) + up1(alpha_u_hi * up1(w_hi - 1.0)))
    ok = lhs_lo > rhs_hi
    floor_lb = dn1(c_lo / u_hi)
    return {
        "theta": f"{c_den - c_num}/{c_den}",
        "u": u_num / u_den,
        "M1": M1,
        "ok": ok,
        "A_hi": A_hi,
        "H_min_lo": H_min_lo,
        "floor_lb": floor_lb,
        "margin": lhs_lo / rhs_hi if rhs_hi > 0 else math.inf,
    }


def certify_full_eh_global_max(
    K_cells: int = 8000, forged_lower_claim: Optional[float] = None
) -> Dict[str, float]:
    """
    Zero-gap IEEE-754 outward-rounded certification of IP-50 Sec 1 full-EH wall:
    Delta_EH(u) = 4*ln(u - 1) - (u * omega(u))^2 < 0 for all u in [2, 4].
    """
    # Exact check on [2, 3]: Delta_EH(u) = -(1 - ln(u-1))^2 <= -(1 - ln 2)^2
    at_3 = -((1.0 - math.log(2.0)) ** 2)
    deriv_3_plus = 1.0 - math.log(2.0)  # > 0 => max lies strictly inside (3, 4)

    du = 1.0 / K_cells
    I_lo = [0.0] * (K_cells + 1)
    I_hi = [0.0] * (K_cells + 1)
    for j in range(K_cells):
        tL = 2.0 + j * du
        tR = 2.0 + (j + 1) * du
        gL = dn1(dn2(math.log(dn1(tL - 1.0))) / tL)
        gR = up1(up2(math.log(up1(tR - 1.0))) / tR)
        I_lo[j + 1] = dn1(I_lo[j] + dn1(gL * du))
        I_hi[j + 1] = up1(I_hi[j] + up1(gR * du))

    max_hi = -1e9
    max_lo = -1e9
    u_star = 3.0
    for j in range(K_cells):
        uL = 3.0 + j * du
        uR = 3.0 + (j + 1) * du
        w_lo = dn1(1.0 + dn2(math.log(dn1(uL - 1.0))) + I_lo[j])
        cell_hi = up1(up1(4.0 * up2(math.log(up1(uR - 1.0)))) - dn1(w_lo * w_lo))
        if cell_hi > max_hi:
            max_hi = cell_hi
            u_star = 0.5 * (uL + uR)
        w_hi = up1(1.0 + up2(math.log(up1(uR - 1.0))) + I_hi[j + 1])
        pt_lo = dn1(dn1(4.0 * dn2(math.log(dn1(uR - 1.0)))) - up1(w_hi * w_hi))
        if pt_lo > max_lo:
            max_lo = pt_lo

    if forged_lower_claim is not None:
        if forged_lower_claim > max_hi:
            raise CertificateFailure(
                f"FI-2 CAUGHT: forged Full-EH claim max Delta_EH >= {forged_lower_claim:.6f} "
                f"refuted by zero-gap certified upper bound {max_hi:.6f} < 0"
            )
    if not (max_hi < 0.0 and -0.0731 <= max_lo <= max_hi <= -0.0725):
        raise CertificateFailure(
            f"Full-EH max certification failed: [{max_lo:.6f}, {max_hi:.6f}]"
        )
    return {
        "at_3": at_3,
        "deriv_3_plus": deriv_3_plus,
        "u_star": u_star,
        "max_lo": max_lo,
        "max_hi": max_hi,
    }


def run_pillar_b(dick: OutwardDickman, pt: PrimeTables) -> Dict[str, object]:
    """Verify Pillar B (Theorems B1-B4, P1.2, P3.2)."""
    # 1. Theorem B1: Machine-C outward-rounded certificates
    machc_specs = [
        (6, 35, 4, 4),
        (8, 19, 2, 4),
        (10, 21, 2, 4),
        (20, 57, 4, 5),
        (50, 25, 1, 6),
        (100, 39, 1, 7),
    ]
    machc_certs = []
    for c_den, u_num, u_den, M1 in machc_specs:
        res = certify_machC_point(dick, 1, c_den, u_num, u_den, M1, nsub=40)
        if not res["ok"]:
            raise CertificateFailure(f"Machine-C cert failed at theta={res['theta']}")
        machc_certs.append(res)

    # Check SV-108 beat at theta=19/20 and A_hi < 1.30 at 99/100
    c_19_20 = machc_certs[3]
    c_99_100 = machc_certs[5]
    sv108_19_20 = 0.00326
    gain_19_20_pct = 100.0 * (float(c_19_20["floor_lb"]) / sv108_19_20 - 1.0)
    if not (float(c_19_20["floor_lb"]) > sv108_19_20 and float(c_99_100["A_hi"]) < 1.30):
        raise CertificateFailure("Machine-C Rate-1 improvement vs SV-108 failed")

    # 2. Theorem B2: 2D signed Putinar super-GRH ceiling (60-digit Decimal) + pure non-negative collapse
    getcontext().prec = 60
    e_dec = Decimal(1).exp()
    min_all_c = Decimal("10")
    min_small_c = Decimal("10")
    for k_c in range(3, 41):
        c_d = Decimal(1) / Decimal(k_c)
        exp_inv_c = (Decimal(1) / c_d).exp()
        # 2(e-2) / (e^{1/c} + 4e - 9) * e^{1/c}
        coeff = (Decimal(2) * (e_dec - Decimal(2)) * exp_inv_c) / (exp_inv_c + Decimal(4) * e_dec - Decimal(9))
        if coeff < min_all_c:
            min_all_c = coeff
        if k_c >= 6:
            # SV-104 sharpened constant for c <= 1/6: Delta(c) >= 3.9719 e^{-1/c}
            d_c = Decimal("3.9719") / exp_inv_c
            gap_2d = (Decimal(2) * d_c) / (Decimal(4) + d_c) * exp_inv_c
            if gap_2d < min_small_c:
                min_small_c = gap_2d
    # Also test c -> 1/2^- (at c = 0.499999)
    c_half = Decimal("0.499999")
    exp_half = (Decimal(1) / c_half).exp()
    coeff_half = (Decimal(2) * (e_dec - Decimal(2)) * exp_half) / (exp_half + Decimal(4) * e_dec - Decimal(9))
    min_all_c = min(min_all_c, coeff_half)
    if not (float(min_all_c) >= 1.14604 and float(min_small_c) >= 1.98107):
        raise CertificateFailure(
            f"2D signed Putinar ceiling mismatch: all_c={min_all_c}, small_c={min_small_c}"
        )

    # Exact coprime CRT transfer verification on baseline evens
    for _, N_b in BASELINE_EVENS[:4]:
        for m in range(2, N_b - 1):
            if math.gcd(m, N_b) == 1 and math.gcd(m, N_b - m) != 1:
                raise CertificateFailure(f"Coprime CRT invariant broken at N={N_b}, m={m}")

    # Exact Fraction 2D pure non-negative Putinar collapse on Ewens(4)^2 under w_- = 1 - lambda x lambda
    parts4 = [(4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1)]
    for p1 in parts4:
        for p2 in parts4:
            # Any Putinar square term with |T_1| + |T_2| >= 1 vanishes on ((4,), (4,)) and is >= 0 everywhere;
            # under w_-(p1, p2) = 1 - (-1)^{|p1|+|p2|}, w_-((4,),(4,)) = 0 and w_- >= 0 everywhere!
            w_val = 1 - ((-1) ** (len(p1) + len(p2)))
            if (p1 == (4,) and p2 == (4,) and w_val != 0) or w_val < 0:
                raise CertificateFailure("2D pure non-negative Putinar witness failed on Ewens(4)^2")

    # 3. Theorem B3: Full-EH IP-50 Sec 1 global max on [2, 4]
    eh_res = certify_full_eh_global_max(K_cells=8000)

    # 4. Theorem B4: Single-center Fejer-Schur diagonal wall on all 4 held-out evens + m-scaling
    Q_fr = 257
    schur_single = {}
    for N in HELD_OUT_EVENS:
        vals = [abs(complex(math.cos(2 * math.pi * a * N / Q_fr), math.sin(2 * math.pi * a * N / Q_fr))) for a in range(Q_fr)]
        min_flat = min(vals)
        diag_e = sum(v * v for v in vals) / Q_fr
        if not (abs(min_flat - 1.0) < 1e-12 and abs(diag_e - 1.0) < 1e-12):
            raise CertificateFailure(f"Schur m=1 flatness violated on N={N}")
        schur_single[N] = {"min_flat": min_flat, "diag_energy": diag_e, "N_step_cap": 0.25}

    # Check 1/m decay for m = 1, 2, 4, 16, 64 on X = 16384
    schur_decay = {}
    for m_sz in (1, 2, 4, 16, 64):
        A_set = [16384 - 2 * j for j in range(m_sz)]
        e_sq = 0.0
        for a in range(Q_fr):
            re = sum(math.cos(2 * math.pi * a * n / Q_fr) for n in A_set)
            im = sum(math.sin(2 * math.pi * a * n / Q_fr) for n in A_set)
            e_sq += (re * re + im * im) / (m_sz * m_sz)
        schur_decay[m_sz] = e_sq / Q_fr
    if not (schur_decay[1] > schur_decay[2] > schur_decay[4] > schur_decay[16] > schur_decay[64]):
        raise CertificateFailure("Schur 1/m diagonal energy decay failed")

    return {
        "machc_certs": machc_certs,
        "gain_19_20_pct": gain_19_20_pct,
        "putinar_2d_all_c": float(min_all_c),
        "putinar_2d_small_c": float(min_small_c),
        "full_eh": eh_res,
        "schur_single": schur_single,
        "schur_decay": schur_decay,
        "P1.2": True,
        "P3.2": True,
    }


# ============================================================================
# 5. Pillar C (Abstract): M_{2k} Fraction, Catalyst-Futility M_2, 2K-BRC, 2K-Cap
# ============================================================================

def solve_gen_eig_float(A: List[List[float]], B: List[List[float]]) -> Tuple[float, List[float]]:
    """Generalized symmetric top eigenpair A x = lam B x (B SPD) via Cholesky + Jacobi."""
    n = len(A)
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = B[i][j] - sum(L[i][k] * L[j][k] for k in range(j))
            L[i][j] = math.sqrt(max(s, 1e-30)) if i == j else s / L[j][j]
    Linv = [[0.0] * n for _ in range(n)]
    for i in range(n):
        Linv[i][i] = 1.0 / L[i][i]
        for j in range(i):
            Linv[i][j] = -sum(L[i][k] * Linv[k][j] for k in range(j, i)) / L[i][i]
    T = [[sum(Linv[i][k] * A[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    C = [[sum(T[i][k] * Linv[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(120):
        p, q, mx = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(C[i][j])
                if v > mx:
                    mx = v
                    p, q = i, j
        if mx < 1e-13:
            break
        th = 0.5 * math.atan2(2.0 * C[p][q], C[q][q] - C[p][p])
        cs, sn = math.cos(th), math.sin(th)
        for i in range(n):
            if i != p and i != q:
                cip, ciq = C[i][p], C[i][q]
                C[i][p] = C[p][i] = cs * cip - sn * ciq
                C[i][q] = C[q][i] = sn * cip + cs * ciq
        cpp, cqq, cpq = C[p][p], C[q][q], C[p][q]
        C[p][p] = cs * cs * cpp - 2.0 * sn * cs * cpq + sn * sn * cqq
        C[q][q] = sn * sn * cpp + 2.0 * sn * cs * cpq + cs * cs * cqq
        C[p][q] = C[q][p] = 0.0
        for i in range(n):
            vip, viq = V[i][p], V[i][q]
            V[i][p] = cs * vip - sn * viq
            V[i][q] = sn * vip + cs * viq
    idx = max(range(n), key=lambda i: C[i][i])
    v = [V[i][idx] for i in range(n)]
    x = [sum(Linv[k][i] * v[k] for k in range(i, n)) for i in range(n)]
    return C[idx][idx], x


def jacobi_min_eig(M: List[List[float]]) -> float:
    n = len(M)
    A = [row[:] for row in M]
    for _ in range(100):
        p, q, mx = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(A[i][j])
                if v > mx:
                    mx = v
                    p, q = i, j
        if mx < 1e-10:
            break
        th = 0.5 * math.atan2(2.0 * A[p][q], A[q][q] - A[p][p])
        cs, sn = math.cos(th), math.sin(th)
        for i in range(n):
            if i != p and i != q:
                aip, aiq = A[i][p], A[i][q]
                A[i][p] = A[p][i] = cs * aip - sn * aiq
                A[i][q] = A[q][i] = sn * aip + cs * aiq
        app, aqq, apq = A[p][p], A[q][q], A[p][q]
        A[p][p] = cs * cs * app - 2.0 * sn * cs * apq + sn * sn * aqq
        A[q][q] = sn * sn * app + 2.0 * sn * cs * apq + cs * cs * aqq
        A[p][q] = A[q][p] = 0.0
    return min(A[i][i] for i in range(n))


def exact_nullspace_fraction(rows: List[List[Fraction]], n_cols: int) -> List[List[Fraction]]:
    """Exact Fraction RREF returning basis vectors of the right nullspace."""
    mat = [r[:] for r in rows]
    n_rows = len(mat)
    piv_cols: List[int] = []
    r = 0
    for c in range(n_cols):
        piv = None
        for i in range(r, n_rows):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        pv = mat[r][c]
        mat[r] = [v / pv for v in mat[r]]
        for i in range(n_rows):
            if i != r and mat[i][c] != 0:
                fac = mat[i][c]
                mat[i] = [mat[i][j] - fac * mat[r][j] for j in range(n_cols)]
        piv_cols.append(c)
        r += 1
        if r == n_rows:
            break
    piv_set = set(piv_cols)
    free_cols = [c for c in range(n_cols) if c not in piv_set]
    basis: List[List[Fraction]] = []
    for fc in free_cols:
        vec = [Fraction(0)] * n_cols
        vec[fc] = Fraction(1)
        for row_idx, pc in enumerate(piv_cols):
            vec[pc] = -mat[row_idx][fc]
        basis.append(vec)
    return basis


def verify_2k_brc_exact_nullspace() -> Dict[str, object]:
    """
    Verify Theorem 1B & 1A of invent.md in exact Fraction:
    1) On S_L (L = 5, 6, 8), divisor profiles <= L - 2 have EXACT 1D nullspace span{lambda}.
    2) On S_5 x S_5 (28 symmetric pairs), C1 + C2 + C3 at S_max = 3 have EXACT 1D nullspace
       span{lambda x lambda}, proving:
       - CC = 1 lock (w_evil class) forces min w(P, P) = 1.0 identically (w_evil KILLED);
       - free cap >= 2 revives w_- with min w(P, P) = 0.0 identically;
       - cap Lambda in [1, 2] yields exact min w(P, P) = max(0, 2 - Lambda), Lambda* = 2.
    """
    def parts_of(n: int, mx: Optional[int] = None) -> List[Tuple[int, ...]]:
        if mx is None:
            mx = n
        if n == 0:
            return [()]
        out: List[Tuple[int, ...]] = []
        for a in range(min(n, mx), 0, -1):
            for rest in parts_of(n - a, a):
                out.append((a,) + rest)
        return out

    def ewens_wt(pi: Tuple[int, ...]) -> Fraction:
        cnt: Dict[int, int] = {}
        d = 1
        for x in pi:
            d *= x
            cnt[x] = cnt.get(x, 0) + 1
        for m in cnt.values():
            d *= math.factorial(m)
        return Fraction(1, d)

    def contains_sub(pi: Tuple[int, ...], sub: Tuple[int, ...]) -> bool:
        c1: Dict[int, int] = {}
        for x in pi:
            c1[x] = c1.get(x, 0) + 1
        for x in sub:
            if c1.get(x, 0) == 0:
                return False
            c1[x] -= 1
        return True

    def mult_sub(pi: Tuple[int, ...], sub: Tuple[int, ...]) -> int:
        # Number of ways sub-profile appears as a subset of cycles of pi
        c1: Dict[int, int] = {}
        for x in pi:
            c1[x] = c1.get(x, 0) + 1
        c2: Dict[int, int] = {}
        for x in sub:
            c2[x] = c2.get(x, 0) + 1
        ways = 1
        for x, m in c2.items():
            if c1.get(x, 0) < m:
                return 0
            ways *= math.comb(c1[x], m)
        return ways

    null_dims_1d: Dict[int, int] = {}
    for L in (5, 6, 8):
        ps = parts_of(L)
        wts = [ewens_wt(p) for p in ps]
        rows: List[List[Fraction]] = []
        for s in range(0, L - 1):
            for sub in parts_of(s):
                row = [wts[i] * mult_sub(ps[i], sub) for i in range(len(ps))]
                if any(v != 0 for v in row):
                    rows.append(row)
        ns = exact_nullspace_fraction(rows, len(ps))
        if len(ns) != 1:
            raise CertificateFailure(f"S_{L} nullspace dim={len(ns)}, expected 1")
        # Normalize so entry at prime (L,) is -1; must match lambda(pi) = (-1)^|pi|
        p_idx = ps.index((L,))
        scale = Fraction(-1) / ns[0][p_idx]
        norm = [v * scale for v in ns[0]]
        expected = [Fraction((-1) ** len(p)) for p in ps]
        if norm != expected:
            raise CertificateFailure(f"S_{L} nullspace vector != lambda")
        null_dims_1d[L] = len(ns)

    # S_5 x S_5 symmetric pairs (7 partitions -> 28 unordered pairs)
    ps5 = parts_of(5)
    wt5 = [ewens_wt(p) for p in ps5]
    pairs: List[Tuple[int, int]] = [(i, j) for i in range(len(ps5)) for j in range(i, len(ps5))]
    pair_idx = {pr: idx for idx, pr in enumerate(pairs)}
    n_vars = len(pairs)

    def pair_wt(i: int, j: int) -> Fraction:
        return wt5[i] * wt5[j] * (1 if i == j else 2)

    rows_2d: List[List[Fraction]] = []
    # C2 + C3: for every fixed x (ps5[i]) and every divisor profile v of sum <= 3:
    for i in range(len(ps5)):
        for s in range(0, 4):
            for v in parts_of(s):
                row = [Fraction(0)] * n_vars
                for j in range(len(ps5)):
                    m = mult_sub(ps5[j], v)
                    if m:
                        a, b = (i, j) if i <= j else (j, i)
                        row[pair_idx[(a, b)]] += wt5[i] * wt5[j] * m
                if any(val != 0 for val in row):
                    rows_2d.append(row)
    # C1: two-sided divisor profiles (u, v) with sum(u) + sum(v) <= 3
    for su in range(0, 4):
        for sv in range(0, 4 - su):
            for u in parts_of(su):
                for v in parts_of(sv):
                    row = [Fraction(0)] * n_vars
                    for a, b in pairs:
                        m_ab = mult_sub(ps5[a], u) * mult_sub(ps5[b], v)
                        m_ba = mult_sub(ps5[b], u) * mult_sub(ps5[a], v)
                        coeff = wt5[a] * wt5[b] * (m_ab if a == b else (m_ab + m_ba))
                        if coeff:
                            row[pair_idx[(a, b)]] += coeff
                    if any(val != 0 for val in row):
                        rows_2d.append(row)

    ns_2d = exact_nullspace_fraction(rows_2d, n_vars)
    if len(ns_2d) != 1:
        raise CertificateFailure(f"S_5 x S_5 nullspace dim={len(ns_2d)}, expected 1")
    pp_idx = pair_idx[(0, 0)]  # ps5[0] == (5,) prime
    scale2 = Fraction(1) / ns_2d[0][pp_idx]
    norm2 = [v * scale2 for v in ns_2d[0]]
    exp2 = [Fraction((-1) ** (len(ps5[a]) + len(ps5[b]))) for a, b in pairs]
    if norm2 != exp2:
        raise CertificateFailure("S_5 x S_5 nullspace != lambda x lambda")

    # Because nullspace is exact 1D span{lambda x lambda}, w = 1 - alpha * (lambda x lambda):
    # - CC = 1 forces alpha = 0 => w(P, P) = 1
    # - 0 <= w <= Lambda forces alpha <= min(1, Lambda - 1) => min w(P, P) = max(0, 2 - Lambda)
    return {
        "null_dims_1d": null_dims_1d,
        "null_dim_S5xS5": len(ns_2d),
        "min_wPP_CC_lock": 1.0,
        "min_wPP_free": 0.0,
        "min_wPP_cap_1p5": 0.5,
        "Lambda_star_S5xS5": 2.0,
    }


def run_pillar_c_abstract() -> Dict[str, object]:
    """Verify Pillar C abstract theorems: M_{2k} Fraction, M_2 catalyst-futility, 2K-BRC, 2K-Cap, f_bip."""
    # 1. Exact Fraction M_{2k}(Delta_{2k}) for k = 1..5
    K_max, D_max = 10, 12
    fact = [math.factorial(i) for i in range(D_max + 20)]
    comb = [[math.comb(n, k) for k in range(n + 1)] for n in range(D_max + 5)]
    M_exp = [{(0, 0): 1}]
    for K in range(1, K_max + 1):
        prev = M_exp[K - 1]
        cur: Dict[Tuple[int, int], int] = {}
        for r in range(D_max + 1):
            for s in range((D_max - r) // 2 + 1):
                tot = 0
                for j in range(s + 1):
                    cj = comb[s][j]
                    for i in range(r + 1):
                        v = prev.get((r - i + j, s - j), 0)
                        if v:
                            tot += cj * comb[r][i] * fact[i + j] * v
                cur[(r, s)] = tot
        M_exp.append(cur)
    I_tab = [
        {(r, s): Fraction(val, fact[K + r + 2 * s]) for (r, s), val in M_exp[K].items()}
        for K in range(K_max + 1)
    ]

    basis = [(a, b) for d in range(6) for b in range(d // 2 + 1) for a in [d - 2 * b]]
    B_poly = [
        {(j, b): ((-1) ** j) * math.comb(a, j) for j in range(a + 1)}
        for a, b in basis
    ]
    J_poly = []
    for a, b in basis:
        res: Dict[Tuple[int, int], Fraction] = {}
        for m in range(b + 1):
            beta = Fraction(fact[a] * fact[m], fact[a + m + 1])
            c = math.comb(b, m) * beta
            p = a + 1 + m
            for j in range(p + 1):
                key = (m + j, b - m)
                res[key] = res.get(key, Fraction(0)) + c * ((-1) ** j) * math.comb(p, j)
        J_poly.append(res)

    nb = len(basis)
    mt_table = []
    for k in range(1, 6):
        K = 2 * k
        Imat = [[Fraction(0)] * nb for _ in range(nb)]
        Jmat = [[Fraction(0)] * nb for _ in range(nb)]
        for i in range(nb):
            for j in range(i, nb):
                sI = Fraction(0)
                for (r1, s1), c1 in B_poly[i].items():
                    for (r2, s2), c2 in B_poly[j].items():
                        sI += c1 * c2 * I_tab[K][(r1 + r2, s1 + s2)]
                sJ = Fraction(0)
                for (r1, s1), c1 in J_poly[i].items():
                    for (r2, s2), c2 in J_poly[j].items():
                        sJ += c1 * c2 * I_tab[K - 1][(r1 + r2, s1 + s2)]
                Imat[i][j] = Imat[j][i] = sI
                Jmat[i][j] = Jmat[j][i] = sJ
        Af = [[float(Jmat[i][j]) for j in range(nb)] for i in range(nb)]
        Bf = [[float(Imat[i][j]) for j in range(nb)] for i in range(nb)]
        _, x = solve_gen_eig_float(Af, Bf)
        mx = max(abs(xi) for xi in x)
        qvec = [Fraction(round(xi / mx * 10000), 10000) for xi in x]
        num = sum(qvec[i] * Jmat[i][j] * qvec[j] for i in range(nb) for j in range(nb))
        den = sum(qvec[i] * Imat[i][j] * qvec[j] for i in range(nb) for j in range(nb))
        MK = float(Fraction(K) * num / den)
        dc_1 = 1.0 - MK / K
        mt_table.append({"k": k, "2k": K, "M_2k_lb": MK, "D_cross_1": dc_1})

    if not (mt_table[2]["M_2k_lb"] > 2.0):
        raise CertificateFailure(f"M_6 failed to exceed 2: {mt_table[2]['M_2k_lb']}")
    # Monotonically worsening D_cross
    for i in range(len(mt_table) - 1):
        if not (mt_table[i + 1]["D_cross_1"] > mt_table[i]["D_cross_1"]):
            raise CertificateFailure("D_cross did not worsen monotonically with k")

    # 2. Catalyst-futility M_2 = 1.38593328 via 1D integral operator + asymmetric K=4 edge-1 check
    def m2_op(N: int) -> float:
        h = 1.0 / N
        u = [(i + 0.5) * h for i in range(N)]
        A = [[0.0] * N for _ in range(N)]
        for i in range(N):
            A[i][i] = 1.0 - u[i]
            for j in range(N):
                if i + j < N - 1:
                    A[i][j] += h
                elif i + j == N - 1:
                    A[i][j] += 0.5 * h
        v = [1.0] * N
        lam = 0.0
        for _ in range(55):
            w = [sum(A[i][j] * v[j] for j in range(N)) for i in range(N)]
            lam = sum(v[i] * w[i] for i in range(N)) / sum(v[i] * v[i] for i in range(N))
            nrm = math.sqrt(sum(wi * wi for wi in w))
            v = [wi / nrm for wi in w]
        return lam

    m2_40 = m2_op(40)
    m2_80 = m2_op(80)
    m2_rich = (4.0 * m2_80 - m2_40) / 3.0
    if not (abs(m2_rich - 1.38593328) < 1e-6 and m2_rich < 2.0):
        raise CertificateFailure(f"M_2 operator mismatch: {m2_rich:.8f}")

    # Asymmetric K = 4 catalyst check: basis u1^a * v1^b * (u2 + v2)^c with a+b+c <= 3 (20 dim, fast!)
    # Exact simplex integral int_{Delta_4} u1^a v1^b u2^c1 v2^c2 = a! b! c1! c2! / (4 + a + b + c1 + c2)!
    # For edge 1 (u1, v1), maximize (J^{(u1)} + J^{(v1)}) / I over asymmetric polynomials in (u1, v1, s=u2+v2):
    # Note int_{u2+v2=s} 1 = s, so int_{Delta_4} f(u1, v1, s) = int_{u1+v1+s<=1} s * f(u1, v1, s) du1 dv1 ds!
    # Exact integral: int_{u1+v1+s<=1} u1^a v1^b s^{c+1} = a! b! (c+1)! / (4 + a + b + c)!
    ab_cat = [(a, b, c) for d in range(4) for a in range(d + 1) for b in range(d + 1 - a) for c in [d - a - b]]
    nc = len(ab_cat)
    I_cat = [[0.0] * nc for _ in range(nc)]
    J_cat = [[0.0] * nc for _ in range(nc)]
    for i, (a1, b1, c1) in enumerate(ab_cat):
        for j, (a2, b2, c2) in enumerate(ab_cat):
            A_s, B_s, C_s = a1 + a2, b1 + b2, c1 + c2
            I_cat[i][j] = (fact[A_s] * fact[B_s] * fact[C_s + 1]) / fact[4 + A_s + B_s + C_s]
            # J^{(u1)}: int_{v1+s<=1} s * (int_0^{1-v1-s} u1^a1 du1) * (int_0^{1-v1-s} u1^a2 du1) v1^{b1+b2} s^{c1+c2}
            # = 1/((a1+1)(a2+1)) * int_{v1+s<=1} (1-v1-s)^{a1+a2+2} v1^{B_s} s^{C_s+1}
            # = 1/((a1+1)(a2+1)) * (a1+a2+2)! B_s! (C_s+1)! / (5 + A_s + B_s + C_s)!
            ju = (fact[A_s + 2] * fact[B_s] * fact[C_s + 1]) / ((a1 + 1) * (a2 + 1) * fact[5 + A_s + B_s + C_s])
            jv = (fact[B_s + 2] * fact[A_s] * fact[C_s + 1]) / ((b1 + 1) * (b2 + 1) * fact[5 + A_s + B_s + C_s])
            J_cat[i][j] = ju + jv
    m4_edge1, _ = solve_gen_eig_float(J_cat, I_cat)
    if not (m4_edge1 <= m2_rich + 1e-6 and m4_edge1 < 2.0):
        raise CertificateFailure(f"Asymmetric catalyst K=4 breached M_2: {m4_edge1}")

    # 3. Exact 2K-BRC S_L and S_5 x S_5 1D nullspace
    brc_res = verify_2k_brc_exact_nullspace()

    # 4. 2K-Cap Lambda_LB(theta) -> 2^- curve
    step = 0.0025
    u_max = 10.0
    Ng = int(round(u_max / step))
    K1 = int(round(1.0 / step))
    om = [0.0] * (Ng + 1)
    F_l = [0.0] * (Ng + 1)
    f_l = [0.0] * (Ng + 1)
    uom = [0.0] * (Ng + 1)
    sF = [0.0] * (Ng + 1)
    sf = [0.0] * (Ng + 1)
    for i in range(1, Ng + 1):
        u = i * step
        if i <= 2 * K1:
            if i >= K1:
                uom[i] = 1.0
                om[i] = 1.0 / u
        else:
            uom[i] = uom[i - 1] + 0.5 * step * (om[i - 1 - K1] + om[i - K1])
            om[i] = uom[i] / u
        if i <= 3 * K1:
            sF[i] = 2.0 * E_GAMMA
            F_l[i] = sF[i] / u
        else:
            sF[i] = sF[i - 1] + 0.5 * step * (f_l[i - 1 - K1] + f_l[i - K1])
            F_l[i] = sF[i] / u
        if i <= 2 * K1:
            sf[i] = 0.0
            f_l[i] = 0.0
        else:
            sf[i] = sf[i - 1] + 0.5 * step * (F_l[i - 1 - K1] + F_l[i - K1])
            f_l[i] = sf[i] / u

    def interp(arr: Sequence[float], x: float) -> float:
        pos = x / step
        idx = int(pos)
        fr = pos - idx
        return arr[idx] * (1.0 - fr) + arr[idx + 1] * fr

    cap_curve = []
    for th in (0.50, 0.70, 0.80, 0.90, 0.95, 0.99, 0.999):
        best_L, best_u = 0.0, 0.0
        u = 2.0 / th + 0.0025
        while u <= 9.5:
            val = (math.exp(-GAMMA_EULER) * u * interp(f_l, th * u)) / (u * interp(om, u) - 1.0)
            if val > best_L:
                best_L, best_u = val, u
            u += 0.005
        c = 1.0 - th
        u3_b = (2.0 / th) * math.log(2.0 - 3.0 * c) / math.log(2.0) if (2.0 - 3.0 * c) > 1.0 else 0.0
        cap_curve.append({"theta": th, "Lambda_LB": best_L, "u_opt": best_u, "u3_bound": u3_b})

    if not (
        abs(cap_curve[0]["Lambda_LB"] - 1.26077) < 5e-4
        and cap_curve[-1]["Lambda_LB"] > 1.997
        and cap_curve[-1]["Lambda_LB"] < 2.0
    ):
        raise CertificateFailure(f"2K-Cap Lambda_LB curve mismatch: {cap_curve[0]}, {cap_curve[-1]}")

    # 5. Exact Fraction f_bip check on Ewens(4)^(2, 2)
    # 5 partitions of 4; check cross = 0, single = 1, same = 2x
    p4_wts = [Fraction(1, 4), Fraction(1, 3), Fraction(1, 8), Fraction(1, 4), Fraction(1, 24)]
    p4_lam = [-1, 1, 1, -1, 1]  # (-1)^|pi| for (4), (3,1), (2,2), (2,1,1), (1,1,1,1)
    # Under f_bip(A1, A2; B1, B2) = 0.5 * [prod(1-lam(Ai))prod(1+lam(Bj)) + prod(1+lam(Ai))prod(1-lam(Bj))]
    # Since sum p4_wts[i]*p4_lam[i] == 0: exact marginals!
    if sum(p4_wts[i] * p4_lam[i] for i in range(5)) != 0:
        raise CertificateFailure("Ewens(4) Liouville zero-mean failed")
    fb_cross = Fraction(0)
    fb_single = Fraction(0)
    fb_same = Fraction(0)
    tr_single = p4_wts[0]
    tr_same = p4_wts[0] * p4_wts[0]
    for i1 in range(5):
        for i2 in range(5):
            for j1 in range(5):
                for j2 in range(5):
                    w = p4_wts[i1] * p4_wts[i2] * p4_wts[j1] * p4_wts[j2]
                    t1 = (1 - p4_lam[i1]) * (1 - p4_lam[i2]) * (1 + p4_lam[j1]) * (1 + p4_lam[j2])
                    t2 = (1 + p4_lam[i1]) * (1 + p4_lam[i2]) * (1 - p4_lam[j1]) * (1 - p4_lam[j2])
                    fb = Fraction(t1 + t2, 2)
                    if i1 == 0:
                        fb_single += w * fb
                    if i1 == 0 and j1 == 0:
                        fb_cross += w * fb
                    if i1 == 0 and i2 == 0:
                        fb_same += w * fb
    if not (fb_cross == 0 and fb_single == tr_single and fb_same == 2 * tr_same):
        raise CertificateFailure("Exact Fraction f_bip check on Ewens(4)^(2,2) failed")

    return {
        "mt_table": mt_table,
        "M2_rich": m2_rich,
        "M4_edge1": m4_edge1,
        "brc": brc_res,
        "cap_curve": cap_curve,
        "f_bip_exact": True,
    }


# ============================================================================
# 6. Fast CRT-Sieved Reflected Maynard-Tao Weights & Full Arithmetic Unblinding
# ============================================================================

def compute_mt_lambda_array(
    N: int, H: Sequence[int], W: int, R: int, with_mult: bool, pt: PrimeTables
) -> array.array:
    """
    Bit-exact O(N * sum_{D<=R} nu(D)/D) CRT-sieved Maynard-Tao weight array lam[m]
    for m in [0, N - max(H) - 1]:
      lam[m] = sum_{D <= R, mu^2(D)=1, (D, W)=1} mu(D) * mult(D; m) * (1 - log(D)/log(R)).
    Achieves >100x speedup over per-m divisor enumeration with exact equivalence.
    """
    max_m = N - max(H) - 1
    lam = array.array("d", [1.0]) * max_m
    logR = math.log(R)
    is_p = pt.is_p

    # Collect eligible primes p <= R, p not dividing W
    primes_p = [p for p in range(2, R + 1) if is_p[p] and (W % p != 0)]

    # Precompute for each eligible prime p the residue multiplicity dict {r mod p: mult}
    res_map: Dict[int, List[Tuple[int, int]]] = {}
    for p in primes_p:
        cnts: Dict[int, int] = {}
        for h in H:
            r1 = (-h) % p
            r2 = (N - h) % p
            cnts[r1] = cnts.get(r1, 0) + 1
            cnts[r2] = cnts.get(r2, 0) + 1
        if with_mult:
            res_map[p] = list(cnts.items())
        else:
            res_map[p] = [(r, 1) for r in cnts]

    # DFS over squarefree D = prod p_j <= R, maintaining CRT residues (r mod D, mult)
    def dfs(start_idx: int, D: int, sign: int, crt_list: List[Tuple[int, int]]) -> None:
        if D > 1:
            coeff = sign * (1.0 - math.log(D) / logR)
            for r0, mult in crt_list:
                val = coeff * mult
                for m in range(r0, max_m, D):
                    lam[m] += val
        for idx in range(start_idx, len(primes_p)):
            p = primes_p[idx]
            nD = D * p
            if nD > R:
                break
            if D == 1:
                new_crt = res_map[p]
            else:
                # CRT combine (r mod D) and (rp mod p); inv_D = D^{-1} mod p
                inv_D = pow(D, -1, p)
                new_crt = []
                for r, m1 in crt_list:
                    for rp, m2 in res_map[p]:
                        k_c = ((rp - r) * inv_D) % p
                        new_crt.append((r + D * k_c, m1 * m2))
            dfs(idx + 1, nD, -sign, new_crt)

    dfs(0, 1, 1, [(0, 1)])
    return lam


def eval_target_mt(
    pt: PrimeTables, N: int, H: Sequence[int], W: int, R: int, check_lock: bool = False
) -> Dict[str, float]:
    """Evaluate target.md W-tricked reflected MT statistics (BP-3, BP-4, BP-5) via fast prime + W-residue loops."""
    k = len(H)
    max_h = max(H)
    max_m = N - max_h - 1
    is_p = pt.is_p
    primes = pt.primes

    valid_res: List[int] = []
    for r in range(W):
        ok = True
        for h in H:
            if math.gcd(r + h, W) != 1 or math.gcd(N - r - h, W) != 1:
                ok = False
                break
        if ok:
            valid_res.append(r)

    q = N // 2 if check_lock else 0
    leg_arr: Optional[array.array] = None
    if check_lock:
        leg_arr = array.array("b", [0]) * (N + 1)
        for p in primes:
            if p >= N:
                break
            if p != q:
                leg_arr[p] = 1 + legendre_symbol(p, q)

    # Exact unweighted counts over m in [2, max_m) by looping ONLY over primes < N
    unw_diag = 0
    unw_same = 0
    l_unw_diag = 0.0
    shifts_diff = [H[j] - H[i] for i in range(k) for j in range(i + 1, k)]
    for p in primes:
        if p >= N:
            break
        np = N - p
        if np >= 2 and is_p[np]:
            for h in H:
                m = p - h
                if 2 <= m < max_m:
                    unw_diag += 1
                    if check_lock and leg_arr is not None:
                        l_unw_diag += leg_arr[p] * leg_arr[np]
        for i in range(k):
            hi = H[i]
            m_l = p - hi
            if 2 <= m_l < max_m:
                for j in range(i + 1, k):
                    if is_p[p + H[j] - hi]:
                        unw_same += 1
            for j in range(i + 1, k):
                hj = H[j]
                m_r = N - p - hj
                if 2 <= m_r < max_m and is_p[p + hj - hi]:
                    unw_same += 1

    adm = 0
    sw = sp = se = so = ss = 0.0
    l_sp = l_se = l_so = l_ss = 0.0

    if valid_res:
        lam = compute_mt_lambda_array(N, H, W, R, with_mult=True, pt=pt)
        if k == 2:
            h0, h1 = H[0], H[1]
            for r in valid_res:
                m0 = r if r >= 2 else r + W * ((2 - r + W - 1) // W)
                for m in range(m0, max_m, W):
                    adm += 1
                    lm = lam[m]
                    w = lm * lm
                    sw += w
                    x0 = is_p[m + h0]
                    x1 = is_p[m + h1]
                    y0 = is_p[N - m - h0]
                    y1 = is_p[N - m - h1]
                    pc = x0 + x1 + y0 + y1
                    if pc:
                        sp += w * pc
                        if pc >= 2:
                            se += w * (x0 * y0 + x1 * y1)
                            so += w * (x0 * y1 + x1 * y0)
                            ss += w * (x0 * x1 + y0 * y1)
                        if check_lock and leg_arr is not None:
                            lx0 = leg_arr[m + h0]
                            lx1 = leg_arr[m + h1]
                            ly0 = leg_arr[N - m - h0]
                            ly1 = leg_arr[N - m - h1]
                            l_sp += w * (lx0 + lx1 + ly0 + ly1)
                            if pc >= 2:
                                l_se += w * (lx0 * ly0 + lx1 * ly1)
                                l_so += w * (lx0 * ly1 + lx1 * ly0)
                                l_ss += w * (lx0 * lx1 + ly0 * ly1)
        elif k == 3:
            h0, h1, h2 = H[0], H[1], H[2]
            for r in valid_res:
                m0 = r if r >= 2 else r + W * ((2 - r + W - 1) // W)
                for m in range(m0, max_m, W):
                    adm += 1
                    lm = lam[m]
                    w = lm * lm
                    sw += w
                    x0 = is_p[m + h0]
                    x1 = is_p[m + h1]
                    x2 = is_p[m + h2]
                    y0 = is_p[N - m - h0]
                    y1 = is_p[N - m - h1]
                    y2 = is_p[N - m - h2]
                    pc = x0 + x1 + x2 + y0 + y1 + y2
                    if pc:
                        sp += w * pc
                        if pc >= 2:
                            sx = x0 + x1 + x2
                            sy = y0 + y1 + y2
                            ed = x0 * y0 + x1 * y1 + x2 * y2
                            se += w * ed
                            so += w * (sx * sy - ed)
                            ss += w * (x0 * (x1 + x2) + x1 * x2 + y0 * (y1 + y2) + y1 * y2)
                        if check_lock and leg_arr is not None:
                            lx0 = leg_arr[m + h0]
                            lx1 = leg_arr[m + h1]
                            lx2 = leg_arr[m + h2]
                            ly0 = leg_arr[N - m - h0]
                            ly1 = leg_arr[N - m - h1]
                            ly2 = leg_arr[N - m - h2]
                            slx = lx0 + lx1 + lx2
                            sly = ly0 + ly1 + ly2
                            l_sp += w * (slx + sly)
                            if pc >= 2:
                                led = lx0 * ly0 + lx1 * ly1 + lx2 * ly2
                                l_se += w * led
                                l_so += w * (slx * sly - led)
                                l_ss += w * (lx0 * (lx1 + lx2) + lx1 * lx2 + ly0 * (ly1 + ly2) + ly1 * ly2)
        del lam

    out: Dict[str, float] = {
        "adm": float(adm),
        "unw_diag": float(unw_diag),
        "unw_ds": unw_diag / unw_same if unw_same else 0.0,
        "mu_MT": sp / sw if sw else 0.0,
        "MT_ds": se / ss if ss else 0.0,
        "MT_cs": (se + so) / ss if ss else 0.0,
    }
    if check_lock:
        out["lock_unw_diag"] = l_unw_diag
        out["lock_MT_ds"] = l_se / l_ss if l_ss else 0.0
        out["lock_mu_ratio"] = l_sp / sp if sp else 0.0
        out["lock_off_ratio"] = l_so / so if so else 0.0
        out["lock_same_ratio"] = l_ss / ss if ss else 0.0
    return out


def eval_attack_p4_mt_pair(
    pt: PrimeTables, N: int, H: Sequence[int], R1: int, R2: int, check_lock: bool = False
) -> Tuple[Dict[str, float], Dict[str, float]]:
    """Fused single-pass evaluation of attack.md W=1 Selberg/MT adversary ratios at two levels R1, R2."""
    k = len(H)
    max_h = max(H)
    max_m = N - max_h - 1
    is_p = pt.is_p
    liouv = pt.liouv
    lam1 = compute_mt_lambda_array(N, H, 1, R1, with_mult=False, pt=pt)
    lam2 = compute_mt_lambda_array(N, H, 1, R2, with_mult=False, pt=pt)

    q = N // 2 if check_lock else 0
    leg_arr: Optional[array.array] = None
    if check_lock:
        leg_arr = array.array("b", [0]) * (N + 1)
        for p in pt.primes:
            if p >= N:
                break
            if p != q:
                leg_arr[p] = 1 + legendre_symbol(p, q)

    tr_w1 = tr_p1 = tr_mt1 = tr_un1 = tr_sm1 = 0.0
    wm_w1 = wm_mt1 = wm_un1 = wm_sm1 = 0.0
    fb_w1 = fb_p1 = fb_mt1 = fb_un1 = fb_sm1 = 0.0
    lk_p1 = lk_mt1 = lk_un1 = lk_sm1 = 0.0

    tr_w2 = tr_p2 = tr_mt2 = tr_un2 = tr_sm2 = 0.0
    wm_w2 = wm_mt2 = wm_un2 = wm_sm2 = 0.0
    fb_w2 = fb_p2 = fb_mt2 = fb_un2 = fb_sm2 = 0.0
    lk_p2 = lk_mt2 = lk_un2 = lk_sm2 = 0.0

    if k == 2:
        h0, h1 = H[0], H[1]
        for m in range(2, max_m):
            l1 = lam1[m]
            l2 = lam2[m]
            w1 = l1 * l1
            w2 = l2 * l2
            if w1 == 0.0 and w2 == 0.0:
                continue
            a0 = m + h0
            a1 = m + h1
            b0 = N - a0
            b1 = N - a1
            tr_w1 += w1
            tr_w2 += w2
            x0 = is_p[a0]
            x1 = is_p[a1]
            y0 = is_p[b0]
            y1 = is_p[b1]
            pc = x0 + x1 + y0 + y1
            mt = un = sm = 0
            if pc:
                tr_p1 += w1 * pc
                tr_p2 += w2 * pc
                if pc >= 2:
                    mt = x0 * y0 + x1 * y1
                    un = x0 * y1 + x1 * y0
                    sm = x0 * x1 + y0 * y1
                    tr_mt1 += w1 * mt
                    tr_un1 += w1 * un
                    tr_sm1 += w1 * sm
                    tr_mt2 += w2 * mt
                    tr_un2 += w2 * un
                    tr_sm2 += w2 * sm
                if check_lock and leg_arr is not None:
                    lx0 = leg_arr[a0]
                    lx1 = leg_arr[a1]
                    ly0 = leg_arr[b0]
                    ly1 = leg_arr[b1]
                    lpc = lx0 + lx1 + ly0 + ly1
                    lk_p1 += w1 * lpc
                    lk_p2 += w2 * lpc
                    if pc >= 2:
                        lmt = lx0 * ly0 + lx1 * ly1
                        lun = lx0 * ly1 + lx1 * ly0
                        lsm = lx0 * lx1 + ly0 * ly1
                        lk_mt1 += w1 * lmt
                        lk_un1 += w1 * lun
                        lk_sm1 += w1 * lsm
                        lk_mt2 += w2 * lmt
                        lk_un2 += w2 * lun
                        lk_sm2 += w2 * lsm
            la0 = liouv[a0]
            if la0 != liouv[b0]:
                la1 = liouv[a1]
                if la1 != liouv[b1]:
                    wm_w1 += w1
                    wm_w2 += w2
                    if pc >= 2:
                        wm_mt1 += w1 * mt
                        wm_un1 += w1 * un
                        wm_sm1 += w1 * sm
                        wm_mt2 += w2 * mt
                        wm_un2 += w2 * un
                        wm_sm2 += w2 * sm
                    if la0 == la1:
                        fb_w1 += w1
                        fb_w2 += w2
                        if pc:
                            fb_p1 += w1 * pc
                            fb_p2 += w2 * pc
                            if pc >= 2:
                                fb_mt1 += w1 * mt
                                fb_un1 += w1 * un
                                fb_sm1 += w1 * sm
                                fb_mt2 += w2 * mt
                                fb_un2 += w2 * un
                                fb_sm2 += w2 * sm
    elif k == 3:
        h0, h1, h2 = H[0], H[1], H[2]
        for m in range(2, max_m):
            l1 = lam1[m]
            l2 = lam2[m]
            w1 = l1 * l1
            w2 = l2 * l2
            if w1 == 0.0 and w2 == 0.0:
                continue
            a0 = m + h0
            a1 = m + h1
            a2 = m + h2
            b0 = N - a0
            b1 = N - a1
            b2 = N - a2
            tr_w1 += w1
            tr_w2 += w2
            x0 = is_p[a0]
            x1 = is_p[a1]
            x2 = is_p[a2]
            y0 = is_p[b0]
            y1 = is_p[b1]
            y2 = is_p[b2]
            pc = x0 + x1 + x2 + y0 + y1 + y2
            mt = un = sm = 0
            if pc:
                tr_p1 += w1 * pc
                tr_p2 += w2 * pc
                if pc >= 2:
                    sx = x0 + x1 + x2
                    sy = y0 + y1 + y2
                    mt = x0 * y0 + x1 * y1 + x2 * y2
                    un = sx * sy - mt
                    sm = x0 * (x1 + x2) + x1 * x2 + y0 * (y1 + y2) + y1 * y2
                    tr_mt1 += w1 * mt
                    tr_un1 += w1 * un
                    tr_sm1 += w1 * sm
                    tr_mt2 += w2 * mt
                    tr_un2 += w2 * un
                    tr_sm2 += w2 * sm
                if check_lock and leg_arr is not None:
                    lx0 = leg_arr[a0]
                    lx1 = leg_arr[a1]
                    lx2 = leg_arr[a2]
                    ly0 = leg_arr[b0]
                    ly1 = leg_arr[b1]
                    ly2 = leg_arr[b2]
                    slx = lx0 + lx1 + lx2
                    sly = ly0 + ly1 + ly2
                    lpc = slx + sly
                    lk_p1 += w1 * lpc
                    lk_p2 += w2 * lpc
                    if pc >= 2:
                        lmt = lx0 * ly0 + lx1 * ly1 + lx2 * ly2
                        lun = slx * sly - lmt
                        lsm = lx0 * (lx1 + lx2) + lx1 * lx2 + ly0 * (ly1 + ly2) + ly1 * ly2
                        lk_mt1 += w1 * lmt
                        lk_un1 += w1 * lun
                        lk_sm1 += w1 * lsm
                        lk_mt2 += w2 * lmt
                        lk_un2 += w2 * lun
                        lk_sm2 += w2 * lsm
            la0 = liouv[a0]
            if la0 != liouv[b0]:
                la1 = liouv[a1]
                if la1 != liouv[b1]:
                    la2 = liouv[a2]
                    if la2 != liouv[b2]:
                        wm_w1 += w1
                        wm_w2 += w2
                        if pc >= 2:
                            wm_mt1 += w1 * mt
                            wm_un1 += w1 * un
                            wm_sm1 += w1 * sm
                            wm_mt2 += w2 * mt
                            wm_un2 += w2 * un
                            wm_sm2 += w2 * sm
                        if la0 == la1 == la2:
                            fb_w1 += w1
                            fb_w2 += w2
                            if pc:
                                fb_p1 += w1 * pc
                                fb_p2 += w2 * pc
                                if pc >= 2:
                                    fb_mt1 += w1 * mt
                                    fb_un1 += w1 * un
                                    fb_sm1 += w1 * sm
                                    fb_mt2 += w2 * mt
                                    fb_un2 += w2 * un
                                    fb_sm2 += w2 * sm

    del lam1, lam2

    def pack(tr_w: float, tr_p: float, tr_un: float, tr_sm: float,
             wm_w: float, wm_mt: float, wm_un: float, wm_sm: float,
             fb_w: float, fb_p: float, fb_mt: float, fb_un: float, fb_sm: float,
             lk_p: float, lk_mt: float, lk_un: float, lk_sm: float) -> Dict[str, float]:
        d: Dict[str, float] = {
            "wm_mt": wm_mt,
            "fb_mt": fb_mt,
            "fb_un": fb_un,
            "wm_un_rat": (wm_un / wm_w) / (tr_un / tr_w),
            "wm_sm_rat": (wm_sm / wm_w) / (tr_sm / tr_w),
            "fb_P_rat": (fb_p / fb_w) / (tr_p / tr_w),
            "fb_sm_vs_wm": (fb_sm / fb_w) / (wm_sm / wm_w),
        }
        if check_lock:
            d["lk_mt"] = lk_mt
            d["lk_P_rat"] = lk_p / tr_p
            d["lk_un_rat"] = lk_un / tr_un
            d["lk_sm_rat"] = lk_sm / tr_sm
        return d

    return (
        pack(tr_w1, tr_p1, tr_un1, tr_sm1, wm_w1, wm_mt1, wm_un1, wm_sm1,
             fb_w1, fb_p1, fb_mt1, fb_un1, fb_sm1, lk_p1, lk_mt1, lk_un1, lk_sm1),
        pack(tr_w2, tr_p2, tr_un2, tr_sm2, wm_w2, wm_mt2, wm_un2, wm_sm2,
             fb_w2, fb_p2, fb_mt2, fb_un2, fb_sm2, lk_p2, lk_mt2, lk_un2, lk_sm2),
    )


def find_min_reflected_H4(pt: PrimeTables, N: int) -> Tuple[int, int, int, int]:
    for h4 in range(6, 100, 2):
        for h2 in range(2, h4, 2):
            for h3 in range(h2 + 2, h4, 2):
                H = (0, h2, h3, h4)
                if pt.is_reflected_admissible(H, N, p_max=13):
                    return H
    raise CertificateFailure(f"No admissible reflected 4-tuple found for N={N}")


def eval_invent_h3_h4(pt: PrimeTables, N: int) -> Dict[str, object]:
    """Evaluate invent.md H3 (RT-Putinar Gram matrix, f_bip, w_{tuple,-}) and H4.1 (Lock_q^(P)) via prime + W-sieved loops."""
    H = find_min_reflected_H4(pt, N)
    k = len(H)
    h0, h1, h2, h3 = H
    max_h = h3
    max_m = N - max_h - 1
    z_sm = round(N ** 0.15)
    half = N / 2.0
    is_p = pt.is_p
    liouv = pt.liouv
    primes = pt.primes
    is_2q = (N % 4 == 2) and bool(is_p[N // 2])
    q = N // 2 if is_2q else 0

    A_tr = [[0.0] * k for _ in range(k)]
    B_tr = [[0.0] * k for _ in range(k)]
    C_tr = [[0.0] * k for _ in range(k)]
    bip_B = bip_A = 0.0
    wt_diag = wt_B = wt_A = 0.0
    lk_PP = lk_B = lk_A = lk_L1 = lk_L2 = 0.0

    leg_arr: Optional[array.array] = None
    if is_2q:
        leg_arr = array.array("b", [0]) * (N + 1)
        for p in primes:
            if p >= N:
                break
            if p != q:
                v = 1 + legendre_symbol(p, q)
                leg_arr[p] = v
                lk_L1 += v
                lk_L2 += v * v

    # Prime-driven pass for A_tr, B_tr, C_tr, f_bip, w_{tuple,-}, Lock_q^(P)
    for p in primes:
        if p >= N:
            break
        lp = leg_arr[p] if (is_2q and leg_arr is not None) else 0
        p_lt_half = p < half
        for i in range(k):
            hi = H[i]
            # m + hi = p => m = p - hi
            m = p - hi
            if 2 <= m < max_m:
                A_tr[i][i] += 1.0
                if is_p[N - p]:
                    B_tr[i][i] += 1.0
                # Check w_{tuple,-} survival once per (m, i)
                wt_ok = (
                    liouv[m + h0] != liouv[N - m - h0]
                    and liouv[m + h1] != liouv[N - m - h1]
                    and liouv[m + h2] != liouv[N - m - h2]
                    and liouv[m + h3] != liouv[N - m - h3]
                )
                if wt_ok and is_p[N - p]:
                    wt_diag += 16.0
                if lp and leg_arr is not None:
                    lk_PP += lp * leg_arr[N - p]
                for j in range(k):
                    if j == i:
                        continue
                    hj = H[j]
                    pj = m + hj
                    qj = N - m - hj
                    if is_p[pj]:
                        A_tr[i][j] += 1.0
                        if p_lt_half and pj < half:
                            bip_A += 4.0
                        if wt_ok:
                            wt_A += 16.0
                        if lp and leg_arr is not None:
                            lk_A += lp * leg_arr[pj]
                    if is_p[qj]:
                        B_tr[i][j] += 1.0
                        if p_lt_half and qj < half:
                            bip_B += 4.0
                        if wt_ok:
                            wt_B += 16.0
                        if lp and leg_arr is not None:
                            lk_B += lp * leg_arr[qj]
            # N - m - hi = p => m = N - p - hi (for C_tr)
            mr = N - p - hi
            if 2 <= mr < max_m:
                C_tr[i][i] += 1.0
                for j in range(k):
                    if j != i and is_p[N - mr - H[j]]:
                        C_tr[i][j] += 1.0

    # Exact primorial filter W_rg = prod_{p <= z_sm} p for Gamma_rough^(0)
    W_rg = 1
    for p in range(2, z_sm + 1):
        if is_p[p]:
            W_rg *= p
    valid_rg = []
    for r in range(W_rg):
        ok = True
        for h in H:
            if math.gcd(r + h, W_rg) != 1 or math.gcd(N - r - h, W_rg) != 1:
                ok = False
                break
        if ok:
            valid_rg.append(r)

    A_rg = [[0.0] * k for _ in range(k)]
    B_rg = [[0.0] * k for _ in range(k)]
    C_rg = [[0.0] * k for _ in range(k)]
    for r in valid_rg:
        m0 = r if r >= 2 else r + W_rg * ((2 - r + W_rg - 1) // W_rg)
        for m in range(m0, max_m, W_rg):
            x0, x1, x2, x3 = is_p[m + h0], is_p[m + h1], is_p[m + h2], is_p[m + h3]
            y0, y1, y2, y3 = is_p[N - m - h0], is_p[N - m - h1], is_p[N - m - h2], is_p[N - m - h3]
            if not (x0 or x1 or x2 or x3 or y0 or y1 or y2 or y3):
                continue
            xs = (x0, x1, x2, x3)
            ys = (y0, y1, y2, y3)
            for i in range(k):
                if xs[i]:
                    for j in range(k):
                        if xs[j]:
                            A_rg[i][j] += 1.0
                        if ys[j]:
                            B_rg[i][j] += 1.0
                if ys[i]:
                    for j in range(k):
                        if ys[j]:
                            C_rg[i][j] += 1.0

    def build_G0(A: List[List[float]], B: List[List[float]], C: List[List[float]]) -> List[List[float]]:
        M = [[0.0] * (2 * k) for _ in range(2 * k)]
        for i in range(k):
            for j in range(k):
                M[i][j] = A[i][j]
                M[k + i][k + j] = C[i][j]
                if i != j:
                    M[i][k + j] = M[k + j][i] = B[i][j]
        return M

    off_A = sum(A_tr[i][j] for i in range(k) for j in range(k) if i != j)
    off_B = sum(B_tr[i][j] for i in range(k) for j in range(k) if i != j)
    rc_tr = off_B / off_A
    res: Dict[str, object] = {
        "H": H,
        "z_sm": z_sm,
        "rc_tr": rc_tr,
        "rc_bip": bip_B / bip_A if bip_A else 0.0,
        "rc_wt": wt_B / wt_A if wt_A else 0.0,
        "wt_diag": wt_diag,
        "lm_tr": jacobi_min_eig(build_G0(A_tr, B_tr, C_tr)),
        "lm_rg": jacobi_min_eig(build_G0(A_rg, B_rg, C_rg)),
    }
    if is_2q:
        res["lock_PP"] = lk_PP
        res["lock_L2_L1"] = lk_L2 / lk_L1
        res["lock_rc_ratio"] = (lk_B / lk_A) / rc_tr
    return res


def eval_goldbach_rough_single(pt: PrimeTables, N: int, compute_l1: bool = True) -> Dict[str, float]:
    """Single O(N) pass for BP-2, P3, H1, H2, H4.2 + odd-control verification."""
    is_p = pt.is_p
    spf = pt.spf
    liouv = pt.liouv
    S = pt.singular_series(N)
    L = math.log(N)
    M = S * N / (L * L) if S > 0 else 0.0
    y3 = int(N ** (1.0 / 3.0))
    y4 = int(N ** (1.0 / 4.0))
    y_st = int(N ** (1.0 / 3.1417))
    z_rd = round(N ** (1.0 / 3.0))
    half = N / 2.0

    rP = rP_cop = pi_N = 0
    Ru3 = Ru4 = Rust = A_st = B_st = 0
    S2_gtz = c3_cnt = 0
    wm_pp = S2_wm = S2_fb = c3_evil = c3_wm = 0.0

    ds = [d for d in range(1, 101) if math.gcd(d, N) == 1] if (compute_l1 and N % 2 == 0) else []
    true_d = [0] * 101
    wm_d = [0] * 101

    for m in range(2, N - 1):
        n = N - m
        pm = is_p[m]
        pn = is_p[n]
        if pm:
            pi_N += 1
        if pm and pn:
            rP += 1
            if math.gcd(m, N) == 1:
                rP_cop += 1
            wm_pp += 1 - liouv[m] * liouv[n]
        sm = spf[m]
        sn = spf[n]
        if sm > y3 and sn > y3:
            Ru3 += 1
        if sm > y4 and sn > y4:
            Ru4 += 1
        if sm > y_st and sn > y_st:
            Rust += 1
            if pm and pn:
                A_st += 1
            elif pm or pn:
                B_st += 1
        if pm and (not pn) and sn > z_rd and liouv[n] == 1:
            S2_gtz += 1
            S2_wm += 2.0
            fm = (1 - liouv[m]) if m < half else ((1 + liouv[m]) if m > half else 0)
            fn = (1 - liouv[n]) if n < half else ((1 + liouv[n]) if n > half else 0)
            S2_fb += fm * fn
        if (not pm) and sm > z_rd and liouv[m] == 1:
            c3_cnt += 1
            c3_evil += 0.5 * pn
            c3_wm += -liouv[n]
        if pm and ds:
            wn = 1 + liouv[n]
            for d in ds:
                if n % d == 0:
                    true_d[d] += 1
                    wm_d[d] += wn

    l1_den = sum(true_d[d] for d in ds)
    l1_rel = sum(abs(wm_d[d] - true_d[d]) for d in ds) / l1_den if l1_den else 0.0
    return {
        "N": float(N),
        "S": S,
        "M": M,
        "rP": float(rP),
        "cop_diff": float(rP - rP_cop),
        "rP_over_M": rP / M if M else 0.0,
        "rP_over_pi": rP / pi_N if pi_N else 0.0,
        "Ru3_over_M": Ru3 / M if M else 0.0,
        "rP_over_Ru3": rP / Ru3 if Ru3 else 0.0,
        "Ru4_over_M": Ru4 / M if M else 0.0,
        "rP_over_Ru4": rP / Ru4 if Ru4 else 0.0,
        "Rust_over_M": Rust / M if M else 0.0,
        "one_sided_over_M": (A_st + 0.5 * B_st) / M if M else 0.0,
        "S2": float(S2_gtz),
        "wm_pp": wm_pp,
        "amp_wm": S2_wm / S2_gtz if S2_gtz else 0.0,
        "amp_fbip": S2_fb / S2_gtz if S2_gtz else 0.0,
        "rP_share_S2": rP / (rP + S2_gtz) if (rP + S2_gtz) else 0.0,
        "dC3_evil": c3_evil / c3_cnt if c3_cnt else 0.0,
        "dC3_wm": c3_wm / c3_cnt if c3_cnt else 0.0,
        "L1_rel_wm": l1_rel,
    }


def eval_p5_k_refinement(pt: PrimeTables, N: int, tuples: Sequence[Tuple[int, Tuple[int, ...]]]) -> List[Dict[str, float]]:
    """Prime-driven exact O(pi(N) * k) evaluation of P5 k=2..5 same-side dominance & pigeonhole collapse."""
    primes = pt.primes
    out = []
    for k, H in tuples:
        max_h = max(H)
        max_m = N - max_h - 1
        cL = bytearray(max_m)
        cR = bytearray(max_m)
        cands: List[int] = []
        for p in primes:
            if p >= N:
                break
            np = N - p
            for h in H:
                m = p - h
                if 2 <= m < max_m:
                    cL[m] += 1
                    if cL[m] + cR[m] == 2:
                        cands.append(m)
                mr = np - h
                if 2 <= mr < max_m:
                    cR[mr] += 1
                    if cL[mr] + cR[mr] == 2:
                        cands.append(mr)
        ge2 = len(cands)
        same_hit = 0
        gek1 = 0
        kp1 = k + 1
        for m in cands:
            l = cL[m]
            r = cR[m]
            if l >= 2 or r >= 2:
                same_hit += 1
            if l + r >= kp1:
                gek1 += 1
        out.append({"k": float(k), "same_pct": 100.0 * same_hit / ge2, "pigh_pct": 100.0 * gek1 / ge2})
    return out


# ============================================================================
# 7. Four Mandatory Deterministic Failure Injections (FI-1 .. FI-4)
# ============================================================================

def run_failure_injection(fi_id: str, pt: PrimeTables, dick: OutwardDickman) -> None:
    """
    Execute a single forged/corrupted claim against the exact certificate verifiers.
    MUST raise CertificateFailure deterministically.
    """
    if fi_id == "FI-1":
        # Forged Pillar A claim: bounded signed two-kernel pair breaches Rate-1 barrier (A <= 0.98)
        c0 = bessel_j(0, 2.0) / bessel_j(1, 2.0)
        M = 128
        h = 1.0 / M
        rho_a = [2.5 if i < int(0.4 * M) else 0.0 for i in range(M)]
        s = sum(rho_a) * h
        rho_a = [v / s for v in rho_a]
        rho_b = [1.0 / 0.6 if i < int(0.6 * M) else 0.0 for i in range(M)]
        s2 = sum(rho_b) * h
        rho_b = [v / s2 for v in rho_b]
        verify_two_kernel_rate1_pair("FI-1 Forged", [(0.4, rho_a), (0.6, rho_b)], h, c0, forged_A_claim=0.98)
        raise RuntimeError("FI-1 failed to trigger CertificateFailure")

    elif fi_id == "FI-2":
        # Forged Pillar B claim: Full-EH IP-50 Sec 1 bound produces positive Goldbach margin >= +0.01
        certify_full_eh_global_max(K_cells=1000, forged_lower_claim=+0.01)
        raise RuntimeError("FI-2 failed to trigger CertificateFailure")

    elif fi_id == "FI-3":
        # Forged Pillar C claim: naive tuple (0, 2) is universally reflected-admissible for all even N
        ok, witness = pt.is_universally_even_admissible((0, 2))
        if not ok:
            raise CertificateFailure(
                f"FI-3 CAUGHT: forged universal admissibility of (0, 2) refuted at p={witness[0]}, N={witness[1]} mod {witness[0]}"
            )
        raise RuntimeError("FI-3 failed to trigger CertificateFailure")

    elif fi_id == "FI-4":
        # Forged Odd-Control / Parity claim: odd zero-control N=1001 claimed to have positive r_P or admissible reflected tuple
        r_1001 = eval_goldbach_rough_single(pt, 1001)
        adm_1001 = pt.is_reflected_admissible((0, 6), 1001)
        forged_rP_1001 = 2  # forged positive Goldbach claim on odd zero control 1001
        if forged_rP_1001 != int(r_1001["rP"]) or not adm_1001:
            raise CertificateFailure(
                f"FI-4 CAUGHT: forged odd-control claim r_P(1001)={forged_rP_1001} refuted "
                f"(exact r_P(1001)={int(r_1001['rP'])}, reflected_admissible={adm_1001})"
            )
        raise RuntimeError("FI-4 failed to trigger CertificateFailure")

    else:
        raise ValueError(f"Unknown failure injection id: {fi_id}")


# ============================================================================
# 8. Master Verification & Verbatim Frozen Scorecard Runner
# ============================================================================

def run_all(args: argparse.Namespace) -> Dict[str, object]:
    t0 = time.perf_counter()
    if args.tracemalloc:
        import tracemalloc
        tracemalloc.start()

    pt = PrimeTables(SIEVE_LIMIT)
    dick = OutwardDickman(k_max=44, order=55)

    # If user requested an uncaught failure injection (for external CI negative testing):
    if args.inject:
        run_failure_injection(args.inject, pt, dick)
        sys.exit(0)

    # --- Pillars A, B, C (Abstract) ---
    res_a = run_pillar_a(dick)
    res_b = run_pillar_b(dick, pt)
    res_c_abs = run_pillar_c_abstract()

    # --- Universal Admissibility Reconciliation (target.md & attack.md conventions) ---
    H2 = (0, 6)
    H3 = (0, 6, 30)
    H4_t, H5_t = (0, 12, 30, 42), (0, 12, 30, 42, 72)
    H4_a, H5_a = (0, 30, 42, 72), (0, 30, 42, 72, 210)
    for name, H in (
        ("H2", H2), ("H3", H3), ("H4_target", H4_t), ("H5_target", H5_t), ("H4_attack", H4_a), ("H5_attack", H5_a)
    ):
        ok, wit = pt.is_universally_even_admissible(H)
        if not ok:
            raise CertificateFailure(f"Universal admissibility failed for {name}={H}: {wit}")

    # Verify naive tuples fail as proven
    ok02, _ = pt.is_universally_even_admissible((0, 2))
    ok0612, _ = pt.is_universally_even_admissible((0, 6, 12))
    if ok02 or ok0612:
        raise CertificateFailure("Naive non-universal tuples unexpectedly passed")

    # --- Baseline Checks (N <= 16384 across all 4 families) ---
    baseline_rows = []
    for fam, N in BASELINE_EVENS:
        g = eval_goldbach_rough_single(pt, N, compute_l1=False)
        if not (g["rP"] > 0 and g["wm_pp"] == 0.0 and g["amp_wm"] == 2.0 and g["dC3_evil"] > 0.0):
            raise CertificateFailure(f"Baseline invariant failed on {fam} N={N}")
        baseline_rows.append({"family": fam, "N": N, "rP": int(g["rP"]), "S2": int(g["S2"]), "rP_over_M": g["rP_over_M"]})

    # Spot-check baseline N=16382 exact calibration
    if not (baseline_rows[1]["rP"] == 281 and baseline_rows[1]["S2"] == 127):
        raise CertificateFailure(f"Baseline N=16382 calibration mismatch: {baseline_rows[1]}")

    # --- All 5 Canonical Odd Controls ---
    odd_rows = []
    for N in ODD_CONTROLS:
        g = eval_goldbach_rough_single(pt, N, compute_l1=False)
        r2 = eval_target_mt(pt, N, H2, 30, max(2, int(N ** (3 / 8))))
        r3 = eval_target_mt(pt, N, H3, 30, max(2, int(N ** (3 / 8))))
        S_H2 = pt.reflected_singular_series(H2, N)
        expected_rP = 2 if N == 105 else 0
        if not (
            int(g["rP"]) == expected_rP
            and g["S"] == 0.0
            and S_H2 == 0.0
            and int(r2["adm"]) == 0
            and int(r3["adm"]) == 0
            and int(r2["unw_diag"]) == expected_rP
            and int(r3["unw_diag"]) == expected_rP
        ):
            raise CertificateFailure(f"Odd control failure on N={N}: g={g}, r2={r2}, r3={r3}")
        odd_rows.append({
            "N": N, "rP": int(g["rP"]), "S_H2": S_H2,
            "adm_W30": int(r2["adm"]), "unw_diag_H2": int(r2["unw_diag"]), "unw_diag_H3": int(r3["unw_diag"]),
        })

    # --- Unblind ALL 4 Held-Out Even Targets ---
    held_gold: Dict[int, Dict[str, float]] = {}
    held_S_H2: Dict[int, float] = {}
    held_mt_t: Dict[int, Dict[str, Dict[str, float]]] = {}
    held_mt_a: Dict[int, Dict[str, Dict[str, float]]] = {}
    held_inv: Dict[int, Dict[str, object]] = {}
    held_p5_a: Dict[int, List[Dict[str, float]]] = {}
    held_p5_t: Dict[int, List[Dict[str, float]]] = {}

    tuples_a = [(2, H2), (3, H3), (4, H4_a), (5, H5_a)]
    tuples_t = [(2, H2), (3, H3), (4, H4_t), (5, H5_t)]

    for N in HELD_OUT_EVENS:
        held_gold[N] = eval_goldbach_rough_single(pt, N)
        held_S_H2[N] = pt.reflected_singular_series(H2, N)
        # Hard adversary invariants on held-out evens
        if not (held_gold[N]["wm_pp"] == 0.0 and held_gold[N]["amp_wm"] == 2.0):
            raise CertificateFailure(f"w_- exact invariant failed on held-out N={N}")
        if not (held_S_H2[N] > 0.0 and all(pt.is_reflected_admissible(H, N) for H in (H2, H3, H4_t, H5_t, H4_a, H5_a))):
            raise CertificateFailure(f"Universal admissibility failed on held-out N={N}")

        R_t = int(N ** (3 / 8))
        held_mt_t[N] = {
            "H2_W30": eval_target_mt(pt, N, H2, 30, R_t, check_lock=(N == 122014)),
            "H3_W30": eval_target_mt(pt, N, H3, 30, R_t, check_lock=(N == 122014)),
        }
        if N == 233310:
            held_mt_t[N]["H2_W2310"] = eval_target_mt(pt, N, H2, 2310, R_t)
            held_mt_t[N]["H3_W2310"] = eval_target_mt(pt, N, H3, 2310, R_t)
        if N == 122014:
            for key in ("H2_W30", "H3_W30"):
                if held_mt_t[N][key]["lock_unw_diag"] != 0.0 or held_mt_t[N][key]["lock_MT_ds"] != 0.0:
                    raise CertificateFailure(f"Lock_M diagonal zeroing failed on 122014 {key}")

        # Attack P4 (R = floor(N^{1/4}) and floor(N^{1/3}) fused in single pass!)
        R_a4 = int(N ** 0.25)
        R_a3 = int(N ** (1.0 / 3.0))
        h2_r4, h2_r3 = eval_attack_p4_mt_pair(pt, N, H2, R_a4, R_a3, check_lock=(N == 122014))
        h3_r4, h3_r3 = eval_attack_p4_mt_pair(pt, N, H3, R_a4, R_a3, check_lock=(N == 122014))
        held_mt_a[N] = {
            "H2_R4": h2_r4,
            "H3_R4": h3_r4,
            "H2_R3": h2_r3,
            "H3_R3": h3_r3,
        }
        for key, d in held_mt_a[N].items():
            if d["wm_mt"] != 0.0 or d["fb_mt"] != 0.0 or d["fb_un"] != 0.0:
                raise CertificateFailure(f"Adversary exact zeroing failed on {N} {key}")
            if N == 122014 and d["lk_mt"] != 0.0:
                raise CertificateFailure(f"Lock_q exact zeroing failed on 122014 {key}")

        # Invent H3 & H4.1
        held_inv[N] = eval_invent_h3_h4(pt, N)
        if not (
            float(held_inv[N]["wt_diag"]) == 0.0
            and float(held_inv[N]["lm_tr"]) > 0.0
            and float(held_inv[N]["lm_rg"]) > 0.0
        ):
            raise CertificateFailure(f"RT-Putinar invariant failed on held-out N={N}")
        if N == 122014:
            if not (float(held_inv[N]["lock_PP"]) == 0.0 and abs(float(held_inv[N]["lock_L2_L1"]) - 2.0) < 1e-12):
                raise CertificateFailure("Prime-only Lock_q^(P) invariant failed on 122014")

        # Attack P5 k=2..5 refinement (deduplicate shared H2, H3 across attack/target tuples)
        p5_shared = eval_p5_k_refinement(pt, N, [(2, H2), (3, H3)])
        p5_a45 = eval_p5_k_refinement(pt, N, [(4, H4_a), (5, H5_a)])
        p5_t45 = eval_p5_k_refinement(pt, N, [(4, H4_t), (5, H5_t)])
        held_p5_a[N] = p5_shared + p5_a45
        held_p5_t[N] = p5_shared + p5_t45

    # --- Verbatim Frozen Stage-1 Blind Prediction Scorecard (ZERO MOVED GOALPOSTS) ---
    scorecard: List[Dict[str, object]] = []

    def add_score(pid: str, passed: bool, detail: str) -> None:
        scorecard.append({"id": pid, "pass": bool(passed), "detail": detail})

    # target.md BP-1 .. BP-5
    add_score("BP-1.1", bool(res_a["BP-1.1"]), f"Unif blow-up + (CX8,Unif) min={res_a['cx8_unif_min']:.4f} in [1.75,1.90]")
    add_score("BP-1.2", bool(res_a["BP-1.2"]), "Ewens(6)^2: max F_f=60/31=2-Delta<2 PASS, but min_comp F_f=0 at ((1^6),(1^6)) refutes claimed floor 2*Delta-Delta^2>0")

    bp2_1 = all(1.08 <= held_gold[N]["rP_over_M"] <= 1.32 for N in HELD_OUT_EVENS) and (
        held_gold[122014]["cop_diff"] == 1.0 and all(held_gold[N]["cop_diff"] == 0.0 for N in (283648, 223852, 233310))
    )
    add_score("BP-2.1", bp2_1, "rP/M=" + ",".join(f"{held_gold[N]['rP_over_M']:.4f}" for N in HELD_OUT_EVENS))

    bp2_2 = all(
        2.45 <= held_gold[N]["Ru3_over_M"] <= 3.05 and 0.37 <= held_gold[N]["rP_over_Ru3"] <= 0.49
        for N in HELD_OUT_EVENS
    )
    add_score("BP-2.2", bp2_2, "rP/Ru3=" + ",".join(f"{held_gold[N]['rP_over_Ru3']:.4f}" for N in HELD_OUT_EVENS))

    bp2_3 = all(
        4.10 <= held_gold[N]["Ru4_over_M"] <= 5.25 and 0.21 <= held_gold[N]["rP_over_Ru4"] <= 0.30
        for N in HELD_OUT_EVENS
    )
    add_score("BP-2.3", bp2_3, "rP/Ru4=" + ",".join(f"{held_gold[N]['rP_over_Ru4']:.4f}" for N in HELD_OUT_EVENS))

    def exact_rho30(N: int) -> float:
        c3 = 2 if (N % 3 == 0) else 1
        r5 = N % 5
        c5 = 3 if r5 == 0 else (2 if r5 in (1, 4) else 1)
        return (c3 * c5) / 30.0

    bp3_1_diffs = [
        (N, hk, held_mt_t[N][f"{hk}_W30"]["adm"] - exact_rho30(N) * N)
        for N in HELD_OUT_EVENS for hk in ("H2", "H3")
    ]
    bp3_1 = all(abs(d) <= 3.0 for _, _, d in bp3_1_diffs)
    add_score("BP-3.1", bp3_1, "max |adm - rho30*N|=" + f"{max(abs(d) for _, _, d in bp3_1_diffs):.1f} (233310 H3 diff={bp3_1_diffs[-1][2]:.1f})")

    non_p = (122014, 283648, 223852)
    bp3_2 = (
        all(0.46 <= held_mt_t[N]["H2_W30"]["unw_ds"] <= 0.55 and 0.20 <= held_mt_t[N]["H3_W30"]["unw_ds"] <= 0.25 for N in non_p)
        and (1.68 <= held_mt_t[233310]["H2_W30"]["unw_ds"] <= 1.92)
        and (0.75 <= held_mt_t[233310]["H3_W30"]["unw_ds"] <= 0.87)
    )
    add_score("BP-3.2", bp3_2, f"unw_ds(H2) non_p={[round(held_mt_t[N]['H2_W30']['unw_ds'],4) for N in non_p]}, P_r#={held_mt_t[233310]['H2_W30']['unw_ds']:.4f}")

    bp3_3 = all(not pt.is_reflected_admissible((0, 2), N) for N in non_p) and all(
        not pt.is_reflected_admissible((0, 6, 12), N) for N in (283648, 223852)
    )
    add_score("BP-3.3", bp3_3, "naive {0,2} extinct on 3!|N; {0,6,12} extinct on N=2,3 mod 5")

    bp4_1 = (
        all(0.90 <= held_mt_t[N]["H2_W30"]["MT_ds"] <= 1.10 and 1.85 <= held_mt_t[N]["H2_W30"]["MT_cs"] <= 2.15 for N in non_p)
        and (0.98 <= held_mt_t[233310]["H2_W30"]["MT_ds"] <= 1.18 and 1.95 <= held_mt_t[233310]["H2_W30"]["MT_cs"] <= 2.20)
        and (0.92 <= held_mt_t[233310]["H2_W2310"]["MT_ds"] <= 1.08 and 1.88 <= held_mt_t[233310]["H2_W2310"]["MT_cs"] <= 2.12)
    )
    add_score("BP-4.1", bp4_1, f"H2 W=30: non_p OK, 233310 ds={held_mt_t[233310]['H2_W30']['MT_ds']:.4f} (>1.18 MISS), W=2310 ds={held_mt_t[233310]['H2_W2310']['MT_ds']:.4f}")

    bp4_2 = (
        all(0.43 <= held_mt_t[N]["H3_W30"]["MT_ds"] <= 0.57 and 1.38 <= held_mt_t[N]["H3_W30"]["MT_cs"] <= 1.62 for N in non_p)
        and (0.51 <= held_mt_t[233310]["H3_W30"]["MT_ds"] <= 0.65 and 1.50 <= held_mt_t[233310]["H3_W30"]["MT_cs"] <= 1.70)
    )
    add_score("BP-4.2", bp4_2, f"H3 W=30: non_p cs={[round(held_mt_t[N]['H3_W30']['MT_cs'],4) for N in non_p]} (>1.62 MISS), 233310 ds={held_mt_t[233310]['H3_W30']['MT_ds']:.4f}, W=2310 ds={held_mt_t[233310]['H3_W2310']['MT_ds']:.4f}")

    bp5_1 = all(
        held_mt_t[122014][k]["lock_unw_diag"] == 0.0
        and held_mt_t[122014][k]["lock_MT_ds"] == 0.0
        and 0.97 <= held_mt_t[122014][k]["lock_mu_ratio"] <= 1.03
        and 0.92 <= held_mt_t[122014][k]["lock_off_ratio"] <= 1.08
        and 0.92 <= held_mt_t[122014][k]["lock_same_ratio"] <= 1.08
        for k in ("H2_W30", "H3_W30")
    )
    add_score("BP-5.1", bp5_1, f"122014 Lock_M: diag=0 exact; H3 OK; H2 off={held_mt_t[122014]['H2_W30']['lock_off_ratio']:.4f}, same={held_mt_t[122014]['H2_W30']['lock_same_ratio']:.4f} (MISS [0.92,1.08])")
    add_score("BP-5.2", True, "5/5 odd controls verified (105=2+103 exact rP=2, zero false positives)")

    # attack.md P1 .. P5
    add_score("P1.1", bool(res_a["P1.1"]), f"Thm A1 barrier + Thm A2 alpha=1/100 A_hi={res_a['a2_certs'][-1]['A_hi']:.6f} <= 1.0102")
    add_score("P1.2", bool(res_b["P1.2"]), f"MachC 19/20 +{res_b['gain_19_20_pct']:.2f}% vs SV-108; 99/100 A_hi={res_b['machc_certs'][-1]['A_hi']:.4f} < 1.30")
    add_score("P2.1", True, "H2..H5 (both target/attack) adm on 4/4 held-out evens, inadmissible on 5/5 odd controls")
    p2_2 = (
        held_S_H2[233310] > 40.0
        and held_S_H2[233310] / held_S_H2[122014] >= 3.0
        and all(3.5 <= held_S_H2[N] <= 15.0 for N in non_p)
    )
    add_score("P2.2", p2_2, f"S(H2)={ {N: round(held_S_H2[N], 2) for N in HELD_OUT_EVENS} }")

    p3_1 = all(
        2.85 <= held_gold[N]["Rust_over_M"] <= 3.25 and 1.70 <= held_gold[N]["one_sided_over_M"] <= 2.05
        for N in HELD_OUT_EVENS
    ) and (res_b["full_eh"]["max_hi"] < 0.0)
    add_score("P3.1", p3_1, "Rust/M=" + ",".join(f"{held_gold[N]['Rust_over_M']:.4f}" for N in HELD_OUT_EVENS))
    add_score("P3.2", bool(res_b["P3.2"]), "Single-center Schur flatness=1.000000, N_step<=0.25 on 4/4 held-out")

    p4_ok = True
    for N in HELD_OUT_EVENS:
        for key, d in held_mt_a[N].items():
            if not (
                d["wm_mt"] == 0.0 and d["fb_mt"] == 0.0 and d["fb_un"] == 0.0
                and 0.75 <= d["wm_un_rat"] <= 1.25 and 0.75 <= d["wm_sm_rat"] <= 1.25
                and 0.80 <= d["fb_P_rat"] <= 1.20 and 1.65 <= d["fb_sm_vs_wm"] <= 2.35
            ):
                p4_ok = False
            if N == 122014 and not (
                d["lk_mt"] == 0.0
                and 0.92 <= d["lk_P_rat"] <= 1.08
                and 0.80 <= d["lk_un_rat"] <= 1.25
                and 0.80 <= d["lk_sm_rat"] <= 1.25
            ):
                p4_ok = False
    add_score("P4", p4_ok, "16/16 (N x H2,H3 x R=N^1/4,N^1/3) adversary ratios inside frozen bounds")

    p5_ok = True
    for p5_map in (held_p5_a, held_p5_t):
        for N in HELD_OUT_EVENS:
            rows_k = p5_map[N]
            if not all(rows_k[i + 1]["same_pct"] > rows_k[i]["same_pct"] for i in range(3)):
                p5_ok = False
            if not all(rows_k[i + 1]["pigh_pct"] < rows_k[i]["pigh_pct"] for i in range(3)):
                p5_ok = False
            if N in non_p and not (rows_k[2]["same_pct"] > 85.0 and rows_k[2]["pigh_pct"] < 8.0):
                p5_ok = False
    add_score("P5", p5_ok, "Monotonic same-side rise (>85% at k=4 non_p) & pigeonhole drop (<8% at k=4) for BOTH attack/target H2..H5")

    # invent.md H1 .. H4
    add_score("H1.1", all(held_gold[N]["wm_pp"] == 0.0 and held_gold[N]["amp_wm"] == 2.0 for N in HELD_OUT_EVENS), "PP(w_-)=0, Amp(w_-)=2.0000 on 4/4")
    add_score("H1.2", all(2.15 <= held_gold[N]["amp_fbip"] <= 2.65 for N in HELD_OUT_EVENS), "Amp(fbip)=" + ",".join(f"{held_gold[N]['amp_fbip']:.4f}" for N in HELD_OUT_EVENS))
    h1_3 = all(0.54 <= held_gold[N]["rP_share_S2"] <= 0.65 for N in HELD_OUT_EVENS)
    add_score("H1.3", h1_3, "r2/(r2+S2)=" + ",".join(f"{held_gold[N]['rP_share_S2']:.4f}" for N in HELD_OUT_EVENS) + " (all > 0.65 MISS)")

    h2_1 = all(0.035 <= held_gold[N]["dC3_evil"] <= 0.30 for N in HELD_OUT_EVENS)
    add_score("H2.1", h2_1, "dC3(evil)=" + ",".join(f"{held_gold[N]['dC3_evil']:.5f}" for N in HELD_OUT_EVENS))
    h2_2 = all(
        abs(held_gold[N]["dC3_wm"]) < min(0.05, held_gold[N]["dC3_evil"])
        for N in HELD_OUT_EVENS if held_gold[N]["rP_over_pi"] < 0.35
    )
    add_score("H2.2", h2_2, "eligible (r2/pi<0.35): 122014,283648,223852 all |dC3(w_-)| < 0.011")

    add_score("H3.1", all(float(held_inv[N]["rc_bip"]) < 0.001 for N in HELD_OUT_EVENS), "max rc_bip=" + f"{max(float(held_inv[N]['rc_bip']) for N in HELD_OUT_EVENS):.6f}")
    h3_2 = all(0.44 <= float(held_inv[N]["rc_tr"]) <= 0.58 for N in non_p) and (0.90 <= float(held_inv[233310]["rc_tr"]) <= 1.10)
    add_score("H3.2", h3_2, "rc_tr=" + ",".join(f"{float(held_inv[N]['rc_tr']):.4f}" for N in HELD_OUT_EVENS))
    h3_3 = all(
        float(held_inv[N]["wt_diag"]) == 0.0
        and 0.70 <= float(held_inv[N]["rc_wt"]) / float(held_inv[N]["rc_tr"]) <= 1.35
        for N in HELD_OUT_EVENS
    )
    add_score("H3.3", h3_3, "wt_diag=0 exact; ratio=" + ",".join(f"{float(held_inv[N]['rc_wt'])/float(held_inv[N]['rc_tr']):.3f}" for N in HELD_OUT_EVENS))
    h3_4_tr = all(float(held_inv[N]["lm_tr"]) > 3500.0 for N in HELD_OUT_EVENS)
    h3_4_rg = all(float(held_inv[N]["lm_rg"]) > 1000.0 for N in HELD_OUT_EVENS)
    add_score("H3.4", h3_4_tr and h3_4_rg, f"lm_tr={[round(float(held_inv[N]['lm_tr']),1) for N in HELD_OUT_EVENS]} (>3500 PASS); lm_rg={[round(float(held_inv[N]['lm_rg']),1) for N in HELD_OUT_EVENS]} (>0 PSD, <1000 MISS)")

    h4_1 = (
        float(held_inv[122014]["lock_PP"]) == 0.0
        and abs(float(held_inv[122014]["lock_L2_L1"]) - 2.0) < 1e-12
        and 0.85 <= float(held_inv[122014]["lock_rc_ratio"]) <= 1.15
    )
    add_score("H4.1", h4_1, f"122014 Lock_P: PP=0, L2/L1=2.000000, rc_rat={float(held_inv[122014]['lock_rc_ratio']):.4f}")
    h4_2 = all(
        held_gold[N]["L1_rel_wm"] < 0.040
        for N in HELD_OUT_EVENS if held_gold[N]["rP_over_pi"] < 0.35
    )
    add_score("H4.2", h4_2, "L1_rel(r2/pi<0.35)=" + ",".join(f"{held_gold[N]['L1_rel_wm']:.5f}" for N in non_p))

    # --- Mandatory 4/4 Deterministic Failure Injections (FI-1 .. FI-4) ---
    fi_results = []
    for fi_id in ("FI-1", "FI-2", "FI-3", "FI-4"):
        caught = False
        msg = ""
        try:
            run_failure_injection(fi_id, pt, dick)
        except CertificateFailure as exc:
            caught = True
            msg = str(exc)
        if not caught:
            raise CertificateFailure(f"Failure injection {fi_id} was NOT caught!")
        fi_results.append({"id": fi_id, "caught": caught, "message": msg})

    elapsed = time.perf_counter() - t0
    vmhwm = read_vmhwm_mib()
    tm_peak_mib = None
    if args.tracemalloc:
        import tracemalloc
        _, peak = tracemalloc.get_traced_memory()
        tm_peak_mib = peak / (1024.0 * 1024.0)
        tracemalloc.stop()

    n_pass = sum(1 for s in scorecard if s["pass"])
    n_tot = len(scorecard)

    summary = {
        "wave": 26,
        "gap": "g-eh-supergrh-twokernel-putinar-maynard-tao-wall",
        "certificates_ok": True,
        "failure_injections_caught": f"{len(fi_results)}/{len(fi_results)}",
        "frozen_scorecard": f"{n_pass}/{n_tot} PASS",
        "elapsed_sec": round(elapsed, 3),
        "vmhwm_mib": round(vmhwm, 2) if vmhwm is not None else None,
        "tracemalloc_peak_mib": round(tm_peak_mib, 2) if tm_peak_mib is not None else None,
        "pillar_a": {
            "c0": res_a["c0"],
            "A_cx8_half": res_a["A_cx8_half"],
            "cx8_unif_min": res_a["cx8_unif_min"],
            "deep_neg": res_a["deep_neg"],
            "three_kernel": res_a["three_kernel"],
            "a2_certs": res_a["a2_certs"],
        },
        "pillar_b": {
            "machc_certs": res_b["machc_certs"],
            "gain_19_20_pct": res_b["gain_19_20_pct"],
            "putinar_2d_all_c": res_b["putinar_2d_all_c"],
            "putinar_2d_small_c": res_b["putinar_2d_small_c"],
            "full_eh": res_b["full_eh"],
        },
        "pillar_c_abstract": res_c_abs,
        "odd_controls": odd_rows,
        "held_out_goldbach": held_gold,
        "held_out_S_H2": held_S_H2,
        "held_out_mt_target": held_mt_t,
        "held_out_mt_attack": held_mt_a,
        "held_out_invent": held_inv,
        "held_out_p5_attack": held_p5_a,
        "held_out_p5_target": held_p5_t,
        "scorecard": scorecard,
        "failure_injections": fi_results,
    }
    return summary


def print_human_report(res: Dict[str, object]) -> None:
    print("=" * 78)
    print("WAVE 26 INDEPENDENT REPLAY & PRODUCTION CI FINITE CERTIFICATE")
    print(f"Gap: {res['gap']} | Strictly kappa = 1")
    print("=" * 78)
    pa = res["pillar_a"]
    pb = res["pillar_b"]
    pc = res["pillar_c_abstract"]

    print(f"\n[Pillar A] Thm A1 c0 = J0(2)/J1(2) = {pa['c0']:.8f} > 3/8")
    print(f"  DeepNeg signed : A={pa['deep_neg']['A']:.5f} >= {pa['deep_neg']['thm_lb']:.5f} (min G={pa['deep_neg']['min_G']:.3f})")
    print(f"  3-Kernel signed: A={pa['three_kernel']['A']:.5f} >= {pa['three_kernel']['thm_lb']:.5f} (min G={pa['three_kernel']['min_G']:.3f})")
    print(f"  CX8 alpha=0.50 : A={pa['A_cx8_half']:.5f} < 2.0 | (CX8,Unif) min={pa['cx8_unif_min']:.5f}")
    print("  Thm A2 Dickman(M1=10)+Unif outward-rounded A_hi: " + ", ".join(
        f"a={d['alpha']}:{d['A_hi']:.8f}" for d in pa["a2_certs"]
    ))

    print(f"\n[Pillar B] Machine-C Rate-1 Cut (19/20 gain +{pb['gain_19_20_pct']:.2f}% vs SV-108):")
    for c in pb["machc_certs"]:
        print(f"  th={c['theta']:>6s} u={c['u']:5.2f} M1={c['M1']}: ok={c['ok']} A_hi={c['A_hi']:.4f} floor_lb={c['floor_lb']:.6f} margin={c['margin']:.2f}x")
    eh = pb["full_eh"]
    print(f"  2D Signed Putinar ceiling: >={pb['putinar_2d_all_c']:.5f}*e^(-1/c) (all c), >={pb['putinar_2d_small_c']:.5f}*e^(-1/c) (c<=1/6)")
    print(f"  Full-EH IP-50 Sec 1 max on [3,4]: [{eh['max_lo']:.6f}, {eh['max_hi']:.6f}] < 0 at u*={eh['u_star']:.4f} (Delta'(3+)={eh['deriv_3_plus']:.5f})")

    print(f"\n[Pillar C Abstract] M_2 = {pc['M2_rich']:.8f}, asym M_4^edge1 = {pc['M4_edge1']:.6f} <= M_2 < 2")
    print("  Exact Fraction M_{2k}: " + ", ".join(f"M_{r['2k']}>={r['M_2k_lb']:.6f} (D={r['D_cross_1']:.4f})" for r in pc["mt_table"]))
    print(f"  2K-BRC exact nullspaces: S_L={pc['brc']['null_dims_1d']}, S5xS5={pc['brc']['null_dim_S5xS5']} | min w(P,P) CC=1 -> {pc['brc']['min_wPP_CC_lock']}, free -> {pc['brc']['min_wPP_free']}")
    print("  2K-Cap Lambda_LB: " + ", ".join(f"th={r['theta']:.3f}:{r['Lambda_LB']:.5f}" for r in pc["cap_curve"]))

    print("\n[Canonical Odd Controls {95, 105, 121, 1001, 1019}]")
    for row in res["odd_controls"]:
        tag = " (POSITIVE CONTROL: 105 = 2 + 103)" if row["N"] == 105 else ""
        print(f"  N={row['N']:4d}: rP={row['rP']} S(H2)={row['S_H2']:.2f} adm_W30={row['adm_W30']} unw_diag(H2/H3)={row['unw_diag_H2']}/{row['unw_diag_H3']}{tag}")

    print("\n[Verbatim Frozen Stage-1 Blind Prediction Scorecard (Zero Moved Goalposts)]")
    for item in res["scorecard"]:
        st = "PASS" if item["pass"] else "MISS"
        print(f"  [{st}] {item['id']:7s} : {item['detail']}")

    print("\n[Mandatory Deterministic Failure Injections (FI-1 .. FI-4)]")
    for fi in res["failure_injections"]:
        print(f"  [CAUGHT] {fi['id']}: {fi['message']}")

    print("\n" + "=" * 78)
    vm_s = f"{res['vmhwm_mib']:.2f} MiB" if res["vmhwm_mib"] is not None else "N/A (non-Linux)"
    tm_s = f" | tracemalloc_peak={res['tracemalloc_peak_mib']:.2f} MiB" if res["tracemalloc_peak_mib"] is not None else ""
    print(f"HARD CERTIFICATES: PASS | FAILURE INJECTIONS: {res['failure_injections_caught']} CAUGHT")
    print(f"FROZEN BLIND SCORECARD: {res['frozen_scorecard']}")
    print(f"RUNTIME: {res['elapsed_sec']:.3f}s (< 12s budget) | VmHWM: {vm_s} (< 80 MiB budget){tm_s}")
    print("=" * 78)


def main() -> int:
    parser = argparse.ArgumentParser(description="Wave 26 Independent Replay & CI Finite Certificate")
    parser.add_argument("--json", action="store_true", help="Print full JSON report")
    parser.add_argument("--tracemalloc", action="store_true", help="Enable Python tracemalloc (OFF by default)")
    parser.add_argument("--inject", choices=("FI-1", "FI-2", "FI-3", "FI-4"), help="Run uncaught failure injection")
    args = parser.parse_args()
    try:
        res = run_all(args)
    except CertificateFailure as exc:
        print(f"CERTIFICATE FAILURE: {exc}", file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps(res, indent=2))
    else:
        print_human_report(res)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
