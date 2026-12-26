#!/usr/bin/env python3
"""Finite model and arithmetic checks for IP-32.
The analytic inputs for the rank-one main term, dispersion estimates and
arithmetic distributions are not implied by these checks.
"""

from __future__ import annotations

import cmath
import math
from fractions import Fraction


def sieve_primes(limit: int) -> list[int]:
    if limit < 2:
        return []
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for p in range(2, int(limit ** 0.5) + 1):
        if is_p[p]:
            is_p[p * p : limit + 1 : p] = b"\x00" * (((limit - p * p) // p) + 1)
    return [i for i in range(2, limit + 1) if is_p[i]]


def mobius_liouville(limit: int) -> tuple[list[int], list[int]]:
    spf = list(range(limit + 1))
    for i in range(2, int(limit ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    mu = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    mu[1] = lam[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        lam[n] = -lam[m]
        mu[n] = 0 if (m % p == 0) else -mu[m]
    return mu, lam


def fft_radix2(a: list[complex]) -> list[complex]:
    n = len(a)
    out = list(a)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            out[i], out[j] = out[j], out[i]
    length = 2
    while length <= n:
        ang = -2.0 * math.pi / length
        wlen = complex(math.cos(ang), math.sin(ang))
        half = length // 2
        for i in range(0, n, length):
            w = 1.0 + 0.0j
            for k in range(half):
                u = out[i + k]
                v = out[i + k + half] * w
                out[i + k] = u + v
                out[i + k + half] = u - v
                w *= wlen
        length <<= 1
    return out


# =============================================================================
# SUITE 1: restricted Fourier matrix, short products, moments and Wronskians
# =============================================================================
def suite1_j1_and_door_f2() -> None:
    print("[1/5] Restricted Fourier matrix, short products and finite witnesses")

    # T = sqrt(q) F diag(1_units) with unnormalized DFT F.
    # This is a scaled partial isometry, not a circulant matrix.
    q = 12
    max_err_dft = 0.0
    for s1 in range(q):
        for s2 in range(q):
            val = 0j
            if math.gcd(s1, q) == 1 and math.gcd(s2, q) == 1:
                for r in range(q):
                    val += q * cmath.exp(-2j * math.pi * (r * s1) / q) * cmath.exp(2j * math.pi * (r * s2) / q)
            expected = float(q * q) if (s1 == s2 and math.gcd(s1, q) == 1) else 0.0
            max_err_dft = max(max_err_dft, abs(val - expected))
    assert max_err_dft < 1e-11

    # A full character sum and an incomplete one give different answers.
    q_s = 29
    dlog = {pow(2, e, q_s): e for e in range(28)}
    assert len(dlog) == 28

    def min_ratio(U):
        ratios = []
        for k in range(1, 28):
            buckets = [0j] * q_s
            for u in range(1, U+1):
                c = cmath.exp(2j * math.pi * ((k*dlog[u]) % 28) / 28)
                for n in range(1, U+1):
                    buckets[u*n % q_s] += c
            ratios.append(sum(abs(t)**2 for t in buckets) / U**2)
        return min(ratios)
    full, short = min_ratio(28), min_ratio(5)
    assert full < 1e-12 and abs(short - 0.68) < 1e-12

    # 1C. Door F2: B4-Wall 2r-th moment peak 1/4 & CYC-2 strict E^inv < E^Q counterexample (A=7, B=14)
    for r in [1, 2, 3, 4]:
        sav_2r = min(Fraction(1, 2), Fraction(3, 4 * r) - Fraction(1, 2))
        if r == 1:
            assert sav_2r == Fraction(1, 4)
        else:
            assert sav_2r <= 0

    # Explicit CYC-2 strict witness: A=7, B=14, (c1, c1p, c2, c2p)=(10, 11, 14, 13), (a1, a2, b1, b2)=(13, 11, 21, 15)
    A_c, B_c = 7, 14
    c1, c1p, c2, c2p = 10, 11, 14, 13
    a1, a2, b1, b2 = 13, 11, 21, 15
    assert B_c * min(c1, c1p, c2, c2p) == 140 > 112 == 16 * A_c
    assert math.gcd(a1, b1 * c1 * b2 * c1p) == 1 and math.gcd(a2, b2 * c2 * b1 * c2p) == 1
    Delta_val = a1 * c1 * c1p * (b1 * c2p - b2 * c2) - a2 * c2 * c2p * (b1 * c1 - b2 * c1p)
    assert Delta_val == 0
    R_mod1 = (
        Fraction(pow(a1, -1, b1 * c1), b1 * c1)
        - Fraction(pow(a1, -1, b2 * c1p), b2 * c1p)
        + Fraction(pow(a2, -1, b2 * c2), b2 * c2)
        - Fraction(pow(a2, -1, b1 * c2p), b1 * c2p)
    )
    frac_part = R_mod1 - math.floor(R_mod1)
    assert frac_part == Fraction(8, 143) != 0
    # W(1,t^-1,t^-2)=-2*t^-6. Multiplying the three functions by t^-1
    # multiplies their Wronskian by t^-3.
    t_w = Fraction(2, 1)
    det_w = (
        (-1 * t_w ** (-2)) * (6 * t_w ** (-4))
        - (-2 * t_w ** (-3)) * (2 * t_w ** (-3))
    )
    assert det_w == Fraction(-2, 1) * (t_w ** (-6))
    assert det_w == Fraction(-1,32) and det_w/t_w**3 == Fraction(-1,256)
    print(f"  DFT error {max_err_dft:.2e}, ratios U=28 <1e-12, U=5 {short:.6f}, CYC={frac_part}, W={det_w}")


# =============================================================================
# SUITE 2: Jacobi matrix and two finite countertests (IP-37, BUG-45)
# =============================================================================
def suite2_chiral_mr_c2() -> None:
    print("[2/5] Additive and reciprocal reflection, two pseudo-weight tests")

    # 2A. Exact M_q^T == T_q^perp & Wave-7 reciprocal slip diagnosis at (N=2310, q=71)
    N_t, q_t = 2310, 71
    # Primitive root mod 71 is 7
    g_root = 7
    dlog = {}
    cur = 1
    for e in range(q_t - 1):
        dlog[cur] = e
        cur = (cur * g_root) % q_t

    def chi(k_idx: int, x: int) -> complex:
        if x % q_t == 0:
            return 0j
        return cmath.exp(2j * math.pi * (k_idx * dlog[x % q_t]) / (q_t - 1))

    # Real test vectors: logarithmic prime weights and Liouville buckets.
    mu, lam = mobius_liouville(N_t)
    primes_N = set(sieve_primes(N_t))
    f_q = [0.0] * q_t
    g_q = [0.0] * q_t
    for n in range(1, N_t):
        r = n % q_t
        if r != 0:
            if n in primes_N:
                f_q[r] += math.log(n)
            g_q[r] += float(lam[n])
    mean_f = sum(f_q[1:]) / (q_t - 1)
    mean_g = sum(g_q[1:]) / (q_t - 1)
    fp = [0.0] + [f_q[x] - mean_f for x in range(1, q_t)]
    gp = [0.0] + [g_q[x] - mean_g for x in range(1, q_t)]

    # Physical additive reflection <fp, T_q gp> vs reciprocal reflection
    phys_add = sum(fp[x] * gp[(N_t - x) % q_t] for x in range(1, q_t) if (N_t - x) % q_t != 0)
    phys_rec = sum(
        fp[x] * gp[pow((N_t - pow(x, -1, q_t)) % q_t, -1, q_t)]
        for x in range(1, q_t)
        if (N_t - pow(x, -1, q_t)) % q_t != 0
    )

    # Character side: M_q_{k, l} = conj(chi_k(N)) * chi_l(N) / (q-1) * J_q(conj(chi_k), chi_l)
    # Compute Gauss sums tau(chi_k) for exact J_q(conj(chi_k), chi_l)
    f_hat = [sum(fp[x] * chi(k, x) for x in range(1, q_t)) for k in range(q_t - 1)]
    g_hat = [sum(gp[x] * chi(k, x) for x in range(1, q_t)) for k in range(q_t - 1)]
    f_chk = [sum(fp[x] * chi(k, x).conjugate() for x in range(1, q_t)) for k in range(q_t - 1)]
    g_chk = [sum(gp[x] * chi(k, x).conjugate() for x in range(1, q_t)) for k in range(q_t - 1)]
    tau = [sum(chi(k, x) * cmath.exp(2j * math.pi * x / q_t) for x in range(1, q_t)) for k in range(q_t - 1)]

    # Evaluate (1/(q-1)) <f_chk, M_q g_chk> and (1/(q-1)) <f_hat, M_q g_hat>
    N_mod = N_t % q_t
    sum_chk = 0j
    sum_hat = 0j
    for k in range(1, q_t - 1):
        for l in range(1, q_t - 1):
            if k == l:
                J_kl = -chi(k, q_t - 1)
            else:
                k_bar = (q_t - 1 - k) % (q_t - 1)
                kl_sum = (k_bar + l) % (q_t - 1)
                J_kl = tau[k_bar] * tau[l] / tau[kl_sum]
            M_kl = chi(k, N_mod).conjugate() * chi(l, N_mod) * J_kl / (q_t - 1)
            sum_chk += f_chk[k].conjugate() * M_kl * g_chk[l]
            sum_hat += f_hat[k].conjugate() * M_kl * g_hat[l]
    sum_chk /= (q_t - 1)
    sum_hat /= (q_t - 1)
    err_add = abs(sum_chk - phys_add)
    err_rec = abs(sum_hat - phys_rec)
    assert err_add < 1e-9 and err_rec < 1e-9

    # The pointwise square identity does not force a weighted average.
    assert all((1-lam[m])**2 == 2-2*lam[m] for m in range(1,200))
    N, R = 2048, 12
    prime_log = [math.log(x) if x in primes_N else 0.0 for x in range(N)]
    prime_rc = [v*(1+lam[N-x]) for x,v in enumerate(prime_log)]
    ratio = sum(v*v for v in prime_rc) / sum(v*v for v in prime_log)
    raw = [0.] + [sum(mu[d]*math.log(R/d) for d in range(1,R+1) if x%d == 0)**2
                  for x in range(1,N)]
    scale = N/sum(raw)
    model = [scale*v*(1+lam[N-x]) for x,v in enumerate(raw)]
    mod17 = sum(model[17::17])/sum(prime_log[17::17])
    corr = sum(model[x]*model[N-x] for x in range(1,N))/N
    assert ratio>2 and mod17>30 and corr>0.8
    print(f"  errors additive={err_add:.2e} reciprocal={err_rec:.2e}, "
          f"energy ratio={ratio:.6f} mod17 ratio={mod17:.6f} correlation/N={corr:.6f}")


# =============================================================================
# SUITE 3: conditional one-step model and exact box arithmetic
# =============================================================================
def suite3_roughness_hypergraph_genus() -> None:
    print("[3/5] One-step model, truncated rectangle and genus factors")

    # 3A. Evaluate the displayed linear sieve functions on their stated ranges.
    GAMMA = 0.5772156649015329

    def f1(s: float) -> float:
        if s <= 2.0:
            return 0.0
        if s <= 4.0:
            return (2.0 * math.exp(GAMMA) / s) * math.log(s - 1.0)
        raise ValueError("s > 4 not needed")

    # Verify pure linear sieve at z = N^{1/3} is identically 0 for all theta <= 2/3, and 2*log(2) at theta = 1
    assert f1(3.0 * 0.5) == 0.0
    assert f1(3.0 * (4.0 / 7.0)) == 0.0
    assert f1(3.0 * (2.0 / 3.0)) == 0.0
    eh_pure = 3.0 * math.exp(-GAMMA) * f1(3.0)
    assert abs(eh_pure - 2.0 * math.log(2.0)) < 1e-12

    # Recompute the IP-37 BUG-46 diagnostic directly from the linear branch
    # exp(-gamma)*F(s)=2/s. It is used only at 0<s<=2.
    def one_step(th, cells=50_000):
        width = (1-th)/(3*cells)
        def debit(t):
            linear = 2/(t*(th-t))
            if t<0.25:
                return linear
            switch = 2*(1+math.log((1-2*t)/t))/(th*t*(1-t))
            return min(linear, switch)
        return 2*math.log(2)/th - width*math.fsum(
            debit(th/3+(j+0.5)*width) for j in range(cells))
    values = [one_step(t) for t in (0.625,0.650,0.654,0.658,0.6581)]
    assert all(abs(v-e)<1e-5 for v,e in zip(values,(-.307188,-.069633,-.034542,-.000201,.000648)))
    assert values[-2] < 0 < values[-1]
    print("  model values", *(f"{v:.8f}" for v in values), "EH", f"{eh_pure:.9f}")
    # WZS parameter substitution, conditional on the given decimal inputs.
    # Bins [0.09, 0.155, 25/128, 0.232, 0.29, 0.50] with weights [2/7, 3/7, 4/7, 5/7, 1]
    bins = [(0.09, 0.155, 2/7), (0.155, 25/128, 3/7), (25/128, 0.232, 4/7), (0.232, 0.29, 5/7), (0.29, 0.50, 1.0)]
    I_wzs = sum(w * math.log((b / (1.0 - b)) / (a / (1.0 - a))) for a, b, w in bins)
    assert abs(I_wzs - 1.53240786) < 1e-6
    # SV-70 uses an outward upper bound for 2K and a lower bound for D_ind.
    kappa_wzs = (6.75734042 * I_wzs) / 2.0063366
    assert abs(kappa_wzs - 5.161148703150449) < 1e-12

    # 3B. Hypergraph-Sieve Conservation: untruncated cherry paradox vs truncated (C_H)^{1/k} >= 2/theta_1
    for alpha in [Fraction(1, 3), Fraction(2, 5), Fraction(1, 2)]:
        Theta_grh = 1 - alpha / 2
        # Untruncated heuristic simplex at Theta = 2 - alpha: Area = (2-alpha)^2 / 8 => C = 8/(2-alpha)^2 < 4
        C_untrunc = Fraction(8, 1) / ((2 - alpha) ** 2)
        assert C_untrunc < 4  # sqrt(C) < 2 paradox!
        # Truncated at theta_1 = 1/2 (GL(1)-GRH), square [0, 1/4]^2 intersected with t1 + t2 <= Theta_grh / 2
        # Since Theta_grh / 2 = (2-alpha)/4 in [3/8, 5/12] and 1/4 + 1/4 = 1/2 > Theta_grh/2,
        # cut corner triangle has side (1/2 - Theta_grh/2) = alpha/4 => Area = 1/16 - (alpha/4)^2 / 2 = (2 - alpha^2)/32
        area_grh = Fraction(1, 16) - (alpha / 4) ** 2 / 2
        assert area_grh == (2 - alpha * alpha) / 32
        C_grh = Fraction(1, 1) / area_grh
        assert C_grh >= 16  # sqrt(C_grh) >= 4 = 2 / (1/2)!
        # Truncated at theta_1 = 1 (EH): Area <= (1/2)^2 = 1/4 => C >= 4 => sqrt(C) >= 2!
        area_eh = Fraction(1, 4) - (alpha / 2) ** 2 / 2
        C_eh = Fraction(1, 1) / area_eh
        assert C_eh >= 4

    # Count allowed sign patterns directly. One of 2^K patterns survives.
    for K in range(1, 8):
        patterns = [mask for mask in range(2**K) if all((mask >> j) & 1 for j in range(K))]
        assert patterns == [2**K-1]
        forbidden = Fraction(2**K-len(patterns),2**K)
        assert 2-2*forbidden == Fraction(1,2**(K-1))
    def principal(n):
        return any(math.isqrt(n-5*y*y)**2 == n-5*y*y for y in range(math.isqrt(n//5)+1))
    assert not principal(3) and not principal(7) and principal(21)
    print(f"  WZS parameters {kappa_wzs:.6f}, truncated C={float(C_grh):.4f}, D=-20 principal-form exception")


# =============================================================================
# SUITE 4: full grid and restricted grid, Parseval and signed sums
# =============================================================================
def suite4_lr_grh_and_l13() -> None:
    print("[4/5] Full and minor grid, unit support and signed decomposition")
    # These are finite DFT norms on the 4096-point grid.
    N_fft = 4096
    mu, lam = mobius_liouville(N_fft)
    primes_fft = set(sieve_primes(N_fft))
    z_cut = 16
    assert z_cut**3 == N_fft
    small_ps = sieve_primes(z_cut)
    P_vec = [complex(1.0 if n in primes_fft else 0.0) for n in range(N_fft)]
    L_vec = [0j] * N_fft
    for n in range(2, N_fft):
        if all(n % p != 0 for p in small_ps):
            L_vec[n] = complex(float(lam[n]))
    P_hat = fft_radix2(P_vec)
    L_hat = fft_radix2(L_vec)

    def lp_norm(vals: list[complex], r: float) -> float:
        return (sum(abs(x) ** r for x in vals) / len(vals)) ** (1.0 / r)

    prod_r2 = lp_norm(P_hat, 2.0) * lp_norm(L_hat, 2.0)
    prod_r4 = lp_norm(P_hat, 4.0) * lp_norm(L_hat, 4.0 / 3.0)
    prod_r6 = lp_norm(P_hat, 6.0) * lp_norm(L_hat, 6.0 / 5.0)
    assert prod_r6 > prod_r4 > prod_r2
    # Restrict the numerator to the minor grid. Removing major arcs
    # invalidates substitution of full-grid Parseval for this energy.
    minor = [k for k in range(N_fft) if all(
        min((k*q) % N_fft, (-k*q) % N_fft)>2*q for q in range(1,17))]
    def restricted(values, r):
        return (math.fsum(abs(values[k])**r for k in minor)/N_fft)**(1/r)
    def lower(r):
        return restricted(P_hat,r)*restricted(L_hat,2)**2/lp_norm(L_hat,r)
    assert 0 < lower(6) < .55*lower(2)
    print(f"  minor bounds r=2 {lower(2):.4f}, r=6 {lower(6):.4f}")
    # Holder's inequality on the full grid.
    for r in [3.0, 4.0, 6.0]:
        rp = r / (r - 1.0)
        assert lp_norm(L_hat, rp) >= (lp_norm(L_hat, 2.0) ** 2) / lp_norm(L_hat, r) - 1e-9

    # 4B. Parseval over ALL Dirichlet characters. Nonunits contribute zero.
    d_p, M_p = 503, 500
    ps_M = sieve_primes(M_p)
    assert len(ps_M) == 95
    # By orthogonality of Dirichlet characters mod d_p: (1/(d_p-1)) sum_chi |sum_{p<=M} chi(p)|^2 == #{p<=M: (p,d)=1}
    # Verify directly via residue buckets mod 503 (since all p <= 500 are distinct mod 503!)
    buckets = {}
    for p in ps_M:
        buckets[p % d_p] = buckets.get(p % d_p, 0) + 1
    ms_chi = sum(v * v for v in buckets.values())  # Parseval over all chi mod 503
    assert ms_chi == 95
    assert [p for p in ps_M if math.gcd(p,502)>1] == [2,251]

    # 4C. Exact zero-error decomposition 2 R_1 = (R_1 + R_2 + R_sq + R_one) - L_{1/3} & w_- saturation +1.0000
    N_e = 2310
    z_e = 13
    assert z_e**3 <= N_e < (z_e+1)**3
    sp_e = sieve_primes(z_e)
    ps_e = set(sieve_primes(N_e))
    R1 = R2 = Rsq = Rone = 0
    L13 = 0
    L13_wminus = 0
    S13_wminus = 0
    for p in ps_e:
        m = N_e - p
        if m == 1 or (m > 1 and all(m % q != 0 for q in sp_e)):
            if m == 1:
                Rone += 1
            elif m in ps_e:
                R1 += 1
            else:
                rt = math.isqrt(m)
                if rt * rt == m:
                    Rsq += 1
                else:
                    R2 += 1
            L13 += lam[m]
            w_m = 1 - lam[p] * lam[m]  # = 1 + lam[m]
            S13_wminus += w_m
            L13_wminus += w_m * lam[m]
    assert 2 * R1 == (R1 + R2 + Rsq + Rone) - L13
    assert S13_wminus > 0 and L13_wminus == S13_wminus  # exact +1.0000 saturation on w_-!
    print(f"  full FFT {prod_r2:.2f} {prod_r4:.2f} {prod_r6:.2f}, MS(503)={ms_chi}, MS(502)=93")
    print(f"  R1={R1} R2={R2} Rsq={Rsq} Rone={Rone} L13={L13}, w- exact on this support")


# =============================================================================
# SUITE 5: filtered/unfiltered coefficient arithmetic and Rosser weights
# =============================================================================
def suite5_rank1_hyperbola() -> None:
    print("[5/5] Conditional coefficients, pointwise Rosser majorants and parity filter")

    def C_hyp(t1: Fraction, t2: Fraction) -> Fraction:
        return (t1 + t2 - 1) / (t1 * t2)

    # Identically 0 along theta1 + theta2 = 1
    for t1 in [Fraction(1, 3), Fraction(2, 5), Fraction(1, 2), Fraction(3, 5), Fraction(2, 3)]:
        assert C_hyp(t1, 1 - t1) == 0
    # Coefficient arithmetic only. No BFI estimate for a varying residue is used.
    assert C_hyp(Fraction(13, 25), Fraction(13, 25)) == Fraction(25, 169) > 0
    assert C_hyp(Fraction(8, 15), Fraction(8, 15)) == Fraction(15, 64) > 0
    th = Fraction(8,15)
    assert 2*(2*th-2)/th**2 == Fraction(-105,16)
    assert th/8 == 2*th - 1
    # Explicit Rosser-Iwaniec upper-bound sieve lambda^+_{D, z}(n) >= 1_{(n, P(z))=1} >= 0
    D_ri, z_ri = 2000, 19
    ps_ri = sieve_primes(z_ri)
    # For every odd prefix index j the product through j-1 times p_j^3
    # is strictly less than D. No ambiguity in beta notation is needed.
    mu_ri, lam_ri = mobius_liouville(D_ri)
    D_plus: list[int] = [1]

    def build_rosser(idx: int, cur_d: int, omega: int) -> None:
        for i in range(idx, -1, -1):
            p = ps_ri[i]
            nd = cur_d * p
            if nd > D_ri:
                continue
            new_omega = omega + 1
            if new_omega % 2 == 1:
                if cur_d * (p ** 3) >= D_ri:
                    continue
            D_plus.append(nd)
            build_rosser(i - 1, nd, new_omega)

    build_rosser(len(ps_ri) - 1, 1, 0)
    sieve_primes_small = set(sieve_primes(1500))
    for n in range(1, 1501):
        val = sum(mu_ri[d] for d in D_plus if n % d == 0)
        rough = 1 if all(n % p != 0 for p in ps_ri) else 0
        assert val >= rough and val >= 0, f"Rosser sieve failed at n={n}: val={val}, rough={rough}"
        filt = (1-lam_ri[n])*val//2
        assert 0 <= filt <= val
        if n > z_ri and n in sieve_primes_small:
            assert filt >= 1
    assert len(D_plus) == 26
    print("  C(8/15,8/15)=15/64, unfiltered=-105/16, 26 Rosser divisors over n<=1500")


def main() -> None:
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    suite1_j1_and_door_f2()
    suite2_chiral_mr_c2()
    suite3_roughness_hypergraph_genus()
    suite4_lr_grh_and_l13()
    suite5_rank1_hyperbola()
    print("IP-32 finite checks passed.")


if __name__ == "__main__":
    main()
