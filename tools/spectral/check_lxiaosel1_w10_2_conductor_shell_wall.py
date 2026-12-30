"""Offline pure-stdlib verification for Wave10-W2 v5 (candidate package prepared for
independent Codex sign-off; closing all 13 original Codex catches + Batch-1 M1..M6
+ Batch-3 B3-1..B3-4 + Batch-5 B5-1..B5-4 + Batch-8 B8-1..B8-3 + Batch-10 B10-1..B10-2):
Part I : Upgrading SV-91 §3.3 GL(1)-GRH visible-conductor threshold under a uniform
         sieve-level gap D_{1,j} <= N^{1-eta} (fixed eta > 0, sufficient for (1.1)
         to yield a uniform power saving; satisfied by continuous SV-91 curve maxima
         Tier I 153/256 [eta=103/256, pre-slack 359/512] and optional SV-86 M_6
         313/512 [eta=199/512, pre-slack 711/1024], as well as smaller SV-91 README
         sampled benchmarks 477/800 and 213/352, B10-1), plus sharp N = 2^k
         moving-theta counterexample (M1/B3-1: unconditional construction & X=1
         principal obstruction; growing-cutoff nonprincipal control conditional on
         GL(1)-GRH), N = 2^68 floor-exponent witness (B5-3), elementary symmetric sum
         sharp lower bound & o(sqrt(ell)) secant split on log E[M^{t_N}] (M4/B5-4),
         all-25-instance moment maxima (B3-4), eligible-prime dyadic strip partition,
         reachable undef empty-shell formatter tested at N=214=2*107 (B8-2/B10-2) &
         power-only ratio labeling (M5), exact U_0 principal vs nonprincipal split
         (M3), and complete max(err_u1, err_u1wm, err_rlam) reporting (M6).
Part II: Exact (q, 2q) twin phase-decoherence, rank-1 C_odd(chi) orthogonal projection
         (including full-q E_2 correction and q=11 k=1 prime-power check), Hadamard
         parity recovery counter-observation, unconditional equal-parity-conditional-
         means linear identity & nonzero-mean quotient guard (with q=5 K=0 witness
         and random (X,Y,Y) E[s]/E[u] vs E[s/u] distinction, M2/B3-3/B5-1) vs GRH
         ordinate-kernel contrast with 2Re(L'/L) relabeling, signed/magnitude ratio
         distinction, and exact unsigned mean log(q/pi)+(psi(1/2)+psi(1))/2+O(log^2 q/q)
         (B5-2), exact 1-point diagonal sum, and exact parity-blind shuffle theorem
         (actual vs model baselines).

Run strictly with:
  python.exe -E -S -B -X utf8 tools/spectral/check_lxiaosel1_w10_2_conductor_shell_wall.py
"""
from __future__ import annotations

from fractions import Fraction
import math
import time


EULER_GAMMA = 0.57721566490153286060651209008240243104215933593992
C2_TWIN = 0.66016181584686957392781211001455577843262336028473


# ---------------------------------------------------------------------------
# Number-theoretic utilities (pure stdlib)
# ---------------------------------------------------------------------------

def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i, v in enumerate(is_p) if v]


def mobius_liouville_omega(limit: int) -> tuple[list[int], list[int], list[int]]:
    mu = [1] * (limit + 1)
    lam = [1] * (limit + 1)
    omega = [0] * (limit + 1)
    mu[0] = lam[0] = 0
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        lam[n] = -lam[m]
        if m % p == 0:
            mu[n] = 0
            omega[n] = omega[m]
        else:
            mu[n] = -mu[m]
            omega[n] = omega[m] + 1
    return mu, lam, omega


def von_mangoldt(limit: int) -> list[float]:
    lam = [0.0] * (limit + 1)
    for p in sieve_primes(limit):
        lp = math.log(p)
        pk = p
        while pk <= limit:
            lam[pk] = lp
            pk *= p
    return lam


def factorize(n: int) -> list[tuple[int, int]]:
    res: list[tuple[int, int]] = []
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            e = 0
            while m % d == 0:
                m //= d
                e += 1
            res.append((d, e))
        d += 1 if d == 2 else 2
    if m > 1:
        res.append((m, 1))
    return res


def euler_phi(n: int) -> int:
    res = n
    for p, _ in factorize(n):
        res = (res // p) * (p - 1)
    return res


def phi_star(d: int) -> int:
    """Exact number of primitive Dirichlet characters of conductor d."""
    res = 1
    for p, e in factorize(d):
        if e == 1:
            res *= p - 2
        else:
            res *= (p ** (e - 2)) * (p - 1) * (p - 1)
    return res


def all_divisors(n: int) -> list[int]:
    divs = [1]
    for p, e in factorize(n):
        cur = list(divs)
        pk = 1
        for _ in range(e):
            pk *= p
            divs.extend(d * pk for d in cur)
    divs.sort()
    return divs


def primitive_root_prime_power(p: int, e: int) -> int:
    """Primitive root modulo odd prime power p^e."""
    mod = p ** e
    phi = (p ** (e - 1)) * (p - 1)
    facs = [q for q, _ in factorize(phi)]
    for g in range(2, mod):
        if g % p == 0:
            continue
        if all(pow(g, phi // q, mod) != 1 for q in facs):
            return g
    raise RuntimeError(f"no primitive root for {p}^{e}")


# ---------------------------------------------------------------------------
# Fast exact FFT (Radix-2 Cooley-Tukey + Bluestein chirp-z for arbitrary M)
# ---------------------------------------------------------------------------

def fft_pow2(a: list[complex], invert: bool = False) -> list[complex]:
    n = len(a)
    arr = list(a)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            arr[i], arr[j] = arr[j], arr[i]
    length = 2
    sign = -2.0 * math.pi if invert else 2.0 * math.pi
    while length <= n:
        half = length >> 1
        ang = sign / length
        wlen = complex(math.cos(ang), math.sin(ang))
        for i in range(0, n, length):
            w = 1.0 + 0.0j
            for k in range(half):
                u = arr[i + k]
                v = arr[i + k + half] * w
                arr[i + k] = u + v
                arr[i + k + half] = u - v
                w *= wlen
        length <<= 1
    if invert:
        inv_n = 1.0 / n
        for i in range(n):
            arr[i] *= inv_n
    return arr


class BluesteinPlan:
    """Exact O(M log M) DFT plan computing X[k] = sum_{j=0}^{M-1} x[j] * exp(2*pi*i*j*k/M)."""

    def __init__(self, m: int) -> None:
        self.m = m
        self.is_pow2 = (m & (m - 1)) == 0
        if not self.is_pow2:
            L = 1
            while L < 2 * m - 1:
                L <<= 1
            self.L = L
            self.chirp = [
                complex(math.cos(math.pi * ((r * r) % (2 * m)) / m),
                        math.sin(math.pi * ((r * r) % (2 * m)) / m))
                for r in range(m)
            ]
            b = [0.0j] * L
            b[0] = 1.0 + 0.0j
            for r in range(1, m):
                c = self.chirp[r].conjugate()
                b[r] = c
                b[L - r] = c
            self.B = fft_pow2(b, invert=False)

    def dft(self, x: list[complex]) -> list[complex]:
        m = self.m
        if m == 1:
            return [x[0]]
        if self.is_pow2:
            return fft_pow2(x, invert=False)
        a = [0.0j] * self.L
        chirp = self.chirp
        for j in range(m):
            a[j] = x[j] * chirp[j]
        A = fft_pow2(a, invert=False)
        B = self.B
        C = [A[i] * B[i] for i in range(self.L)]
        c = fft_pow2(C, invert=True)
        return [c[k] * chirp[k] for k in range(m)]


# ---------------------------------------------------------------------------
# Multidimensional exact character transform on (Z/NZ)*
# ---------------------------------------------------------------------------

def char_transform_general(N: int, vecs: list[list[float]]) -> tuple[list[int], list[int], list[list[complex]]]:
    """Compute exact Dirichlet character transforms for all chi mod N on multiple real vectors.
    Returns (conductors, parities_chi_minus_1, list_of_transforms).
    """
    facs = factorize(N)
    dims: list[int] = []
    pp_specs = []
    for p, a in facs:
        pk = p ** a
        if p == 2:
            if a == 1:
                continue
            elif a == 2:
                dims.append(2)
                dlog = {1: 0, 3: 1}
                pp_specs.append(("2_4", pk, a, dlog))
            else:
                ord_t = 1 << (a - 2)
                dims.append(2)
                dims.append(ord_t)
                dlog2 = {}
                cur = 1
                for t in range(ord_t):
                    dlog2[cur] = (0, t)
                    dlog2[(pk - cur) % pk] = (1, t)
                    cur = (cur * 5) % pk
                pp_specs.append(("2_hi", pk, a, dlog2))
        else:
            phi_pk = (p ** (a - 1)) * (p - 1)
            g = primitive_root_prime_power(p, a)
            dlog = {}
            cur = 1
            for k in range(phi_pk):
                dlog[cur] = k
                cur = (cur * g) % pk
            dims.append(phi_pk)
            pp_specs.append(("odd", pk, a, p, dlog))

    total_phi = 1
    for d in dims:
        total_phi *= d
    assert total_phi == euler_phi(N)

    strides = [1] * len(dims)
    for i in range(len(dims) - 2, -1, -1):
        strides[i] = strides[i + 1] * dims[i + 1]

    unit_idx: list[tuple[int, int]] = []
    for u in range(1, N):
        if math.gcd(u, N) != 1:
            continue
        idx = 0
        di = 0
        for spec in pp_specs:
            kind = spec[0]
            if kind == "2_4":
                _, pk, _, dlog = spec
                idx += dlog[u % pk] * strides[di]
                di += 1
            elif kind == "2_hi":
                _, pk, _, dlog2 = spec
                s, t = dlog2[u % pk]
                idx += s * strides[di] + t * strides[di + 1]
                di += 2
            else:
                _, pk, _, _, dlog = spec
                idx += dlog[u % pk] * strides[di]
                di += 1
        unit_idx.append((u, idx))
    assert len(unit_idx) == total_phi

    plans = {d: BluesteinPlan(d) for d in set(dims)}
    out_vecs: list[list[complex]] = []
    for v in vecs:
        buf = [0.0j] * total_phi
        for u, idx in unit_idx:
            val = v[u]
            if val != 0.0:
                buf[idx] = complex(val, 0.0)
        for ax, d in enumerate(dims):
            if d == 1:
                continue
            st = strides[ax]
            plan = plans[d]
            block = d * st
            for base in range(0, total_phi, block):
                for off in range(st):
                    sl = [buf[base + off + j * st] for j in range(d)]
                    tr = plan.dft(sl)
                    for j in range(d):
                        buf[base + off + j * st] = tr[j]
        out_vecs.append(buf)

    conductors = [1] * total_phi
    parities = [1] * total_phi
    for flat in range(total_phi):
        rem = flat
        coords = []
        for st in strides:
            coords.append(rem // st)
            rem %= st
        q_c = 1
        par = 1
        di = 0
        for spec in pp_specs:
            kind = spec[0]
            if kind == "2_4":
                e = coords[di]
                di += 1
                if e == 1:
                    q_c *= 4
                    par = -par
            elif kind == "2_hi":
                _, _, a, _ = spec
                es = coords[di]
                et = coords[di + 1]
                di += 2
                if es == 1:
                    par = -par
                if et == 0:
                    if es == 1:
                        q_c *= 4
                else:
                    v2 = (et & -et).bit_length() - 1
                    q_c *= 1 << (a - v2)
            else:
                _, _, a, p, _ = spec
                e = coords[di]
                di += 1
                if e % 2 == 1:
                    par = -par
                if e != 0:
                    vp = 0
                    tmp = e
                    while vp < a - 1 and tmp % p == 0:
                        tmp //= p
                        vp += 1
                    q_c *= p ** (a - vp)
        conductors[flat] = q_c
        parities[flat] = par

    cnt: dict[int, int] = {}
    for q_c in conductors:
        cnt[q_c] = cnt.get(q_c, 0) + 1
    for d in all_divisors(N):
        assert cnt.get(d, 0) == phi_star(d), f"conductor count mismatch at N={N}, d={d}"

    return conductors, parities, out_vecs


# ---------------------------------------------------------------------------
# Rosser-Iwaniec upper-sieve weight beta^+ (STANDARD linear sieve: d_prev * p^3 <= D)
# ---------------------------------------------------------------------------

def ri_upper_beta_standard(n: int, z: int, D: int, primes_le_z: list[int], N: int, strict_lt_z: bool = False) -> int:
    """Standard linear-sieve (beta=2) Rosser-Iwaniec upper weight:
    d = p_1 > p_2 > ... > p_r with p_1...p_{2k-2} * p_{2k-1}^3 <= D at every odd step.
    """
    if strict_lt_z:
        ps = [p for p in primes_le_z if p < z and n % p == 0 and N % p != 0]
    else:
        ps = [p for p in primes_le_z if p <= z and n % p == 0 and N % p != 0]
    ps.reverse()
    total = 0

    def rec(idx: int, d: int, omega_d: int) -> None:
        nonlocal total
        total += 1 if (omega_d & 1) == 0 else -1
        for j in range(idx, len(ps)):
            p = ps[j]
            nd = d * p
            if nd > D:
                continue
            # Odd step: require d_prev * p^3 <= D, i.e., nd * p * p <= D
            if ((omega_d + 1) & 1) == 1 and nd * p * p > D:
                continue
            rec(j + 1, nd, omega_d + 1)

    rec(0, 1, 0)
    return total


def ri_upper_beta_legacy_p2(n: int, z: int, D: int, primes_le_z: list[int], N: int) -> int:
    """Legacy SV-91 verify.py L361-384 p^2 odd-step test (for explicit discrepancy witness)."""
    ps = [p for p in primes_le_z if p < z and n % p == 0 and N % p != 0]
    ps.reverse()
    total = 0

    def rec(idx: int, d: int, omega_d: int) -> None:
        nonlocal total
        total += 1 if (omega_d & 1) == 0 else -1
        for j in range(idx, len(ps)):
            p = ps[j]
            nd = d * p
            if nd > D:
                continue
            if ((omega_d + 1) & 1) == 1 and nd * p > D:
                continue
            rec(j + 1, nd, omega_d + 1)

    rec(0, 1, 0)
    return total


# ---------------------------------------------------------------------------
# SUITE 1: Co-conductor measure, sharp exp(C*ell^2/log ell) & O(1)-moment bounds
#          across ALL 25 evaluated instances (B3-4), elementary symmetric sum
#          threshold (M4/B5-4), primorial deficit, tau_4, eligible-prime strip
#          partition (M5), half-integer Perron
# ---------------------------------------------------------------------------

def local_moment_p(p: int, a: int, sigma: float) -> float:
    """Exact E_N[p^{sigma * E_p}] for p^a || N under P_N(D=d) = phi^*(d)/phi(N)."""
    if a == 1:
        if p == 2:
            return 2.0 ** sigma
        return (p - 2) / (p - 1) + (p ** sigma) / (p - 1)
    r = p ** (-(1.0 - sigma))
    tot = 1.0 - 1.0 / p
    if a >= 3:
        tot += (1.0 - 1.0 / p) * r * (1.0 - (r ** (a - 2))) / (1.0 - r)
    tot += ((p - 2) / (p - 1)) * (r ** (a - 1))
    tot += (p / (p - 1)) * (r ** a)
    return tot


def suite1_coconductor_sharp_transition_and_tau4() -> None:
    print("=== SUITE 1: Co-Conductor Measure, All-25 Maxima (B3-4), Sharp Transition (M4/B5-4), Deficit, tau_4 & Strips/Perron ===", flush=True)

    # Running maxima folded over ALL 25 evaluated instances (7 composites + 14 primorial/sq + 4 powers of 2)
    max_E_sig = 0.0
    max_sharp_logE = 0.0
    n_mom_instances = 0

    # 1A. Exact probability normalization, pointwise bound, local factorization (7 small composite targets)
    test_Ns = [210, 1000, 2310, 4096, 30030, 510510, 720720]
    for N in test_Ns:
        phi_N = euler_phi(N)
        divs = all_divisors(N)
        assert sum(phi_star(d) for d in divs) == phi_N
        ell = math.log(math.log(N))
        sigma = min(0.25, 1.0 / ell)
        t_sharp = math.log(ell) / (2.0 * ell)
        assert 0.0 < t_sharp < 0.25
        direct_mom = 0.0
        direct_mom_t = 0.0
        for d in divs:
            m = N // d
            ps_d = phi_star(d)
            assert ps_d * euler_phi(m) <= phi_N, f"pointwise bound failed at N={N}, m={m}"
            w = ps_d / phi_N
            direct_mom += w * (m ** sigma)
            direct_mom_t += w * (m ** t_sharp)
        prod_mom = 1.0
        prod_mom_t = 1.0
        for p, a in factorize(N):
            prod_mom *= local_moment_p(p, a, sigma)
            prod_mom_t *= local_moment_p(p, a, t_sharp)
        assert abs(direct_mom - prod_mom) < 1e-12, f"sigma factorization mismatch at N={N}"
        assert abs(direct_mom_t - prod_mom_t) < 1e-12, f"t_sharp factorization mismatch at N={N}"
        max_E_sig = max(max_E_sig, prod_mom)
        max_sharp_logE = max(max_sharp_logE, math.log(prod_mom_t) / math.sqrt(ell))
        n_mom_instances += 1

    # Constant audit & switch threshold (CATCH-W10-2-9)
    primes_1000 = sieve_primes(8000)
    odd_primes_100 = [p for p in primes_1000 if 3 <= p <= 100]
    const_partial = math.log(4.0) + 5.0 * sum(p ** (-1.5) for p in odd_primes_100)
    const_tail_ub = const_partial + 5.0 * (2.0 / math.sqrt(100.0))
    const_3_ub = math.log(4.0) + 3.0 * (sum(p ** (-1.5) for p in odd_primes_100) + 0.2)
    switch_N = math.exp(math.exp(4.0))
    assert const_partial > 3.706 and const_tail_ub < 4.71
    assert abs(switch_N - 5.148435562634557e23) / switch_N < 1e-12
    print(f"  [1A] Constant audit: log(4)+5*sum_{{3<=p<=100}} p^(-3/2)={const_partial:.6f} (<{const_tail_ub:.3f}; "
          f"3-coeff <{const_3_ub:.3f}); switch N>=exp(exp 4)={switch_N:.4e}.", flush=True)

    # 1B. Double-moment scaling + M4 secant upper-bound split + B3-4 all-25-instance maxima
    max_logN_unsq = 0.0
    max_logN_sq = 0.0
    print("  [1B] Moments across 7 composites + 14 primorials (unsq & sq) + 4 powers of 2 (all 25 in both maxima; B3-4/M4/M6):", flush=True)
    for r in (5, 10, 20, 50, 100, 250, 500):
        ps = primes_1000[:r]
        logN = sum(math.log(p) for p in ps)
        ell = math.log(logN)
        max_logN_unsq = max(max_logN_unsq, logN)
        sigma = min(0.25, 1.0 / ell)
        mom = math.exp(sum(math.log(local_moment_p(p, 1, sigma)) for p in ps))
        max_E_sig = max(max_E_sig, mom)

        t_sharp = math.log(ell) / (2.0 * ell)
        assert 0.0 < t_sharp < 0.25
        log_mom_sharp = sum(math.log(local_moment_p(p, 1, t_sharp)) for p in ps)
        ratio_sqrt_ell = log_mom_sharp / math.sqrt(ell)
        max_sharp_logE = max(max_sharp_logE, ratio_sqrt_ell)
        n_mom_instances += 1

        logN_sq = 2.0 * logN
        max_logN_sq = max(max_logN_sq, logN_sq)
        ell_sq = math.log(logN_sq)
        sigma_sq = min(0.25, 1.0 / ell_sq)
        mom_sq = math.exp(sum(math.log(local_moment_p(p, 2, sigma_sq)) for p in ps))
        max_E_sig = max(max_E_sig, mom_sq)
        t_sq = math.log(ell_sq) / (2.0 * ell_sq)
        assert 0.0 < t_sq < 0.25
        ratio_sq = sum(math.log(local_moment_p(p, 2, t_sq)) for p in ps) / math.sqrt(ell_sq)
        max_sharp_logE = max(max_sharp_logE, ratio_sq)
        n_mom_instances += 1

        print(f"    P_{r:<3d}# (logN={logN:6.1f}, sq={logN_sq:6.1f}): E[M^sig]={mom:.4f}/{mom_sq:.4f} | "
              f"logE[M^t]/sqrt(ell)={ratio_sqrt_ell:.4f}/{ratio_sq:.4f}", flush=True)

    # M4: Verify actual prime sum <= secant envelope (<= sqrt(ell)+O(1)) & split at log p = (1-delta)*ell
    logN_500 = max_logN_unsq
    ell_500 = math.log(logN_500)
    t_500 = math.log(ell_500) / (2.0 * ell_500)
    odd_ps_le_logN = [p for p in primes_1000 if 3 <= p <= logN_500]
    actual_p_sum = sum(((p ** t_500) - 1.0) / (p - 1.0) for p in odd_ps_le_logN)
    secant_env = ((math.sqrt(ell_500) - 1.0) / ell_500) * sum(math.log(p) / (p - 1.0) for p in odd_ps_le_logN)
    delta_sp = 0.25
    cut_p = math.exp((1.0 - delta_sp) * ell_500)
    split_lo = sum(((p ** t_500) - 1.0) / (p - 1.0) for p in odd_ps_le_logN if p <= cut_p)
    split_hi = sum(((p ** t_500) - 1.0) / (p - 1.0) for p in odd_ps_le_logN if p > cut_p)
    assert actual_p_sum <= secant_env + 1e-12
    assert abs((split_lo + split_hi) - actual_p_sum) < 1e-12
    assert split_hi <= math.sqrt(ell_500) * sum(1.0 / (p - 1.0) for p in odd_ps_le_logN if p > cut_p) + 1e-12

    max_logN_pow2 = 0.0
    for k in (12, 100, 1000, 10000):
        logN = k * math.log(2.0)
        max_logN_pow2 = max(max_logN_pow2, logN)
        ell = math.log(logN)
        sigma = min(0.25, 1.0 / ell)
        mom = local_moment_p(2, k, sigma)
        t_sharp = math.log(ell) / (2.0 * ell)
        assert 0.0 < t_sharp < 0.25
        ratio_p2 = math.log(local_moment_p(2, k, t_sharp)) / math.sqrt(ell)
        max_E_sig = max(max_E_sig, mom)
        max_sharp_logE = max(max_sharp_logE, ratio_p2)
        n_mom_instances += 1
        assert mom < 3.0
    assert n_mom_instances == 25
    assert max_E_sig < 5.0 and max_sharp_logE < 1.5
    print(f"    Maxima over all {n_mom_instances} instances (7 comp + 14 primorial/sq + 4 pow2; B3-4/M6): "
          f"log(P_500#)={max_logN_unsq:.1f}, sq={max_logN_sq:.1f}, 2^10000={max_logN_pow2:.1f}; "
          f"max_E_sig={max_E_sig:.4f}, max_sharp_logE={max_sharp_logE:.4f}.", flush=True)
    print(f"    M4 secant check (P_500#): actual_sum={actual_p_sum:.4f} <= secant_env={secant_env:.4f} "
          f"(sqrt(ell)={math.sqrt(ell_500):.4f}; split delta=0.25: lo={split_lo:.4f}, hi={split_hi:.4f}).", flush=True)

    # 1C. Primorial sharpness: Bin(m,1/y) + M4 elementary symmetric sum on (y/2,y] AND (y^(1-delta),y]
    # B8-1: Empty odd-prime subset S = empty at N = 30 (y = 5, k = 2) has Z_empty = 0 a.s., mu_empty = 0, P(Z_empty = k) = 0 (k >= 1)
    N_emp, y_emp, k_emp = 30, 5, 2
    S_emp: list[int] = []
    assert N_emp == 2 * 3 * 5 and len(S_emp) == 0
    mu_emp = sum(1.0 / (p - 1.0) for p in S_emp)
    assert mu_emp == 0.0
    p_emp_k = sum(phi_star(d) for d in all_divisors(N_emp) if sum(1 for p in S_emp if (N_emp // d) % p == 0) == k_emp) / euler_phi(N_emp)
    assert p_emp_k == 0.0
    print("  [1C] Primorial counting obstruction & M4/B8-1 elem sym sum (S=empty N=30,y=5,k=2 => P=0; nonempty dyadic & y^(1-delta)):", flush=True)
    for r in (50, 200, 500):
        ps = primes_1000[:r]
        y = ps[-1]
        logN = sum(math.log(p) for p in ps)
        ell = math.log(logN)
        top_ps = [p for p in ps if p > y / 2]
        m = len(top_ps)
        assert m > 0  # nonempty S required for b_S / mu_S (B8-1)
        c_val = 0.8
        k_grow = max(2, math.ceil(c_val * ell / math.log(ell)))
        dp = [0.0] * (m + 1)
        dp[0] = 1.0
        for p in top_ps:
            qp = 1.0 / (p - 1.0)
            for j in range(m, 0, -1):
                dp[j] = dp[j] * (1.0 - qp) + dp[j - 1] * qp
            dp[0] *= (1.0 - qp)
        prob_ge2 = 1.0 - dp[0] - dp[1]
        ratio_vs_invlog = prob_ge2 * logN
        assert ratio_vs_invlog > 1.0
        p_bin_k = math.comb(m, k_grow) * ((1.0 / y) ** k_grow) * ((1.0 - 1.0 / y) ** (m - k_grow))
        p_exact_ge_k = sum(dp[k_grow:])
        assert p_exact_ge_k >= p_bin_k * (1.0 - 1e-12)
        mu_dy = sum(1.0 / (p - 1.0) for p in top_ps)
        b_dy = max(1.0 / (p - 1.0) for p in top_ps)
        elem_lb_2 = dp[0] * (mu_dy ** 2 / 2.0) * (1.0 - b_dy / mu_dy)
        assert dp[2] >= elem_lb_2 * (1.0 - 1e-12) and elem_lb_2 > 0.0
        delta_c = 0.25
        s_delta = [p for p in ps if p > (y ** (1.0 - delta_c))]
        assert len(s_delta) > 0  # nonempty S_delta required for b_S / mu_S (B8-1)
        mu_d = sum(1.0 / (p - 1.0) for p in s_delta)
        b_d = max(1.0 / (p - 1.0) for p in s_delta)
        dp_d = [0.0] * (k_grow + 1)
        dp_d[0] = 1.0
        for p in s_delta:
            qp = 1.0 / (p - 1.0)
            for j in range(k_grow, 0, -1):
                dp_d[j] = dp_d[j] * (1.0 - qp) + dp_d[j - 1] * qp
            dp_d[0] *= (1.0 - qp)
        elem_lb_d = dp_d[0] * ((mu_d ** k_grow) / math.factorial(k_grow)) * (1.0 - math.comb(k_grow, 2) * b_d / mu_d)
        assert dp_d[k_grow] >= elem_lb_d * (1.0 - 1e-12) and elem_lb_d > 0.0
        logM_dy_lb = k_grow * math.log(y / 2.0)
        logM_d_lb = k_grow * (1.0 - delta_c) * math.log(y)
        scale_unit = (ell * ell) / math.log(ell)
        print(f"    P_{r:<3d}# (y={y:4d}, m={m:3d}): mu_dy*ell={mu_dy*ell:.4f} (log2=0.6931), P(Z>=2)={prob_ge2:.3e} ({ratio_vs_invlog:4.1f}x/logN) | "
              f"k={k_grow}: dy P>={p_exact_ge_k:.2e}>=Bin={p_bin_k:.2e} (logM>={logM_dy_lb/scale_unit:.2f}u); S_0.25 P={dp_d[k_grow]:.2e}>=e_k={elem_lb_d:.2e} (>={logM_d_lb/scale_unit:.2f}u)", flush=True)

    # 1D. Primorial singular-series deficit exact constant check: (N/phi(N) - S(N)) * log N / e^{gamma_E} -> 1
    print("  [1D] Primorial singular-series deficit [(N/phi - S(N)) * log N / e^{gamma_E} -> 1.0]:", flush=True)
    exp_gamma = math.exp(EULER_GAMMA)
    for r in (50, 200, 500):
        ps = primes_1000[:r]
        y = ps[-1]
        logN = sum(math.log(p) for p in ps)
        n_over_phi = 1.0
        prod_le_y_ss = 1.0
        for p in ps:
            n_over_phi *= p / (p - 1.0)
            if p > 2:
                prod_le_y_ss *= 1.0 - 1.0 / ((p - 1.0) ** 2)
        tail_prod = C2_TWIN / prod_le_y_ss
        assert 0.0 < tail_prod < 1.0
        deficit_norm = n_over_phi * (1.0 - tail_prod) * logN / exp_gamma
        assert 0.7 < deficit_norm < 1.25
        print(f"    P_{r:<3d}# (y={y:4d}): N/phi={n_over_phi:.4f}, 1-tail={1.0-tail_prod:.3e}, "
              f"norm_deficit={deficit_norm:.4f} (asymp 1.0000, NOT 2.0!)", flush=True)

    # 1E. Elementary Parseval bound: 30,030 pointwise checks + 5 summatory checks
    _, _, omega = mobius_liouville_omega(30030)
    Nmax = 30030
    tau2 = [0] * (Nmax + 1)
    for d in range(1, Nmax + 1):
        for m in range(d, Nmax + 1, d):
            tau2[m] += 1
    tau4 = [0] * (Nmax + 1)
    for d in range(1, Nmax + 1):
        t2d = tau2[d]
        for k in range(1, Nmax // d + 1):
            tau4[d * k] += t2d * tau2[k]
    for n in range(1, Nmax + 1):
        assert (4 ** omega[n]) <= tau4[n]
    for N in (210, 1000, 2310, 4096, 30030):
        s4 = sum(4 ** omega[n] for n in range(1, N + 1))
        st4 = sum(tau4[n] for n in range(1, N + 1))
        assert s4 <= st4 <= N * ((1.0 + math.log(N)) ** 3)
    print("  [1E] Elementary bound 4^omega(n) <= tau_4(n) verified on 30,030 n<=30030 & 5 summatory targets.", flush=True)

    # 1F. Half-integer Perron cutoffs + M5 eligible-prime dyadic strip partition
    for N, A0, bad_b in ((108, 1, 85), (124, 2, 119), (116, 3, 115)):
        L = math.log(N)
        N_minus = N * (L ** (-A0))
        N_plus = N * (1.0 - L ** (-A0))
        assert bad_b > N_plus and bad_b < N_plus + 0.5
        X_minus = math.ceil(N_minus) - 0.5
        X_plus = math.floor(N_plus) + 0.5
        for b in range(1, N + 1):
            assert (N_minus <= b <= N_plus) == (X_minus < b < X_plus)
        assert not (X_minus < bad_b < X_plus)

    primes_300 = sieve_primes(300)
    prime_set_300 = set(primes_300)
    for N in (16, 62, 64, 124, 210, 1000, 2310, 4096, 30030):
        lo_r = N ** (1.0 / 3.0)
        hi_r = math.sqrt(N)
        c_lo = round(lo_r)
        if c_lo ** 3 == N:
            assert c_lo not in prime_set_300
        c_hi = math.isqrt(N)
        if c_hi * c_hi == N:
            assert c_hi not in prime_set_300
        elig_half_open = [p for p in primes_300 if lo_r <= p < hi_r]
        elig_open_closed = [p for p in primes_300 if lo_r < p <= hi_r]
        assert elig_half_open == elig_open_closed
        J = math.ceil(math.log2(N) / 6.0)
        covered: list[int] = []
        p_left = lo_r
        for _ in range(J):
            p_right = min(2.0 * p_left, hi_r)
            assert p_right <= 2.0 * p_left + 1e-12
            covered.extend(p for p in primes_300 if p_left < p <= p_right)
            p_left = p_right
        assert abs(p_left - hi_r) < 1e-12 and covered == elig_half_open
    print("  [1F] Half-integer Perron cutoffs (N in {108,124,116}) & M5 eligible-prime dyadic strip partition verified.", flush=True)
    print("[Suite 1 PASS]\n", flush=True)


# ---------------------------------------------------------------------------
# SUITE 2: M1/B3-1 N=2^k Moving-Theta Counterexample (unconditional X=1
#          principal witness), B5-3 Floor Witness at N=2^68, Standard RI p^3
#          Regression, Sparse Crossover (M5), and Finite (Z/NZ)* Transform
#          Check (M3/M5/M6)
# ---------------------------------------------------------------------------

def suite2_ri_and_finite_transform_check() -> None:
    print("=== SUITE 2: M1/B3-1 Moving-Theta Principal Witness, B5-3 Floor, RI p^3, Sparse Ratio & Finite Transform ===", flush=True)

    # 2A. M1/B3-1 sharp boundary counterexample: N = 2^k, A0 = 2, D = N-1, z = floor(N/log^2 N)
    # Note: This routine computes the unconditional X=1 principal-term obstruction only.
    max_ce_N = 262144
    primes_ce = sieve_primes(max_ce_N)
    pi_ce = [0] * (max_ce_N + 1)
    for p in primes_ce:
        pi_ce[p] = 1
    for i in range(1, max_ce_N + 1):
        pi_ce[i] += pi_ce[i - 1]
    mu_ce = [1] * (max_ce_N + 1)
    lam_ce = [1] * (max_ce_N + 1)
    lpf_ce = [1] * (max_ce_N + 1)
    for p in primes_ce:
        if p == 2:
            continue
        for m in range(p, max_ce_N + 1, 2 * p):
            lpf_ce[m] = p
            lam_ce[m] = -lam_ce[m]
            mu_ce[m] = -mu_ce[m]
        p2 = p * p
        if p2 <= max_ce_N:
            for m in range(p2, max_ce_N + 1, 2 * p2):
                mu_ce[m] = 0
            pk = p2
            while pk <= max_ce_N:
                for m in range(pk, max_ce_N + 1, 2 * pk):
                    lam_ce[m] = -lam_ce[m]
                pk *= p

    print("  [2A] M1/B3-1 counterexample (unconditional X=1 principal witness; N=2^k, A0=2, D=N-1, z=floor(N/log^2 N)):", flush=True)
    ce_expected = {
        4096: (59, 15, -65, 224),
        65536: (532, 1611, 1371, 3201),
        262144: (1684, 8428, 7944, 11509),
    }
    prev_ratio = -1e9
    for N_ce in (4096, 65536, 262144):
        D_ce = N_ce - 1
        L_ce = math.log(N_ce)
        N_lo_ce = N_ce / (L_ce * L_ce)
        N_hi_ce = N_ce * (1.0 - 1.0 / (L_ce * L_ce))
        z_ce = int(N_lo_ce)
        half_N = N_ce // 2
        start_odd = z_ce + 1 if (z_ce % 2 == 0) else z_ce + 2
        f_base = sum(lam_ce[n] for n in range(start_odd, N_ce, 2))
        lifts = sum(1 for d in range(half_N + 1, N_ce, 2) if mu_ce[d] == 1 and lpf_ce[d] < z_ce)
        f_prin = f_base + lifts
        lo_p1 = N_ce ** (1.0 / 3.0)
        hi_p1 = math.sqrt(N_ce)
        g_prin = 0
        for p1 in primes_ce:
            if p1 <= 2 or p1 <= lo_p1:
                continue
            if p1 > hi_p1:
                break
            p2_min = max(p1, math.ceil(N_lo_ce / p1))
            p2_max = int(N_hi_ce // p1)
            if p2_max >= p2_min:
                g_prin += pi_ce[p2_max] - pi_ce[p2_min - 1]
        assert (z_ce, lifts, f_prin, g_prin) == ce_expected[N_ce], (
            f"M1 witness mismatch at N={N_ce}: {(z_ce, lifts, f_prin, g_prin)} vs {ce_expected[N_ce]}"
        )
        if N_ce == 4096:
            lifts_set = {d for d in range(half_N + 1, N_ce, 2) if mu_ce[d] == 1 and lpf_ce[d] < z_ce}
            assert len(lifts_set) == lifts and all(2 * d > N_ce for d in lifts_set)
            for n in range(1, N_ce, 2):
                beta_val = 1 + (1 if n in lifts_set else 0)
                is_rough = 1 if (n == 1 or all(n % p != 0 for p in primes_ce if 2 < p < z_ce)) else 0
                assert beta_val >= is_rough
                if is_rough:
                    assert beta_val == 1
        u_prin_ce = (f_prin * g_prin) / half_N
        norm_ratio = u_prin_ce / (N_ce / (L_ce * L_ce))
        assert norm_ratio > prev_ratio
        prev_ratio = norm_ratio
        gap_theta = 1.0 - math.log(D_ce) / L_ce
        assert gap_theta > 0.0
        print(f"    N={N_ce:6d} (D={D_ce:6d}, z={z_ce:4d}, 1-theta={gap_theta:.2e}): "
              f"lifts={lifts:4d}, F0={f_prin:+5d}, G0={g_prin:5d}, U_prin/(N/log^2 N)={norm_ratio:+.4f}", flush=True)
    assert prev_ratio > 0.41

    # B5-3: Floor rounding in exact level exponent at N = 2^68
    N_fl = 1 << 68
    L_fl = 68.0 * math.log(2.0)
    y_fl = N_fl / (L_fl ** 12)
    D_fl = int(y_fl)
    assert D_fl == 2 and abs(y_fl - 2.4548627735) < 1e-8
    theta_fl_exact = math.log(D_fl) / L_fl
    theta_fl_asymp = 1.0 - 12.0 * math.log(L_fl) / L_fl
    assert abs(theta_fl_exact - (1.0 / 68.0)) < 1e-15
    assert abs(theta_fl_asymp - 0.0190535644) < 1e-8
    assert abs((theta_fl_asymp - theta_fl_exact) - math.log(y_fl / D_fl) / L_fl) < 1e-15
    assert (theta_fl_asymp - theta_fl_exact) > 0.004
    print(f"    B5-3 floor (N=2^68): N/log^12N={y_fl:.10f}, D={D_fl}, "
          f"theta=1/68={theta_fl_exact:.10f} vs 1-12llN/lN={theta_fl_asymp:.10f}.", flush=True)

    # 2B. Standard RI p^3 vs legacy SV-91 p^2 witness (CATCH-W10-2-11)
    N_w, D_w, z_w, n_w = 75052, 537, 8, 105
    assert N_w - 149 * 503 == n_w and math.gcd(n_w, N_w) == 1
    ps_w = sieve_primes(z_w)
    b_std = ri_upper_beta_standard(n_w, z_w, D_w, ps_w, N_w, strict_lt_z=True)
    b_leg = ri_upper_beta_legacy_p2(n_w, z_w, D_w, ps_w, N_w)
    assert b_std == 1 and b_leg == 0
    for n in range(1, 1001):
        b = ri_upper_beta_standard(n, z_w, D_w, ps_w, N_w, strict_lt_z=True)
        rough = 1 if all((n % p != 0 or N_w % p == 0) for p in ps_w if p < z_w) else 0
        assert b >= rough
    print(f"  [2B] RI witness (N={N_w}, D={D_w}, z={z_w}, n={n_w}): std p^3 beta^+={b_std} vs legacy p^2={b_leg}; "
          f"beta^+>=1_rough verified on 1..1000.", flush=True)

    # 2C. Sparse-divisor crossover, empty-shell guard & continuous-curve calibration (CATCH-W10-2-10, M5, B8-2, B10-1)
    # B10-1: Pure-Fraction verification separating SV-91 README sampled benchmarks (477/800, 213/352)
    # from true continuous SV-91 curve maxima (153/256 at u=103/256; 313/512 at u=199/512).
    u_t1_peak = Fraction(103, 256)
    th_t1_cont = min(1 - u_t1_peak, Fraction(2, 3), Fraction(57, 160) + Fraction(3, 5) * u_t1_peak)
    assert th_t1_cont == Fraction(153, 256)
    assert th_t1_cont - Fraction(477, 800) == Fraction(9, 6400) > 0
    assert 1 - th_t1_cont == Fraction(103, 256) and 1 - th_t1_cont / 2 == Fraction(359, 512)
    u_m6_peak = Fraction(199, 512)
    th_m6_cont = Fraction(153, 352) + Fraction(5, 11) * u_m6_peak
    assert th_m6_cont == 1 - u_m6_peak == Fraction(313, 512)
    assert th_m6_cont - Fraction(213, 352) == Fraction(35, 5632) > 0
    assert 1 - th_m6_cont == Fraction(199, 512) and 1 - th_m6_cont / 2 == Fraction(711, 1024)

    p_big = 10007
    N_8p, N_2p = 8 * p_big, 2 * p_big
    X_8p, X_2p = N_8p ** 0.8, N_2p ** 0.8
    assert X_8p < p_big and X_2p < p_big
    divs_2p_below = [d for d in all_divisors(N_2p) if 1 < d <= X_2p]
    assert divs_2p_below == [2] and phi_star(2) == 0
    M_8p = sum(phi_star(d) for d in all_divisors(N_8p) if 1 < d <= X_8p)
    M_2p = sum(phi_star(d) for d in divs_2p_below)
    assert M_8p == 3 > 0 and M_2p == 0
    # X = 1 also has empty nonprincipal shell M_N(1) == 0
    assert sum(phi_star(d) for d in all_divisors(N_8p) if 1 < d <= 1) == 0
    assert sum(phi_star(d) for d in all_divisors(N_2p) if 1 < d <= 1) == 0
    # Crossover quotient is defined strictly when M_N(X) > 0 (both bounds vanish when M_N(X) == 0).
    # Inherited SV-91 README u=2/5 sampled benchmark uses 477/1600; continuous Tier I peak uses 153/512.
    full_8p_ratio_eps0 = math.sqrt(M_8p / euler_phi(N_8p)) * (N_8p ** (477.0 / 1600.0)) / (math.log(N_8p) ** 5.5)
    full_8p_ratio_cont = math.sqrt(M_8p / euler_phi(N_8p)) * (N_8p ** (153.0 / 512.0)) / (math.log(N_8p) ** 5.5)
    assert full_8p_ratio_eps0 < 1e-6 and full_8p_ratio_cont < 1e-6
    print(f"  [2C] Sparse/empty shells X=N^0.8<p={p_big} (B8-2/B10-1): M_{{8p}}=3>0 (eps=0 ratio: {full_8p_ratio_eps0:.2e} sample, {full_8p_ratio_cont:.2e} cont); M_{{2p}}=0 (undef), M(1)=0; peaks 153/256 (+9/6400), 313/512 (+35/5632).", flush=True)

    # 2D. Finite-scale exact (Z/NZ)* transform & Plancherel/CS check (M3 U_0 split, M5/B10-1 label, M6 all 3 residuals, B8-2/B10-2 reachable undef)
    maxN = 30030
    primes = sieve_primes(maxN)
    _, lam_liouv, _ = mobius_liouville_omega(maxN)
    vlam = von_mangoldt(maxN)

    def format_power_only_ratio(n_vis: int, phi_val: int, n_val: int) -> str:
        """Power-only ratio under SV-91 README u=2/5 sample 477/800; returns 'undef' when n_vis == 0."""
        if n_vis <= 0:
            return "undef"
        return f"{math.sqrt(n_vis / phi_val) * (n_val ** (477.0 / 1600.0)):5.2f}x"

    # Direct formatter unit check for empty shell (B10-2)
    assert format_power_only_ratio(0, 10006, 20014) == "undef"

    def run_suite2d_row(N: int) -> tuple[int, list[int], str, str, str]:
        phi_N = euler_phi(N)
        p1_lo = math.ceil(N ** (1.0 / 3.0))
        p1_hi = math.isqrt(N - 1)
        D1 = max(4, int(N ** 0.56))
        z1 = max(3, int(D1 ** (1.0 / 3.0)))
        primes_le_z1 = [p for p in primes if p <= z1]

        f1 = [0.0] * N
        f1_wm = [0.0] * N
        gsemi = [0.0] * N
        lam_cop = [0.0] * N

        for n in range(1, N):
            if math.gcd(n, N) != 1:
                continue
            lam_cop[n] = vlam[n]
            if n > z1:
                b = float(ri_upper_beta_standard(n, z1, D1, primes_le_z1, N, strict_lt_z=False))
                f1[n] = lam_liouv[n] * b
                f1_wm[n] = (lam_liouv[n] - 1.0) * b

        for p1 in primes:
            if p1 < p1_lo:
                continue
            if p1 > p1_hi:
                break
            if N % p1 == 0:
                continue
            for p2 in primes:
                if p2 < p1:
                    continue
                prod = p1 * p2
                if prod >= N:
                    break
                if N % p2 == 0:
                    continue
                gsemi[prod] = 1.0

        dir_u1 = sum(f1[N - b] * gsemi[b] for b in range(1, N) if gsemi[b] != 0.0)
        dir_u1_wm = sum(f1_wm[N - b] * gsemi[b] for b in range(1, N) if gsemi[b] != 0.0)
        dir_u0 = dir_u1 - dir_u1_wm
        dir_rlam = sum(lam_cop[m] * lam_cop[N - m] for m in range(1, N) if lam_cop[m] != 0.0)
        dir_f1_l2 = sum(f1[n] * f1[n] for n in range(1, N))
        assert dir_f1_l2 <= N * ((1.0 + math.log(N)) ** 3)

        conds, pars, [F1, F1WM, G, L] = char_transform_general(N, [f1, f1_wm, gsemi, lam_cop])
        spec_f1_l2 = sum(abs(x) ** 2 for x in F1) / phi_N
        rel_parseval_err = abs(spec_f1_l2 - dir_f1_l2) / max(1.0, dir_f1_l2)
        assert rel_parseval_err < 1e-8

        sqN = math.sqrt(N)
        # Inherited SV-91 README u=2/5 sampled Tier I shell cutoff (continuous peak gives 359/512)
        sv91_cut = N ** (1123.0 / 1600.0)
        top_cut = N / 4.0

        shell_cnt = [0] * 5
        u1_sh = [0.0] * 5
        u1wm_sh = [0.0] * 5
        rlam_sh = [0.0] * 5
        f1_l2_vis = g_l2_vis = max_f1_vis = max_g_vis = 0.0
        n_vis = 0

        for i in range(phi_N):
            q_c = conds[i]
            sgn = pars[i]
            if q_c == 1:
                sh = 0
            elif q_c <= sqN:
                sh = 1
            elif q_c <= sv91_cut:
                sh = 2
            elif q_c <= top_cut:
                sh = 3
            else:
                sh = 4
            shell_cnt[sh] += 1
            u1_sh[sh] += sgn * (F1[i] * G[i].conjugate()).real / phi_N
            u1wm_sh[sh] += sgn * (F1WM[i] * G[i].conjugate()).real / phi_N
            rlam_sh[sh] += sgn * (L[i].real * L[i].real + L[i].imag * L[i].imag) / phi_N
            if 1 < q_c <= top_cut:
                n_vis += 1
                af = abs(F1[i])
                ag = abs(G[i])
                f1_l2_vis += af * af
                g_l2_vis += ag * ag
                if af > max_f1_vis:
                    max_f1_vis = af
                if ag > max_g_vis:
                    max_g_vis = ag

        err_u1 = abs(sum(u1_sh) - dir_u1)
        err_u1wm = abs(sum(u1wm_sh) - dir_u1_wm)
        err_rlam = abs(sum(rlam_sh) - dir_rlam)
        max_err3 = max(err_u1, err_u1wm, err_rlam)
        assert err_u1 < 1e-7 and err_u1wm < 1e-7 and err_rlam < 1e-6

        u0_prin = u1_sh[0] - u1wm_sh[0]
        u0_nonprin = sum(u1_sh[1:]) - sum(u1wm_sh[1:])
        assert abs((u0_prin + u0_nonprin) - dir_u0) < 1e-7
        if N == 4096:
            assert abs(dir_u0 - 110.0) < 1e-12
            assert abs(u0_prin - (1364.0 * 227.0 / 2048.0)) < 1e-9
            assert abs(u0_nonprin - (110.0 - 1364.0 * 227.0 / 2048.0)) < 1e-9

        vis_sum = sum(u1_sh[1:4])
        cs_vis_exact = math.sqrt(f1_l2_vis * g_l2_vis) / phi_N
        cs_parseval_ptg = math.sqrt(spec_f1_l2 * phi_N) * (math.sqrt(n_vis) * max_g_vis) / phi_N
        sv91_emp = (n_vis * max_f1_vis * max_g_vis) / phi_N
        assert abs(vis_sum) <= cs_vis_exact + 1e-8
        assert cs_vis_exact <= cs_parseval_ptg + 1e-8
        assert cs_vis_exact <= sv91_emp + 1e-8
        # B10-2: Format power-only ratio with NO unconditional blocking assert n_vis > 0 before it
        pow_str = format_power_only_ratio(n_vis, phi_N, N)
        rlam_defect = dir_rlam - rlam_sh[0]
        top_def_pct = 100.0 * rlam_sh[4] / rlam_defect if rlam_defect != 0 else 0.0
        row_str = (
            f"    N={N:5d} (phi={phi_N:4d}): shells={shell_cnt} | U1={dir_u1:6.1f} "
            f"(q=1:{u1_sh[0]:+6.1f}, |vis|={abs(vis_sum):5.2f}<=CS={cs_vis_exact:7.2f}<={cs_parseval_ptg:7.2f}, "
            f"pwr={pow_str}) | R_def={rlam_defect:+7.1f} (q>N/4:{top_def_pct:5.1f}%) | err3={max_err3:.1e}"
        )
        u0_str = f"N={N}:{dir_u0:.0f}(p={u0_prin:.4f},np={u0_nonprin:+.4f})"
        return n_vis, shell_cnt, pow_str, row_str, u0_str

    nonempty_fixtures = [(210, 32), (1000, 159), (2310, 344), (4096, 511), (30030, 4274)]
    print("  [2D] Finite transform (single D1=floor(N^0.56), RI p^3, no R2; pwr=sqrt(M/phi)*N^(477/1600) SV-91 README sample; err3=max(u1,u1wm,rlam)):", flush=True)
    u0_summary: list[str] = []
    for N, exp_nvis in nonempty_fixtures:
        n_vis, _, pow_str, row_str, u0_str = run_suite2d_row(N)
        assert n_vis == exp_nvis and n_vis > 0 and pow_str != "undef"  # named nonempty fixtures only
        u0_summary.append(u0_str)
        print(row_str, flush=True)

    # B10-2 (closes B8-2 100%): Execute the SAME Suite 2D row path on empty-shell N=214=2*107 (X=53.5<107)
    n_vis_empty, shells_empty, pow_empty, row_empty, _ = run_suite2d_row(214)
    assert n_vis_empty == 0 and shells_empty == [1, 0, 0, 0, 105] and pow_empty == "undef"
    print(f"  [2D-empty B10-2] {row_empty.strip()}", flush=True)

    print("  [2E] M3 U_0=U_1-U_1^(w-) exact principal/nonprincipal split: " + "; ".join(u0_summary), flush=True)
    print("[Suite 2 PASS]\n", flush=True)


# ---------------------------------------------------------------------------
# SUITE 3: Exact (q, 2q) Twin Decomposition, Rank-1 C_odd(chi) Projection,
#          Full-q E_2 Correction & q=11 k=1 Prime-Power Check
# ---------------------------------------------------------------------------

def suite3_q2q_twin_and_codd_projection() -> None:
    print("=== SUITE 3: Exact (q, 2q) Twin Phase-Decoherence, Rank-1 C_odd Projection & E_2 Check ===", flush=True)
    qs_main = [101, 251, 509, 1019, 2333, 4001]
    qs_all = [11] + qs_main
    max2q = 2 * max(qs_all)
    primes = set(sieve_primes(max2q))
    vlam = von_mangoldt(max2q)

    k1_q11 = 2.0 * math.log(2.0) * vlam[9]
    assert (11 - 2) not in primes and abs(k1_q11 - 2.0 * math.log(2.0) * math.log(3.0)) < 1e-15

    for q in qs_all:
        assert q in primes and (q - 2) not in primes
        rp_q = sum(1 for p in range(2, q) if p in primes and (q - p) in primes)
        rp_2q = sum(1 for p in range(2, 2 * q) if p in primes and (2 * q - p) in primes)
        assert rp_q == 0 and rp_2q > 0

        M = q - 1
        g = primitive_root_prime_power(q, 1)
        dlog = [0] * q
        cur = 1
        for j in range(M):
            dlog[cur] = j
            cur = (cur * g) % q

        a_sodd = [0.0j] * M
        a_dodd = [0.0j] * M
        a_e2lo = [0.0j] * M
        a_codd = [0.0j] * M
        for n in range(1, q):
            j = dlog[n]
            if n & 1:
                a_sodd[j] += vlam[n]
                a_codd[j] += 1.0
            else:
                a_e2lo[j] += vlam[n]
        for n in range(q + 1, 2 * q):
            if n & 1:
                a_dodd[dlog[n - q]] += vlam[n]

        plan = BluesteinPlan(M)
        S_odd = plan.dft(a_sodd)
        D_odd = plan.dft(a_dodd)
        E2_lo = plan.dft(a_e2lo)
        C_odd = plan.dft(a_codd)

        if q == 101:
            max_bf_err = 0.0
            for k in range(M):
                acc = 0.0j
                for j in range(M):
                    if a_sodd[j] != 0.0j:
                        ang = 2.0 * math.pi * ((j * k) % M) / M
                        acc += a_sodd[j] * complex(math.cos(ang), math.sin(ang))
                max_bf_err = max(max_bf_err, abs(acc - S_odd[k]))
            assert max_bf_err < 1e-10

        S_q = [S_odd[k] + E2_lo[k] for k in range(M)]
        S_2q = [S_odd[k] + D_odd[k] for k in range(M)]

        R_q_dir = sum(vlam[m] * vlam[q - m] for m in range(1, q))
        Kq = (q - 1).bit_length() - 1
        R_q_pow2 = 2.0 * math.log(2.0) * sum(vlam[q - (1 << k)] for k in range(1, Kq + 1))
        assert abs(R_q_dir - R_q_pow2) < 1e-11
        R_2q_dir = sum(vlam[m] * vlam[2 * q - m] for m in range(1, 2 * q) if math.gcd(m, 2 * q) == 1)

        diag_sodd = sum((1.0 if k % 2 == 0 else -1.0) * (abs(S_odd[k]) ** 2) for k in range(M)) / M
        diag_dodd = sum((1.0 if k % 2 == 0 else -1.0) * (abs(D_odd[k]) ** 2) for k in range(M)) / M
        diag_e2 = sum((1.0 if k % 2 == 0 else -1.0) * (abs(E2_lo[k]) ** 2) for k in range(M)) / M
        cross_e2_d = 2.0 * sum((1.0 if k % 2 == 0 else -1.0) * (E2_lo[k] * D_odd[k].conjugate()).real for k in range(M)) / M
        cross_sd = 2.0 * sum((1.0 if k % 2 == 0 else -1.0) * (S_odd[k] * D_odd[k].conjugate()).real for k in range(M)) / M
        cross_sq_d = 2.0 * sum((1.0 if k % 2 == 0 else -1.0) * (S_q[k] * D_odd[k].conjugate()).real for k in range(M)) / M
        R_q_spec = sum((1.0 if k % 2 == 0 else -1.0) * (abs(S_q[k]) ** 2) for k in range(M)) / M
        R_2q_spec = sum((1.0 if k % 2 == 0 else -1.0) * (abs(S_2q[k]) ** 2) for k in range(M)) / M

        max_diag_err = max(abs(diag_sodd), abs(diag_dodd), abs(diag_e2), abs(cross_e2_d))
        assert max_diag_err < 1e-9
        assert abs(R_q_spec - R_q_dir) < 1e-8
        assert abs(R_2q_spec - R_2q_dir) < 1e-8
        assert abs(cross_sd - R_2q_dir) < 1e-8
        assert abs(cross_sq_d - R_2q_dir) < 1e-8

        S0 = S_odd[0].real
        D0 = D_odd[0].real
        E0 = E2_lo[0].real
        assert abs(E0 - Kq * math.log(2.0)) < 1e-12
        max_codd_even = max(abs(C_odd[k]) for k in range(2, M, 2))
        assert max_codd_even < 1e-9
        norm2_codd = sum(abs(C_odd[k]) ** 2 for k in range(1, M, 2)) / M
        assert abs(norm2_codd - M / 4.0) < 1e-9

        ip_s_c = sum((S_odd[k] * C_odd[k].conjugate()).real for k in range(1, M, 2)) / M
        ip_d_c = sum((D_odd[k] * C_odd[k].conjugate()).real for k in range(1, M, 2)) / M
        ip_e2_c = sum((E2_lo[k] * C_odd[k].conjugate()).real for k in range(1, M, 2)) / M
        ip_sq_c = sum((S_q[k] * C_odd[k].conjugate()).real for k in range(1, M, 2)) / M
        assert abs(ip_s_c - 0.5 * S0) < 1e-8
        assert abs(ip_d_c - (-0.5 * D0)) < 1e-8
        assert abs(ip_e2_c - (-0.5 * E0)) < 1e-9
        assert abs(ip_sq_c - 0.5 * (S0 - E0)) < 1e-8

        rank1_full_q = (ip_sq_c ** 2) / norm2_codd
        prin_full_q = (abs(S_q[0]) ** 2) / M
        assert abs(rank1_full_q - ((S0 - E0) ** 2) / M) < 1e-8
        assert abs(prin_full_q - ((S0 + E0) ** 2) / M) < 1e-8

        ip_sd_odd = sum((S_odd[k] * D_odd[k].conjugate()).real for k in range(1, M, 2)) / M
        ip_sd_even_np = sum((S_odd[k] * D_odd[k].conjugate()).real for k in range(2, M, 2)) / M
        assert abs((-4.0 * ip_sd_odd) - R_2q_dir) < 1e-8
        assert abs(2.0 * ip_sd_even_np + 2.0 * ip_sd_odd + 2.0 * S0 * D0 / M) < 1e-8

        c_lo = 2.0 * S0 / M
        c_hi = -2.0 * D0 / M
        S_perp = [S_odd[k] - c_lo * C_odd[k] for k in range(1, M, 2)]
        D_perp = [D_odd[k] - c_hi * C_odd[k] for k in range(1, M, 2)]

        e_even_lo = sum(abs(S_odd[k]) ** 2 for k in range(2, M, 2)) / M
        e_odd_perp_lo = sum(abs(x) ** 2 for x in S_perp) / M
        e_even_hi = sum(abs(D_odd[k]) ** 2 for k in range(2, M, 2)) / M
        e_odd_perp_hi = sum(abs(x) ** 2 for x in D_perp) / M
        assert abs(e_odd_perp_lo - e_even_lo) < 1e-8
        assert abs(e_odd_perp_hi - e_even_hi) < 1e-8

        ip_perp = sum((S_perp[i] * D_perp[i].conjugate()).real for i in range(len(S_perp))) / M
        assert abs(ip_perp - (-ip_sd_even_np)) < 1e-8
        assert abs((4.0 * S0 * D0 / M - 4.0 * ip_perp) - R_2q_dir) < 1e-8

        rank1_q_en = (S0 * S0) / M
        rank1_2q_en = ((S0 - D0) ** 2) / M
        rho_perp = ip_perp / math.sqrt(e_odd_perp_lo * e_odd_perp_hi)
        thresh_cop = (S0 * D0 / M) / math.sqrt(e_odd_perp_lo * e_odd_perp_hi)

        if q == 101:
            max_l0_err = 0.0
            for k in range(1, M, 2):
                b1 = 0.0j
                for a in range(1, q):
                    ang = 2.0 * math.pi * ((k * dlog[a]) % M) / M
                    b1 += a * complex(math.cos(ang), math.sin(ang))
                l0 = -b1 / q
                ang2 = 2.0 * math.pi * ((k * dlog[2]) % M) / M
                chi2 = complex(math.cos(ang2), math.sin(ang2))
                max_l0_err = max(max_l0_err, abs(C_odd[k] - (1.0 - 2.0 * chi2) * l0))
            assert max_l0_err < 1e-10

        if q == 11:
            print(f"  [3A] q=11 check (r_P=0, q-2=9=3^2): k=1 term={k1_q11:.6f}, R(11)={R_q_dir:.4f} | "
                  f"full-q rank1=(S0-E0)^2/10={rank1_full_q:.4f} vs prin=(S0+E0)^2/10={prin_full_q:.4f} (S0^2/10={rank1_q_en:.4f})", flush=True)
            continue

        ev_sq = [abs(S_q[k]) ** 2 for k in range(2, M, 2)]
        od_sq = [abs(S_q[k]) ** 2 for k in range(1, M, 2)]
        ev_s2q = [abs(S_2q[k]) ** 2 for k in range(2, M, 2)]
        od_s2q = [abs(S_2q[k]) ** 2 for k in range(1, M, 2)]

        def mean_std(vals: list[float]) -> tuple[float, float]:
            mu_v = sum(vals) / len(vals)
            var_v = sum((x - mu_v) ** 2 for x in vals) / len(vals)
            return mu_v, math.sqrt(var_v)

        me_q, se_q = mean_std(ev_sq)
        mo_q, so_q = mean_std(od_sq)
        me_2q, se_2q = mean_std(ev_s2q)
        mo_2q, so_2q = mean_std(od_s2q)
        r_ev_q = se_q / (mo_q - me_q)
        r_od_q = so_q / (mo_q - me_q)
        r_ev_2q = se_2q / (mo_2q - me_2q)
        r_od_2q = so_2q / (mo_2q - me_2q)

        hl_pred = 4.0 * C2_TWIN * q * ((q - 1.0) / (q - 2.0))
        print(f"  q={q:4d}: R(q)={R_q_dir:5.2f}, R(2q)={R_2q_dir:7.1f} (HL={hl_pred:7.1f}, r_P={rp_2q:3d}) | max_diag={max_diag_err:.1e}", flush=True)
        print(f"         C_odd odd-en: {rank1_q_en:6.1f}->{rank1_2q_en:5.2f} ({rank1_q_en/max(rank1_2q_en,1e-9):7.1f}x) | "
              f"full-q rank1/prin={rank1_full_q:6.1f}/{prin_full_q:6.1f} | rho={rho_perp:+.4f}<{thresh_cop:.4f}", flush=True)
        print(f"         std/gap: [q] ev={r_ev_q:.2f}, od={r_od_q:.2f} | [2q] ev={r_ev_2q:.2f}, od={r_od_2q:.2f}", flush=True)

    print("[Suite 3 PASS]\n", flush=True)


# ---------------------------------------------------------------------------
# SUITE 4: Hadamard Parity Recovery, Unconditional Equal-Parity-Mean Identity
#          & Nonzero-Mean Quotient Guard (M2/B3-3/B5-1), GRH Ordinate-Kernel
#          2Re(L'/L) & Unsigned Mean (B5-2), Exact 1-Point Sum, & Shuffle
# ---------------------------------------------------------------------------

def digamma_half_int(m: int) -> float:
    """Exact psi(m/2) for positive integer m using psi(1) = -gamma, psi(1/2) = -gamma - 2*log(2)."""
    if m % 2 == 0:
        n = m // 2
        return -EULER_GAMMA + sum(1.0 / k for k in range(1, n))
    n = (m - 1) // 2
    return -EULER_GAMMA - 2.0 * math.log(2.0) + sum(2.0 / (2 * k - 1) for k in range(1, n + 1))


def suite4_hadamard_and_parity_blind_shuffle() -> None:
    print("=== SUITE 4: Hadamard Recovery, B5-1/B5-2 Equal-Mean Guard & 2Re(L'/L) GRH Kernel, 1-Point Sum & Shuffle ===", flush=True)

    # 4A. Hadamard parity recovery asymptotics (CATCH-W10-2-1)
    vlam_64 = von_mangoldt(64)
    for x in (100, 1000, 10000):
        diff_a1 = x * (digamma_half_int(x + 1) - digamma_half_int(x))
        assert abs(diff_a1 - 1.0) < 1.0 / x
    tail_20 = sum(vlam_64[n] * (n ** (-20)) for n in range(2, 65))
    tail_40 = sum(vlam_64[n] * (n ** (-40)) for n in range(2, 65))
    r20 = tail_20 / (math.log(2.0) * (2.0 ** (-20)))
    r40 = tail_40 / (math.log(2.0) * (2.0 ** (-40)))
    assert abs(r20 - 1.0) < 1e-3 and abs(r40 - 1.0) < 1e-6
    print(f"  [4A] Hadamard parity recovery: x*[psi((x+1)/2)-psi(x/2)] at x=10^4 is "
          f"{10000*(digamma_half_int(10001)-digamma_half_int(10000)):.7f} (->1); "
          f"|-zeta'/zeta(40)|/(log2*2^-40)={r40:.8f} (->1).", flush=True)

    # 4B. J_0 == log(2), unconditional equal-parity-conditional-means linear identity &
    #     nonzero-mean quotient guard (B5-1), and GRH ordinate-kernel 2Re(L'/L) & unsigned mean (B5-2)
    h = 0.01
    n_steps = 1500
    j0 = 0.0
    for k in range(-n_steps, n_steps + 1):
        g = k * h
        w = 0.5 if abs(k) == n_steps else 1.0
        j0 += w * h / ((0.25 + g * g) * math.cosh(math.pi * g))
    j0 *= 0.25
    err_j0 = abs(j0 - math.log(2.0))
    assert err_j0 < 1e-12
    print(f"  [4B] J_0 = {j0:.15f} vs log(2) = {math.log(2.0):.15f} (err={err_j0:.2e}).", flush=True)

    # B5-1: Unified guarded equal-parity-conditional-means verifier in exact Fraction
    # Linear identities s = -K/(q-1) and (q-2)*s = -u hold for every K; quotient s/u = -1/(q-2)
    # is computed strictly under the guard u != 0 (i.e., K != 0).
    def check_equal_means(
        q_val: int,
        ev_vals: list[Fraction],
        od_vals: list[Fraction],
        K_val: Fraction,
    ) -> tuple[Fraction, Fraction, Fraction | None]:
        assert len(ev_vals) == (q_val - 3) // 2 and len(od_vals) == (q_val - 1) // 2
        assert sum(ev_vals) / len(ev_vals) == K_val
        assert sum(od_vals) / len(od_vals) == K_val
        s_val = (sum(ev_vals) - sum(od_vals)) / (q_val - 1)
        u_val = (sum(ev_vals) + sum(od_vals)) / (q_val - 1)
        assert s_val == -K_val / (q_val - 1)
        assert (q_val - 2) * s_val == -u_val
        if u_val != 0:
            quot = s_val / u_val
            assert quot == Fraction(-1, q_val - 2)
            return s_val, u_val, quot
        return s_val, u_val, None

    # B5-1 (ii): q = 5, K = 0 witness with nonprincipal even=0 and odd=(1, -1) -> s = u = 0
    q_b5 = 5
    s_zero, u_zero, quot_zero = check_equal_means(
        q_b5, [Fraction(0)], [Fraction(1), Fraction(-1)], Fraction(0)
    )
    assert s_zero == 0 and u_zero == 0 and quot_zero is None

    # B5-1 (iii) & B8-3: Separate exact-Fraction test for q = 5 random witness
    # Draw (X, Y) uniformly from {1, 3}^2 and map to triple (X, Y, Y) on (even, odd, odd).
    # Per-outcome equal means fail when X != Y, so this uses its own exact-Fraction check
    # with explicit X + 2*Y >= 3 and E[u] != 0 guards rather than check_equal_means.
    outcomes = [(Fraction(x), Fraction(y)) for x in (1, 3) for y in (1, 3)]
    assert any(x != y for x, y in outcomes)
    assert all(x + 2 * y >= 3 for x, y in outcomes)
    es_rand = sum((x - 2 * y) / (q_b5 - 1) for x, y in outcomes) / len(outcomes)
    eu_rand = sum((x + 2 * y) / (q_b5 - 1) for x, y in outcomes) / len(outcomes)
    assert eu_rand != 0 and (q_b5 - 2) * es_rand == -eu_rand
    ratio_of_exp = es_rand / eu_rand
    exp_of_ratio = sum((x - 2 * y) / (x + 2 * y) for x, y in outcomes) / len(outcomes)
    assert ratio_of_exp == Fraction(-1, 3)
    assert exp_of_ratio == Fraction(-31, 105) and exp_of_ratio != ratio_of_exp
    print(f"       B5-1 q=5: K=0 (0,1,-1) => s={int(s_zero)}, u={int(u_zero)}, 3s=-u (0/0 guarded) | "
          f"(X,Y,Y) => E[s]/E[u]={ratio_of_exp} vs E[s/u]={exp_of_ratio}.", flush=True)

    vlam_big = von_mangoldt(200000)
    assert vlam_big[1] == 0.0  # n=1 vanishes in the unsigned progression sum (B3-3)
    psi_half = digamma_half_int(1)
    psi_one = digamma_half_int(2)
    half_psi_sum = 0.5 * (psi_half + psi_one)
    for q in (101, 251, 443):
        # B5-1 (i): Unconditional equal-parity-conditional-means check at K = 3.25 != 0
        # Exact Fraction check (non-constant values) + float guard u != 0.
        n_ev, n_od = (q - 3) // 2, (q - 1) // 2
        K_frac = Fraction(13, 4)
        vals_ev_f = [K_frac + Fraction(2 * j - (n_ev - 1), 2) for j in range(n_ev)]
        vals_od_f = [K_frac + Fraction(2 * j - (n_od - 1), 2) for j in range(n_od)]
        _, _, quot_nz = check_equal_means(q, vals_ev_f, vals_od_f, K_frac)
        assert quot_nz == Fraction(-1, q - 2)
        K_test = 3.25
        vals_ev = [K_test + (j - 0.5 * (n_ev - 1)) for j in range(n_ev)]
        vals_od = [K_test + (j - 0.5 * (n_od - 1)) for j in range(n_od)]
        s_eq = (sum(vals_ev) - sum(vals_od)) / (q - 1.0)
        u_eq = (sum(vals_ev) + sum(vals_od)) / (q - 1.0)
        assert abs(s_eq - (-K_test / (q - 1.0))) < 1e-12
        assert abs((q - 2.0) * s_eq - (-u_eq)) < 1e-12
        assert u_eq != 0.0
        if u_eq != 0.0:
            assert abs(s_eq / u_eq - (-1.0 / (q - 2.0))) < 1e-12

        # B5-2: GRH ordinate-kernel finite truncation at X = q^2 (2Re(L'/L) factor of 2 retained per R331)
        X = q * q
        s_cong = sum(vlam_big[n] / n for n in range(q - 1, X + 1, q))
        s_all = sum(vlam_big[n] / n for n in range(2, X + 1) if n % q != 0)
        re_lp_signed = -s_cong + s_all / (q - 1.0)
        two_re_lp_signed = 2.0 * re_lp_signed
        bound = (math.log(q) ** 2) / q
        assert abs(two_re_lp_signed) < 5.0 * bound
        if q == 101:
            assert abs(re_lp_signed - 0.062407582) < 1e-6
            assert abs(re_lp_signed / bound - 0.2959325) < 1e-6

        s_cong_plus1 = sum(vlam_big[n] / n for n in range(q + 1, X + 1, q))
        two_re_lp_unsig = 2.0 * (-s_cong_plus1 + s_all / (q - 1.0))
        assert abs(two_re_lp_unsig) < 5.0 * bound

        signed_1pt = (0.5 * (psi_half - psi_one) - (math.log(q / math.pi) + psi_half) / (q - 1.0)) + two_re_lp_signed
        unsigned_asymp = math.log(q / math.pi) + half_psi_sum
        unsigned_1pt = (math.log(q / math.pi) * (q - 2.0) / (q - 1.0)
                        + ((q - 3.0) / 2.0 * psi_half + (q - 1.0) / 2.0 * psi_one) / (q - 1.0) + two_re_lp_unsig)
        assert abs(unsigned_1pt - (unsigned_asymp - (math.log(q / math.pi) + psi_half) / (q - 1.0) + two_re_lp_unsig)) < 1e-13
        unsig_err = abs(unsigned_1pt - unsigned_asymp)
        assert unsig_err < 5.0 * bound
        assert unsigned_1pt > 0.4 * math.log(q)

        signed_ratio = signed_1pt / unsigned_1pt
        assert signed_ratio < 0.0  # signed ratio leading term is -(log 2)/log q (B5-2)
        ratio_formula = abs(signed_ratio)
        ratio_scalar = 1.0 / (q - 2.0)
        assert ratio_formula > 10.0 * ratio_scalar
        print(f"       q={q:3d}: 2Re(L'/L) s-avg={two_re_lp_signed:+.5f} ({abs(two_re_lp_signed)/bound:.2f}b; Re={re_lp_signed:+.5f}) | "
              f"GRH 1/(1/4+g^2): s={signed_1pt:+.4f}, u={unsigned_1pt:.4f} vs asymp={unsigned_asymp:.4f} (err={unsig_err/bound:.2f}b), "
              f"|s/u|={ratio_formula:.4f}>>1/(q-2)={ratio_scalar:.4f}", flush=True)

    # 4C. Exact Parity-Blind Shuffle (Actual vs Model Baselines) & Inferred 1-Point Proxy
    qs = [101, 251, 509, 1019, 2333, 4001]
    vlam_2q = von_mangoldt(2 * max(qs))
    ln2 = math.log(2.0)
    print("  [4C] Exact Parity-Blind Shuffle (Actual B=A0^2/(q-1) vs Model B=X_a^2/(q-1)) & Inferred 1-Point Proxy:", flush=True)
    for q in qs:
        M = q - 1
        X1 = q - 0.5
        X2 = 2.0 * q - 0.5

        A0_q = sum(vlam_2q[n] for n in range(1, q))
        V_q = sum(vlam_2q[n] ** 2 for n in range(1, q))
        B_act_q = (A0_q ** 2) / M
        B_mod_q = (X1 ** 2) / M
        nonprin_corr_q = (V_q - B_act_q) / (q - 2)
        shuf_act_q = B_act_q - nonprin_corr_q
        shuf_mod_q = B_mod_q - nonprin_corr_q

        A0_2q = sum(vlam_2q[n] for n in range(1, 2 * q) if math.gcd(n, 2 * q) == 1)
        V_2q = sum(vlam_2q[n] ** 2 for n in range(1, 2 * q) if math.gcd(n, 2 * q) == 1)
        B_act_2q = (A0_2q ** 2) / M
        B_mod_2q = (X2 ** 2) / M
        nonprin_corr_2q = (V_2q - B_act_2q) / (q - 2)
        shuf_act_2q = B_act_2q - nonprin_corr_2q
        shuf_mod_2q = B_mod_2q - nonprin_corr_2q

        R_q = sum(vlam_2q[m] * vlam_2q[q - m] for m in range(1, q))
        R_2q = sum(vlam_2q[m] * vlam_2q[2 * q - m] for m in range(1, 2 * q) if math.gcd(m, 2 * q) == 1)

        pred_act_q = B_act_q - ln2 * q
        pred_mod_q = B_mod_q - ln2 * q
        pred_act_2q = B_act_2q - 2.0 * ln2 * q
        pred_mod_2q = B_mod_2q - 2.0 * ln2 * q

        proxy_off_act_q = R_q - pred_act_q
        proxy_off_mod_q = R_q - pred_mod_q
        proxy_off_act_2q = R_2q - pred_act_2q
        proxy_off_mod_2q = R_2q - pred_mod_2q

        if q == 101:
            assert abs(shuf_act_q - 86.09119161740004) < 1e-8
            assert abs(shuf_mod_q - 98.64848597513308) < 1e-8
            assert abs(pred_act_q - 18.437340405712476) < 1e-8
            assert abs(pred_mod_q - 30.994634763445518) < 1e-8

        assert shuf_act_q > 0.7 * q and shuf_mod_q > 0.9 * q
        assert pred_act_q > 0.15 * q and pred_mod_q > 0.25 * q
        assert proxy_off_act_q < 0.0 and proxy_off_mod_q < 0.0

        print(f"    q={q:4d} [q] : true={R_q:5.1f} | shuf(act/mod)={shuf_act_q:6.1f}/{shuf_mod_q:6.1f} | "
              f"1pt(act/mod)={pred_act_q:6.1f}/{pred_mod_q:6.1f} | proxy_off/q(act/mod)={proxy_off_act_q/q:+.4f}/{proxy_off_mod_q/q:+.4f}", flush=True)
        print(f"           [2q]: true={R_2q:7.1f} | shuf(act/mod)={shuf_act_2q:7.1f}/{shuf_mod_2q:7.1f} | "
              f"1pt(act/mod)={pred_act_2q:7.1f}/{pred_mod_2q:7.1f} | proxy_off/q(act/mod)={proxy_off_act_2q/q:+.4f}/{proxy_off_mod_2q/q:+.4f}", flush=True)

    print(f"  Asymptotic constants: 1-log(2)={1-ln2:.6f}, 4*C2-(4-2*log(2))={4*C2_TWIN-(4-2*ln2):+.6f}.", flush=True)
    print("[Suite 4 PASS]\n", flush=True)


def main() -> None:
    t0 = time.perf_counter()
    suite1_coconductor_sharp_transition_and_tau4()
    suite2_ri_and_finite_transform_check()
    suite3_q2q_twin_and_codd_projection()
    suite4_hadamard_and_parity_blind_shuffle()
    dt = time.perf_counter() - t0
    print(f"ALL WAVE10-W2 V5 CANDIDATE VERIFICATION SUITES PASSED in {dt:.3f}s.", flush=True)


if __name__ == "__main__":
    main()
