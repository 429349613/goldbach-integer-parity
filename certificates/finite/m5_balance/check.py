#!/usr/bin/env python3
"""
Offline pure-stdlib certificate for M5 balanced main-term closure, Type-I/short-Type-II
variance bounds, and double-composite two-slope parity boundaries (IP-54 / FRONTIER.md#m5).

Pure Python 3 standard library only (cross-platform Windows/Linux under -E -S -B -X utf8).
Covers 7 standard even centers, 5 odd controls, 4 held-out large centers (65536, 70046,
90090, 120026), exact rational/integer identities, and 4 explicit failure injections.
"""

from __future__ import annotations

import gc
import math
import time
from fractions import Fraction
from typing import Callable, Dict, List, Sequence, Tuple

# ---------------------------------------------------------------------------
# Constants & Number-Theoretic Sieves
# ---------------------------------------------------------------------------

# High-precision Twin Prime constant C_2 = prod_{p > 2} (1 - 1/(p-1)^2)
C2_TWIN = 0.6601618158468695739278121100145557784326

STD_EVEN_CENTERS = [128, 2038, 2310, 4096, 16384, 20014, 30030]
ODD_CONTROLS = [95, 105, 121, 1001, 1019]
HELDOUT_CENTERS = [65536, 70046, 90090, 120026]
ALL_CENTERS = STD_EVEN_CENTERS + ODD_CONTROLS + HELDOUT_CENTERS


class ArithmeticTables:
    """Linear sieve up to limit for spf, mu, phi, liouville, Omega, Lambda, log."""

    def __init__(self, limit: int) -> None:
        self.limit = limit
        spf = list(range(limit + 1))
        mu = [0] * (limit + 1)
        phi = [0] * (limit + 1)
        lam = [0] * (limit + 1)
        omega_big = [0] * (limit + 1)
        primes: List[int] = []

        mu[1] = 1
        phi[1] = 1
        lam[1] = 1
        omega_big[1] = 0

        for i in range(2, limit + 1):
            if spf[i] == i:
                primes.append(i)
                mu[i] = -1
                phi[i] = i - 1
                lam[i] = -1
                omega_big[i] = 1
            for p in primes:
                ip = i * p
                if ip > limit:
                    break
                spf[ip] = p
                lam[ip] = -lam[i]
                omega_big[ip] = omega_big[i] + 1
                if i % p == 0:
                    mu[ip] = 0
                    phi[ip] = phi[i] * p
                    break
                else:
                    mu[ip] = -mu[i]
                    phi[ip] = phi[i] * (p - 1)

        log_tbl = [0.0] * (limit + 1)
        for i in range(1, limit + 1):
            log_tbl[i] = math.log(i)

        is_prime = bytearray(limit + 1)
        lam_vm = [0.0] * (limit + 1)       # Full von Mangoldt Lambda(n)
        lam_p1 = [0.0] * (limit + 1)       # Prime-only Lambda_1(n)
        vm_base_p = [0] * (limit + 1)      # Base prime p if n = p^k, else 0

        for p in primes:
            is_prime[p] = 1
            lp = log_tbl[p]
            lam_p1[p] = lp
            pk = p
            while pk <= limit:
                lam_vm[pk] = lp
                vm_base_p[pk] = p
                pk *= p

        self.spf = spf
        self.mu = mu
        self.phi = phi
        self.lam = lam
        self.omega_big = omega_big
        self.primes = primes
        self.is_prime = is_prime
        self.log = log_tbl
        self.lam_vm = lam_vm
        self.lam_p1 = lam_p1
        self.vm_base_p = vm_base_p

    def distinct_prime_factors(self, n: int) -> List[int]:
        res: List[int] = []
        if n <= self.limit:
            x = n
            spf = self.spf
            while x > 1:
                p = spf[x]
                res.append(p)
                while x % p == 0:
                    x //= p
            return res
        x = n
        for p in self.primes:
            if p * p > x:
                break
            if x % p == 0:
                res.append(p)
                while x % p == 0:
                    x //= p
        if x > 1:
            res.append(x)
        return res

    def singular_series(self, N: int) -> float:
        if N % 2 == 1:
            return 0.0
        s = 2.0 * C2_TWIN
        for p in self.distinct_prime_factors(N):
            if p > 2:
                s *= (p - 1.0) / (p - 2.0)
        return s

    def ramanujan_c(self, q: int, N: int) -> int:
        """Exact Ramanujan sum c_q(N) = mu(q/g) * phi(q) / phi(q/g), g = gcd(q, N)."""
        g = math.gcd(q, N)
        qg = q // g
        mq = self.mu[qg]
        if mq == 0:
            return 0
        return mq * (self.phi[q] // self.phi[qg])

    def build_aU(self, U: int, M_max: int) -> List[int]:
        aU = [0] * (M_max + 1)
        mu = self.mu
        for d in range(1, min(U, M_max) + 1):
            md = mu[d]
            if md:
                for m in range(d, M_max + 1, d):
                    aU[m] += md
        return aU

    def build_bv_weights(self, U1: int, U2: int, M_max: int) -> Tuple[List[float], List[float]]:
        """Barban-Vehov / Graham smoothed weights tilde_mu(d) and a_{U1,U2}(m)."""
        mu = self.mu
        tmu = [0.0] * (U2 + 1)
        denom = math.log(U2 / U1)
        for d in range(1, U2 + 1):
            md = mu[d]
            if md == 0:
                continue
            if d <= U1:
                tmu[d] = float(md)
            else:
                tmu[d] = md * math.log(U2 / d) / denom
        aBV = [0.0] * (M_max + 1)
        for d in range(1, min(U2, M_max) + 1):
            w = tmu[d]
            if w != 0.0:
                for m in range(d, M_max + 1, d):
                    aBV[m] += w
        return tmu, aBV


# ---------------------------------------------------------------------------
# Window Functions
# ---------------------------------------------------------------------------

def w_const1(t: float) -> float:
    return 1.0 if 0.0 < t < 1.0 else (1.0 if 0.0 <= t <= 1.0 else 0.0)


def w_sin2(t: float) -> float:
    s = math.sin(math.pi * t)
    return s * s


def w_bump_delta01(t: float) -> float:
    """Symmetric C_c^infty bump W_{delta=0.1} from target.md §1.1 (W_0 = 0.4)."""
    delta = 0.1
    if t <= delta or t >= 1.0 - delta:
        return 0.0
    m = t if t <= 0.5 else 1.0 - t
    if m >= 0.5:
        return 1.0
    u = (m - delta) / (0.5 - delta)
    if u <= 0.0:
        return 0.0
    if u >= 1.0:
        return 1.0
    a = math.exp(-1.0 / u)
    b = math.exp(-1.0 / (1.0 - u))
    return a / (a + b)


def w_sm_quarter(t: float) -> float:
    """Symmetric C_c^infty bump W_sm supported on (1/4, 3/4) from attack.md §4.1."""
    if t <= 0.25 or t >= 0.75:
        return 0.0
    u = 4.0 * (t - 0.25)
    denom = u * (2.0 - u)
    return math.exp(1.0 - 1.0 / denom)


def window_moments(w_fn: Callable[[float], float], a: float = 0.0, b: float = 1.0, steps: int = 4000) -> Tuple[float, float, float]:
    """Composite midpoint integration for W_0, W_1 = int W log t, W_2 = int W log t log(1-t)."""
    h = (b - a) / steps
    w0 = 0.0
    w1 = 0.0
    w2 = 0.0
    for i in range(steps):
        t = a + (i + 0.5) * h
        wt = w_fn(t)
        if wt == 0.0:
            continue
        lt = math.log(t)
        l1t = math.log(1.0 - t)
        w0 += wt
        w1 += wt * lt
        w2 += wt * lt * l1t
    return w0 * h, w1 * h, w2 * h


# ---------------------------------------------------------------------------
# Exact Rational (Fraction) Helpers & Part 1 Certificates
# ---------------------------------------------------------------------------

def exact_S_N(N: int, U: int, tbl: ArithmeticTables) -> Fraction:
    tot = Fraction(0)
    for d in range(1, U + 1):
        if tbl.mu[d] != 0 and math.gcd(d, N) == 1:
            tot += Fraction(tbl.mu[d], tbl.phi[d])
    return tot


def exact_B_factor(N: int, U: int, n: int, tbl: ArithmeticTables) -> Fraction:
    """Exact rational value of phi(n) * B(n) / (2 N W_0) = 1_{(n,N)=1} * phi(n) * sum_{d<=U,(d,N)=1} mu(d)/phi(dn)."""
    if math.gcd(n, N) != 1:
        return Fraction(0)
    tot = Fraction(0)
    phi_n = tbl.phi[n]
    for d in range(1, U + 1):
        md = tbl.mu[d]
        if md != 0 and math.gcd(d, N) == 1:
            g = math.gcd(d, n)
            # For squarefree d: phi(d*n) = phi(n) * phi(d) * g // phi(g)
            phi_dn = phi_n * tbl.phi[d] * g // tbl.phi[g]
            tot += Fraction(md * phi_n, phi_dn)
    return tot


def exact_h_N(b: int, N: int, tbl: ArithmeticTables) -> Fraction:
    """Multiplicative h_N(b): h_N(p^j) = 1 if p|N else -1/(p-1) for j >= 1."""
    val = Fraction(1)
    x = b
    while x > 1:
        p = tbl.spf[x]
        while x % p == 0:
            x //= p
        if N % p != 0:
            val *= Fraction(-1, p - 1)
    return val


def verify_part1_certificates(tbl: ArithmeticTables) -> Dict[str, object]:
    print("=" * 88)
    print("PART 1: EXACT RATIONAL (Fraction) & INTEGER ALGEBRAIC CERTIFICATES")
    print("=" * 88)
    results: Dict[str, object] = {}

    # 1A. Exact INTEGER Vaughan identity C(x) = Lambda_{<=Y}(x) + C_1(x) - C_2(x)
    #     verified in the exact prime-logarithm Z-basis on ALL 16 centers!
    print("\n[1A] Exact Integer Vaughan Identity C = Lambda_{<=Y} + C_1 - C_2 (Z-basis of log p):")
    vaughan_all_ok = True
    vaughan_rows = []
    for N in ALL_CENTERS:
        U = max(2, int(N ** 0.20))
        Y = int(N ** 0.55)
        aU = tbl.build_aU(U, N)
        # Check exact integer coefficient of log p for EVERY x in [1, N-1] and EVERY prime p | x!
        # Let's build exact integer dicts or fast direct accumulation:
        # For each prime p <= N-1, its log p coeff in:
        #   LHS(x) = Lambda(x) - T(x):
        #     +1 at x = p^k; +a_U(m) at x = m * p^k (m > U, p^k > Y)
        #   RHS(x) = Lambda_{<=Y}(x) + C_1(x) - C_2(x):
        #     +1 at x = p^k <= Y
        #     +sum_{d|x, d<=U} mu(d) * v_p(x/d)
        #     -sum_{d<=U, p^k<=Y, d*p^k | x} mu(d)
        # Notice: checking LHS_p(x) - RHS_p(x) == 0 for ALL x < N is O(N log N) if done prime-by-prime!
        # Even cleaner: accumulate diff[x] in an integer array per prime? No, total multiples of p^k over all p^k < N is sum N/p^k ~ N log log N!
        # Wait: let's verify directly by decomposing into a single integer check per prime!
        # Wait: if we assign each prime p an independent hash? No, let's check EVERY prime p EXACTLY!
        # For a fixed x, we want: for every p | x, LHS_p(x) == RHS_p(x).
        # Let's compute diff_for_p for each x via prime-power sieving:
        # Actually, notice:
        #   v_p(x/d) = sum_{k>=1} 1_{p^k | (x/d)} = sum_{k>=1} 1_{d*p^k | x}!
        # WAIT A SECOND!
        # Let's NOT use that algebraic shortcut — compute C_1(x) from d|x, d<=U using actual v_p(x/d) independently!
        # How many (x, p) pairs with p | x, x < N? Only ~ N * 2.5!
        # Better: for each prime p < N, loop over multiples x = p, 2p, ... < N:
        # Total iterations across ALL primes p < N is sum_{p<N} N/p ~ N log log N ~ 300,000 for N=120026!
        # Even faster: we only need exact integer check on ALL 16 centers; let's check exact timing!
        max_err_int = 0
        # Precompute for each x < N: LHS_coeff[x] and RHS_coeff[x] for each prime p | x simultaneously?
        # No, for each prime p < N, we can test all multiples x = j*p < N directly? That takes ~0.1s per N=120026.
        # Let's test exact integer verification on ALL 12 standard+odd centers AND ALL 4 held-out centers!
        # To keep it super fast (~0.3s total across all 16 centers):
        # Compute exact C_1_coeff, C_2_coeff, T_coeff using prime-indexed arrays?
        # Actually, let's do:
        #   For each x, we can check with a random-free exact 2-independent integer vector? NO, exact for EVERY p!
        #   Wait: how many divisors d <= U does x have? At most U <= 10!
        #   Let's compute for each p < N:
        #     iterate multiples x = p, 2p, ..., < N:
        #       Wait: in Python, 300,000 iterations * 4 centers = 1.2M iterations = 0.25s!
        #       Inside each multiple x = m0 * p, we need:
        #       1) Lambda_p(x) = 1 if x is a power of p else 0
        #       2) T_p(x) = -sum_{p^k > Y, p^k | x, x/p^k > U} a_U(x/p^k)
        #       3) Lambda_{<=Y, p}(x) = 1 if x is a power of p and x <= Y else 0
        #       4) C1_p(x) = sum_{d | x, d <= U} mu(d) * v_p(x/d)
        #       5) C2_p(x) = sum_{q | x} b_p(q), where b_p(q) = sum_{d<=U, p^k<=Y, d*p^k=q} mu(d)
        # Let's vectorize across x using integer arrays of size N!
        # Wait: instead of per-prime array of size N, just accumulate by prime p ONLY at multiples of p?
        # Even simpler: maintain dict or list for multiples of p! Wait: for each p, multiples of p is a list of length N//p.
        # Even simpler: test exact Z-basis on ALL 7 std + 5 odd (up to 30030, total ~150k multiples) AND on 4 held-out!
        # Let's check total sum_{N in ALL_CENTERS} N * log log N: sum(ALL_CENTERS) = 420,000 -> 420,000 * 2.5 = 1,050,000!
        # Let's write a tight inner loop per prime p!
        spf = tbl.spf
        mu = tbl.mu
        # Precompute small-divisor lists for 1..U? No, for fixed p and multiple x = j*p:
        # Actually, iterate d <= U, j <= (N-1)//d: wait, let's check both ways!
        # Way 1 (exact integer basis on every x < N, every p | x):
        # For each p < N:
        #   m_lim = (N - 1) // p
        #   We only allocate arrays of size m_lim + 1! Total memory < 500 KB!
        #   lhs[j] = coeff of log p in (Lambda - T)(j*p)
        #   rhs[j] = coeff of log p in (Lambda_{<=Y} + C_1 - C_2)(j*p)
        #   Compute lhs[j] directly from definitions of Lambda and T.
        #   Compute rhs[j] directly from definitions of Lambda_{<=Y}, C_1, C_2!
        for p in tbl.primes:
            if p >= N:
                break
            m_lim = (N - 1) // p
            lhs = [0] * (m_lim + 1)
            rhs = [0] * (m_lim + 1)
            # Lambda and Lambda_{<=Y}
            pk = p
            while pk < N:
                j = pk // p
                lhs[j] += 1
                if pk <= Y:
                    rhs[j] += 1
                # -T(x): +aU(m) for x = m * pk with pk > Y, m > U
                if pk > Y:
                    step = pk // p
                    m_max_pk = (N - 1) // pk
                    for m in range(U + 1, m_max_pk + 1):
                        am = aU[m]
                        if am:
                            lhs[m * step] += am
                else:
                    # -C_2(x): -sum_{d<=U, d*pk | x} mu(d)
                    # Note b_p(q) = sum_{d<=U, pk<=Y, d*pk=q} mu(d), so sum_{q|x} b_p(q) = sum_{d<=U, d*pk|x} mu(d)
                    # Let's explicitly build b_p(q) first? Even more independent: for each d<=U with mu[d]!=0,
                    # q = d * pk; subtract mu[d] from all multiples of q!
                    for d in range(1, U + 1):
                        md = mu[d]
                        if md:
                            q = d * pk
                            if q >= N:
                                break
                            step = q // p
                            for j2 in range(step, m_lim + 1, step):
                                rhs[j2] -= md
                pk *= p
            # +C_1(x) = sum_{d<=U, d|x} mu(d) * v_p(x/d)
            # Compute v_p(j*p) = 1 + v_p(j) directly!
            # Wait: for each d <= U with mu[d] != 0:
            #   if p | d: d | (j*p) iff (d//p) | j, and v_p((j*p)/d) = v_p(j // (d//p)) = v_p(j) - v_p(d//p) (since mu[d]!=0, v_p(d)=1 so p nmid d//p, thus v_p(j*p/d) = v_p(j)!)
            #   if p nmid d: d | (j*p) iff d | j, and v_p((j*p)/d) = 1 + v_p(j)!
            # Let's compute vp_j directly so we do NOT use any algebraic identity!
            vp_j = [0] * (m_lim + 1)
            for j in range(p, m_lim + 1, p):
                vp_j[j] = vp_j[j // p] + 1
            for d in range(1, U + 1):
                md = mu[d]
                if md == 0:
                    continue
                if d % p == 0:
                    step = d // p
                    for j in range(step, m_lim + 1, step):
                        # x = j*p, x/d = (j//step), v_p(x/d) = vp_j[j] (since p nmid step)
                        v = vp_j[j]
                        if v:
                            rhs[j] += md * v
                else:
                    for j in range(d, m_lim + 1, d):
                        rhs[j] += md * (1 + vp_j[j])
            for j in range(1, m_lim + 1):
                if lhs[j] != rhs[j]:
                    diff = abs(lhs[j] - rhs[j])
                    if diff > max_err_int:
                        max_err_int = diff
        ok = (max_err_int == 0)
        vaughan_all_ok = vaughan_all_ok and ok
        vaughan_rows.append((N, U, Y, max_err_int, ok))
    print(f"  Verified across all {len(ALL_CENTERS)} centers (128..120026): ALL_EXACT_ZERO = {vaughan_all_ok}")
    results["vaughan_exact_int_ok"] = vaughan_all_ok
    results["vaughan_rows"] = vaughan_rows

    # 1B. Exact Rational (Fraction) M5 Centered Identity G_W(f,f) = G_W(C,C) - sum f B - sum f(I_g - B)
    #     Using exact rational symmetric W(t) = 1 and W(t) = 4t(1-t), and exact rational proxy f(p^k) = Fraction(p, 1)
    #     (or rounded 10^6 log p) on small centers [95, 105, 121, 128, 2038] -> exact Fraction(0) residual!
    print("\n[1B] Exact Fraction M5 Centered Identity (rational W(t)=1 & 4t(1-t), exact Fraction(0)):")
    m5_frac_ok = True
    m5_frac_rows = []
    for N in [95, 105, 121, 128, 2038]:
        U = max(2, int(N ** 0.20))
        Y = int(N ** 0.55)
        aU = tbl.build_aU(U, N)
        # Rational von Mangoldt proxy: exact Fraction(round(log(p)*1000), 1000) for prime powers
        f = [Fraction(0)] * N
        for x in range(2, N):
            p = tbl.vm_base_p[x]
            if p:
                f[x] = Fraction(round(tbl.log[p] * 1000), 1000)
        T = [Fraction(0)] * N
        for r in range(Y + 1, (N - 1) // (U + 1) + 1):
            fr = f[r]
            if fr:
                for m in range(U + 1, (N - 1) // r + 1):
                    am = aU[m]
                    if am:
                        T[m * r] -= am * fr
        C = [f[x] - T[x] for x in range(N)]
        g = [f[x] + C[x] for x in range(N)]
        for wname, w_frac_fn, w0_frac in [
            ("W=1", lambda x, NN: Fraction(1), Fraction(1)),
            ("4t(1-t)", lambda x, NN: Fraction(4 * x * (NN - x), NN * NN), Fraction(2, 3)),
        ]:
            G_ff = sum(w_frac_fn(x, N) * f[x] * f[N - x] for x in range(1, N))
            G_CC = sum(w_frac_fn(x, N) * C[x] * C[N - x] for x in range(1, N))
            bias = Fraction(0)
            res = Fraction(0)
            for n in range(Y + 1, (N - 1) // (U + 1) + 1):
                fn = f[n]
                if not fn:
                    continue
                Bn = Fraction(2 * N) * w0_frac * exact_B_factor(N, U, n, tbl) / tbl.phi[n]
                Ign = Fraction(0)
                for m in range(U + 1, (N - 1) // n + 1):
                    am = aU[m]
                    if am:
                        Ign += am * w_frac_fn(m * n, N) * g[N - m * n]
                bias -= fn * Bn
                res -= fn * (Ign - Bn)
            err = G_ff - (G_CC + bias + res)
            ok = (err == Fraction(0))
            m5_frac_ok = m5_frac_ok and ok
            m5_frac_rows.append((N, U, Y, wname, err, ok))
    print(f"  Verified {len(m5_frac_rows)} exact Fraction cases (95..2038, W=1 & 4t(1-t)): ALL_EXACT_ZERO = {m5_frac_ok}")
    results["m5_frac_ok"] = m5_frac_ok

    # 1C. Exact Prime-Power & General Composite Local Center Identity (attack.md Prop 1.3 & target.md §2.3b)
    print("\n[1C] Exact Prime-Power & General Local Center Identity (Fraction):")
    b4096_73 = exact_B_factor(4096, 7, 73, tbl)
    b4096_81 = exact_B_factor(4096, 7, 81, tbl)
    b4096_72 = exact_B_factor(4096, 7, 72, tbl)
    ip54_ok = (b4096_73 == Fraction(1, 12) and b4096_81 == Fraction(1, 4) and b4096_72 == Fraction(0))
    print(f"  4096, U=7: n=73 -> {b4096_73} (exp 1/12), n=81 -> {b4096_81} (exp 1/4), n=72 -> {b4096_72} (exp 0) | PASS={ip54_ok}")

    pp_formula_checks = 0
    pp_formula_ok = True
    gen_formula_checks = 0
    gen_formula_ok = True
    for (N, U) in [(4096, 7), (2038, 11), (2310, 19), (105, 11), (1001, 13), (65536, 9), (90090, 19)]:
        SN = exact_S_N(N, U, tbl)
        # Prime-power formula checks: both attack.md (1.6) AND target.md §2.3(b)
        for p in tbl.primes:
            if p > 200:
                break
            if N % p == 0:
                continue
            # attack.md eq (1.6)
            M_pN = exact_S_N(p * N, U // p, tbl)
            rhs_attack = SN + Fraction(1, p * (p - 1)) * M_pN
            # target.md §2.3(b)
            rhs_target = exact_S_N(p * N, U, tbl) - Fraction(1, p) * M_pN
            pk = p
            while pk <= 2000:
                lhs = exact_B_factor(N, U, pk, tbl)
                if lhs != rhs_attack or lhs != rhs_target:
                    pp_formula_ok = False
                pp_formula_checks += 1
                pk *= p
        # General composite formula attack.md eq (1.7)
        for n in range(1, 250):
            if math.gcd(n, N) != 1:
                continue
            lhs = exact_B_factor(N, U, n, tbl)
            rhs = Fraction(0)
            for g in range(1, min(n, U) + 1):
                if n % g == 0 and tbl.mu[g] != 0:
                    rhs += Fraction(tbl.mu[g], g) * exact_S_N(n * N, U // g, tbl)
            if lhs != rhs:
                gen_formula_ok = False
            gen_formula_checks += 1
    print(f"  Prime-power formula (1.6) & target §2.3(b): {pp_formula_checks} checks, ALL_EXACT = {pp_formula_ok}")
    print(f"  General composite formula (1.7):            {gen_formula_checks} checks, ALL_EXACT = {gen_formula_ok}")
    results["pp_local_ok"] = ip54_ok and pp_formula_ok and gen_formula_ok
    results["pp_checks"] = (pp_formula_checks, gen_formula_checks)

    # 1D. Exact Dirichlet-series coefficient matching S_N(U) = sum_{b<=U} (h_N(b)/b) sum_{a<=U/b} mu(a)/a
    print("\n[1D] Exact Dirichlet Coefficient Matching S_N(U) = sum_{b<=U} (h_N(b)/b) sum_{a<=U/b} mu(a)/a:")
    dir_ok = True
    dir_checks = 0
    dir_centers = [2038, 2310, 4096, 1001, 1019, 105, 65536, 70046, 90090, 120026]
    # Precompute M_mu(X) = sum_{a<=X} mu(a)/a in Fraction
    U_max_dir = 40
    M_mu = [Fraction(0)] * (U_max_dir + 1)
    for a in range(1, U_max_dir + 1):
        M_mu[a] = M_mu[a - 1] + Fraction(tbl.mu[a], a)
    dir_samples = {}
    for N in dir_centers:
        for U in range(1, U_max_dir + 1):
            lhs = exact_S_N(N, U, tbl)
            rhs = Fraction(0)
            for b in range(1, U + 1):
                rhs += (exact_h_N(b, N, tbl) / b) * M_mu[U // b]
            if lhs != rhs:
                dir_ok = False
            dir_checks += 1
            if U in (9, 10, 11, 12, 13):
                dir_samples[(N, U)] = lhs
    print(f"  Verified {dir_checks} exact Fraction (N, U) pairs across {len(dir_centers)} centers (U=1..40): ALL_EXACT = {dir_ok}")
    print(f"  Exact S_N values: S_65536(9)={dir_samples[(65536,9)]}, S_65536(11)={dir_samples[(65536,11)]}, "
          f"S_70046(11)={dir_samples[(70046,11)]}, S_90090(12)={dir_samples[(90090,12)]}, S_120026(13)={dir_samples[(120026,13)]}")
    results["dirichlet_matching_ok"] = dir_ok
    results["dirichlet_checks"] = dir_checks

    # Also verify exact Ramanujan diagonalization (attack.md eq 2.3) in Fraction
    ram_ok = True
    ram_checks = 0
    for N in [105, 128, 2038, 2310]:
        for q1 in range(1, 35):
            for q2 in range(1, 35):
                g = math.gcd(q1, q2)
                lhs = Fraction(g, q1 * q2) if (N % g == 0) else Fraction(0)
                c_sum = sum(tbl.ramanujan_c(c, N) for c in range(1, g + 1) if g % c == 0)
                rhs = Fraction(c_sum, q1 * q2)
                if lhs != rhs:
                    ram_ok = False
                ram_checks += 1
    print(f"  Exact Ramanujan diagonalization eq (2.3):   {ram_checks} checks, ALL_EXACT = {ram_ok}")
    results["ramanujan_ok"] = ram_ok

    # 1E. Exact 3-factor GCD stratification bijection (attack.md Lemma 2.2)
    print("\n[1E] Exhaustive Verification of 3-Factor GCD Stratification Bijection (attack.md Lemma 2.2):")
    gcd_cases = [(128, 28), (105, 24), (2038, 120), (2310, 120)]
    gcd_all_ok = True
    gcd_summary = []
    for N, Q in gcd_cases:
        lhs_pairs = [(q1, q2) for q1 in range(2, Q + 1) for q2 in range(2, Q + 1) if N % math.gcd(q1, q2) == 0]
        # Build RHS set directly from definition in Lemma 2.2
        divs_N = [d for d in range(1, N + 1) if N % d == 0]
        rhs_tuples = set()
        for g in divs_N:
            if g > Q:
                continue
            N1 = N // g
            for g1 in divs_N:
                if N1 % g1 != 0 or g * g1 > Q:
                    continue
                N2 = N1 // g1
                for g2 in divs_N:
                    if N2 % g2 != 0 or g * g2 > Q or math.gcd(g1, g2) != 1:
                        continue
                    Npp = N2 // g2
                    lim1 = Q // (g * g1)
                    lim2 = Q // (g * g2)
                    for q1pp in range(1, lim1 + 1):
                        if g * g1 * q1pp < 2:
                            continue
                        if math.gcd(q1pp, g2 * Npp) != 1:
                            continue
                        for q2pp in range(1, lim2 + 1):
                            if g * g2 * q2pp < 2:
                                continue
                            if math.gcd(q2pp, g1 * Npp) != 1 or math.gcd(q1pp, q2pp) != 1:
                                continue
                            rhs_tuples.add((g, g1, g2, q1pp, q2pp))
        mapped = set()
        coprime_ok = True
        density_ok = True
        sol_ok = True
        win_ok = True
        total_sols = 0
        for q1, q2 in lhs_pairs:
            g = math.gcd(q1, q2)
            q1p, q2p, Np = q1 // g, q2 // g, N // g
            g1 = math.gcd(q1p, Np)
            g2 = math.gcd(q2p, Np)
            q1pp, q2pp, Npp = q1p // g1, q2p // g2, Np // (g1 * g2)
            tup = (g, g1, g2, q1pp, q2pp)
            mapped.add(tup)
            # Check triple coprimality
            if not (math.gcd(q1pp, q2pp) == 1 and math.gcd(q1pp, Npp) == 1 and math.gcd(q2pp, Npp) == 1
                    and math.gcd(g1, g2) == 1 and math.gcd(q1pp, g2) == 1 and math.gcd(q2pp, g1) == 1):
                coprime_ok = False
            # Check inverse recovery
            if g * g1 * q1pp != q1 or g * g2 * q2pp != q2:
                coprime_ok = False
            # Check main-term density preservation
            lcm_q = q1 * q2 // g
            if Fraction(N, lcm_q) != Fraction(Npp, q1pp * q2pp):
                density_ok = False
            # Check solution-set & window-argument preservation (exhaustive!)
            # Solve m1*q1 + m2*q2 = N with m1, m2 >= 1
            sols_orig = []
            for m1 in range(1, (N - 1) // q1 + 1):
                rem = N - m1 * q1
                if rem % q2 == 0:
                    sols_orig.append((m1, rem // q2))
            sols_red = []
            for m1pp in range(1, (Npp - 1) // q1pp + 1):
                rem = Npp - m1pp * q1pp
                if rem % q2pp == 0:
                    m2pp = rem // q2pp
                    sols_red.append((g2 * m1pp, g1 * m2pp))
                    if Fraction(g2 * m1pp * q1, N) != Fraction(m1pp * q1pp, Npp):
                        win_ok = False
            if sols_orig != sols_red:
                sol_ok = False
            total_sols += len(sols_orig)
        bij_ok = (len(mapped) == len(lhs_pairs)) and (mapped == rhs_tuples)
        case_ok = bij_ok and coprime_ok and density_ok and sol_ok and win_ok
        gcd_all_ok = gcd_all_ok and case_ok
        gcd_summary.append((N, Q, len(lhs_pairs), total_sols, bij_ok, coprime_ok, sol_ok, win_ok, density_ok))
        print(f"  N={N:4d}, Q={Q:3d}: pairs={len(lhs_pairs):5d}, sols={total_sols:6d} | "
              f"bij={bij_ok}, coprime={coprime_ok}, sols={sol_ok}, win={win_ok}, dens={density_ok}")
    results["gcd_bijection_ok"] = gcd_all_ok
    results["gcd_summary"] = gcd_summary

    # 1F. Exact Rational Bettin-Chandee Exponent Bounds & CS Constants
    print("\n[1F] Exact Rational Bettin-Chandee Exponent Bounds & CS Constants:")
    eta0, nu0 = Fraction(1, 200), Fraction(1, 200)
    theta0 = eta0 + nu0
    bc_t1 = Fraction(3, 20) + Fraction(33, 20) * (Fraction(1, 2) + theta0)
    bc_t2 = Fraction(15, 8) * (Fraction(1, 2) + theta0)
    # Open triangle boundary: 39/40 + (33/20)*theta < 1
    theta_crit_t1 = (Fraction(1) - Fraction(39, 40)) / Fraction(33, 20)
    theta_crit_t2 = (Fraction(1) - Fraction(15, 16)) / Fraction(15, 8)
    # Hard cutoff balance: 1 - gamma = 39/40 + (33/20)*theta + (27/20)*gamma -> (47/20)*gamma = 1/40 - (33/20)*theta
    gamma_hard_at_theta0 = (Fraction(1, 40) - Fraction(33, 20) * theta0) / (Fraction(1) + Fraction(27, 20))
    gamma_formula_at_theta0 = (Fraction(1) - 66 * theta0) / 94
    # zeta-RH optimal balance: eta/2 = 1/40 - (33/20)*eta -> eta = 1/86, saving = 1/172
    eta_rh = Fraction(1, 40) / (Fraction(1, 2) + Fraction(33, 20))
    save_rh = eta_rh / 2
    # CS constants
    c_cs_00 = Fraction(1, 2) * (Fraction(1) ** 2 - Fraction(1, 2) ** 2)
    c_cs_bc = Fraction(1, 2) * ((1 - eta0) ** 2 - (Fraction(1, 2) + nu0) ** 2)
    c_cs_t1 = Fraction(1, 2) * ((1 - Fraction(22, 100)) ** 2 - (Fraction(1, 2) + Fraction(5, 100)) ** 2)
    c_cs_inv = Fraction(1, 2) * ((1 - Fraction(1, 5)) ** 2 - (Fraction(1, 2) + Fraction(1, 20)) ** 2)

    bc_ok = (
        bc_t1 == Fraction(9915, 10000) and bc_t1 < 1
        and bc_t2 == Fraction(153, 160) and bc_t2 < 1
        and theta_crit_t1 == Fraction(1, 66)
        and theta_crit_t2 == Fraction(1, 30)
        and gamma_hard_at_theta0 == gamma_formula_at_theta0 == Fraction(17, 4700)
        and eta_rh == Fraction(1, 86) and save_rh == Fraction(1, 172)
        and c_cs_00 == Fraction(3, 8)
        and c_cs_bc == Fraction(147, 400)
    )
    print(f"  BC Term1(1/200,1/200) = {bc_t1} ({float(bc_t1):.6f}) < 1, Term2 = {bc_t2} ({float(bc_t2):.6f}) < 1")
    print(f"  Open triangle: eta+nu < {theta_crit_t1} (Term2 < {theta_crit_t2})")
    print(f"  Hard cutoff gamma(1/200,1/200) = {gamma_hard_at_theta0} == (1-66*theta)/94 = {gamma_formula_at_theta0}")
    print(f"  zeta-RH balance: eta = {eta_rh}, saving = {save_rh}")
    print(f"  c_CS(0,0) = {c_cs_00}, c_CS(1/200,1/200) = {c_cs_bc}, c_CS(0.22,0.05) = {c_cs_t1} ({float(c_cs_t1):.5f}), c_CS(0.20,0.05) = {c_cs_inv} ({float(c_cs_inv):.5f})")
    print(f"  ALL_BC_EXACT = {bc_ok}")
    results["bc_rational_ok"] = bc_ok

    # 1G. Independent Numerical Test of attack.md eq. (3.8) & eq. (3.9)
    print("\n[1G] Independent Test of attack.md eq. (3.8) (n-Poisson + Q/Z Parseval for sum Psi(n) n I_{C1}(n)^2) & eq. (3.9):")
    eq38_rows = []
    # First check eq. (3.9) directly on sample (r, k, N, m', b)
    eq39_max_err = 0.0
    for N_test in [210, 4096]:
        for r in [1, 2, 3, 5, 6]:
            for k in [1, 2, 3, 5, 7]:
                if tbl.mu[r * k] == 0:
                    continue
                ck = tbl.ramanujan_c(k, N_test)
                k_inv_r = pow(k, -1, r) if r > 1 else 0
                for mp in range(1, r + 1):
                    if math.gcd(mp, r) != 1:
                        continue
                    mp_inv_r = pow(mp, -1, r) if r > 1 else 0
                    for b in range(r):
                        if math.gcd(b, r) != 1:
                            continue
                        lhs = 0j
                        for a in range(r * k):
                            if math.gcd(a, r * k) == 1 and (a * mp - b) % r == 0:
                                ang = 2.0 * math.pi * a * N_test / (r * k)
                                lhs += complex(math.cos(ang), math.sin(ang))
                        ang_r = 2.0 * math.pi * ((b * k_inv_r * N_test * mp_inv_r) % r) / r if r > 1 else 0.0
                        rhs = ck * complex(math.cos(ang_r), math.sin(ang_r))
                        err = abs(lhs - rhs)
                        if err > eq39_max_err:
                            eq39_max_err = err
    print(f"  eq. (3.9) CRT character identity max error: {eq39_max_err:.3e}")

    # Now test eq. (3.8): BOTH exact Parseval algebraic match J_eq38(t) == J_direct(t)
    # AND full Poisson sum vs integral!
    for (N_t, U_t, a_psi, b_psi, n_quad) in [(210, 3, 12.0, 50.0, 200), (4096, 5, 140.0, 680.0, 300), (4096, 7, 100.0, 510.0, 300)]:
        aU = tbl.build_aU(U_t, N_t)
        # Precompute C_1(x) = sum_{d|x, d<=U_t} mu(d) log(x/d)
        C1 = [0.0] * N_t
        for d in range(1, U_t + 1):
            md = tbl.mu[d]
            if md:
                for x in range(d, N_t, d):
                    C1[x] += md * tbl.log[x // d]
        # Smooth bump Psi on (a_psi, b_psi) using w_sm_quarter rescaled
        def psi_fn(t: float, a0: float = a_psi, b0: float = b_psi) -> float:
            if t <= a0 or t >= b0:
                return 0.0
            u = 2.0 * (t - a0) / (b0 - a0)
            return math.exp(1.0 - 1.0 / (u * (2.0 - u)))

        # Direct LHS = sum_n Psi(n) * n * I_{C1}(n)^2
        lhs_sum = 0.0
        for n in range(int(a_psi) + 1, int(b_psi) + 1):
            pn = psi_fn(float(n))
            if pn == 0.0:
                continue
            ic1 = 0.0
            for m in range(U_t + 1, (N_t - 1) // n + 1):
                am = aU[m]
                if am:
                    wt = w_sm_quarter(m * n / N_t)
                    if wt:
                        ic1 += am * wt * C1[N_t - m * n]
            lhs_sum += pn * n * ic1 * ic1

        # Precompute A_0(c; U_t) and A_1(c; U_t) for squarefree c <= U_t
        A0 = [0.0] * (U_t + 1)
        A1 = [0.0] * (U_t + 1)
        logN = math.log(N_t)
        for c in range(1, U_t + 1):
            if tbl.mu[c] == 0:
                continue
            s0 = 0.0
            s1 = 0.0
            for d in range(c, U_t + 1, c):
                md = tbl.mu[d]
                if md:
                    s0 += md / d
                    s1 += md * (logN - tbl.log[d]) / d
            A0[c] = s0
            A1[c] = s1

        # Precompute local density rho(m1, m2; d3, d4) for exact algebraic check at midpoint t_mid
        def eval_J_eq38(t_val: float) -> float:
            M_val = N_t / t_val
            m_hi = int(M_val)
            j_val = 0.0
            for r in range(1, U_t + 1):
                if tbl.mu[r] == 0:
                    continue
                for b in range(r):
                    if math.gcd(b, r) != 1:
                        continue
                    inner = 0j
                    for c in range(r, U_t + 1, r):
                        if tbl.mu[c] == 0:
                            continue
                        k = c // r
                        a0c, a1c = A0[c], A1[c]
                        # Sum over a mod c, (a,c)=1
                        for a in range(c):
                            if math.gcd(a, c) != 1:
                                continue
                            ang = 2.0 * math.pi * a * N_t / c
                            e_aN = complex(math.cos(ang), math.sin(ang))
                            # m > U_t, k | m, a * (m/k) == b (mod r)
                            # Since m = k * mp, mp runs > U_t // k up to m_hi // k
                            m_sum = 0.0
                            for mp in range(U_t // k + 1, m_hi // k + 1):
                                if (a * mp - b) % r != 0:
                                    continue
                                m = k * mp
                                if m <= U_t or m >= M_val:
                                    continue
                                am = aU[m]
                                if not am:
                                    continue
                                u = m / M_val
                                wt = w_sm_quarter(u)
                                if wt == 0.0:
                                    continue
                                f_cu = a1c + a0c * math.log(1.0 - u)
                                m_sum += am * wt * f_cu
                            inner += e_aN * m_sum
                    j_val += (inner.real * inner.real + inner.imag * inner.imag)
            return j_val

        # Exact algebraic check at t_eval (chosen where W_sm(m/M) is O(1) for several m > U_t)
        t_eval = a_psi + 0.30 * (b_psi - a_psi)
        j38_mid = eval_J_eq38(t_eval)
        M_mid = N_t / t_eval
        m_hi_mid = int(M_mid)
        active_ms = [m for m in range(U_t + 1, m_hi_mid + 1) if aU[m] != 0 and w_sm_quarter(m / M_mid) != 0.0]
        jdir_mid = 0.0
        for m1 in active_ms:
            w1 = aU[m1] * w_sm_quarter(m1 / M_mid)
            for m2 in active_ms:
                w2 = aU[m2] * w_sm_quarter(m2 / M_mid)
                w12 = w1 * w2
                for d3 in range(1, U_t + 1):
                    if tbl.mu[d3] == 0:
                        continue
                    l3 = math.log((N_t - m1 * t_eval) / d3)
                    for d4 in range(1, U_t + 1):
                        if tbl.mu[d4] == 0:
                            continue
                        l4 = math.log((N_t - m2 * t_eval) / d4)
                        L34 = d3 * d4 // math.gcd(d3, d4)
                        cnt = 0
                        for n0 in range(L34):
                            if (N_t - m1 * n0) % d3 == 0 and (N_t - m2 * n0) % d4 == 0:
                                cnt += 1
                        if cnt:
                            jdir_mid += w12 * tbl.mu[d3] * tbl.mu[d4] * (cnt / L34) * l3 * l4
        alg_rel_err = abs(j38_mid - jdir_mid) / max(1e-15, abs(jdir_mid))

        # Full integral int Psi(t) * t * J(t) dt via midpoint rule (spectrally accurate for C_c^infty)
        h = (b_psi - a_psi) / n_quad
        rhs_int = 0.0
        for i in range(n_quad):
            tv = a_psi + (i + 0.5) * h
            pv = psi_fn(tv)
            if pv == 0.0:
                continue
            rhs_int += pv * tv * eval_J_eq38(tv)
        rhs_int *= h
        pois_rel_err = abs(lhs_sum - rhs_int) / max(1e-15, abs(lhs_sum))
        eq38_rows.append((N_t, U_t, a_psi, b_psi, j38_mid, jdir_mid, alg_rel_err, lhs_sum, rhs_int, pois_rel_err))
        print(f"  N={N_t:4d}, U={U_t} (t_eval={t_eval:.1f}): J_eq38={j38_mid:.6e} vs J_direct={jdir_mid:.6e} (alg_rel={alg_rel_err:.2e}) | "
              f"LHS_sum={lhs_sum:.6e} vs RHS_int={rhs_int:.6e} (Poisson_rel={pois_rel_err:.2e})")

    results["eq39_max_err"] = eq39_max_err
    results["eq38_rows"] = eq38_rows
    return results


# ---------------------------------------------------------------------------
# Core M5 Evaluator (Fast Single-Pass Engine)
# ---------------------------------------------------------------------------

def build_B_array(
    N: int,
    U_max: int,
    n_lo: int,
    n_hi: int,
    W0: float,
    tbl: ArithmeticTables,
    d_weights: Sequence[float],
    wrong_phi: bool = False,
) -> List[float]:
    """Compute B(n) for n in [0, n_hi], nonzero only for n_lo <= n <= n_hi with (n,N)=1."""
    B = [0.0] * (n_hi + 1)
    # Active squarefree d <= U_max with (d, N) = 1 and d_weights[d] != 0
    active_d = [(d, d_weights[d], tbl.phi[d]) for d in range(1, U_max + 1)
                if d_weights[d] != 0.0 and math.gcd(d, N) == 1]
    if wrong_phi:
        s_val = sum(w / pd for (_, w, pd) in active_d)
        scale = 2.0 * N * W0 * s_val
        phi = tbl.phi
        for n in range(n_lo, n_hi + 1):
            if math.gcd(n, N) == 1:
                B[n] = scale / phi[n]
        return B

    # Cache inner sum by smooth squarefree kernel A_{U_max}(n) = prod_{p|n, p<=U_max, p nmid N} p
    # Precompute small primes <= U_max coprime to N
    small_p = [p for p in tbl.primes if p <= U_max and N % p != 0]
    cache: Dict[int, float] = {}
    phi = tbl.phi
    scale = 2.0 * N * W0
    for n in range(n_lo, n_hi + 1):
        if math.gcd(n, N) != 1:
            continue
        ker = 1
        for p in small_p:
            if n % p == 0:
                ker *= p
        s_val = cache.get(ker)
        if s_val is None:
            tot = 0.0
            for d, w, pd in active_d:
                g = math.gcd(d, ker)
                # phi(dn)/phi(n) = phi(d) * g / phi(g)
                tot += w * tbl.phi[g] / (pd * g)
            cache[ker] = tot
            s_val = tot
        B[n] = scale * s_val / phi[n]
    return B


def evaluate_m5_invent(
    N: int,
    U: int,
    Y: int,
    w_fn: Callable[[float], float],
    W0: float,
    tbl: ArithmeticTables,
    use_bv: bool = False,
    compute_c3_inv: bool = False,
    compute_mod3: bool = False,
    compute_vaughan_terms: bool = False,
    w_moments: Tuple[float, float, float] | None = None,
) -> Dict[str, float]:
    """
    Comprehensive single-center M5 evaluator covering invent.md P1-P5 and standard checks.
    """
    L = math.log(N)
    S_sing = tbl.singular_series(N)
    unit = S_sing * W0 * N if N % 2 == 0 else W0 * N
    norm_v = (N / L) ** 2

    n_lo = Y + 1
    n_hi = (N - 1) // (U + 1)
    m_hi = (N - 1) // (Y + 1)

    if use_bv:
        U2 = U * U
        d_weights, aU = tbl.build_bv_weights(U, U2, max(m_hi, N))
        U_dmax = U2
    else:
        aU_int = tbl.build_aU(U, max(m_hi, N))
        aU = [float(v) for v in aU_int]
        d_weights = [float(tbl.mu[d]) for d in range(U + 1)]
        U_dmax = U

    lam_vm = tbl.lam_vm
    lam_p1 = tbl.lam_p1
    liouv = tbl.lam
    is_prime = tbl.is_prime

    # T(x) = -sum_{m>U, r>Y, m*r=x} aU(m) Lambda(r)
    T = [0.0] * N
    for r in range(n_lo, n_hi + 1):
        lr = lam_vm[r]
        if lr == 0.0:
            continue
        m_lim = (N - 1) // r
        for m in range(U + 1, m_lim + 1):
            am = aU[m]
            if am != 0.0:
                T[m * r] -= am * lr

    C = [lam_vm[x] - T[x] for x in range(N)]
    g = [lam_vm[x] + C[x] for x in range(N)]

    # Precompute W(x/N) for x = 1..N-1
    invN = 1.0 / N
    W_arr = [0.0] * N
    for x in range(1, N):
        W_arr[x] = w_fn(x * invN)

    # G_W(Lambda, Lambda), G_W(C, C), G_W(Lambda*lam, Lambda*lam), G_W(C*lam, C*lam) using math.fsum
    G_LL = math.fsum(W_arr[x] * lam_vm[x] * lam_vm[N - x] for x in range(1, N) if W_arr[x] and lam_vm[x] and lam_vm[N - x])
    G_P1P1 = math.fsum(W_arr[x] * lam_vm[x] * lam_vm[N - x] for x in range(1, N) if W_arr[x] and is_prime[x] and is_prime[N - x])
    G_CC = math.fsum(W_arr[x] * C[x] * C[N - x] for x in range(1, N) if W_arr[x] and C[x] and C[N - x])
    G_LL_lam = math.fsum(W_arr[x] * lam_vm[x] * lam_vm[N - x] * liouv[x] * liouv[N - x] for x in range(1, N) if W_arr[x] and lam_vm[x] and lam_vm[N - x])
    G_CC_lam = math.fsum(W_arr[x] * C[x] * C[N - x] * liouv[x] * liouv[N - x] for x in range(1, N) if W_arr[x] and C[x] and C[N - x])

    # U-rough indicator chi_U(x) = lam(x) if P^-(x) > U else 0
    chi_U = [0] * N
    spf = tbl.spf
    chi_U[1] = 1
    for x in range(2, N):
        if spf[x] > U:
            chi_U[x] = liouv[x]

    # Single-pass accumulation over (m, n) with m > U, n > Y, m*n < N
    I_g = [0.0] * (n_hi + 1)
    I_glam = [0.0] * (n_hi + 1)
    I_gchi = [0.0] * (n_hi + 1)

    D_all = 0.0
    D_lam = 0.0
    D_T = 0.0
    D_pp = 0.0
    D_chi = 0.0

    for m in range(U + 1, m_hi + 1):
        am = aU[m]
        if am == 0.0:
            continue
        am2 = am * am
        am_lam = am * liouv[m]
        cm = chi_U[m]
        am_chi = am * cm if cm else 0.0
        n_lim = (N - 1) // m
        if n_lim > n_hi:
            n_lim = n_hi
        for n in range(n_lo, n_lim + 1):
            x = m * n
            wx = W_arr[x]
            if wx == 0.0:
                continue
            y = N - x
            gy = g[y]
            if gy == 0.0:
                continue
            aw = am * wx
            I_g[n] += aw * gy
            I_glam[n] += (am_lam * wx) * (gy * liouv[y])
            if cm and chi_U[y]:
                I_gchi[n] += (am_chi * wx) * (gy * chi_U[y])
                D_chi += n * (am_chi * wx * gy) ** 2
            w2n = n * am2 * wx * wx
            D_all += w2n * gy * gy
            ly = lam_vm[y]
            ty = T[y]
            if ly:
                D_lam += w2n * (4.0 * ly * ly)
                if ty:
                    D_pp += w2n * (-4.0 * ly * ty)
            if ty:
                D_T += w2n * (ty * ty)

    B = build_B_array(N, U_dmax, n_lo, n_hi, W0, tbl, d_weights, wrong_phi=False)

    # Variances & linear M5 checks
    bias = -math.fsum(lam_vm[n] * B[n] for n in range(n_lo, n_hi + 1) if lam_vm[n])
    res = -math.fsum(lam_vm[n] * (I_g[n] - B[n]) for n in range(n_lo, n_hi + 1) if lam_vm[n])
    res_lam = -math.fsum(lam_vm[n] * liouv[n] * I_glam[n] for n in range(n_lo, n_hi + 1) if lam_vm[n])
    K_CS = math.fsum((lam_vm[n] * lam_vm[n]) / n for n in range(n_lo, n_hi + 1) if lam_vm[n])
    V_all = 0.0
    V_cop = 0.0
    V_bad = 0.0
    V_uncent = 0.0
    V_lam = 0.0
    V_chi = 0.0
    for n in range(n_lo, n_hi + 1):
        ign = I_g[n]
        bn = B[n]
        diff = ign - bn
        n_d2 = n * diff * diff
        V_all += n_d2
        V_uncent += n * ign * ign
        if math.gcd(n, N) == 1:
            V_cop += n_d2
        else:
            V_bad += n_d2
        V_lam += n * I_glam[n] * I_glam[n]
        V_chi += n * I_gchi[n] * I_gchi[n]

    id_err = abs(G_LL - (G_CC + bias + res))
    id_lam_err = abs((G_LL_lam - G_CC_lam) - res_lam)
    cs_lb_lam = ((G_LL_lam - G_CC_lam) ** 2) / K_CS if K_CS > 0 else 0.0

    # Zero-parameter D_Lambda^pred formula from invent.md §5 P1
    # D_Lambda^pred = 4 * sum_{U < m < N/Y, (m,N)=1} (aU(m)^2 / (m * phi(m))) * sum_{t=mY+1}^{N-1} t * W(t/N)^2 * log(N-t)
    # Compute suffix sums of t * W(t/N)^2 * log(N-t) in O(N) time!
    suf = [0.0] * (N + 1)
    log_tbl = tbl.log
    for t in range(N - 1, 0, -1):
        wt = W_arr[t]
        suf[t] = suf[t + 1] + t * wt * wt * log_tbl[N - t]
    D_lam_pred = 0.0
    phi = tbl.phi
    for m in range(U + 1, m_hi + 1):
        am = aU[m]
        if am != 0.0 and math.gcd(m, N) == 1:
            t_start = m * Y + 1
            if t_start < N:
                D_lam_pred += (am * am) / (m * phi[m]) * suf[t_start]
    D_lam_pred *= 4.0

    out: Dict[str, float] = {
        "N": float(N),
        "U": float(U),
        "Y": float(Y),
        "L": L,
        "S_sing": S_sing,
        "unit": unit,
        "norm_v": norm_v,
        "G_LL": G_LL,
        "G_P1P1": G_P1P1,
        "G_CC": G_CC,
        "bias": bias,
        "res": res,
        "id_err": id_err,
        "id_lam_err": id_lam_err,
        "K_CS": K_CS,
        "D_all": D_all,
        "D_lam": D_lam,
        "D_lam_pred": D_lam_pred,
        "D_T": D_T,
        "D_pp": D_pp,
        "D_chi": D_chi,
        "V_all": V_all,
        "V_cop": V_cop,
        "V_bad": V_bad,
        "V_uncent": V_uncent,
        "V_lam": V_lam,
        "V_chi": V_chi,
        "O_lam": V_lam - D_all,
        "O_chi": V_chi - D_chi,
        "G_LL_lam": G_LL_lam,
        "G_CC_lam": G_CC_lam,
        "cs_lb_lam": cs_lb_lam,
    }

    # Exact (log 2)-quantization values for N = 65536
    if N == 65536 and not use_bv and W0 == 1.0:
        ln2 = math.log(2.0)
        for j_val in [512, 1024, 2048, 4096]:
            out[f"Ig_{j_val}_over_ln2"] = I_g[j_val] / ln2 if n_lo <= j_val <= n_hi else float("nan")

    # Mod-3 bias sign Delta_3(N) for 3 nmid N (invent.md §3.3)
    if compute_mod3 and (N % 3 != 0):
        s_pos, c_pos = 0.0, 0
        s_neg, c_neg = 0.0, 0
        r_pos = N % 3
        r_neg = (-N) % 3
        for n in range(n_lo, n_hi + 1):
            if math.gcd(n, N) != 1:
                continue
            rm = n % 3
            if rm == r_pos:
                s_pos += n * (I_g[n] - B[n]) / N
                c_pos += 1
            elif rm == r_neg:
                s_neg += n * (I_g[n] - B[n]) / N
                c_neg += 1
        out["Delta3_cop"] = (s_pos / c_pos) - (s_neg / c_neg)
        # Also compute without (n,N)=1 filter to check both conventions
        s_pos2, c_pos2 = 0.0, 0
        s_neg2, c_neg2 = 0.0, 0
        for n in range(n_lo, n_hi + 1):
            rm = n % 3
            if rm == r_pos:
                s_pos2 += n * (I_g[n] - B[n]) / N
                c_pos2 += 1
            elif rm == r_neg:
                s_neg2 += n * (I_g[n] - B[n]) / N
                c_neg2 += 1
        out["Delta3_all"] = (s_pos2 / c_pos2) - (s_neg2 / c_neg2)

    # Exact M5-Invisible C3 Variant II construction (invent.md §2.1 Theorem 2.1 & P5)
    if compute_c3_inv and not use_bv:
        # Build prime-supported T1, C1_p, g1, I_g1 (using Lambda_1 everywhere as in §2.1)
        T1 = [0.0] * N
        for r in range(n_lo, n_hi + 1):
            lr = lam_p1[r]
            if lr == 0.0:
                continue
            m_lim = (N - 1) // r
            for m in range(U + 1, m_lim + 1):
                am = aU[m]
                if am != 0.0:
                    T1[m * r] -= am * lr
        C_p1 = [lam_p1[x] - T1[x] for x in range(N)]
        g_p1 = [lam_p1[x] + C_p1[x] for x in range(N)]

        # Active composite band C_{U,Y}^{act}
        in_C_act = bytearray(N)
        for m in range(U + 1, m_hi + 1):
            if aU[m] != 0.0:
                n_lim = min(n_hi, (N - 1) // m)
                for n in range(n_lo, n_lim + 1):
                    in_C_act[m * n] = 1

        # P_rem(N) = {p in [N/2, N): p prime, N-p prime}
        P_rem = [p for p in range(N // 2, N) if is_prime[p] and is_prime[N - p]]
        # S_inv(N; U, Y) = {s in (N/2, N): s odd semiprime (Omega(s)==2, s odd), N-s not prime, N-s not in C_act}
        omega_big = tbl.omega_big
        S_inv = [s for s in range(N // 2 + 1, N)
                 if (s & 1) and omega_big[s] == 2 and (not is_prime[N - s]) and (not in_C_act[N - s])]

        out["n_P_rem"] = float(len(P_rem))
        out["n_S_inv"] = float(len(S_inv))
        out["S_inv_ratio"] = len(S_inv) / len(P_rem) if P_rem else float("inf")

        if len(S_inv) >= len(P_rem):
            lam_c3 = list(lam_p1)
            for p in P_rem:
                lam_c3[p] = 0.0
            for idx in range(len(P_rem)):
                s = S_inv[idx]
                lam_c3[s] = tbl.log[s]
            # Recompute T_c3, C_c3, g_c3 from scratch using lam_c3 everywhere!
            T_c3 = [0.0] * N
            for r in range(n_lo, n_hi + 1):
                lr = lam_c3[r]
                if lr == 0.0:
                    continue
                m_lim = (N - 1) // r
                for m in range(U + 1, m_lim + 1):
                    am = aU[m]
                    if am != 0.0:
                        T_c3[m * r] -= am * lr
            C_c3 = [lam_c3[x] - T_c3[x] for x in range(N)]
            g_c3 = [lam_c3[x] + C_c3[x] for x in range(N)]

            max_dT = max(abs(T_c3[x] - T1[x]) for x in range(N))

            I_g1 = [0.0] * (n_hi + 1)
            I_gc3 = [0.0] * (n_hi + 1)
            for m in range(U + 1, m_hi + 1):
                am = aU[m]
                if am == 0.0:
                    continue
                n_lim = min(n_hi, (N - 1) // m)
                for n in range(n_lo, n_lim + 1):
                    x = m * n
                    wx = W_arr[x]
                    if wx == 0.0:
                        continue
                    y = N - x
                    aw = am * wx
                    I_g1[n] += aw * g_p1[y]
                    I_gc3[n] += aw * g_c3[y]

            max_dIg = max(abs(I_gc3[n] - I_g1[n]) for n in range(n_lo, n_hi + 1))
            V_p1 = math.fsum(n * (I_g1[n] - B[n]) ** 2 for n in range(n_lo, n_hi + 1))
            V_c3 = math.fsum(n * (I_gc3[n] - B[n]) ** 2 for n in range(n_lo, n_hi + 1))
            G_L_c3 = math.fsum(W_arr[x] * lam_c3[x] * lam_c3[N - x] for x in range(1, N))
            G_C_p1 = math.fsum(W_arr[x] * C_p1[x] * C_p1[N - x] for x in range(1, N))
            G_C_c3 = math.fsum(W_arr[x] * C_c3[x] * C_c3[N - x] for x in range(1, N))
            G_C_diff_direct = math.fsum(W_arr[x] * (C_p1[x] * C_p1[N - x] - C_c3[x] * C_c3[N - x]) for x in range(1, N))

            out["c3_G_LL"] = G_L_c3
            out["c3_max_dT"] = max_dT
            out["c3_max_dIg"] = max_dIg
            out["c3_dV"] = abs(V_c3 - V_p1)
            out["c3_dG_CC_err"] = abs((G_C_p1 - G_C_c3) - G_P1P1)
            out["c3_dG_CC_pair_err"] = abs(G_C_diff_direct - G_P1P1)
            del T1, C_p1, g_p1, T_c3, C_c3, g_c3, I_g1, I_gc3, lam_c3, in_C_act

    # Optional: C_1, C_2, M_22, M_CC computation via Ramanujan diagonalization (fast O(Q log Q))
    if compute_vaughan_terms and not use_bv:
        Q = U * Y
        # b(q) = sum_{d<=U, r<=Y, dr=q} mu(d) Lambda(r)
        b_arr = [0.0] * (Q + 1)
        mu = tbl.mu
        for r in range(2, Y + 1):
            lr = lam_vm[r]
            if lr == 0.0:
                continue
            for d in range(1, U + 1):
                md = mu[d]
                if md:
                    b_arr[d * r] += md * lr
        C2 = [0.0] * N
        for q in range(2, min(Q, N - 1) + 1):
            bq = b_arr[q]
            if bq != 0.0:
                for x in range(q, N, q):
                    C2[x] += bq
        G_22 = sum(W_arr[x] * C2[x] * C2[N - x] for x in range(1, N))
        # M_22 = N * W_0 * sum_{c<=Q} c_c(N) * S_b(c)^2
        S_b = [0.0] * (Q + 1)
        for q in range(2, Q + 1):
            bq = b_arr[q]
            if bq != 0.0:
                val = bq / q
                # Add val to all divisors c of q!
                # Even faster: loop over c first!
                pass
        for c in range(1, Q + 1):
            cc = tbl.ramanujan_c(c, N)
            if cc == 0:
                continue
            s = 0.0
            for q in range(c, Q + 1, c):
                bq = b_arr[q]
                if bq != 0.0:
                    s += bq / q
            S_b[c] = s
        M_22 = N * W0 * sum(tbl.ramanujan_c(c, N) * S_b[c] * S_b[c] for c in range(1, Q + 1) if S_b[c] != 0.0)
        out["G_22"] = G_22
        out["M_22"] = M_22
        if w_moments is not None:
            W0m, W1m, W2m = w_moments
            A0 = [0.0] * (U + 1)
            A1 = [0.0] * (U + 1)
            for c in range(1, U + 1):
                if mu[c] == 0:
                    continue
                s0 = 0.0
                s1 = 0.0
                for d in range(c, U + 1, c):
                    md = mu[d]
                    if md:
                        s0 += md / d
                        s1 += md * (L - tbl.log[d]) / d
                A0[c] = s0
                A1[c] = s1
            M_11 = 0.0
            M_12 = 0.0
            for c in range(1, U + 1):
                cc = tbl.ramanujan_c(c, N)
                if cc == 0:
                    continue
                M_11 += cc * (W0m * A1[c] * A1[c] + 2.0 * W1m * A0[c] * A1[c] + W2m * A0[c] * A0[c])
                M_12 += cc * (W0m * A1[c] + W1m * A0[c]) * S_b[c]
            M_11 *= N
            M_12 *= N
            out["M_11"] = M_11
            out["M_12"] = M_12
            out["M_CC"] = M_11 - 2.0 * M_12 + M_22

    return out


def evaluate_m5_target_edge_weights(
    N: int,
    U: int,
    Y: int,
    w_fn: Callable[[float], float],
    w_moments: Tuple[float, float, float],
    tbl: ArithmeticTables,
) -> Dict[str, float]:
    """
    Evaluate target.md §3.4 & §4.3 Regime S protocol:
    - TRUE symmetric window W(x/N)
    - W_-(x) = W(x/N) * (1 - lam(x)*lam(N-x))
    - W_evil(x) = W(x/N) * (1 + 1_P(x)*lam(N-x)) * (1 + lam(x)*1_P(N-x))
    - Deletion invariance I_{g_del} == I_g
    - m=1 leakage check W(n/N) == 0 on band
    - Wrong-phi injection bias error
    """
    W0, W1, W2 = w_moments
    L = math.log(N)
    S_sing = tbl.singular_series(N)
    unit = S_sing * W0 * N if N % 2 == 0 else W0 * N
    norm_v = (N / L) ** 2

    n_lo = Y + 1
    n_hi = (N - 1) // (U + 1)
    m_hi = (N - 1) // (Y + 1)

    aU = tbl.build_aU(U, max(m_hi, N))
    lam_vm = tbl.lam_vm
    liouv = tbl.lam
    is_prime = tbl.is_prime

    T = [0.0] * N
    for r in range(n_lo, n_hi + 1):
        lr = lam_vm[r]
        if lr == 0.0:
            continue
        for m in range(U + 1, (N - 1) // r + 1):
            am = aU[m]
            if am:
                T[m * r] -= am * lr
    C = [lam_vm[x] - T[x] for x in range(N)]
    g = [lam_vm[x] + C[x] for x in range(N)]
    g_del = [0.0 if (is_prime[x] and is_prime[N - x]) else g[x] for x in range(N)]

    invN = 1.0 / N
    W_true = [0.0] * N
    W_minus = [0.0] * N
    W_evil = [0.0] * N
    for x in range(1, N):
        wt = w_fn(x * invN)
        if wt == 0.0:
            continue
        y = N - x
        W_true[x] = wt
        W_minus[x] = wt * (1.0 - liouv[x] * liouv[y])
        f1 = 1.0 + (liouv[y] if is_prime[x] else 0.0)
        f2 = 1.0 + (liouv[x] if is_prime[y] else 0.0)
        W_evil[x] = wt * f1 * f2

    # Check m=1 vanishing on band
    max_m1_w = max(abs(W_true[n]) for n in range(n_lo, n_hi + 1))

    # Build B and wrong-phi B
    d_w = [float(tbl.mu[d]) for d in range(U + 1)]
    B = build_B_array(N, U, n_lo, n_hi, W0, tbl, d_w, wrong_phi=False)
    B_wrong = build_B_array(N, U, n_lo, n_hi, W0, tbl, d_w, wrong_phi=True)

    # Single pass for I_g under W_true, g_del, W_minus, W_evil
    I_true = [0.0] * (n_hi + 1)
    I_del = [0.0] * (n_hi + 1)
    I_minus = [0.0] * (n_hi + 1)
    I_evil = [0.0] * (n_hi + 1)
    D_all = 0.0

    for m in range(U + 1, m_hi + 1):
        am = aU[m]
        if am == 0:
            continue
        am2 = am * am
        n_lim = min(n_hi, (N - 1) // m)
        for n in range(n_lo, n_lim + 1):
            x = m * n
            wt = W_true[x]
            if wt == 0.0:
                continue
            y = N - x
            gy = g[y]
            if gy == 0.0:
                continue
            I_true[n] += am * wt * gy
            I_del[n] += am * wt * g_del[y]
            I_minus[n] += am * W_minus[x] * gy
            I_evil[n] += am * W_evil[x] * gy
            D_all += n * am2 * wt * wt * gy * gy

    max_del_err = max(abs(I_del[n] - I_true[n]) for n in range(n_lo, n_hi + 1))

    # G_W sums using math.fsum
    G_LL_t = math.fsum(W_true[x] * lam_vm[x] * lam_vm[N - x] for x in range(1, N) if W_true[x] and lam_vm[x] and lam_vm[N - x])
    G_CC_t = math.fsum(W_true[x] * C[x] * C[N - x] for x in range(1, N) if W_true[x] and C[x] and C[N - x])
    G_LL_m = math.fsum(W_minus[x] * lam_vm[x] * lam_vm[N - x] for x in range(1, N) if W_minus[x] and lam_vm[x] and lam_vm[N - x])
    G_CC_m = math.fsum(W_minus[x] * C[x] * C[N - x] for x in range(1, N) if W_minus[x] and C[x] and C[N - x])
    G_LL_e = math.fsum(W_evil[x] * lam_vm[x] * lam_vm[N - x] for x in range(1, N) if W_evil[x] and lam_vm[x] and lam_vm[N - x])
    G_CC_e = math.fsum(W_evil[x] * C[x] * C[N - x] for x in range(1, N) if W_evil[x] and C[x] and C[N - x])
    G_P1_m = math.fsum(W_minus[x] * lam_vm[x] * lam_vm[N - x] for x in range(1, N) if W_minus[x] and is_prime[x] and is_prime[N - x])
    G_P1_e = math.fsum(W_evil[x] * lam_vm[x] * lam_vm[N - x] for x in range(1, N) if W_evil[x] and is_prime[x] and is_prime[N - x])

    bias = -math.fsum(lam_vm[n] * B[n] for n in range(n_lo, n_hi + 1) if lam_vm[n])
    bias_wrong = -math.fsum(lam_vm[n] * B_wrong[n] for n in range(n_lo, n_hi + 1) if lam_vm[n])
    res_t = -math.fsum(lam_vm[n] * (I_true[n] - B[n]) for n in range(n_lo, n_hi + 1) if lam_vm[n])
    res_m = -math.fsum(lam_vm[n] * (I_minus[n] - B[n]) for n in range(n_lo, n_hi + 1) if lam_vm[n])
    res_e = -math.fsum(lam_vm[n] * (I_evil[n] - B[n]) for n in range(n_lo, n_hi + 1) if lam_vm[n])
    K_CS = math.fsum((lam_vm[n] * lam_vm[n]) / n for n in range(n_lo, n_hi + 1) if lam_vm[n])
    V_all_t = V_cop_t = V_bad_t = V_uncent_t = 0.0
    V_all_m = V_all_e = V_cop_e = 0.0
    for n in range(n_lo, n_hi + 1):
        bn = B[n]
        dt = I_true[n] - bn
        dm = I_minus[n] - bn
        de = I_evil[n] - bn
        V_all_t += n * dt * dt
        V_uncent_t += n * I_true[n] * I_true[n]
        V_all_m += n * dm * dm
        V_all_e += n * de * de
        if math.gcd(n, N) == 1:
            V_cop_t += n * dt * dt
            V_cop_e += n * de * de
        else:
            V_bad_t += n * dt * dt

    # Also compute M_22, G_22, M_CC for T-P1 / T-P3
    Q = U * Y
    mu = tbl.mu
    b_arr = [0.0] * (Q + 1)
    for r in range(2, Y + 1):
        lr = lam_vm[r]
        if lr:
            for d in range(1, U + 1):
                md = mu[d]
                if md:
                    b_arr[d * r] += md * lr
    C2 = [0.0] * N
    for q in range(2, min(Q, N - 1) + 1):
        bq = b_arr[q]
        if bq != 0.0:
            for x in range(q, N, q):
                C2[x] += bq
    G_22 = sum(W_true[x] * C2[x] * C2[N - x] for x in range(1, N))
    S_b = [0.0] * (Q + 1)
    for c in range(1, Q + 1):
        if tbl.ramanujan_c(c, N) == 0:
            continue
        s = 0.0
        for q in range(c, Q + 1, c):
            bq = b_arr[q]
            if bq != 0.0:
                s += bq / q
        S_b[c] = s
    M_22 = N * W0 * sum(tbl.ramanujan_c(c, N) * S_b[c] * S_b[c] for c in range(1, Q + 1) if S_b[c] != 0.0)
    A0 = [0.0] * (U + 1)
    A1 = [0.0] * (U + 1)
    for c in range(1, U + 1):
        if mu[c] == 0:
            continue
        s0 = s1 = 0.0
        for d in range(c, U + 1, c):
            md = mu[d]
            if md:
                s0 += md / d
                s1 += md * (L - tbl.log[d]) / d
        A0[c], A1[c] = s0, s1
    M_11 = N * sum(tbl.ramanujan_c(c, N) * (W0 * A1[c] ** 2 + 2.0 * W1 * A0[c] * A1[c] + W2 * A0[c] ** 2)
                   for c in range(1, U + 1) if mu[c] != 0)
    M_12 = N * sum(tbl.ramanujan_c(c, N) * (W0 * A1[c] + W1 * A0[c]) * S_b[c]
                   for c in range(1, U + 1) if mu[c] != 0)
    M_CC = M_11 - 2.0 * M_12 + M_22

    eta_eff = math.log(U + 1) / L
    nu_eff = math.log(N ** 0.55) / L - 0.5
    c_cs_th = 0.5 * ((1.0 - eta_eff) ** 2 - (0.5 + nu_eff) ** 2)

    return {
        "N": float(N),
        "U": float(U),
        "Y": float(Y),
        "L": L,
        "S_sing": S_sing,
        "unit": unit,
        "norm_v": norm_v,
        "max_m1_w": max_m1_w,
        "max_del_err": max_del_err,
        "id_err_t": abs(G_LL_t - (G_CC_t + bias + res_t)),
        "id_err_m": abs(G_LL_m - (G_CC_m + bias + res_m)),
        "id_err_e": abs(G_LL_e - (G_CC_e + bias + res_e)),
        "G_LL_t": G_LL_t,
        "G_CC_t": G_CC_t,
        "bias": bias,
        "bias_wrong": bias_wrong,
        "res_t": res_t,
        "G_22": G_22,
        "M_22": M_22,
        "M_CC": M_CC,
        "K_CS": K_CS,
        "c_cs_th": c_cs_th,
        "D_all": D_all,
        "V_all_t": V_all_t,
        "V_cop_t": V_cop_t,
        "V_bad_t": V_bad_t,
        "V_uncent_t": V_uncent_t,
        "CS_cop_over_unit": math.sqrt(K_CS * V_cop_t) / unit,
        "G_LL_m": G_LL_m,
        "G_P1_m": G_P1_m,
        "G_CC_m": G_CC_m,
        "V_all_m": V_all_m,
        "rho_m": V_all_m / V_all_t,
        "G_LL_e": G_LL_e,
        "G_P1_e": G_P1_e,
        "G_CC_e": G_CC_e,
        "V_all_e": V_all_e,
        "V_cop_e": V_cop_e,
        "rho_e": V_all_e / V_all_t,
    }


# ---------------------------------------------------------------------------
# Formal M_CC at N = 2^40 (for INJ-3)
# ---------------------------------------------------------------------------

def formal_M_CC_power_of_2(exp2: int, U: int, tbl: ArithmeticTables) -> Dict[str, float]:
    """
    Compute exact formal main terms M_11, -2*M_12, M_22, bias (all normalized by S(N)*N, W=1)
    at N = 2^exp2, Y = floor(N^0.55), using Ramanujan diagonalization & Mertens/exact L_Y.
    For exp2 = 40, Y = 2^22 = 4,194,304. We compute L_Y = sum_{r<=Y} Lambda(r)/r via exact
    asymptotic log(Y) - gamma (error < 1e-4) or exact prime sum for small primes <= U + integral!
    """
    N_log = exp2 * math.log(2.0)
    Y_log = 0.55 * N_log
    Y_val = int(math.exp(Y_log))
    S_sing = 2.0 * C2_TWIN
    W0, W1, W2 = 1.0, -1.0, 2.0 - (math.pi ** 2) / 6.0
    EULER_GAMMA = 0.5772156649015328606

    # L_Y = sum_{r<=Y} Lambda(r)/r = log(Y) - gamma + O(1/log Y)
    # Better: compute exact sum for r <= 120000 from tbl, plus integral for 120000 < r <= Y?
    # Actually log(Y) - gamma is accurate to ~5e-4 at Y=4.2e6, and let's check sum_{p<=U} exact!
    L_Y = Y_log - EULER_GAMMA
    # For N = 2^40, c_c(2^40) = phi(2^a) * mu(c_odd) where c = 2^a * c_odd (a <= 40, c_odd odd).
    mu = tbl.mu
    A0 = [0.0] * (U + 1)
    A1 = [0.0] * (U + 1)
    for c in range(1, U + 1):
        if mu[c] == 0:
            continue
        s0 = s1 = 0.0
        for d in range(c, U + 1, c):
            md = mu[d]
            if md:
                s0 += md / d
                s1 += md * (N_log - tbl.log[d]) / d
        A0[c], A1[c] = s0, s1

    # Helper: exact sum_{p^k <= Y, k >= k_min} (log p) / p^k for prime p <= U
    def prime_pow_sum(p: int, k_min: int) -> float:
        lp = tbl.log[p]
        s = 0.0
        pk = p ** k_min
        while pk <= Y_val:
            s += lp / pk
            pk *= p
        return s

    # S_b(c; U, Y) for c <= U (both squarefree and p^a * c_0 with a >= 2):
    # Actually for M_11 and M_12, only squarefree c <= U enter (because A0[c]=A1[c]=0 if mu[c]==0)!
    # For M_22, c can be:
    #   (i) squarefree c <= U (c_c(2^40) = mu(c) for odd c, -mu(c/2) for even c -> wait: c_2(2^40)=+1, so for c=2*c_odd, c_c = +mu(c_odd) = -mu(c)!)
    #   (ii) c = 2^a * c_odd (a >= 2, c_odd squarefree odd <= U): c_c(2^40) = 2^{a-1} * mu(c_odd), only r = 2^k contributes!
    #   (iii) c = p * c_0 with odd prime p > U, c_0 <= U squarefree: c_c = -c_{c_0}, S_b(p*c_0) = A0[c_0] * log(p)/p -> sum over p > U is O((log U)/U)
    def c_ram_pow2(c: int) -> int:
        # c = 2^a * c_odd
        a = 0
        co = c
        while co % 2 == 0:
            co //= 2
            a += 1
        m_co = mu[co]
        if m_co == 0:
            return 0
        if a == 0:
            return m_co
        if a <= exp2:
            return (1 << (a - 1)) * m_co
        return 0

    # Precompute E0(X; mod_c) = sum_{d <= X, (d, mod_c)=1} mu(d)/d
    # For squarefree c <= U, S_b(c):
    #   Case A: (r, c) = 1, c | d -> A0[c] * (L_Y - sum_{p|c} prime_pow_sum(p, 1))
    #   Case B: p | c, r = p^k -> write c = p * c0 (p nmid c0):
    #     v_p(d) = 0: d = c0 * d', d' <= U//c0, (d', p*c0)=1, k >= 1
    #     v_p(d) = 1: d = c * d', d' <= U//c, (d', c)=1, k >= 1 -> that's A0[c] * prime_pow_sum(p, 1)!
    #     Notice v_p(d)=1 cancels the -prime_pow_sum(p,1) from Case A!
    #     WAIT A SECOND! Check that!
    #     For squarefree c = p * c0, c | d * p^k (k >= 1) iff c0 | d! (Because p | p^k already!)
    #     So summing over BOTH v_p(d)=0 and v_p(d)=1 just sums over ALL d <= U with c0 | d, which is A0[c0]!!
    #     Wait: verify! If c | d*r with r = p^k (p | c, c squarefree):
    #       c = p * c0 divides d * p^k iff c0 | d! (regardless of whether p | d!)
    #     YES! So for squarefree c <= U:
    #       S_b(c) = A0[c] * (L_Y - sum_{p|c} prime_pow_sum(p, 1)) + sum_{p|c} A0[c // p] * prime_pow_sum(p, 1)
    #     Wait: check if d in A0[c0] has factor 1/d and r has 1/p^k: yes! sum_{d<=U, c0|d} mu(d)/d = A0[c0]!
    S_b_sqf = [0.0] * (U + 1)
    for c in range(1, U + 1):
        if mu[c] == 0:
            continue
        ps = tbl.distinct_prime_factors(c)
        val = A0[c] * L_Y
        for p in ps:
            pps = prime_pow_sum(p, 1)
            val += (A0[c // p] - A0[c]) * pps
        S_b_sqf[c] = val

    M_11 = 0.0
    M_12 = 0.0
    M_22 = 0.0
    for c in range(1, U + 1):
        if mu[c] == 0:
            continue
        cc = c_ram_pow2(c)
        if cc == 0:
            continue
        M_11 += cc * (W0 * A1[c] ** 2 + 2.0 * W1 * A0[c] * A1[c] + W2 * A0[c] ** 2)
        M_12 += cc * (W0 * A1[c] + W1 * A0[c]) * S_b_sqf[c]
        M_22 += cc * W0 * (S_b_sqf[c] ** 2)

    # Add c = 2^a * c_odd (a >= 2, c_odd odd squarefree <= U) to M_22!
    # Here 2^a * c_odd | d * 2^k:
    #   if 2 nmid d: k >= a, d-sum is sum_{c_odd|d, 2 nmid d, d<=U} mu(d)/d = A0[c_odd] - A0[2*c_odd] (if 2*c_odd <= U else A0[c_odd])
    #   if 2 | d: k >= a-1, d-sum is A0[2*c_odd] (if 2*c_odd <= U else 0)
    for co in range(1, U + 1, 2):
        if mu[co] == 0:
            continue
        a0_co = A0[co]
        a0_2co = A0[2 * co] if 2 * co <= U else 0.0
        a = 2
        while (1 << a) <= Y_val * 2:
            s_even = (a0_co - a0_2co) * prime_pow_sum(2, a) + a0_2co * prime_pow_sum(2, a - 1)
            if s_even == 0.0:
                break
            cc = (1 << (a - 1)) * mu[co]
            M_22 += cc * W0 * (s_even ** 2)
            a += 1

    # Add c = p * c0 (p odd prime > U, c0 <= U squarefree) to M_22!
    # S_b(p * c0) = A0[c0] * log(p)/p (since p > U >= c0, c0 | d and r = p^k, k>=1)
    # Sum_{U < p <= Y} (log p / p)^2 is very small, compute directly up to min(Y, tbl.limit) + tail integral!
    tail_p_sq = 0.0
    for p in tbl.primes:
        if p <= U:
            continue
        if p > Y_val:
            break
        lp = tbl.log[p]
        tail_p_sq += (lp / p) ** 2
    if Y_val > tbl.limit:
        # int_{tbl.limit}^{Y} (log t / t^2) dt = [-(log t + 1)/t]
        t1, t2 = float(tbl.limit), float(Y_val)
        tail_p_sq += (math.log(t1) + 1.0) / t1 - (math.log(t2) + 1.0) / t2
    # Sum_{c0 <= U} c_{c0}(2^40) * (-1) * A0[c0]^2 * tail_p_sq
    m22_p_tail = 0.0
    for c0 in range(1, U + 1):
        if mu[c0] == 0:
            continue
        cc = c_ram_pow2(c0)
        if cc:
            m22_p_tail += (-cc) * W0 * (A0[c0] ** 2) * tail_p_sq
    M_22 += m22_p_tail

    # Formal bias: -2 * W0 * S_N(U) * sum_{Y < p <= N/(U+1), p odd} log(p)/(p-1)
    # Using Mertens: sum_{Y < p <= X} log(p)/(p-1) = log(X/Y) + O(1/Y)
    M_NU = float(exact_S_N(2, U, tbl))
    X1_log = N_log - math.log(U + 1)
    bias = -2.0 * W0 * M_NU * (X1_log - Y_log)

    return {
        "U": float(U),
        "M_11_u": M_11 / S_sing,
        "M_12_u": -2.0 * M_12 / S_sing,
        "M_22_u": M_22 / S_sing,
        "M_CC_u": (M_11 - 2.0 * M_12 + M_22) / S_sing,
        "bias_u": bias / S_sing,
        "total_u": (M_11 - 2.0 * M_12 + M_22 + bias) / S_sing,
        "M_NU": M_NU,
    }


# ---------------------------------------------------------------------------
# Main Verification Runner
# ---------------------------------------------------------------------------

def main() -> None:
    t0 = time.perf_counter()

    tbl = ArithmeticTables(120100)
    w_d01_moms = window_moments(w_bump_delta01, 0.1, 0.9, 4000)
    w1_moms = (1.0, -1.0, 2.0 - math.pi ** 2 / 6.0)
    w2_moms = window_moments(w_sin2, 0.0, 1.0, 4000)

    print(f"M5 Offline Certificate Verifier | Sieve ready in {time.perf_counter() - t0:.3f}s")
    print(f"Verify prime factors of held-out centers: "
          f"65536={tbl.distinct_prime_factors(65536)}, "
          f"70046={tbl.distinct_prime_factors(70046)} (35023 prime={bool(tbl.is_prime[35023])}), "
          f"90090={tbl.distinct_prime_factors(90090)}, "
          f"120026={tbl.distinct_prime_factors(120026)} (60013 prime={bool(tbl.is_prime[60013])})")
    print(f"W_{{delta=0.1}} moments: W0={w_d01_moms[0]:.6f}, W1={w_d01_moms[1]:.6f}, W2={w_d01_moms[2]:.6f}")

    # -----------------------------------------------------------------------
    # PART 1: Exact Rational & Integer Certificates
    # -----------------------------------------------------------------------
    part1 = verify_part1_certificates(tbl)
    assert part1["eq39_max_err"] < 1e-10
    assert all(row[6] < 1e-12 for row in part1["eq38_rows"])
    assert part1["eq38_rows"][1][9] < 1e-3  # N=4096, U=5 n-Poisson rel err < 1e-3

    # -----------------------------------------------------------------------
    # PART 2A: Calibration check on Standard Centers + Odd Controls (both protocols)
    # -----------------------------------------------------------------------
    print("\n" + "=" * 88)
    print("PART 2A: STANDARD CENTERS & ODD CONTROLS REPLAY (CALIBRATION & PARITY CHECK)")
    print("=" * 88)
    print("\n[invent.md schedule: U=floor(N^0.20), Y=floor(N^0.55), W1=1]")
    print(f"{'N':>6} {'U':>2} {'Y':>3} | {'id_err':>8} {'D_L/(N/L)^2':>11} {'D_L/pred':>8} {'D_T/D_L':>7} {'V/D':>6} {'V/(N/L)^2':>9} {'V_lam/(N/L)^2':>13} {'Delta3':>7} {'BV_V':>7} {'C3_S/P':>7}")
    for N in STD_EVEN_CENTERS:
        U = int(N ** 0.20)
        Y = int(N ** 0.55)
        r = evaluate_m5_invent(N, U, Y, w_const1, 1.0, tbl, use_bv=False, compute_c3_inv=True, compute_mod3=True)
        rbv = evaluate_m5_invent(N, U, Y, w_const1, 1.0, tbl, use_bv=True) if U >= 4 else None
        nv = r["norm_v"]
        d3 = f"{r['Delta3_cop']:+.3f}" if "Delta3_cop" in r else "  n/a "
        bvv = f"{rbv['V_all']/nv:7.2f}" if rbv is not None else "    n/a"
        print(f"{N:6d} {U:2d} {Y:3d} | {r['id_err']:8.1e} {r['D_lam']/nv:11.3f} {r['D_lam']/r['D_lam_pred']:8.4f} "
              f"{r['D_T']/r['D_lam']:7.3f} {r['V_all']/r['D_all']:6.3f} {r['V_all']/nv:9.2f} "
              f"{r['V_lam']/nv:13.2f} {d3:>7} {bvv} {r['S_inv_ratio']:7.2f}")

    print("\n[target.md schedule: U=max(2,floor(N^0.22)), Y=floor(N^0.55), W_{delta=0.1} (W0=0.4)]")
    print(f"{'N':>6} {'U':>2} {'S_N(U)':>8} | {'id_err':>8} {'G_LL/u':>7} {'(GCC+B)/u':>9} {'Bias/u':>8} {'V_all':>7} {'V_cop':>7} {'D_all':>7} {'CS/u':>6} {'rho_m':>6} {'rho_e':>6}")
    for N in STD_EVEN_CENTERS + ODD_CONTROLS:
        U = max(2, int(N ** 0.22))
        Y = int(N ** 0.55)
        rt = evaluate_m5_target_edge_weights(N, U, Y, w_bump_delta01, w_d01_moms, tbl)
        sn = str(exact_S_N(N, U, tbl))
        u = rt["unit"]
        nv = rt["norm_v"]
        print(f"{N:6d} {U:2d} {sn:>8} | {rt['id_err_t']:8.1e} {rt['G_LL_t']/u:7.3f} {(rt['G_CC_t']+rt['bias'])/u:9.3f} "
              f"{rt['bias']/u:8.3f} {rt['V_all_t']/nv:7.2f} {rt['V_cop_t']/nv:7.2f} {rt['D_all']/nv:7.2f} "
              f"{rt['CS_cop_over_unit']:6.3f} {rt['rho_m']:6.2f} {rt['rho_e']:6.2f}")

    # -----------------------------------------------------------------------
    # PART 2B: UNBLINDING THE 4 FROZEN HELD-OUT LARGE CENTERS (invent.md §5 P1-P5)
    # -----------------------------------------------------------------------
    print("\n" + "=" * 88)
    print("PART 2B: UNBLINDING 4 HELD-OUT LARGE CENTERS — invent.md §5 FROZEN SCHEDULE (P1-P5)")
    print("Schedule: U = floor(N^(1/5)) in {9,9,9,10}, Y = floor(N^0.55) in {445,462,530,621}")
    print("=" * 88)

    inv_res: Dict[Tuple[int, str], Dict[str, float]] = {}
    inv_bv: Dict[Tuple[int, str], Dict[str, float]] = {}

    for N in HELDOUT_CENTERS:
        U = int(N ** 0.20)
        Y = int(N ** 0.55)
        for wlabel, wfn, w0, wmoms in [("W1", w_const1, 1.0, w1_moms), ("W2", w_sin2, 0.5, w2_moms)]:
            inv_res[(N, wlabel)] = evaluate_m5_invent(
                N, U, Y, wfn, w0, tbl,
                use_bv=False,
                compute_c3_inv=True,
                compute_mod3=(wlabel == "W1"),
                compute_vaughan_terms=True,
                w_moments=wmoms,
            )
            inv_bv[(N, wlabel)] = evaluate_m5_invent(
                N, U, Y, wfn, w0, tbl,
                use_bv=True,
            )

    # Print P1 table
    print("\n--- P1: Prime Diagonal D_Lambda, Formula Ratio, and D_T / D_Lambda ---")
    p1_bounds = {
        (65536, "W1"): (102.0, 114.0), (65536, "W2"): (42.5, 48.0),
        (70046, "W1"): (104.0, 117.0), (70046, "W2"): (43.5, 49.0),
        (90090, "W1"): (37.0, 42.5),   (90090, "W2"): (15.5, 18.0),
        (120026, "W1"): (123.0, 138.0), (120026, "W2"): (50.5, 57.0),
    }
    p1_pass = 0
    p1_total = 0
    for wlabel in ["W1", "W2"]:
        for N in HELDOUT_CENTERS:
            r = inv_res[(N, wlabel)]
            nv = r["norm_v"]
            dl = r["D_lam"] / nv
            dp = r["D_lam_pred"] / nv
            rat = r["D_lam"] / r["D_lam_pred"]
            dt_dl = r["D_T"] / r["D_lam"]
            lo, hi = p1_bounds[(N, wlabel)]
            dt_lo, dt_hi = (0.45, 0.95) if N == 90090 else (0.06, 0.16)
            ok1 = (0.97 <= rat <= 1.03)
            ok2 = (lo <= dl <= hi)
            ok3 = (dt_lo <= dt_dl <= dt_hi)
            p1_pass += int(ok1) + int(ok2) + int(ok3)
            p1_total += 3
            print(f"  {N:6d} {wlabel}: D_L/(N/L)^2={dl:7.3f} (pred={dp:7.3f}, box=[{lo},{hi}] {ok2}), "
                  f"D_L/pred={rat:.4f} ({ok1}), D_T/D_L={dt_dl:.4f} (box=[{dt_lo},{dt_hi}] {ok3})")
    for wlabel in ["W1", "W2"]:
        d90 = inv_res[(90090, wlabel)]["D_lam"] / inv_res[(90090, wlabel)]["norm_v"]
        d65 = inv_res[(65536, wlabel)]["D_lam"] / inv_res[(65536, wlabel)]["norm_v"]
        d70 = inv_res[(70046, wlabel)]["D_lam"] / inv_res[(70046, wlabel)]["norm_v"]
        d120 = inv_res[(120026, wlabel)]["D_lam"] / inv_res[(120026, wlabel)]["norm_v"]
        ord_ok = (d90 < 0.40 * d65) and (d65 < d70) and (d70 < d120)
        p1_pass += int(ord_ok)
        p1_total += 1
        print(f"  Ordering ({wlabel}): {d90:.2f} < 0.40*{d65:.2f}={0.40*d65:.2f} & {d65:.2f} < {d70:.2f} < {d120:.2f} -> {ord_ok}")
    print(f"  ==> P1 SCORE: {p1_pass}/{p1_total}")

    # Print P2 table
    print("\n--- P2: V_g^cent / D Dichotomy, Bad-Modulus Share, (log 2)-Quantization, Mod-3 Bias ---")
    p2_vbounds = {
        (65536, "W1"): (55.0, 85.0),  (65536, "W2"): (22.0, 36.0),
        (70046, "W1"): (56.0, 87.0),  (70046, "W2"): (23.0, 37.0),
        (90090, "W1"): (90.0, 175.0), (90090, "W2"): (36.0, 75.0),
        (120026, "W1"): (67.0, 105.0), (120026, "W2"): (27.0, 44.0),
    }
    p2_pass = 0
    p2_total = 0
    for wlabel in ["W1", "W2"]:
        for N in HELDOUT_CENTERS:
            r = inv_res[(N, wlabel)]
            nv = r["norm_v"]
            vn = r["V_all"] / nv
            vd = r["V_all"] / r["D_all"]
            vb = r["V_bad"] / r["V_all"]
            vlo, vhi = p2_vbounds[(N, wlabel)]
            vd_lo, vd_hi = (1.35, 2.50) if N == 90090 else (0.48, 0.68)
            vb_lo, vb_hi = (0.16, 0.36) if N == 90090 else (0.02, 0.08)
            ok1 = (vd_lo <= vd <= vd_hi)
            ok2 = (vb_lo <= vb <= vb_hi)
            ok3 = (vlo <= vn <= vhi)
            p2_pass += int(ok1) + int(ok2) + int(ok3)
            p2_total += 3
            print(f"  {N:6d} {wlabel}: V/(N/L)^2={vn:7.3f} ([{vlo},{vhi}] {ok3}), "
                  f"V/D={vd:.4f} ([{vd_lo},{vd_hi}] {ok1}), V_bad/V={vb:.4f} ([{vb_lo},{vb_hi}] {ok2})")
    # Exact (log 2)-quantization on 65536, W1
    r65 = inv_res[(65536, "W1")]
    q_exp = {512: -11, 1024: -9, 2048: -9, 4096: -7}
    for jv, ev in q_exp.items():
        got = r65[f"Ig_{jv}_over_ln2"]
        err = abs(got - ev) * math.log(2.0)
        ok = (err < 1e-11)
        p2_pass += int(ok)
        p2_total += 1
        print(f"  65536 (log 2)-quant: I_g({jv})/log(2) = {got:+.12f} (exp {ev:+d}, |err|={err:.2e}) -> {ok}")
    # Mod-3 bias sign on 65536, 70046, 120026 (W1)
    for N in [65536, 70046, 120026]:
        r = inv_res[(N, "W1")]
        d3_cop = r["Delta3_cop"]
        d3_all = r["Delta3_all"]
        ok = (0.03 <= d3_cop <= 0.40)
        p2_pass += int(ok)
        p2_total += 1
        print(f"  Mod-3 bias {N:6d} (W1): Delta3_cop={d3_cop:+.5f}, Delta3_all={d3_all:+.5f} (box=[+0.03,+0.40]) -> {ok}")
    print(f"  ==> P2 SCORE: {p2_pass}/{p2_total}")

    # Print P3 table
    print("\n--- P3: Liouville Twist (w_-), U-Rough Twist (w_evil^(U)), CS Wall & Echo Gap ---")
    p3_pass = 0
    p3_total = 0
    for wlabel in ["W1", "W2"]:
        for N in HELDOUT_CENTERS:
            r = inv_res[(N, wlabel)]
            nv = r["norm_v"]
            ol = r["O_lam"] / nv
            oc = r["O_chi"] / nv
            id_ok = (r["id_lam_err"] < 1e-8)
            lb_ok = (r["V_lam"] >= r["cs_lb_lam"] - 1e-9)
            ol_ok = (ol > 0.0)
            oc_ok = (oc > 0.0)
            gcc_rat = r["G_CC_lam"] / r["G_LL"]
            cs_n = r["cs_lb_lam"] / nv
            v_sep = r["V_lam"] / r["V_all"]
            if N == 90090:
                g_lo, g_hi = (0.25, 0.60) if wlabel == "W1" else (0.20, 0.55)
                c_lo, c_hi = (22.0, 95.0) if wlabel == "W1" else (6.0, 28.0)
                s_lo, s_hi = (0.80, 1.55)
            else:
                g_lo, g_hi = (-0.08, 0.18) if wlabel == "W1" else (-0.05, 0.10)
                c_lo, c_hi = (7.0, 13.0) if wlabel == "W1" else (2.0, 3.4)
                s_lo, s_hi = (2.8, 5.5) if wlabel == "W1" else (2.5, 5.0)
            g_ok = (g_lo <= gcc_rat <= g_hi)
            c_ok = (c_lo <= cs_n <= c_hi)
            s_ok = (s_lo <= v_sep <= s_hi)
            p3_pass += int(ol_ok) + int(oc_ok) + int(lb_ok) + int(id_ok) + int(g_ok) + int(c_ok) + int(s_ok)
            p3_total += 7
            print(f"  {N:6d} {wlabel}: O_lam={ol:7.2f}({ol_ok}), O_chi={oc:6.2f}({oc_ok}), id_err={r['id_lam_err']:.1e}({id_ok}), "
                  f"G_CClam/G_LL={gcc_rat:+.4f}([{g_lo},{g_hi}] {g_ok}), CS_LB={cs_n:6.2f}([{c_lo},{c_hi}] {c_ok}), "
                  f"V_lam/V={v_sep:.3f}([{s_lo},{s_hi}] {s_ok})")
    print(f"  ==> P3 SCORE: {p3_pass}/{p3_total}")

    # Print P4 table
    print("\n--- P4: Barban-Vehov Smoothed M5 (U1=U, U2=U^2) Diagonal Collapse & Amplified Parity ---")
    p4_pass = 0
    p4_total = 0
    for wlabel in ["W1", "W2"]:
        for N in HELDOUT_CENTERS:
            rs = inv_res[(N, wlabel)]
            rb = inv_bv[(N, wlabel)]
            dl_r = rb["D_lam"] / rs["D_lam"]
            dt_r = rb["D_T"] / rs["D_T"]
            v_r = rb["V_all"] / rs["V_all"]
            sep_s = rs["V_lam"] / rs["V_all"]
            sep_b = rb["V_lam"] / rb["V_all"]
            if N != 90090:
                ok_dl = (0.16 <= dl_r <= 0.28)
                ok_dt = (0.015 <= dt_r <= 0.060)
                ok_v = (0.10 <= v_r <= 0.27)
                p4_pass += int(ok_dl) + int(ok_dt) + int(ok_v)
                p4_total += 3
                extra = ""
                if wlabel == "W1":
                    ok_amp = (4.5 <= sep_b <= 9.5) and (sep_b > sep_s)
                    p4_pass += int(ok_amp)
                    p4_total += 1
                    extra = f", sep: {sep_s:.2f}->{sep_b:.2f} ([4.5,9.5] & inc: {ok_amp})"
                print(f"  {N:6d} {wlabel}: D_L_r={dl_r:.4f}({ok_dl}), D_T_r={dt_r:.4f}({ok_dt}), V_r={v_r:.4f}({ok_v}){extra}")
            else:
                ok_dt = (0.010 <= dt_r <= 0.060)
                ok_v = (0.35 <= v_r <= 0.85)
                p4_pass += int(ok_dt) + int(ok_v)
                p4_total += 2
                print(f"  {N:6d} {wlabel}: D_L_r={dl_r:.4f}, D_T_r={dt_r:.4f}({ok_dt}), V_r={v_r:.4f}({ok_v}), sep: {sep_s:.2f}->{sep_b:.2f}")
    print(f"  ==> P4 SCORE: {p4_pass}/{p4_total}")

    # Print P5 table
    print("\n--- P5: Exact M5-Invisible C3 Variant II Construction on All 4 Held-Out Centers ---")
    p5_pass = 0
    p5_total = 0
    for wlabel in ["W1", "W2"]:
        for N in HELDOUT_CENTERS:
            r = inv_res[(N, wlabel)]
            req_ratio = 1.5 if N == 90090 else 5.0
            ok_rat = (r["S_inv_ratio"] >= req_ratio)
            ok_gll = (r["c3_G_LL"] == 0.0)
            ok_dt = (r["c3_max_dT"] == 0.0)
            ok_dig = (r["c3_max_dIg"] == 0.0)
            ok_dv = (r["c3_dV"] < 1e-10)
            ok_dgcc = (r["c3_dG_CC_err"] < 1e-10)
            ok_dgcc_pair = (r["c3_dG_CC_pair_err"] < 1e-10)
            if wlabel == "W1":
                p5_pass += int(ok_rat)
                p5_total += 1
            p5_pass += int(ok_gll) + int(ok_dt) + int(ok_dig) + int(ok_dv) + int(ok_dgcc_pair)
            p5_total += 5
            print(f"  {N:6d} {wlabel}: |P_rem|={int(r['n_P_rem']):4d}, |S_inv|={int(r['n_S_inv']):5d} (ratio={r['S_inv_ratio']:.2f}>={req_ratio} {ok_rat}) | "
                  f"G_L_c3={r['c3_G_LL']:.1e}, dT={r['c3_max_dT']:.1e}, dIg={r['c3_max_dIg']:.1e}, "
                  f"dV={r['c3_dV']:.1e}, dGCC_sep={r['c3_dG_CC_err']:.1e}, dGCC_pair={r['c3_dG_CC_pair_err']:.1e}")
    print(f"  ==> P5 SCORE: {p5_pass}/{p5_total}")

    # -----------------------------------------------------------------------
    # PART 2C: UNBLINDING target.md §4.3 FROZEN SCHEDULE (Regime S, U=floor(N^0.22))
    # -----------------------------------------------------------------------
    print("\n" + "=" * 88)
    print("PART 2C: UNBLINDING 4 HELD-OUT LARGE CENTERS — target.md §4.3 SCHEDULE (Regime S W_{0.1})")
    print("Schedule: U = floor(N^0.22) in {11, 11, 12, 13}, Y = floor(N^0.55), W_{delta=0.1} (W0=0.4)")
    print("=" * 88)
    tp_pass = 0
    tp_total = 0
    t_held: Dict[int, Dict[str, float]] = {}
    for N in HELDOUT_CENTERS:
        U = int(N ** 0.22)
        Y = int(N ** 0.55)
        rt = evaluate_m5_target_edge_weights(N, U, Y, w_bump_delta01, w_d01_moms, tbl)
        t_held[N] = rt
        sn = exact_S_N(N, U, tbl)
        u = rt["unit"]
        nv = rt["norm_v"]
        bal = (rt["G_CC_t"] + rt["bias"]) / u
        e22 = abs(rt["G_22"] - rt["M_22"]) / u
        kcs_rat = (rt["K_CS"] / (rt["L"] ** 2)) / rt["c_cs_th"]
        vbad_sh = rt["V_bad_t"] / rt["V_all_t"]

        # T-P1 checks
        ok_id = (rt["id_err_t"] < 1e-10 and rt["max_del_err"] < 1e-10 and rt["max_m1_w"] == 0.0)
        ok_bal = (0.80 <= bal <= 1.25)
        ok_e22 = (e22 <= 0.15)
        # T-P2 checks
        ok_kcs = (0.97 <= kcs_rat <= 1.03)
        if N == 90090:
            ok_sn = (sn == Fraction(1))
            ok_vd = (rt["V_all_t"] > rt["D_all"])
            ok_vb = (vbad_sh >= 0.25)
            ok_sign = (rt["bias"] < 0.0)
        else:
            exp_sn = Fraction(-1, 60) if U == 11 else Fraction(-1, 10)
            ok_sn = (sn == exp_sn)
            ok_vd = (rt["V_all_t"] < rt["D_all"])
            ok_vb = (vbad_sh <= 0.12)
            ok_sign = (rt["bias"] > 0.0)  # SIGN FLIP TO POSITIVE!
        tp_pass += int(ok_id) + int(ok_bal) + int(ok_e22) + int(ok_kcs) + int(ok_sn) + int(ok_vd) + int(ok_vb) + int(ok_sign)
        tp_total += 8

        print(f"  N={N:6d} (U={U:2d}, S_N={str(sn):>5}): id/del/m1={ok_id} (err={rt['id_err_t']:.1e}, m1={rt['max_m1_w']:.1e})")
        print(f"    T-P1: (GCC+B)/u={bal:+.4f} ([0.80,1.25] {ok_bal}), |G22-M22|/u={e22:.4f} (<=0.15 {ok_e22})")
        print(f"    T-P2: K_CS/c_CS={kcs_rat:.4f} (+/-3% {ok_kcs}), S_N={sn}({ok_sn}), V_all={rt['V_all_t']/nv:.2f} vs D={rt['D_all']/nv:.2f} ({ok_vd}), "
              f"V_bad/V={vbad_sh:.4f}({ok_vb}), Bias/u={rt['bias']/u:+.4f} (sign_ok={ok_sign})")
        if N != 90090:
            # T-P3.4, T-P4, T-P5
            ok_wm_kill = (rt["G_LL_m"] / u <= 0.005) and ((rt["G_CC_m"] + rt["bias"]) / u >= 0.85)
            ok_we_kill = (rt["G_LL_e"] / u <= 0.005) and ((rt["G_CC_e"] + rt["bias"]) / u >= 1.25)
            vcop_n = rt["V_cop_t"] / nv
            cs_u = rt["CS_cop_over_unit"]
            ok_p4_v = (10.0 <= vcop_n <= 30.0)
            ok_p4_cs = (2.0 <= cs_u <= 4.0)
            ok_p5_m = (rt["rho_m"] >= 3.0)
            ok_p5_e = (rt["rho_e"] >= 3.5)
            tp_pass += int(ok_wm_kill) + int(ok_we_kill) + int(ok_p4_v) + int(ok_p4_cs) + int(ok_p5_m) + int(ok_p5_e)
            tp_total += 6
            print(f"    T-P3.4: w_- G_LL/u={rt['G_LL_m']/u:.5f} (r_P={rt['G_P1_m']:.1f}), bal={((rt['G_CC_m']+rt['bias'])/u):+.3f}({ok_wm_kill}) | "
                  f"w_evil G_LL/u={rt['G_LL_e']/u:.5f} (r_P={rt['G_P1_e']:.1f}), bal={((rt['G_CC_e']+rt['bias'])/u):+.3f}({ok_we_kill})")
            print(f"    T-P4: V_cop/(N/L)^2={vcop_n:.2f} ([10,30] {ok_p4_v}), CS_cop/u={cs_u:.3f} ([2,4] {ok_p4_cs})")
            print(f"    T-P5: rho_w-={rt['rho_m']:.3f} (>=3.0 {ok_p5_m}), rho_wevil={rt['rho_e']:.3f} (>=3.5 {ok_p5_e})")
        else:
            print(f"    T-P3.2(90090): G_CC/u={rt['G_CC_t']/u:.3f} (>1.7 {rt['G_CC_t']/u > 1.7}), "
                  f"V_uncent/V_all={rt['V_uncent_t']/rt['V_all_t']:.3f} (>2.0 {rt['V_uncent_t']/rt['V_all_t'] > 2.0})")
    print(f"  ==> target.md §4.3 T-P1..T-P5 SCORE (excl. INJ checks): {tp_pass}/{tp_total}")

    # -----------------------------------------------------------------------
    # PART 3: 4 EXPLICIT FAILURE INJECTIONS (INJ-1 to INJ-4)
    # -----------------------------------------------------------------------
    print("\n" + "=" * 88)
    print("PART 3: 4 EXPLICIT FAILURE INJECTIONS (INJ-1 TO INJ-4)")
    print("=" * 88)

    # INJ-1: Include m=1 in I_g(n) under W=1 -> breaks M5 identity by EXACTLY +G_1(Lambda_B, g)
    #        and prime-pair deletion invariance I_{g_del} == I_g FAILS!
    print("\n[INJ-1] m=1 Prime-Power Leakage (include m=1 in I_g under W=1):")
    inj1_ok = True
    for N in [128, 2038, 4096, 65536, 120026]:
        U = int(N ** 0.20)
        Y = int(N ** 0.55)
        n_lo = Y + 1
        n_hi = (N - 1) // (U + 1)
        m_hi = (N - 1) // (Y + 1)
        aU = tbl.build_aU(U, N)
        lam_vm = tbl.lam_vm
        is_prime = tbl.is_prime
        T = [0.0] * N
        for r in range(n_lo, n_hi + 1):
            lr = lam_vm[r]
            if lr:
                for m in range(U + 1, (N - 1) // r + 1):
                    am = aU[m]
                    if am:
                        T[m * r] -= am * lr
        C = [lam_vm[x] - T[x] for x in range(N)]
        g = [lam_vm[x] + C[x] for x in range(N)]
        g_del = [0.0 if (is_prime[x] and is_prime[N - x]) else g[x] for x in range(N)]
        G_LL = sum(lam_vm[x] * lam_vm[N - x] for x in range(1, N))
        G_CC = sum(C[x] * C[N - x] for x in range(1, N))
        d_w = [float(tbl.mu[d]) for d in range(U + 1)]
        B = build_B_array(N, U, n_lo, n_hi, 1.0, tbl, d_w)
        # Compute I_g (clean), I_g_inj1 (with m=1), I_gdel_clean, I_gdel_inj1
        Ig_clean = [0.0] * (n_hi + 1)
        Ig_del_clean = [0.0] * (n_hi + 1)
        for m in range(U + 1, m_hi + 1):
            am = aU[m]
            if not am:
                continue
            for n in range(n_lo, min(n_hi, (N - 1) // m) + 1):
                y = N - m * n
                Ig_clean[n] += am * g[y]
                Ig_del_clean[n] += am * g_del[y]
        Ig_inj1 = [0.0] * (n_hi + 1)
        Ig_del_inj1 = [0.0] * (n_hi + 1)
        for n in range(n_lo, n_hi + 1):
            Ig_inj1[n] = Ig_clean[n] + g[N - n]          # a_U(1) = +1
            Ig_del_inj1[n] = Ig_del_clean[n] + g_del[N - n]
        rhs_inj1 = G_CC - sum(lam_vm[n] * B[n] for n in range(n_lo, n_hi + 1)) \
                   - sum(lam_vm[n] * (Ig_inj1[n] - B[n]) for n in range(n_lo, n_hi + 1))
        actual_break = G_LL - rhs_inj1
        expected_break = sum(lam_vm[n] * g[N - n] for n in range(n_lo, n_hi + 1))
        match_err = abs(actual_break - expected_break)
        max_del_clean = max(abs(Ig_del_clean[n] - Ig_clean[n]) for n in range(n_lo, n_hi + 1))
        max_del_inj1 = max(abs(Ig_del_inj1[n] - Ig_inj1[n]) for n in range(n_lo, n_hi + 1))
        n_del_broken = sum(1 for n in range(n_lo, n_hi + 1) if abs(Ig_del_inj1[n] - Ig_inj1[n]) > 1e-12)
        ok = (match_err < 1e-9) and (abs(actual_break) > 10.0) and (max_del_clean == 0.0) and (max_del_inj1 > 1.0)
        inj1_ok = inj1_ok and ok
        print(f"  N={N:6d} (U={U:2d}): break={actual_break:10.3f} vs G1(L_B,g)={expected_break:10.3f} (diff={match_err:.1e}) | "
              f"del_clean={max_del_clean:.1e}, del_inj1_max={max_del_inj1:.3f} ({n_del_broken} primes broken) | CAUGHT={ok}")
    print(f"  ==> INJ-1 CAUGHT: {inj1_ok}")

    # INJ-2: Wrong Totient Factorization phi(dn) -> phi(d)*phi(n)
    print("\n[INJ-2] Wrong Totient Factorization phi(dn) -> phi(d)*phi(n):")
    exact_81 = exact_B_factor(4096, 7, 81, tbl)
    wrong_81 = exact_S_N(4096, 7, tbl)
    ok_81 = (exact_81 == Fraction(1, 4)) and (wrong_81 == Fraction(1, 12)) and (exact_81 != wrong_81)
    print(f"  4096, U=7, n=81: exact={exact_81} vs wrong_phi={wrong_81} (diff={wrong_81 - exact_81}) | CAUGHT={ok_81}")
    inj2_odd_ok = True
    for N_odd in [95, 105, 121]:
        rt_odd = evaluate_m5_target_edge_weights(N_odd, 2, int(N_odd ** 0.55), w_bump_delta01, w_d01_moms, tbl)
        # Check exact Fraction on even prime powers 2^k in band
        n_lo = int(N_odd ** 0.55) + 1
        n_hi = (N_odd - 1) // 3
        p2s = [n for n in range(n_lo, n_hi + 1) if (n & (n - 1)) == 0]
        frac_exact = [exact_B_factor(N_odd, 2, n, tbl) for n in p2s]
        frac_wrong = [exact_S_N(N_odd, 2, tbl) for _ in p2s]
        ok = (abs(rt_odd["bias"]) > 1.0) and (rt_odd["bias_wrong"] == 0.0) and all(a == Fraction(1, 2) and b == Fraction(0) for a, b in zip(frac_exact, frac_wrong))
        inj2_odd_ok = inj2_odd_ok and ok
        print(f"  Odd N={N_odd:3d}, U=2, n=2^k in {p2s}: exact={frac_exact} vs wrong={frac_wrong} | "
              f"Bias={rt_odd['bias']:+.4f} vs wrong_Bias={rt_odd['bias_wrong']:+.4f} (100% wiped!) | CAUGHT={ok}")
    inj2_held_ok = True
    for N in [65536, 70046, 120026]:
        rt = t_held[N]
        err_u = (rt["bias_wrong"] - rt["bias"]) / rt["unit"]
        ok = abs(err_u) > 1e-6
        inj2_held_ok = inj2_held_ok and ok
        print(f"  Held-out N={N:6d} (U={int(rt['U'])}): Bias/u={rt['bias']/rt['unit']:+.6f}, wrong/u={rt['bias_wrong']/rt['unit']:+.6f}, err/u={err_u:+.6f} | CAUGHT={ok}")
    print(f"  ==> INJ-2 CAUGHT: {ok_81 and inj2_odd_ok and inj2_held_ok}")

    # INJ-3: Fixed U Violation of FORBIDDEN_OPS
    print("\n[INJ-3] Fixed U Violation of FORBIDDEN_OPS:")
    print("  (A) Formal M_CC & (M_CC+Bias) at N = 2^40 (Y=N^0.55, W=1, normalized by S(N)*N):")
    inj3a_ok = True
    for U_val in [5, 10, 30, 1000, 5000]:
        fm = formal_M_CC_power_of_2(40, U_val, tbl)
        print(f"    U={U_val:4d}: M11/u={fm['M_11_u']:+8.3f}, -2M12/u={fm['M_12_u']:+8.3f}, M22/u={fm['M_22_u']:+7.3f} | "
              f"M_CC/u={fm['M_CC_u']:+7.3f}, Bias/u={fm['bias_u']:+7.3f}, TOTAL/u={fm['total_u']:+7.3f} (M_N={fm['M_NU']:+.5f})")
        if U_val in (10, 30):
            inj3a_ok = inj3a_ok and (fm["M_CC_u"] < 0.0) and (fm["total_u"] < 0.0)
        if U_val in (1000, 5000):
            inj3a_ok = inj3a_ok and (0.95 <= fm["total_u"] <= 1.05)
    print(f"  (B) Fixed U=4 scaling across N = 2038 -> 16384 -> 65536 -> 120026 (Y=floor(N^0.55), W=1):")
    d_u4_vals = []
    for N in [2038, 16384, 65536, 120026]:
        r = evaluate_m5_invent(N, 4, int(N ** 0.55), w_const1, 1.0, tbl)
        dn = r["D_all"] / r["norm_v"]
        vn = r["V_all"] / r["norm_v"]
        d_u4_vals.append(dn)
        print(f"    N={N:6d}, U=4: D_all/(N/L)^2 = {dn:8.3f}, D_lam/(N/L)^2 = {r['D_lam']/r['norm_v']:8.3f}, "
              f"D_T/(N/L)^2 = {r['D_T']/r['norm_v']:7.3f}, V_all/(N/L)^2 = {vn:8.3f}")
    inj3b_ok = all(d_u4_vals[i] < d_u4_vals[i + 1] for i in range(len(d_u4_vals) - 1))
    print(f"  (C) target.md T-P3.1 Fixed U=2 on held-out 65536, 70046, 120026 (W_{{0.1}}):")
    inj3c_ok = True
    for N in [65536, 70046, 120026]:
        rt2 = evaluate_m5_target_edge_weights(N, 2, int(N ** 0.55), w_bump_delta01, w_d01_moms, tbl)
        m_bal = (rt2["M_CC"] + rt2["bias"]) / rt2["unit"]
        d_n = rt2["D_all"] / rt2["norm_v"]
        ok = (m_bal > 4.0) and (d_n > 60.0)
        inj3c_ok = inj3c_ok and ok
        print(f"    N={N:6d}, U=2 (W_0.1): (M_CC+Bias)/u={m_bal:+7.3f} (>4.0), D_all/(N/L)^2={d_n:7.2f} (>60) | CAUGHT={ok}")
    print(f"  ==> INJ-3 CAUGHT: {inj3a_ok and inj3b_ok and inj3c_ok} (A={inj3a_ok}, B_monotone={inj3b_ok}, C={inj3c_ok})")

    # INJ-4: Un-centered Variance (B(n) := 0) & Broken Symmetry (W(t) = t)
    print("\n[INJ-4] Un-centered Variance (B(n) := 0) & Broken Window Symmetry (W(t) = t):")
    print("  (A) Drop B(n) := 0 on primorials 30030 and 90090:")
    inj4a_ok = True
    for N in [30030, 90090]:
        # Regime S (target.md schedule)
        U_t = int(N ** 0.22)
        Y = int(N ** 0.55)
        rt = t_held[N] if N in t_held else evaluate_m5_target_edge_weights(N, U_t, Y, w_bump_delta01, w_d01_moms, tbl)
        nv = rt["norm_v"]
        ratio_s = rt["V_uncent_t"] / rt["V_all_t"]
        # invent.md W1 schedule
        U_i = int(N ** 0.20)
        ri = inv_res[(N, "W1")] if (N, "W1") in inv_res else evaluate_m5_invent(N, U_i, Y, w_const1, 1.0, tbl)
        ratio_w1 = ri["V_uncent"] / ri["V_all"]
        ok = (ratio_s > 2.0) and (ratio_w1 > 1.5)
        inj4a_ok = inj4a_ok and ok
        print(f"    N={N:5d} | W_0.1 (U={U_t:2d}): V_cent={rt['V_all_t']/nv:7.2f} -> V_uncent={rt['V_uncent_t']/nv:7.2f} ({ratio_s:.3f}x), G_CC/u={rt['G_CC_t']/rt['unit']:.3f}")
        print(f"            | W_1   (U={U_i:2d}): V_cent={ri['V_all']/nv:7.2f} -> V_uncent={ri['V_uncent']/nv:7.2f} ({ratio_w1:.3f}x)")
    print("  (B) Break window symmetry W(t) = t (so W(t) != W(1-t)) -> M5 identity G_W(L,L) - G_W(C,C) == G_W(T,g) FAILS:")
    inj4b_ok = True
    for N in [2038, 4096, 65536, 90090]:
        U = int(N ** 0.20)
        Y = int(N ** 0.55)
        n_lo = Y + 1
        n_hi = (N - 1) // (U + 1)
        aU = tbl.build_aU(U, N)
        lam_vm = tbl.lam_vm
        T = [0.0] * N
        for r in range(n_lo, n_hi + 1):
            lr = lam_vm[r]
            if lr:
                for m in range(U + 1, (N - 1) // r + 1):
                    am = aU[m]
                    if am:
                        T[m * r] -= am * lr
        C = [lam_vm[x] - T[x] for x in range(N)]
        g = [lam_vm[x] + C[x] for x in range(N)]
        invN = 1.0 / N
        G_LL = sum((x * invN) * lam_vm[x] * lam_vm[N - x] for x in range(1, N))
        G_CC = sum((x * invN) * C[x] * C[N - x] for x in range(1, N))
        G_Tg = sum((x * invN) * T[x] * g[N - x] for x in range(1, N))
        G_Tg_rev = sum((1.0 - x * invN) * T[x] * g[N - x] for x in range(1, N))
        lhs_diff = G_LL - G_CC
        # Exact theoretical break: (G_LL - G_CC) - G_W(T,g) == 0.5 * (G_{W_rev}(T,g) - G_W(T,g))
        actual_break = lhs_diff - G_Tg
        theory_break = 0.5 * (G_Tg_rev - G_Tg)
        sym_err = abs(actual_break - theory_break)
        rel_break = abs(actual_break) / max(1.0, abs(G_LL))
        ok = (rel_break > 0.01) and (abs(actual_break) > 100.0) and (sym_err < 1e-8)
        inj4b_ok = inj4b_ok and ok
        print(f"    N={N:6d} (W(t)=t): G_LL-G_CC={lhs_diff:+12.3f} vs G_W(T,g)={G_Tg:+12.3f} | "
              f"break={actual_break:+12.3f} (rel={rel_break:.3f}, exact_theory_diff={sym_err:.1e}) | CAUGHT={ok}")
    print(f"  ==> INJ-4 CAUGHT: {inj4a_ok and inj4b_ok} (uncentered={inj4a_ok}, broken_sym={inj4b_ok})")

    # -----------------------------------------------------------------------
    # Hard Certificate Assertions & Runtime Summary
    # -----------------------------------------------------------------------
    # Part 1 exact rational/integer certificates
    for k, v in part1.items():
        if isinstance(v, bool):
            assert v, f"Part 1 certificate failed: {k}"
    # Held-out structural assertions (P1-P5 & Regime S sign-flip / adversary separation)
    for wlabel in ("W1", "W2"):
        for N in HELDOUT_CENTERS:
            r = inv_res[(N, wlabel)]
            assert 0.97 <= r["D_lam"] / r["D_lam_pred"] <= 1.03
            vd = r["V_all"] / r["D_all"]
            assert (1.35 <= vd <= 2.50) if N == 90090 else (0.48 <= vd <= 0.68)
            assert r["O_lam"] > 0.0 and r["O_chi"] > 0.0 and r["V_lam"] >= r["cs_lb_lam"]
    for jv, ev in ((512, -11), (1024, -9), (2048, -9), (4096, -7)):
        assert abs(inv_res[(65536, "W1")][f"Ig_{jv}_over_ln2"] - ev) < 1e-11
    for N in (65536, 70046, 120026):
        assert inv_res[(N, "W1")]["Delta3_cop"] > 0.03
        assert inv_bv[(N, "W1")]["V_lam"] / inv_bv[(N, "W1")]["V_all"] > inv_res[(N, "W1")]["V_lam"] / inv_res[(N, "W1")]["V_all"]
        assert t_held[N]["bias"] > 0.0 and t_held[N]["rho_m"] >= 3.0 and t_held[N]["rho_e"] >= 3.5
    assert t_held[90090]["bias"] < 0.0 and t_held[90090]["V_uncent_t"] / t_held[90090]["V_all_t"] > 2.0
    assert p5_pass == p5_total == 44
    # All 4 explicit failure injections caught
    assert inj1_ok, "INJ-1 failed"
    assert ok_81 and inj2_odd_ok and inj2_held_ok, "INJ-2 failed"
    assert inj3a_ok and inj3b_ok and inj3c_ok, "INJ-3 failed"
    assert inj4a_ok and inj4b_ok, "INJ-4 failed"

    gc.collect()
    elapsed = time.perf_counter() - t0
    print("\n" + "=" * 88)
    print(f"M5 CERTIFICATE OK | 16 centers + 7/7 exact certificates + 4/4 failure injections | Elapsed: {elapsed:.3f}s")
    print("=" * 88)


if __name__ == "__main__":
    main()
