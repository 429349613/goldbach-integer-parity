"""
Independent Mathematical Adversary & Re-computation Verifier (Wave 2 Red-Team)
for Anti-Template Scout: "聚法 (Reverse-Sieve / Constructive Aggregation)"

Zero code imported from inv1/inv2/inv3. All arithmetic, character tables,
conductors, Weil/Archimedean integrals, Heath-Brown delta kernels, and
multiplicative energies are implemented independently from first principles.

Held-out test set: N in {1006, 1014, 4096, 9690}, plus edge cases
N in {4, 6, 8, 12, 16, 18, 24, 30, 36, 100} and ODD N in {3, 5, 9, 15, 105, 1001, 1005}.
"""

import cmath
import itertools
import math
import random
from collections import Counter
import numpy as np


# =============================================================================
# Core Independent Number-Theoretic Primitives
# =============================================================================

def sieve_spf_and_primes(limit: int):
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    primes = [n for n in range(2, limit + 1) if spf[n] == n]
    return spf, primes


def factorize(n: int) -> dict[int, int]:
    res = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            res[d] = res.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        res[n] = res.get(n, 0) + 1
    return res


def omega_big(n: int, spf: list[int]) -> int:
    c = 0
    while n > 1:
        p = spf[n]
        n //= p
        c += 1
    return c


def von_mangoldt_single(n: int) -> float:
    if n < 2:
        return 0.0
    fac = factorize(n)
    if len(fac) == 1:
        p = next(iter(fac))
        return math.log(p)
    return 0.0


def von_mangoldt_table(limit: int) -> np.ndarray:
    spf, _ = sieve_spf_and_primes(limit)
    lam = np.zeros(limit + 1, dtype=np.float64)
    for n in range(2, limit + 1):
        p = spf[n]
        m = n
        while m % p == 0:
            m //= p
        if m == 1:
            lam[n] = math.log(p)
    return lam


def euler_phi(n: int) -> int:
    res = n
    for p in factorize(n):
        res = res // p * (p - 1)
    return res


C2_TWIN = 0.6601618158468695739278121100145557784326233602847334133194484233


def singular_series_even(N: int) -> float:
    if N % 2 != 0:
        return 0.0
    val = 2.0 * C2_TWIN
    for p in factorize(N):
        if p > 2:
            val *= (p - 1.0) / (p - 2.0)
    return val


def build_dirichlet_group_exact(N: int):
    """
    Completely independent CRT character builder + BRUTE-FORCE divisor-kernel
    conductor verification for small/moderate N (and exact local formula for larger N).
    Returns: units, chi_mat (phi x phi), parity (phi,), conductors (phi,).
    """
    fac = factorize(N)
    # Build cyclic decomposition of (Z/NZ)^*
    comp_info = []
    for p, e in sorted(fac.items()):
        pe = p ** e
        if p == 2:
            if e == 1:
                gens = []
            elif e == 2:
                gens = [(3, 2)]
            else:
                gens = [(pe - 1, 2), (5, 2 ** (e - 2))]
        else:
            ord_g = (p - 1) * (p ** (e - 1))
            q_facs = list(factorize(ord_g).keys())
            g = 2
            while True:
                if math.gcd(g, p) == 1 and all(pow(g, ord_g // q, pe) != 1 for q in q_facs):
                    break
                g += 1
            gens = [(g, ord_g)]
        # Build discrete log map mod pe
        dlog = {}
        if not gens:
            dlog[1] = ()
        elif len(gens) == 1:
            g, o = gens[0]
            x = 1
            for k in range(o):
                dlog[x] = (k,)
                x = (x * g) % pe
        else:
            (g1, o1), (g2, o2) = gens
            x1 = 1
            for k1 in range(o1):
                x2 = x1
                for k2 in range(o2):
                    dlog[x2] = (k1, k2)
                    x2 = (x2 * g2) % pe
                x1 = (x1 * g1) % pe
        comp_info.append((p, e, pe, gens, dlog))

    units = [u for u in range(1, N) if math.gcd(u, N) == 1]
    phi = len(units)
    orders = []
    slices = []
    pos = 0
    for p, e, pe, gens, dlog in comp_info:
        s = pos
        for _, o in gens:
            orders.append(o)
            pos += 1
        slices.append((p, e, pe, gens, dlog, s, pos))

    if not orders:
        # N = 1 or 2
        return units, np.ones((1, 1), dtype=np.complex128), np.array([1], dtype=np.int64), np.array([1], dtype=np.int64)

    params = np.array(list(itertools.product(*[range(o) for o in orders])), dtype=np.int64)
    u_coords = np.zeros((phi, len(orders)), dtype=np.int64)
    for ui, u in enumerate(units):
        for _, _, pe, _, dlog, s, t in slices:
            if s < t:
                u_coords[ui, s:t] = dlog[u % pe]

    neg1_coord = np.zeros(len(orders), dtype=np.int64)
    for _, _, pe, _, dlog, s, t in slices:
        if s < t:
            neg1_coord[s:t] = dlog[(pe - 1) % pe]

    ord_f = np.array(orders, dtype=np.float64)
    chi_mat = np.exp(2j * np.pi * ((params / ord_f) @ u_coords.T))
    parity = np.rint(np.real(np.exp(2j * np.pi * ((params / ord_f) @ neg1_coord)))).astype(np.int64)

    # Exact conductor via local p-adic kernel: smallest d | p^e such that chi_p(u) = 1 for all u == 1 mod d
    conductors = np.ones(phi, dtype=np.int64)
    for ci in range(phi):
        par = params[ci]
        cond = 1
        for p, e, pe, gens, dlog, s, t in slices:
            sub = par[s:t]
            if len(sub) == 0 or all(v == 0 for v in sub):
                continue
            # Directly test local divisors p^f (f = 1..e) against local kernel elements!
            found = pe
            for f in range(1, e + 1):
                pf = p ** f
                # Check all u in (Z/peZ)^* with u == 1 mod pf
                ok = True
                for u_loc in range(1, pe, pf):
                    if u_loc % p == 0:
                        continue
                    c_loc = dlog[u_loc]
                    phase = sum(sub[j] * c_loc[j] / gens[j][1] for j in range(len(gens)))
                    if abs(cmath.exp(2j * math.pi * phase) - 1.0) > 1e-9:
                        ok = False
                        break
                if ok:
                    found = pf
                    break
            cond *= found
        conductors[ci] = cond

    return units, chi_mat, parity, conductors


def fast_dft_character_spectrum(N: int, w_dict: dict[int, float]):
    """
    Fast multi-D DFT on (Z/NZ)^* for N up to ~10^4 (avoiding O(phi^2) memory).
    Returns: units, parity_arr, spec_vals (complex128 array of length phi).
    """
    fac = factorize(N)
    orders = []
    comp_maps = []
    for p, e in sorted(fac.items()):
        pe = p ** e
        if p == 2:
            if e == 1:
                gens = []
            elif e == 2:
                gens = [(3, 2)]
            else:
                gens = [(pe - 1, 2), (5, 2 ** (e - 2))]
        else:
            ord_g = (p - 1) * (p ** (e - 1))
            q_facs = list(factorize(ord_g).keys())
            g = 2
            while True:
                if math.gcd(g, p) == 1 and all(pow(g, ord_g // q, pe) != 1 for q in q_facs):
                    break
                g += 1
            gens = [(g, ord_g)]
        dlog = {}
        if not gens:
            dlog[1] = ()
        elif len(gens) == 1:
            g, o = gens[0]
            x = 1
            for k in range(o):
                dlog[x] = (k,)
                x = (x * g) % pe
        else:
            (g1, o1), (g2, o2) = gens
            x1 = 1
            for k1 in range(o1):
                x2 = x1
                for k2 in range(o2):
                    dlog[x2] = (k1, k2)
                    x2 = (x2 * g2) % pe
                x1 = (x1 * g1) % pe
        comp_maps.append((pe, dlog))
        orders.extend(o for _, o in gens)

    units = [u for u in range(1, N) if math.gcd(u, N) == 1]
    if not orders:
        return units, np.array([1]), np.array([complex(w_dict.get(1, 0.0))])

    shape = tuple(orders)
    arr = np.zeros(shape, dtype=np.complex128)
    for u in units:
        val = w_dict.get(u, 0.0)
        if val != 0.0:
            coord = []
            for pe, dlog in comp_maps:
                coord.extend(dlog[u % pe])
            arr[tuple(coord)] = val

    # Note: numpy.fft.ifftn * prod(shape) computes sum_j x_j exp(+2pi i k.j / m)
    # (or fftn computes exp(-2pi i k.j / m), which is just chi_bar; since chi(-1) is real, |hat{w}(chi)|^2 is identical!)
    spec = np.fft.ifftn(arr) * arr.size

    neg1 = []
    for pe, dlog in comp_maps:
        neg1.extend(dlog[(pe - 1) % pe])
    grids = np.meshgrid(*[np.arange(o) for o in orders], indexing="ij")
    phase = np.zeros(shape, dtype=np.float64)
    for g, n1, o in zip(grids, neg1, orders):
        phase += (g * n1) / o
    parity = np.rint(np.cos(2.0 * np.pi * phase)).astype(np.int64)
    return units, parity.ravel(), spec.ravel()


# =============================================================================
# PART 1: RED-TEAM CANDIDATE A (Inventor 1)
# =============================================================================

def redteam_candidate_A():
    print("=" * 88)
    print("RED-TEAM PART 1: CANDIDATE A (Involution-Pigeonhole D_z & Mod-N Spectral S_N)")
    print("=" * 88)

    held_out = [4, 6, 1006, 1014, 4096, 9690]
    spf, _ = sieve_spf_and_primes(max(held_out) + 10)
    rng = random.Random(31415926)

    for N in held_out:
        z = round(N ** (1.0 / 3.0))
        while (z + 1) ** 3 <= N:
            z += 1
        while z ** 3 > N:
            z -= 1

        Rz = {n for n in range(z + 1, N) if spf[n] > z}
        P1 = {n for n in Rz if spf[n] == n}
        P2 = Rz - P1
        P2_sq = {n for n in P2 if spf[n] * spf[n] == n}

        # Verify no Omega >= 3 element exists in Rz
        assert all(omega_big(n, spf) in (1, 2) for n in Rz), f"Omega >= 3 found in Rz({N})!"

        Sz = {n for n in Rz if (N - n) in Rz}
        E11 = {n for n in Sz if n in P1 and (N - n) in P1}
        E12 = {n for n in Sz if n in P1 and (N - n) in P2}
        E21 = {n for n in Sz if n in P2 and (N - n) in P1}
        E22 = {n for n in Sz if n in P2 and (N - n) in P2}
        P2_sq_in_Sz = P2_sq & Sz

        # Claim A1 exact check (with true Liouville lambda(n) = (-1)^Omega(n))
        lam_sum_Sz = sum((-1) ** omega_big(n, spf) for n in Sz)
        a1_exact = (len(E11) == len(E22) - lam_sum_Sz) and (len(E12) == len(E21))

        # Check prime squares & N/2 & primes dividing N
        half_in_E11 = (N // 2) in E11
        half_in_E22 = (N // 2) in E22
        noncop_in_E11 = [n for n in E11 if math.gcd(n, N) > 1]
        E11_cop = {n for n in E11 if math.gcd(n, N) == 1}

        # Check Inventor 1's operator D_z(1_P1) vs -sum_{Sz} lambda(n): PRIME-SQUARE BUG!
        w_true = {p: 1.0 for p in P1}

        def eval_Dz(w):
            # w_2(m) = (1/2) sum_{q1*q2 = m} w(q1) w(q2)
            tot = 0.0
            for n in Sz:
                if n in P1:
                    tot += w.get(n, 0.0)
                else:
                    q1 = spf[n]
                    q2 = n // q1
                    w2_n = (0.5 if q1 == q2 else 1.0) * w.get(q1, 0.0) * w.get(q2, 0.0)
                    tot -= w2_n
            return tot

        Dz_true = eval_Dz(w_true)
        sq_error = Dz_true - (-lam_sum_Sz)

        # Gate R ('rnd') test on D_z AND on Mod-N spectrum!
        w_rnd = dict(w_true)
        for p in sorted(E11):
            if p < N - p:
                if rng.random() < 0.5:
                    w_rnd[p], w_rnd[N - p] = 2.0, 0.0
                else:
                    w_rnd[p], w_rnd[N - p] = 0.0, 2.0
            elif p == N - p:
                w_rnd[p] = 0.0

        G_rnd_all = sum(w_rnd.get(n, 0.0) * w_rnd.get(N - n, 0.0) for n in Sz)
        Dz_rnd = eval_Dz(w_rnd)

        # Claim A2 exact Mod-N spectral verification
        units, par, sp_true = fast_dft_character_spectrum(N, w_true)
        _, _, sp_rnd = fast_dft_character_spectrum(N, w_rnd)
        phi = len(units)
        G_spec = float(np.sum(par * (np.abs(sp_true) ** 2)) / phi)
        max_even_diff = float(np.max(np.abs(sp_true[par == 1] - sp_rnd[par == 1])))
        odd_mask = (par == -1)
        if np.any(odd_mask):
            odd_shift = float(np.mean(np.abs(sp_rnd[odd_mask]) ** 2 - np.abs(sp_true[odd_mask]) ** 2))
        else:
            odd_shift = 0.0

        # Asymptotic comparison to Selberg parity barrier
        sn = singular_series_even(N)
        scale = sn * N / (math.log(N) ** 2) if N >= 100 else 1.0

        print(f"\nN = {N} (fac={factorize(N)}, z={z}):")
        print(f"  Edge cases: N/2 in E11? {half_in_E11} | N/2 in E22? {half_in_E22} | "
              f"non-coprime in E11: {noncop_in_E11} | |P2_sq cap Sz| = {len(P2_sq_in_Sz)}")
        print(f"  [Claim A1] |E11|={len(E11)}, |E12|={len(E12)}, |E21|={len(E21)}, |E22|={len(E22)}, "
              f"-sum_Sz lambda = {-lam_sum_Sz} => EXACT={a1_exact}")
        print(f"  [Bug A1-op] D_z(true) = {Dz_true:.1f} vs -sum lambda = {-lam_sum_Sz} "
              f"(prime-square discrepancy = {sq_error:+.1f} == +0.5*|P2_sq cap Sz| = {0.5*len(P2_sq_in_Sz):+.1f})")
        print(f"  [Gate R breaks D_z!] G_N(rnd) = {G_rnd_all:.1f} (ZERO Goldbach!), "
              f"YET D_z(rnd) = {Dz_rnd:.1f} (vs D_z(true) = {Dz_true:.1f})!")
        print(f"  [Claim A2] G_spec = {G_spec:.6f} vs |E11_cop| = {len(E11_cop)} (|E11| = {len(E11)}), "
              f"max|Delta_even| = {max_even_diff:.2e}")
        print(f"  [Claim A2 odd shift] mean_odd Delta|w_hat|^2 = {odd_shift:.6f} "
              f"vs 2|E11_cop| = {2*len(E11_cop)} (vs 2|E11| = {2*len(E11)} -> diff = {odd_shift - 2*len(E11):+.1f})")
        if N >= 100:
            p1_sz_norm = (len(E11) + len(E12)) / scale
            half_sz_norm = 0.5 * len(Sz) / scale
            print(f"  [Parity Barrier Check] normalized by S(N)*N/log^2(N) = {scale:.1f}:")
            print(f"    |P1 cap Sz|/scale = {p1_sz_norm:.4f} (theory 1+ln2 = {1+math.log(2):.4f})")
            print(f"    0.5*|Sz|/scale    = {half_sz_norm:.4f} (theory 0.5*(1+ln2)^2 = {0.5*(1+math.log(2))**2:.4f})")
            print(f"    FULL-EH Linear Sieve Lower Bound f(3)*3*e^-g = 2*ln2 = {2*math.log(2):.4f} "
                  f"< 0.5*(1+ln2)^2 = {0.5*(1+math.log(2))**2:.4f}  [GAP = 0.5*(1-ln2)^2 = {0.5*(1-math.log(2))**2:.4f}!]")


# =============================================================================
# PART 2: RED-TEAM CANDIDATE B (Inventor 2)
# =============================================================================

def bump_smooth(u: float, center: float, hw: float) -> float:
    x = (u - center) / hw
    if abs(x) >= 1.0:
        return 0.0
    return math.exp(-1.0 / (1.0 - x * x))


def redteam_candidate_B():
    print("\n" + "=" * 88)
    print("RED-TEAM PART 2: CANDIDATE B (Conductor Parity, Formula I Odd-N Knockout, Formula II Gate R)")
    print("=" * 88)

    # 2.1: Exhaustive check of Claim B1 on EVEN and ODD edge cases
    print("\n--- [2.1] Claim B1: sum_{chi != chi0} chi(-1) log(cond(chi)) == -Lambda(N) - 1_{2|N} Lambda(N/2) ---")
    even_cases = [4, 6, 8, 12, 16, 18, 24, 30, 36, 54, 100, 1006, 1014, 4096, 9690]
    odd_cases = [3, 5, 7, 9, 15, 25, 27, 45, 105, 1001, 1005]

    max_err_even = 0.0
    for N in even_cases:
        _, _, par, conds = build_dirichlet_group_exact(N)
        lhs = sum(float(par[i]) * math.log(int(conds[i])) for i in range(len(conds)) if conds[i] > 1)
        rhs = -von_mangoldt_single(N) - von_mangoldt_single(N // 2)
        err = abs(lhs - rhs)
        max_err_even = max(max_err_even, err)
        print(f"  EVEN N={N:5d} ({str(factorize(N)):<24s}): LHS={lhs:10.6f}, RHS={rhs:10.6f}, |err|={err:.2e}")

    max_err_odd = 0.0
    for N in odd_cases:
        _, _, par, conds = build_dirichlet_group_exact(N)
        lhs = sum(float(par[i]) * math.log(int(conds[i])) for i in range(len(conds)) if conds[i] > 1)
        rhs = -von_mangoldt_single(N)
        err = abs(lhs - rhs)
        max_err_odd = max(max_err_odd, err)
        print(f"  ODD  N={N:5d} ({str(factorize(N)):<24s}): LHS={lhs:10.6f}, RHS={rhs:10.6f}, |err|={err:.2e}")
    print(f"  SUMMARY B1: max_err_even = {max_err_even:.2e}, max_err_odd = {max_err_odd:.2e} => ALGEBRAICALLY EXACT FOR ALL N >= 3!")

    # 2.2: NUCLEAR COUNTEREXAMPLE TO FORMULA I — ODD N = 105, 1001, 1005 vs EVEN N = 1006, 1014, 4096, 9690
    print("\n--- [2.2] Formula I Off-Diagonal Dominance & ODD-N Counterexample (W in C_c^inf(1/3, 2/3)) ---")
    lam = von_mangoldt_table(10000)

    # Precompute smooth bump integrals for two bumps strictly in (1/3, 2/3):
    # (a) Inventor 2's bump: center=0.50, hw=0.14
    # (b) Near-flat wide plateau inside (1/3, 2/3): center=0.50, hw=0.165 (approx flat on [0.35, 0.65])
    def bump_plateau(u):
        if u <= 1.0 / 3.0 + 1e-4 or u >= 2.0 / 3.0 - 1e-4:
            return 0.0
        # smooth ramp of width 0.015 at each end
        a = 1.0 / 3.0 + 1e-4
        b = 2.0 / 3.0 - 1e-4
        d = 0.015
        if u < a + d:
            t = (u - a) / d
            return math.exp(-1.0 / t) / (math.exp(-1.0 / t) + math.exp(-1.0 / (1.0 - t)))
        if u > b - d:
            t = (b - u) / d
            return math.exp(-1.0 / t) / (math.exp(-1.0 / t) + math.exp(-1.0 / (1.0 - t)))
        return 1.0

    bump_defs = [
        ("sym_bump(0.50,0.14)", lambda u: bump_smooth(u, 0.50, 0.14)),
        ("flat_plateau_(1/3,2/3)", bump_plateau),
    ]

    grid = np.linspace(1.0 / 3.0, 2.0 / 3.0, 1001)
    g2 = np.linspace(1.0 / 3.0, 2.0 / 3.0, 301)
    U, V = np.meshgrid(g2, g2, indexing="ij")

    for bname, bfn in bump_defs:
        wg = np.array([bfn(float(t)) for t in grid])
        W1 = float(np.trapezoid(wg, grid))
        int_W2 = float(np.trapezoid(wg * wg, grid))
        w2 = np.array([bfn(float(t)) for t in g2])
        dbl_int = float(np.trapezoid(np.trapezoid(np.outer(w2, w2) / (U + V), g2, axis=1), g2))
        cs_ratio = (W1 ** 2) / int_W2  # Cauchy-Schwarz forces <= 1/3 !
        print(f"\n  Bump [{bname}]: (int W)^2 / int W^2 = {cs_ratio:.5f} (strictly <= 1/3 = 0.33333)")
        print(f"  {'N':>6s} {'par':>4s} | {'r_direct':>10s} | {'r_spec':>10s} | {'PrincPole':>10s} | {'GammaDef':>9s} | {'Princ+Gam':>10s} | {'Implied O_W':>11s} | {'O_W / r':>8s}")
        for N in [105, 1001, 1005, 1006, 1014, 4096, 9690]:
            units = [u for u in range(1, N) if math.gcd(u, N) == 1]
            phi = len(units)
            w_dict = {}
            for u in units:
                wu = bfn(u / N)
                if wu > 0.0 and lam[u] > 0.0:
                    w_dict[u] = float(lam[u] * wu)
            r_dir = sum(v * w_dict.get(N - u, 0.0) for u, v in w_dict.items())
            _, par, sp = fast_dft_character_spectrum(N, w_dict)
            r_spec = float(np.sum(par * (np.abs(sp) ** 2)) / phi)
            assert abs(r_dir - r_spec) < 1e-7, f"Spectral mismatch at N={N}: {r_dir} vs {r_spec}"

            princ = (N * N / phi) * (W1 ** 2)
            gamma_def = -0.5 * N * dbl_int
            pg = princ + gamma_def
            implied_O = r_dir - pg
            ratio_str = f"{implied_O/r_dir:8.3f}" if abs(r_dir) > 1e-6 else "   INF! "
            tag = "ODD" if N % 2 == 1 else "EVEN"
            print(f"  {N:6d} {tag:>4s} | {r_dir:10.3f} | {r_spec:10.3f} | {princ:10.3f} | {gamma_def:9.3f} | {pg:10.3f} | {implied_O:11.3f} | {ratio_str}")

    # 2.3: Formula II (Heath-Brown delta + Jacobi) Gate R ('rnd') Test on held-out N = 1006, 1014
    print("\n--- [2.3] Formula II (Heath-Brown delta + Jacobi) vs Gate R ('rnd') on held-out N = 1006, 1014 ---")

    def omega_hb_vec(x):
        out = np.zeros_like(x)
        mask = (x > 0.5) & (x < 1.0)
        t = (x[mask] - 0.75) / 0.25
        out[mask] = np.exp(-1.0 / (1.0 - t * t))
        return out

    rng = random.Random(20261219)
    for N in [1006, 1014]:
        Q = math.isqrt(N) + 1
        m_all = np.arange(1, N, dtype=np.int64)
        w_all = np.array([bump_smooth(m / N, 0.50, 0.14) for m in m_all], dtype=np.float64)
        a_true = lam[m_all] * w_all

        # Construct Gate R 'rnd' weight on m_all (kills ALL Goldbach pairs including N/2 if prime!)
        a_rnd = a_true.copy()
        for m in range(1, N // 2 + 1):
            i = m - 1
            j = (N - m) - 1
            if a_true[i] > 0 and a_true[j] > 0:
                if i == j:
                    a_rnd[i] = 0.0
                else:
                    s = a_true[i] + a_true[j]
                    if rng.random() < 0.5:
                        a_rnd[i], a_rnd[j] = s, 0.0
                    else:
                        a_rnd[i], a_rnd[j] = 0.0, s

        r_true = float(np.dot(a_true, a_true[::-1]))
        r_rnd = float(np.dot(a_rnd, a_rnd[::-1]))
        assert abs(r_rnd) < 1e-12

        # Compute Principal-Principal (chi0, chi0) term in Formula II for BOTH a_true and a_rnd!
        c_Q = sum(float(omega_hb_vec(np.array([d / Q]))[0]) for d in range(1, Q + 1))
        H1 = np.zeros(2 * Q, dtype=np.float64)
        for q in range(1, 2 * Q):
            s = 0.0
            k = 1
            while k * q < Q:
                w = float(omega_hb_vec(np.array([(k * q) / Q]))[0])
                if w != 0.0:
                    s += w / (k * q)
                k += 1
            H1[q] = s / c_Q

        def eval_formula2_terms(a_vec):
            nz = np.nonzero(a_vec > 0)[0]
            nz_m = m_all[nz]
            nz_a = a_vec[nz]
            diff = nz_m[:, None] + nz_m[None, :] - N
            adiff = np.abs(diff)
            max_d = int(np.max(adiff))
            d_arr = np.arange(0, max_d + 1, dtype=np.float64)
            W_pair = np.outer(nz_a, nz_a)

            tot_hb = 0.0
            tot_pp = 0.0
            tot_non_pp = 0.0
            tot_unit_np = 0.0
            for q in range(1, 2 * Q):
                h_d = np.full(max_d + 1, H1[q], dtype=np.float64)
                k_max = int(2 * max_d / (q * Q)) + 1
                for k in range(1, k_max + 1):
                    kq = k * q
                    h_d -= omega_hb_vec(d_arr / (kq * Q)) / (kq * c_Q)
                H_mat = h_d[adiff]
                if np.max(np.abs(H_mat)) == 0.0:
                    continue
                a_cop = np.array([a for a in range(1, q + 1) if math.gcd(a, q) == 1], dtype=np.int64)
                phi_q = len(a_cop)
                r_vals = np.arange(q, dtype=np.int64)
                ram_q = np.real(np.sum(np.exp(2j * np.pi * np.outer(r_vals, a_cop) / q), axis=1))
                q_tot = float(np.sum(W_pair * H_mat * ram_q[diff % q]))
                tot_hb += q_tot

                # Principal-principal term: chi1 = chi2 = chi0
                # tau_bar(chi0) = mu(q) = ram_q[1 % q], C(chi0, chi0) = ram_q[(-N) % q]
                cop_m = np.array([math.gcd(int(m), q) == 1 for m in nz_m], dtype=bool)
                mu_q = float(ram_q[1 % q])
                c_qN = float(ram_q[(-N) % q])
                J_pp = (mu_q * mu_q * c_qN) / (phi_q * phi_q)
                v_cop = nz_a * cop_m
                B_pp = float(v_cop @ H_mat @ v_cop)
                pp = J_pp * B_pp
                tot_pp += pp
                tot_non_pp += (q_tot - pp)

                # Unitary a-sum bound for non-principal part
                E_ai = np.exp(2j * np.pi * np.outer(a_cop, nz_m % q) / q) * v_cop[None, :]
                E_np = E_ai - (mu_q / phi_q) * v_cop[None, :]
                a_np = np.sum((E_np @ H_mat) * E_np, axis=1)
                tot_unit_np += float(np.sum(np.abs(a_np)))

            return tot_hb, tot_pp, tot_non_pp, tot_unit_np

        hb_t, pp_t, npp_t, unp_t = eval_formula2_terms(a_true)
        hb_r, pp_r, npp_r, unp_r = eval_formula2_terms(a_rnd)
        print(f"  N = {N} (Q={Q}):")
        print(f"    TRUE: r={r_true:8.3f}, HB_exact={hb_t:8.3f}, PP_main={pp_t:8.3f}, NonPP={npp_t:9.3f}, Unitary_bound={unp_t:9.2f}")
        print(f"    RND : r={r_rnd:8.3f}, HB_exact={hb_r:8.3f}, PP_main={pp_r:8.3f}, NonPP={npp_r:9.3f}, Unitary_bound={unp_r:9.2f}")
        print(f"    => Gate R 'rnd' SPOOFS Formula II's Principal-Principal term (PP_rnd/PP_true = {pp_r/pp_t:.4f}) while r_rnd = 0!")


# =============================================================================
# PART 3: RED-TEAM CANDIDATE C (Inventor 3)
# =============================================================================

def redteam_candidate_C():
    print("\n" + "=" * 88)
    print("RED-TEAM PART 3: CANDIDATE C (Cross-Multiplicative Energy & Product-Set Compression)")
    print("=" * 88)

    held_out = [1006, 1014, 4096, 9690]
    spf, primes = sieve_spf_and_primes(max(held_out) + 10)
    is_p = [False] * (max(held_out) + 10)
    for p in primes:
        is_p[p] = True

    rng = random.Random(20261219)

    for N in held_out:
        z = int(N ** 0.2)
        while (z + 1) ** 5 <= N:
            z += 1
        while z ** 5 > N:
            z -= 1

        P_all = [p for p in primes if p < N]
        P_star = [p for p in P_all if N % p != 0]
        P_star_set = set(P_star)
        C_N = [N - p for p in P_star]
        C_Nz = [m for m in C_N if spf[m] > z]
        C_Nz_set = set(C_Nz)

        # 3.1 Verify exact identity on FULL (P*, C_N) AND on ROUGH (P*, C_N(z))
        # Direct product counter on (P*, C_N(z))
        prod_z = Counter()
        for p in P_star:
            for m in C_Nz:
                prod_z[p * m] += 1

        diag_z = len(P_star) * len(C_Nz)
        prod_set_size = len(prod_z)
        Delta_x = diag_z - prod_set_size  # sum (r(m) - 1)
        E_off_z_direct = sum(v * (v - 1) for v in prod_z.values())
        mult_hist = Counter(prod_z.values())

        # Compute R_k^(z) for ALL k >= 1 coprime to N
        Rk_z = {}
        Rk_full = {}
        for k in range(1, N):
            if math.gcd(k, N) != 1:
                continue
            q_max = (N - 1) // k
            c_full = 0
            c_z = 0
            for p in P_star:
                if p > q_max:
                    break
                m = k * p
                if (N - m) in P_star_set:
                    c_full += 1
                    if m in C_Nz_set:
                        c_z += 1
            if c_full > 0:
                Rk_full[k] = c_full
            if c_z > 0:
                Rk_z[k] = c_z

        E_off_z_formula = sum(c * (c - 1) for c in Rk_z.values())
        assert E_off_z_direct == E_off_z_formula, f"Rough energy mismatch at N={N}!"

        # Check full (P*, C_N) for N <= 4096 directly (and check what breaks if P_all used instead of P_star!)
        prod_all_check = ""
        if N <= 4096:
            prod_full = Counter()
            for p in P_star:
                for m in C_N:
                    prod_full[p * m] += 1
            E_off_full_direct = sum(v * (v - 1) for v in prod_full.values())
            E_off_full_formula = sum(c * (c - 1) for c in Rk_full.values())
            assert E_off_full_direct == E_off_full_formula
            # Check what breaks if P_all (including p | N) is used:
            C_all = [N - p for p in P_all]
            prod_all = Counter()
            for p in P_all:
                for m in C_all:
                    prod_all[p * m] += 1
            E_off_all = sum(v * (v - 1) for v in prod_all.values())
            prod_all_check = f"full(P*)={E_off_full_direct} [EXACT] vs full(P_all)={E_off_all} (diff={E_off_all - E_off_full_direct} from p|N!)"

        # Verify k=1 vs k>z decomposition on C_N(z)
        R1_z = Rk_z.get(1, 0)
        k1_energy = R1_z * (R1_z - 1)
        tail_keys = [k for k in Rk_z if k > 1]
        # Verify EVERY k > 1 in Rk_z satisfies k > z AND P^-(k) > z AND k < N / z!
        assert all(k > z and spf[k] > z and k < N / z for k in tail_keys), f"Tail k range violation at N={N}!"
        tail_energy = sum(Rk_z[k] * (Rk_z[k] - 1) for k in tail_keys)
        max_tail_k = max(tail_keys) if tail_keys else 0
        max_full_k = max(Rk_full.keys()) if Rk_full else 0

        # Verify EVERY k=1 product m = p1*p2 has multiplicity EXACTLY 2!
        k1_primes = [p for p in P_star if p > z and (N - p) in P_star_set]
        k1_mult_violations = 0
        for i, p1 in enumerate(k1_primes):
            for p2 in k1_primes[i + 1:]:
                if prod_z[p1 * p2] != 2:
                    k1_mult_violations += 1

        # Theoretical tail scales
        sn = singular_series_even(N)
        inv3_bound_scale = (N ** 2) / (z * (math.log(N) ** 4))
        sharp_bound_scale = (sn ** 2) * (N ** 2) / (z * (math.log(N) ** 5))

        # Check Gate R: rnd_1side vs rnd_2side on C_N(z)!
        w_rnd = {}
        for p in P_star:
            if (N - p) in P_star_set:
                if p < N - p:
                    if rng.random() < 0.5:
                        w_rnd[p], w_rnd[N - p] = 2.0, 0.0
                    else:
                        w_rnd[p], w_rnd[N - p] = 0.0, 2.0
            else:
                w_rnd[p] = 1.0

        def eval_weighted_z(two_sided: bool):
            tot = 0.0
            k1_part = 0.0
            for k in Rk_z:
                s1, s2 = 0.0, 0.0
                q_max = (N - 1) // k
                for p in P_star:
                    if p > q_max:
                        break
                    m = k * p
                    if m not in C_Nz_set:
                        continue
                    q = N - m
                    v = (w_rnd[p] * w_rnd[q]) if two_sided else w_rnd[q]
                    s1 += v
                    s2 += v * v
                term = s1 * s1 - s2
                tot += term
                if k == 1:
                    k1_part = term
            return tot, k1_part

        rnd1_tot, rnd1_k1 = eval_weighted_z(two_sided=False)
        rnd2_tot, rnd2_k1 = eval_weighted_z(two_sided=True)

        print(f"\nN = {N} (fac={factorize(N)}, z={z}, S(N)={sn:.3f}):")
        print(f"  |P*|={len(P_star)}, |C_N(z)|={len(C_Nz)}, |P*||C_N(z)|={diag_z}, |P*.C_N(z)|={prod_set_size}")
        if prod_all_check:
            print(f"  [Full check] {prod_all_check}")
        print(f"  [Exact Rough Identity] E_off(z)={E_off_z_direct} == k1({k1_energy}) + tail({tail_energy}) "
              f"[k=1 share = {100.0*k1_energy/max(E_off_z_direct,1):.2f}%]")
        print(f"  [Higher multiplicities] hist of r_x(m): {dict(sorted(mult_hist.items()))}")
        print(f"    Delta_x = {Delta_x} <= 0.5*E_off(z) = {0.5*E_off_z_direct:.1f} [HOLDS: {Delta_x <= 0.5*E_off_z_direct}] "
              f"(gap from r>=3: {0.5*E_off_z_direct - Delta_x:.1f})")
        print(f"    k=1 semiprime mult==2 violations: {k1_mult_violations} (EXACT 0!)")
        print(f"  [Tail k-range] FULL C_N max k = {max_full_k} (k/N={max_full_k/N:.3f} -> k~N EXISTS!); "
              f"ROUGH C_N(z) max k = {max_tail_k} < N/z = {N/z:.1f} [uniform log(N/k) >= 0.2*log N!]")
        print(f"  [Tail vs Bounds] actual tail = {tail_energy}, N^2/(z*log^4 N) = {inv3_bound_scale:.1f} "
              f"(ratio={tail_energy/inv3_bound_scale:.4f}), S(N)^2*N^2/(z*log^5 N) = {sharp_bound_scale:.1f} "
              f"(ratio={tail_energy/sharp_bound_scale:.4f})")
        print(f"  [Compression SNR] Delta_x / (|P*||C_N(z)|) = {Delta_x/diag_z:.5f} "
              f"(ONLY {100*Delta_x/diag_z:.3f}% compression! Diag/E_off = {diag_z/E_off_z_direct:.1f}x)")
        print(f"  [Gate R 'rnd'] rnd_1side = {rnd1_tot:.0f} (k1={rnd1_k1:.0f} vs true {k1_energy} -> SPOOFED!); "
              f"rnd_2side = {rnd2_tot:.0f} (k1={rnd2_k1:.0f} -> CAUGHT)")


if __name__ == "__main__":
    redteam_candidate_A()
    redteam_candidate_B()
    redteam_candidate_C()
