"""Wave11-A2 v2 (Candidate for Independent Sign-Off) offline pure-stdlib verifier:
  Suite 1: Part I -- Twisted prime-modulus LS (CATCH-2-3), non-equicontinuous bounded continuous
           counterexample beating 1/8 unconditionally via clean smooth keys (|u-1/2|>=0.1 saving
           > 0.00124) & Pi_4 density counterexample 1-f(t)f(u)>=15/16 (B2-W11-2-A), CRT prime-power
           shift, lambda=0 exact Taylor remainder & division-free 4KR bound (B4-W11-2-C), qualified
           full-Y quadratic floor & P=0.1*W_1*W_2 witness (B2-W11-2-B), Thm 1C centered-product
           counterexample (CATCH-2-4), exact nonoverlap (1-ln2)/2 with finite witness N=96 (8,-16) -> 3/31
           (B4-W11-2-A) & overlap 0.00811337, consistent W_h(m)=Z_*(m+2h) shifted vs raw trig MSEs
           (B2-W11-2-D / B4-W11-2-B), true P+ vs proxy & exact parity audit (CATCH-2-7).
  Suite 2: Part II -- Unconditional (1-ln2)/4 = 0.076713204860 discontinuous g_N breakthrough
           (zero EH/BV/Selberg/Weil), plateau-bump smoothing at s=floor(N/(L ln L)), log(6)/L negative
           shift & 1/Q = 6*N^(-1/2)*L^(-10) factor check (CATCH-2-1 / B4-W11-2-C), Pi_4 exactness,
           withdrawn Selberg broken-cap regression (CATCH-2-2), exact integer-product-key PL-all &
           true vs proxy nonsmooth singletons (CATCH-2-7).
  Suite 3: Part IIIA -- SV-91 Module D full-period comb identity, exact Fraction finite denominator
           energy fractions (N=4 -> 0, N=60 -> 4/105, N=168 -> 13/385; B4-W11-2-A), exact closed-form
           DFT/Parseval on Z/210Z and Z/2310Z with outward residual bounds (B4-W11-2-F), primorial split
           bound, & asymptotic even-N -> infty Dickman-2 full-period denominator tail 0.455456479971...
           (45.545648%, B2-W11-2-E / B4-W11-2-A).
  Suite 4: Part IIIB -- Scoped soft-min results (nonempty interior N>=6 for Jensen vs empty interior at
           N=4,5, odd N=105 z=1 -> 84 vs z=2 -> 0 truncation, B4-W11-2-D; uniform S_beta sufficiency
           beta > sqrt(N) ln pi(sqrt N)), explicit counterexamples N=10 with exact d_3(5)=2/3 giving
           S(5)=+0.13947431153923 > S(4)=-0.43838476885868 at beta=sqrt(10)/2 (B2-W11-2-C / B4-W11-2-F),
           odd N (odd DFT modes vanish), N=60 z=7<sqrt(60), shell (4,-4,0) (CATCH-2-5, CATCH-2-6), and
           exact integer floor cube root icbrt (CATCH-2-7).

Note: Finite-N numerical checks validate exact finite identities, regression counterexamples, and
empirical sanity only; they do NOT certify asymptotic limit theorems (which rest on the ZFC proofs
in REPORT.md).

Pure Python 3.12 stdlib only; run strictly with:
  python.exe -E -S -B -X utf8 tools/models/check_lxiaosel1_w11_2_discontinuous_floor_wall.py
"""
from __future__ import annotations

import cmath
from collections import Counter, defaultdict
from fractions import Fraction
import math
import time


ASSERT_COUNT = 0


def chk(cond: bool, msg: str) -> None:
    global ASSERT_COUNT
    ASSERT_COUNT += 1
    if not cond:
        raise AssertionError(f"Check #{ASSERT_COUNT} FAILED: {msg}")


def icbrt(n: int) -> int:
    """Exact integer floor cube root: r^3 <= n < (r+1)^3."""
    r = int(n ** (1.0 / 3.0))
    while (r + 1) ** 3 <= n:
        r += 1
    while r ** 3 > n:
        r -= 1
    return r


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i, v in enumerate(is_p) if v]


def mobius_and_liouville(limit: int) -> tuple[list[int], list[int]]:
    mu = [1] * (limit + 1)
    lam = [1] * (limit + 1)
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
        mu[n] = 0 if (m % p == 0) else -mu[m]
    return mu, lam


def primitive_root(p: int) -> int:
    if p == 2:
        return 1
    phi = p - 1
    facs = []
    m = phi
    d = 2
    while d * d <= m:
        if m % d == 0:
            facs.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        facs.append(m)
    for g in range(2, p):
        if all(pow(g, phi // f, p) != 1 for f in facs):
            return g
    raise RuntimeError(f"no primitive root mod {p}")


def build_exact_z_keys(limit: int, y_cut: int, primes_all: list[int]) -> tuple[list[int], bytearray]:
    """Build exact integer product keys K[u] = prod_{d|u, 1<d<u, d<=Y} exp(Lambda(d)) and true P^+(u)<=Y flags."""
    keys = [1] * (limit + 1)
    smooth = bytearray(b"\x01") * (limit + 1)
    smooth[0] = 0
    for p in primes_all:
        if p > limit:
            break
        if p <= y_cut:
            d = p
            while d <= y_cut:
                for u in range(2 * d, limit + 1, d):
                    keys[u] *= p
                d *= p
        else:
            for u in range(p, limit + 1, p):
                smooth[u] = 0
    return keys, smooth


def build_z_trunc_norm(limit: int, y_cut: int, log_cut: float, primes_le_y: list[int]) -> list[float]:
    """Normalized truncated short-divisor field tilde_W^(alpha)(m) = (1/log(Y_1)) * sum_{p^a|m, p^a<=Y_1} log p."""
    z = [0.0] * (limit + 1)
    for p in primes_le_y:
        if p > y_cut:
            break
        lp = math.log(p) / log_cut
        pk = p
        while pk <= y_cut:
            for m in range(pk, limit + 1, pk):
                z[m] += lp
            pk *= p
    return z


def exact_full_period_tail_fraction(N: int, primes_all: list[int]) -> Fraction:
    """Exact Fraction P_{W_N}(D > N) on full period Z / P_{sqrt N} Z for even N >= 4."""
    sq = math.isqrt(N)
    ps = [p for p in primes_all if p <= sq]
    dp: dict[int, Fraction] = {1: Fraction(1, 1)}
    tot_prod = Fraction(1, 1)
    for p in ps:
        w = Fraction(1, p - 1) if (N % p == 0) else Fraction(2, p - 2)
        tot_prod *= (1 + w)
        new_dp = dict(dp)
        for d, val in dp.items():
            nd = d * p
            if nd <= N:
                new_dp[nd] = new_dp.get(nd, Fraction(0, 1)) + val * w
        dp = new_dp
    frac_le = sum(dp.values(), Fraction(0, 1)) / tot_prod
    return Fraction(1, 1) - frac_le


def suite1_multivariate_floors_and_catches() -> None:
    """Suite 1: Part I -- Twisted prime-modulus LS, equicontinuity counterexample + unconditional saving +
    Pi_4 density counterexample (B2-W11-2-A), CRT powers + lambda=0 & division-free 4KR (B4-W11-2-C),
    qualified quadratic floor + C=0.1 witness (B2-W11-2-B), Thm 1C counterexample, exact nonoverlap
    with finite witness N=96 (8,-16) -> 3/31 (B4-W11-2-A) & overlap, consistent W_h(m)=Z_*(m+2h) shifted
    vs raw trig MSEs (B2-W11-2-D / B4-W11-2-B), true P+ vs proxy & parity."""
    ln2 = math.log(2.0)

    # 1A. CATCH-2-3: Divide out g = gcd(a+s1, D0), expand mod D0' into psi, apply ONLY prime-modulus LS (p > D0)
    D0 = 10  # e.g. D0 = 2*5, a+s1 = 4 => g = 2, D0' = 5, a' = 2
    a_plus_s1 = 4
    g_div = math.gcd(a_plus_s1, D0)
    D0p = D0 // g_div
    ap = a_plus_s1 // g_div
    chk(g_div == 2 and D0p == 5 and ap == 2, "g-division parameters")
    g_d0p = primitive_root(D0p)
    dl_d0p = {pow(g_d0p, r, D0p): r for r in range(D0p - 1)}
    max_orth_err = 0.0
    for k in range(1, 31):
        for q in (11, 13, 17, 19):
            lhs = 1.0 if ((k * q) % D0 == a_plus_s1 % D0) else 0.0
            rhs = 0.0 + 0.0j
            if k % g_div == 0 and (k // g_div) % D0p != 0 and q % D0p != 0:
                r_tot = (dl_d0p[(k // g_div) % D0p] + dl_d0p[q % D0p] - dl_d0p[ap % D0p]) % (D0p - 1)
                for j in range(D0p - 1):
                    rhs += cmath.exp(2j * math.pi * j * r_tot / (D0p - 1))
                rhs /= (D0p - 1)
            max_orth_err = max(max_orth_err, abs(lhs - rhs))
    chk(max_orth_err < 1e-13, f"twisted mod-D0' orthogonality err {max_orth_err}")

    P_ls = [11, 13, 17, 19]
    K_ls = 40
    P_max = max(P_ls)
    max_ls_ratio = 0.0
    for j_psi in range(D0p - 1):
        u_seq = []
        for k in range(1, K_ls + 1):
            if k % g_div == 0 and (k // g_div) % D0p != 0:
                u_seq.append(cmath.exp(2j * math.pi * j_psi * dl_d0p[(k // g_div) % D0p] / (D0p - 1)))
            else:
                u_seq.append(0.0 + 0.0j)
        l2_sq = sum(abs(v) ** 2 for v in u_seq)
        ls_lhs = 0.0
        for p in P_ls:
            gp = primitive_root(p)
            dlp = {pow(gp, r, p): r for r in range(p - 1)}
            for j in range(1, p - 1):
                sv = sum(
                    val * cmath.exp(2j * math.pi * j * dlp[idx % p] / (p - 1))
                    for idx, val in enumerate(u_seq, start=1)
                    if idx % p != 0
                )
                ls_lhs += (p / (p - 1)) * (abs(sv) ** 2)
        ls_rhs = (P_max * P_max + K_ls - 1) * l2_sq
        chk(ls_lhs <= ls_rhs + 1e-9, f"prime-modulus twisted LS failed for j_psi={j_psi}")
        max_ls_ratio = max(max_ls_ratio, ls_lhs / ls_rhs)

    # 1B. CATCH-2-3 & B2-W11-2-A: Non-equicontinuous bounded continuous counterexample,
    #     unconditional saving >= 0.1^2*(1 - ln 2 - ln 1.2) > 0.00124, AND Pi_4 density counterexample
    N_ce = 10000
    L_ce = math.log(N_ce)
    Y_ce = math.isqrt(N_ce + 2)
    primes_ce = sieve_primes(N_ce + 2)
    keys_ce, smooth_ce = build_exact_z_keys(N_ce + 2, Y_ce, primes_ce)
    lo_ce, hi_ce = N_ce // 3 + 1, (2 * N_ce - 1) // 3 + 1
    m_ce = hi_ce - lo_ce
    smooth_exact_map: dict[int, float] = {}
    max_nonsmooth_k = 0
    min_smooth_exact_k = N_ce + 10
    for n in range(lo_ce, hi_ce):
        m = N_ce - n
        u = m + 2
        if smooth_ce[u] and keys_ce[u] == u:
            chk(u not in smooth_exact_map, "distinct smooth keys")
            smooth_exact_map[u] = math.log(keys_ce[m]) / L_ce
            min_smooth_exact_k = min(min_smooth_exact_k, u)
        else:
            max_nonsmooth_k = max(max_nonsmooth_k, keys_ce[u])
    chk(min_smooth_exact_k > max_nonsmooth_k, "clean smooth keys strictly separated from all non-smooth and dirty keys")
    mse_nonequic = 0.0
    mse_const_half = 0.0
    emp_clean_saving = 0.0
    emp_clean_far_cnt = 0
    for n in range(lo_ce, hi_ce):
        m = N_ce - n
        u = m + 2
        y_true = math.log(keys_ce[m]) / L_ce
        pred = smooth_exact_map.get(keys_ce[u], 0.5)
        chk(0.0 <= pred <= 1.0, "counterexample Phi_N bounded in [0, 1]")
        mse_nonequic += (y_true - pred) ** 2
        mse_const_half += (y_true - 0.5) ** 2
        if keys_ce[u] in smooth_exact_map:
            emp_clean_saving += (y_true - 0.5) ** 2
            if abs(y_true - 0.5) >= 0.1:
                emp_clean_far_cnt += 1
    mse_nonequic /= m_ce
    mse_const_half /= m_ce
    emp_clean_saving /= m_ce
    emp_far_saving_lb = 0.01 * (emp_clean_far_cnt / m_ce)
    chk(abs((mse_const_half - emp_clean_saving) - mse_nonequic) < 1e-14, "exact spike MSE saving identity")
    chk(emp_clean_saving >= emp_far_saving_lb > 0.00124, "finite-N spike saving exceeds unconditional 0.00124 floor")
    chk(mse_nonequic < 0.095 < 0.125, f"non-equicontinuous counterexample did not beat 1/8: {mse_nonequic}")

    uncond_saving = 0.01 * (1.0 - ln2 - math.log(1.2))
    uncond_spike_ub = 0.125 - uncond_saving
    chk(abs(uncond_saving - 0.0012453126264610013) < 1e-15 and uncond_saving > 0.00124,
        f"unconditional spike saving mismatch: {uncond_saving}")
    chk(uncond_spike_ub < 0.12376 < 0.125, f"unconditional spike UB must be < 1/8: {uncond_spike_ub}")

    a_p4 = ln2
    f0 = (0.5 - 0.75 * a_p4) / (1.0 - a_p4)
    chk(-0.25 < f0 < 0.0, f"f(0) must lie in (-1/4, 0), got {f0}")
    ef_analytic = (1.0 - a_p4) * f0 + (0.75 * a_p4 - 0.5)
    exf_analytic = 0.75 * 0.5 - (1.0 - 0.25) / 2.0
    eu2f_analytic = 0.375 * (1.0 - 0.25) - (1.0 - 0.125) / 3.0
    chk(abs(ef_analytic) < 1e-15 and abs(exf_analytic) < 1e-15, "Pi_4 f orthogonality analytic")
    chk(abs(eu2f_analytic - (-1.0 / 96.0)) < 1e-15, f"E[u^2 f(u)] must be -1/96, got {eu2f_analytic}")
    res_pi_f_exact = a_p4 / 8.0 + (0.75 * a_p4 - 0.5) / 96.0
    chk(res_pi_f_exact > a_p4 / 8.0 + 2e-4, f"Pi_4 residual must exceed a/8: {res_pi_f_exact} vs {a_p4/8}")
    n_p4 = 400
    h_p4 = 0.5 / n_p4
    xs_p4 = [0.0] + [0.5 + (i + 0.5) * h_p4 for i in range(n_p4)]
    ws_p4 = [1.0 - a_p4] + [math.log((0.5 + (i + 1) * h_p4) / (0.5 + i * h_p4)) for i in range(n_p4)]
    fs_p4 = [f0] + [0.75 - x for x in xs_p4[1:]]
    end_fs = [f0, 0.25, -0.25]
    min_dens_exact = min(1.0 - fa * fb for fa in end_fs for fb in end_fs)
    min_dens_grid = min(1.0 - fa * fb for fa in fs_p4 for fb in fs_p4)
    chk(abs(min_dens_exact - 15.0 / 16.0) < 1e-15 and min_dens_grid >= 15.0 / 16.0 - 1e-15,
        f"Pi_4 density lower bound 15/16 failed: exact={min_dens_exact}, grid={min_dens_grid}")
    ef_num = math.fsum(w * fv for w, fv in zip(ws_p4, fs_p4))
    exf_num = math.fsum(w * xv * fv for w, xv, fv in zip(ws_p4, xs_p4, fs_p4))
    ex2f_num = math.fsum(w * ((xv - 0.5) ** 2) * fv for w, xv, fv in zip(ws_p4, xs_p4, fs_p4))
    chk(abs(ef_num) < 1e-6 and abs(exf_num) < 1e-6 and abs(ex2f_num - (-1.0 / 96.0)) < 1e-6,
        f"Pi_4 quadrature moment checks failed: ef={ef_num}, exf={exf_num}, ex2f={ex2f_num}")
    w_t_pos = math.fsum(ws_p4[1:])
    wf_t_pos = math.fsum(w * fv for w, fv in zip(ws_p4[1:], fs_p4[1:]))
    var_u_num = math.fsum(w * ((xv - 0.5) ** 2) for w, xv in zip(ws_p4, xs_p4))
    res_pi_f_num = w_t_pos * var_u_num - wf_t_pos * ex2f_num
    chk(abs(math.fsum(ws_p4) - 1.0) < 1e-14 and abs(var_u_num - 0.125) < 1e-6, "Pi_4 base measure mass and variance")
    chk(abs(res_pi_f_num - res_pi_f_exact) < 1e-6 and res_pi_f_num > a_p4 / 8.0,
        f"Pi_4 residual quadrature mismatch: num={res_pi_f_num}, exact={res_pi_f_exact}")

    # 1C. CATCH-2-3 & B4-W11-2-C: Handle lambda=0 explicitly (T_{2R}(0)=1, remainder=0), drop undefined lambda/(4K*lambda)
    #     via division-free (4K)^(-4KR) bound, and verify CRT prime-power shift O(1/(alpha L)) via 4|(m+s)
    for R_val in (1, 3, 4):
        t2r_zero = sum(((-0.0) ** j) / math.factorial(j) for j in range(2 * R_val))
        chk(t2r_zero == 1.0 and abs(math.exp(0.0) - t2r_zero) == 0.0, f"lambda=0 exact T_{{2R}}(0)=1 for R={R_val}")
    for K_val, R_val in ((2, 3), (3, 4)):
        lhs_fac = math.factorial(4 * K_val * R_val) / (math.factorial(2 * R_val) ** (2 * K_val))
        rhs_fac = (2 * K_val) ** (4 * K_val * R_val)
        chk(lhs_fac <= rhs_fac, f"multinomial bound failed for K={K_val}, R={R_val}")
        # Division-free moment factor (valid for all lambda >= 0 without dividing by lambda):
        chk(lhs_fac * ((4 * K_val) ** (-4 * K_val * R_val)) <= 2.0 ** (-4 * K_val * R_val), "division-free (4K)^(-4KR) decay")
        for lam_val in (0, 1, 2):
            for x_test in (0.0, 0.7, 2.5):
                chk((lam_val * x_test) ** (4 * K_val * R_val)
                    <= ((4 * K_val) ** (-4 * K_val * R_val)) * math.factorial(4 * K_val * R_val)
                    * math.exp(4 * K_val * lam_val * x_test) + 1e-12,
                    f"division-free Markov bound at K={K_val}, R={R_val}, lam={lam_val}, x={x_test}")
    y1_pp = 30
    log_y1_pp = math.log(y1_pp)
    pp_4_contrib = (math.log(2.0) / log_y1_pp) * 0.25
    lo_pp, hi_pp = 30000 // 3 + 1, (2 * 30000 - 1) // 3 + 1
    pp_emp = math.fsum(
        (math.log(p) / log_y1_pp) * ((hi_pp + 1) // pk - (lo_pp + 1) // pk)
        for p in (2, 3, 5)
        for pk in (p * p, p * p * p, p * p * p * p)
        if pk <= y1_pp
    ) / (hi_pp - lo_pp)
    chk(pp_4_contrib > 0.05 and pp_emp > pp_4_contrib and pp_emp > 15.0 / math.sqrt(30000),
        f"prime powers shift mean by Theta(1/(alpha L)) >> N^-1/2: 4-only={pp_4_contrib}, total={pp_emp}")

    # 1D. CATCH-2-3 & B2-W11-2-B: Theorem 1B qualified quadratic floor (C > sqrt(6)/3 vs 0 < C <= sqrt(6)/3)
    #     and explicit C = 0.1 witness (P = 0.1 W_1 W_2 under W_h(m) = Z_*(m + 2h))
    c_thresh = math.sqrt(6.0) / 3.0
    chk(abs(1.0 / (1458.0 * (c_thresh ** 4)) - (1.0 / 648.0)) < 1e-15, "threshold continuity at sqrt(6)/3 (high branch)")
    chk(abs((1.0 / 72.0) * ((1.0 - c_thresh * math.sqrt(2.0 / 3.0)) ** 2) - (1.0 / 648.0)) < 1e-15,
        "threshold continuity at sqrt(6)/3 (low branch)")
    for C_val in (1.0, 2.0, 5.0):
        chk(C_val > c_thresh, f"C={C_val} > sqrt(6)/3")
        a_opt = 1.0 / (9.0 * C_val * C_val)
        chk(a_opt < 1.0 / 6.0, f"alpha_opt < 1/6 for C={C_val}")
        lb_c = 0.5 * (a_opt ** 2) * ((1.0 - 2.0 * C_val * math.sqrt(a_opt)) ** 2)
        chk(abs(lb_c - 1.0 / (1458.0 * (C_val ** 4))) < 1e-15, f"exact 1/(1458 C^4) for C={C_val}")
    c_wit = 0.1
    chk(c_wit < c_thresh and (1.0 / (9.0 * c_wit * c_wit)) > 1.0 / 6.0, "C=0.1 lies below sqrt(6)/3 so alpha*=1/(9C^2) > 1/6")
    unqual_wit = 1.0 / (1458.0 * (c_wit ** 4))
    qual_wit = (1.0 / 72.0) * ((1.0 - c_wit * math.sqrt(2.0 / 3.0)) ** 2)
    grid_sup_wit = max(
        0.5 * ((i / 6000.0) ** 2) * (max(0.0, 1.0 - 2.0 * c_wit * math.sqrt(i / 6000.0)) ** 2)
        for i in range(1, 1000)
    )
    chk(abs(unqual_wit - 6.858710562414266) < 1e-9 and unqual_wit > 1.0, "unqualified 1/(1458 C^4) = 6.8587 > 1 fails for C=0.1")
    chk(0.0 < qual_wit < 1.0 and abs(qual_wit - 0.0117134354233) < 1e-9 and abs(qual_wit - grid_sup_wit) < 1e-4,
        f"qualified supremum bound for C=0.1 failed: qual={qual_wit}, grid={grid_sup_wit}")
    s_prim = 2 * 3 * 5 * 7 * 11 * 13  # 30030
    shift_log_sum = sum(math.log(p) / p for p in (2, 3, 5, 7, 11, 13))
    chk(shift_log_sum < 3.0 * math.log(math.log(s_prim)), "primorial shift prime-divisor sum << log L")

    # 1E. CATCH-2-4 & B4-W11-2-A: Centered-product counterexample, exact nonoverlap/overlap constants,
    #     AND Codex's finite witness N=96, shifts (8, -16) giving exact 3/31 < (1-ln2)/2 (showing liminf is required)
    vals_x = [0.0, 0.55, 0.65, 0.75, 0.85, 0.95]
    probs_x = [1.0 - ln2] + [math.log((0.5 + 0.1 * (i + 1)) / (0.5 + 0.1 * i)) for i in range(5)]
    chk(abs(sum(probs_x) - 1.0) < 1e-14, "discrete mu_X probability sum")
    mean_x0 = sum(v * p for v, p in zip(vals_x, probs_x))
    cov_identical_neighbors = sum(
        p0 * p1 * (x0 - mean_x0) * (x1 * x1) * math.sin(3.0 * x1)
        for x0, p0 in zip(vals_x, probs_x)
        for x1, p1 in zip(vals_x, probs_x)
    )
    prod_diag_mass = sum(p * p for p in probs_x)
    chk(abs(cov_identical_neighbors) < 1e-15 and prod_diag_mass < 0.25, "centered tests do not determine joint neighbor law")

    nonov_exact = 0.5 * (1.0 - ln2)
    nonov_old = 0.5 + math.log(2.0 / 3.0)
    chk(abs(nonov_exact - 0.15342640972002736) < 1e-15 and nonov_exact < 0.15343 and nonov_exact > nonov_old,
        "exact nonoverlap (1-ln2)/2")

    # B4-W11-2-A finite witness: N = 96, shifts (s1, s2) = (8, -16) => |I|=31, P_I(A1 \ A2) = 3/31 < (1-ln2)/2
    N_fw = 96
    s1_fw, s2_fw = 8, -16
    Y_fw = math.isqrt(N_fw + max(abs(s1_fw), abs(s2_fw)))  # floor(sqrt(112)) = 10
    primes_fw = sieve_primes(N_fw + abs(s1_fw) + 1)
    _, smooth_fw = build_exact_z_keys(N_fw + abs(s1_fw), Y_fw, primes_fw)
    lo_fw, hi_fw = N_fw // 3 + 1, (2 * N_fw - 1) // 3 + 1  # range(33, 64), length 31
    nonov_fw_cnt = sum(1 for m in range(lo_fw, hi_fw) if smooth_fw[m + s1_fw] and not smooth_fw[m + s2_fw])
    nonov_fw_frac = Fraction(nonov_fw_cnt, hi_fw - lo_fw)
    chk(hi_fw - lo_fw == 31 and nonov_fw_frac == Fraction(3, 31) and float(nonov_fw_frac) < nonov_exact,
        f"B4-W11-2-A finite witness N=96 (8,-16) expected 3/31 < {nonov_exact}, got {nonov_fw_frac}")

    a_ov, b_ov = 0.40, 0.49
    y0 = math.log(b_ov / a_ov)
    m_1d = 2000
    h_1d = (b_ov - a_ov) / m_1d
    z0 = math.fsum(
        math.log(2.0 * (1.0 - (a_ov + (i + 0.5) * h_1d))) / (a_ov + (i + 0.5) * h_1d)
        for i in range(m_1d)
    ) * h_1d
    lb_a12_1d = 0.25 * y0 * (y0 - 2.0 * z0)
    m_2d = 60
    h_2d = (b_ov - a_ov) / m_2d
    lb_a12_2d = 0.25 * math.fsum(
        (1.0 - math.log(2.0 * (1.0 - (a_ov + (ix + 0.5) * h_2d))) - math.log(2.0 * (1.0 - (a_ov + (iy + 0.5) * h_2d))))
        * h_2d * h_2d / ((a_ov + (ix + 0.5) * h_2d) * (a_ov + (iy + 0.5) * h_2d))
        for ix in range(m_2d) for iy in range(m_2d)
    )
    chk(abs(lb_a12_1d - 0.008113373787) < 1e-9 and abs(lb_a12_2d - lb_a12_1d) < 1e-6,
        f"overlap integral mismatch: 1d={lb_a12_1d}, 2d={lb_a12_2d}")

    print(f"[Suite 1] twisted_orth={max_orth_err:.2e}, LS_ratio={max_ls_ratio:.3f}<=1, "
          f"spike_saving_lb={uncond_saving:.6f}>0.00124 (emp={mse_nonequic:.5f}), "
          f"Pi4_res={res_pi_f_exact:.6f}>ln2/8={a_p4/8:.6f} (dens>={min_dens_exact:.4f}), "
          f"quad(C=0.1):qual={qual_wit:.6f}<1<unqual={unqual_wit:.4f}, "
          f"nonov={nonov_exact:.10f} (N=96:{nonov_fw_frac}), ov={lb_a12_1d:.8f}:", flush=True)

    # 1F. CATCH-2-7, B2-W11-2-D & B4-W11-2-B: Finite-scale audit on N = 10000, 30030, 100000, 100001
    #     100% standardized on IP-40 convention W_h(m) := Z_*(m + 2h):
    #       W_1(m) = Z_*(m + 2), W_{-1}(m) = Z_*(m - 2), W_2(m) = Z_*(m + 4),
    #       tilde_W_2^(alpha)(m) = (1/log Y_1) * sum_{p^a|(m+4), p^a<=Y_1} log p, Y_1 = max(7, floor(N^alpha(N))).
    primes_big = sieve_primes(100010)
    mse_even_quad = mse_odd_quad = 0.0
    for N in (10000, 30030, 100000, 100001):
        L = math.log(N)
        Y = math.isqrt(N + 8)
        keys, smooth = build_exact_z_keys(N + 8, Y, primes_big)
        primes_y = [p for p in primes_big if p <= Y]
        alpha_n = 1.0 / max(2.5, math.log(L))
        y1 = max(7, int(N ** alpha_n))
        zt = build_z_trunc_norm(N + 8, y1, math.log(y1), primes_y)

        lo, hi = N // 3 + 1, (2 * N - 1) // 3 + 1
        m_len = hi - lo
        w_h0 = [math.log(keys[N - n]) / L for n in range(lo, hi)]         # W_0(m) = Z_*(m)
        w_h1 = [math.log(keys[N + 2 - n]) / L for n in range(lo, hi)]     # W_1(m) = Z_*(m + 2)
        w_hm1 = [math.log(keys[N - 2 - n]) / L for n in range(lo, hi)]    # W_{-1}(m) = Z_*(m - 2)
        w_h2 = [math.log(keys[N + 4 - n]) / L for n in range(lo, hi)]     # W_2(m) = Z_*(m + 4)
        wt_h2 = [zt[N + 4 - n] for n in range(lo, hi)]                    # tilde_W_2^(alpha)(m) at m + 4
        m0 = math.fsum(w_h0) / m_len
        v0 = math.fsum((x - m0) ** 2 for x in w_h0) / m_len

        p_hyb = [
            0.5 + 0.2 * math.sin(3.0 * a * math.exp(-0.5 * b)) + 0.05 * (((N - n) % 6) - 2.5) * a
            for n, a, b in zip(range(lo, hi), w_h1, wt_h2)
        ]
        p_quad = [0.25 + a * c for a, c in zip(w_h1, w_h2)]
        p_sin2 = [0.5 + 0.3 * math.sin(2.0 * math.pi * a * c) for a, c in zip(w_h1, w_h2)]
        p_k3 = [0.5 + 0.25 * math.cos(math.pi * (a * b + c * c)) for a, b, c in zip(w_h1, w_hm1, w_h2)]

        stats = []
        for tag, pred in (("hyb", p_hyb), ("W1*W2", p_quad), ("0.5+0.3sin", p_sin2), ("0.5+0.25cos", p_k3)):
            mse = math.fsum((y - p) ** 2 for y, p in zip(w_h0, pred)) / m_len
            cov = math.fsum((y - m0) * p for y, p in zip(w_h0, pred)) / m_len
            chk(mse > 0.120, f"MSE unexpectedly low at N={N}, {tag}: {mse}")
            chk(abs(cov) < 0.015, f"Cov too large at N={N}, {tag}: {cov}")
            if N == 100000 and tag == "hyb":
                chk(abs(mse - 0.15673659) < 1e-6, f"hyb MSE mismatch at 100k: {mse}")
            if N == 100000 and tag == "W1*W2":
                chk(abs(mse - 0.18994045) < 1e-6, f"0.25+W1*W2 MSE mismatch at 100k: {mse}")
                mse_even_quad = mse
            if N == 100001 and tag == "W1*W2":
                mse_odd_quad = mse
            if N == 100000 and tag == "0.5+0.3sin":
                chk(abs(mse - 0.16859203) < 1e-6, f"shifted sin MSE mismatch at 100k: {mse}")
            if N == 100000 and tag == "0.5+0.25cos":
                chk(abs(mse - 0.16827336) < 1e-6, f"shifted cos MSE mismatch at 100k: {mse}")
            stats.append(f"{tag}:{mse:.6f}({cov:+.5f})")

        extra = ""
        if N == 100000:
            # B2-W11-2-D & B4-W11-2-B: Shifted (0.168592, 0.168273) vs raw trig (0.366589, 0.884505) on W_1, W_{-1}, W_2
            mse_raw_sin = math.fsum((y - math.sin(2.0 * math.pi * a * c)) ** 2 for y, a, c in zip(w_h0, w_h1, w_h2)) / m_len
            mse_raw_cos = math.fsum((y - math.cos(math.pi * (a * b + c * c))) ** 2 for y, a, b, c in zip(w_h0, w_h1, w_hm1, w_h2)) / m_len
            chk(abs(mse_raw_sin - 0.36658851) < 1e-6 and abs(mse_raw_cos - 0.88450462) < 1e-6,
                f"raw trig MSE mismatch at 100k: sin={mse_raw_sin}, cos={mse_raw_cos}")
            # B2-W11-2-B & B4-W11-2-B: Empirical check on P = 0.1 * W_1 * W_2 witness
            mse_c01 = math.fsum((y - 0.1 * a * c) ** 2 for y, a, c in zip(w_h0, w_h1, w_h2)) / m_len
            chk(qual_wit < mse_c01 < 1.0 < unqual_wit and abs(mse_c01 - 0.30909164) < 1e-6,
                f"C=0.1 empirical MSE out of range: {mse_c01}")
            t_no = sum(1 for n in range(lo, hi) if smooth[N + 2 - n] and not smooth[N + 4 - n]) / m_len
            t_and = sum(1 for n in range(lo, hi) if smooth[N + 2 - n] and smooth[N + 4 - n]) / m_len
            p_no = sum(1 for n in range(lo, hi) if 3 * keys[N + 2 - n] > N + 3 and 3 * keys[N + 4 - n] <= N + 3) / m_len
            p_and = sum(1 for n in range(lo, hi) if 3 * keys[N + 2 - n] > N + 3 and 3 * keys[N + 4 - n] > N + 3) / m_len
            chk(abs(t_no - 0.22638226) < 1e-6 and abs(t_and - 0.10209102) < 1e-6, "true P+ overlap fractions at 100k")
            chk(abs(p_no - 0.21792218) < 1e-6 and abs(p_and - 0.08868089) < 1e-6, "proxy overlap fractions at 100k")
            chk(t_no > nonov_exact and t_and > lb_a12_1d, "true P+ exceeds ZFC bounds")
            extra = (f" | raw_sin:{mse_raw_sin:.6f} raw_cos:{mse_raw_cos:.6f} 0.1W1W2:{mse_c01:.6f}"
                     f" | trueP+:{t_no:.5f}/{t_and:.5f} proxy:{p_no:.5f}/{p_and:.5f}")
        ptag = "odd " if (N % 2 == 1) else "even"
        print(f"  N={N:6d} ({ptag}, Var={v0:.5f}) | " + " | ".join(stats) + extra, flush=True)
    chk(abs(mse_even_quad - mse_odd_quad) > 1e-5, "exact 6-dec parity difference on quadratic is visible, not masked")
    keys30, smooth30 = build_exact_z_keys(30005, math.isqrt(30004), primes_big)
    lo30, hi30 = 30000 // 3 + 1, (2 * 30000 - 1) // 3 + 1
    m30 = hi30 - lo30
    t30_no = sum(1 for m in range(lo30, hi30) if smooth30[m + 2] and not smooth30[m + 4]) / m30
    t30_and = sum(1 for m in range(lo30, hi30) if smooth30[m + 2] and smooth30[m + 4]) / m30
    p30_no = sum(1 for m in range(lo30, hi30) if 3 * keys30[m + 2] > 30003 and 3 * keys30[m + 4] <= 30003) / m30
    p30_and = sum(1 for m in range(lo30, hi30) if 3 * keys30[m + 2] > 30003 and 3 * keys30[m + 4] > 30003) / m30
    chk(abs(t30_no - 0.23062306) < 1e-6 and abs(t30_and - 0.10411041) < 1e-6, "true P+ overlap at 30k")
    chk(abs(p30_no - 0.21952195) < 1e-6 and abs(p30_and - 0.08570857) < 1e-6, "proxy overlap at 30k")
    print(f"  N= 30000 (|I|={m30}) overlap audit | trueP+:{t30_no:.5f}/{t30_and:.5f} proxy:{p30_no:.5f}/{p30_and:.5f}", flush=True)
    print("[Suite 1 PASS] Part I catches (CATCH-2-3, 2-4, 2-7; B2-W11-2-A, B, D; B4-W11-2-A, B, C) verified.", flush=True)


def suite2_discontinuous_gn_sealed() -> None:
    """Suite 2: Part II -- Unconditional (1-ln2)/4 = 0.076713204860, plateau-bump smoothing (CATCH-2-1),
    density normalization & 1/Q = 6*N^(-1/2)*L^(-10) factor check (B4-W11-2-C), Pi_4 sharpness,
    withdrawn Selberg broken-cap regression (CATCH-2-2), exact integer-key PL-all (CATCH-2-7)."""
    ln2 = math.log(2.0)
    c_new = (1.0 - ln2) / 4.0
    c_w10_raw = 0.00414326  # private unsealed W10-4
    c_w10_sealed = (math.log(4.0 / 3.0) - 1.0 / 6.0) / 18.0  # private w10_4_sealed = 0.006723078...
    hl_opt = ln2 / 8.0  # conditional HL-2-Avg benchmark only
    chk(abs(c_new - 0.07671320486001367) < 1e-15, "exact (1-ln2)/4")
    chk(abs(c_w10_sealed - 0.006723078099173013) < 1e-14, f"exact w10_4_sealed comparator: {c_w10_sealed}")
    chk(abs(c_new / c_w10_raw - 18.51518004) < 1e-5, "18.515x over raw W10-4")
    chk(abs(c_new / c_w10_sealed - 11.41042893) < 1e-5, f"11.410x over w10_4_sealed: {c_new / c_w10_sealed}")
    chk(abs(c_new / hl_opt - 0.88539008) < 1e-6, "88.54% of conditional HL-2-Avg")

    # 2A. CATCH-2-1 & B4-W11-2-C: Plateau-bump smoothing, negative shift log(6)/L, and 1/Q = 6*N^(-1/2)*L^(-10)
    N_sm = 100000
    L_sm = math.log(N_sm)
    s_big = int(N_sm / (L_sm * math.log(L_sm)))
    old_shift_err = s_big * L_sm / N_sm
    lo_sm, hi_sm = N_sm // 3 + 1, (2 * N_sm - 1) // 3 + 1
    m_sm = hi_sm - lo_sm
    diff_cnt = 0
    for u in range(N_sm // 3 - s_big - 2, (2 * N_sm) // 3 + s_big + 3):
        in_shifted_i = (lo_sm <= (u - s_big) < hi_sm)
        x = u / N_sm
        w_is_1 = (1.0 / 3.0 + 1.0 / L_sm <= x <= 2.0 / 3.0 - 1.0 / L_sm)
        w_is_0 = (x <= 1.0 / 3.0) or (x >= 2.0 / 3.0)
        if not ((in_shifted_i and w_is_1) or ((not in_shifted_i) and w_is_0)):
            diff_cnt += 1
    plateau_frac = diff_cnt / m_sm
    L_asym = 200.0
    old_asym = 1.0 / math.log(L_asym)
    target_rate = math.sqrt(math.log(L_asym) / L_asym)
    new_asym = 6.0 / L_asym + 6.0 / (L_asym * math.log(L_asym))
    chk(old_shift_err > 0.35 and plateau_frac <= 6.0 / L_sm + 6.0 * s_big / N_sm + 1e-3,
        f"plateau bump failed: old={old_shift_err}, frac={plateau_frac}")
    chk(old_asym > target_rate and new_asym < target_rate,
        f"asymptotic plateau vs naive rate check failed: old={old_asym}, new={new_asym}, target={target_rate}")

    # B4-W11-2-C: Lower endpoint Q = sqrt(N)*L^10 / 6 gives exact 1/Q = 6 * N^(-1/2) * L^(-10)
    q_lo_sm = math.sqrt(N_sm) * (L_sm ** 10) / 6.0
    inv_q_exact = 6.0 * (N_sm ** -0.5) * (L_sm ** -10)
    chk(abs((1.0 / q_lo_sm) / inv_q_exact - 1.0) < 1e-14, "1/Q = 6 * N^(-1/2) * L^(-10) factor check")

    y_g = math.isqrt(N_sm)
    ps_g = [p for p in sieve_primes(y_g) if p > 10]
    g_mean_shift = math.fsum(math.log(p) / p for p in ps_g) / L_sm
    g_pos = [0.0] * (N_sm + 1)
    for p in ps_g:
        lp = math.log(p) / L_sm
        for u in range(p, N_sm + 1, p):
            g_pos[u] += lp
    max_abs_g = max(abs(g_pos[m] - g_mean_shift) for m in range(lo_sm, hi_sm))
    chk(max_abs_g < 1.0, f"pointwise |G(m)| must be <= 1, got {max_abs_g}")

    s_neg = -(N_sm // 7)
    max_neg_dev = max(abs(math.log(m + s_neg) / L_sm - 1.0) for m in (lo_sm, hi_sm - 1))
    chk(max_neg_dev <= math.log(6.0) / L_sm and max_neg_dev > math.log(3.0) / L_sm,
        f"negative shift needs log(6)/L not log(3)/L: dev={max_neg_dev}")

    # 2B. Exact pointwise inequality 1_{t>0}*u^2 >= t*(1-ln t)*u + (u*ln u)*t
    grid = [0.0] + [0.5 + 0.5 * i / 200.0 for i in range(201)]
    min_slack = 1e9
    eq_hits = 0
    for t in grid:
        phi1 = 0.0 if t == 0.0 else t * (1.0 - math.log(t))
        ind_t = 1.0 if t > 0.0 else 0.0
        for u in grid:
            phi2 = 0.0 if u == 0.0 else u * math.log(u)
            slack = ind_t * u * u - (phi1 * u + phi2 * t)
            if slack < min_slack:
                min_slack = slack
            if abs(slack) < 1e-14:
                eq_hits += 1
    chk(min_slack >= -1e-15, f"pointwise inequality violated: {min_slack}")
    chk(eq_hits >= 201 * 3 - 2, "equality locus on t=0, u=0, u=t")

    # 2C. Exact Pi_4 primal-dual sharpness via pi* (scoped strictly to Pi_4!)
    p00 = 1.5 - 2.0 * ln2
    mass_axis = ln2 - 0.5
    mass_diag = 0.5
    chk(p00 > 0.1137 and abs((p00 + mass_axis) - (1.0 - ln2)) < 1e-15, "pi* t=0 marginal")
    chk(abs((p00 + 2.0 * mass_axis + mass_diag) - 1.0) < 1e-15, "pi* total mass = 1")
    chk(abs((0.5 - 0.5 * ln2) - 0.5 * (1.0 - ln2)) < 1e-15, "pi* t=0 u-moment")
    chk(abs((0.25 - 0.25 * ln2) - c_new) < 1e-15, "pi* attains (1-ln2)/4 on Pi_4")

    # 2D. Lemma 2.1 Term (A) pointwise bound for arbitrary c_k in {-1, +1}
    p1_toy, p2_toy = 17, 200
    primes_toy = [p for p in sieve_primes(p2_toy) if p > p1_toy]
    L_toy = 2.0 * math.log(p2_toy)
    max_ta_ratio = 0.0
    for k in (19 * 23, 29 * 31 * 37, 1000, 17 * 19 * 101):
        s_a = sum(
            math.log(p) * abs((1.0 / (p - 1.0) if k % p != 0 else 0.0) - 1.0 / p)
            for p in primes_toy
        ) / L_toy
        ub = math.log(k) / (L_toy * p1_toy) + sum(math.log(p) / (p * (p - 1.0)) for p in primes_toy) / L_toy
        chk(s_a <= ub + 1e-15, f"Term A bound failed at k={k}")
        max_ta_ratio = max(max_ta_ratio, s_a / ub)

    # 2E. CATCH-2-2: Regression check demonstrating WHY old printed Selberg cap is WITHDRAWN
    for t_c, u_c in ((0.6, 0.7), (0.8, 0.65), (0.9, 0.55)):
        old_cap = min(
            (2.0 / (u_c * (t_c - u_c)) if u_c < t_c else 0.0),
            (2.0 / (t_c * (u_c - t_c)) if u_c > t_c else 0.0),
            8.0 / ((t_c + u_c - 1.0) ** 2),
        )
        chk(old_cap == 0.0, f"old printed cap must vanish off-diagonal, got {old_cap}")

    def diag_piecewise_gain(n_grid: int) -> float:
        h = 0.5 / n_grid
        pts = [0.5 + (i + 0.5) * h for i in range(n_grid)]
        res = []
        for i, t in enumerate(pts):
            rem = 0.5
            lf_i, rt_i = i, i + 1
            while rem > 0.0:
                lf = (pts[lf_i] / t - 1.0 - math.log(pts[lf_i] / t)) if lf_i >= 0 else 10.0
                rt = (pts[rt_i] / t - 1.0 - math.log(pts[rt_i] / t)) if rt_i < n_grid else 10.0
                if lf <= rt:
                    u = pts[lf_i]
                    lf_i -= 1
                else:
                    u = pts[rt_i]
                    rt_i += 1
                cap = 8.0 * t * u / ((t + u - 1.0) ** 2)
                if t != u:
                    cap = min(cap, 2.0 * max(t, u) / abs(t - u))
                mass = min(rem, cap * h)
                rem -= mass
                res.append(mass * h * min(lf, rt))
        return math.fsum(res)

    g100 = diag_piecewise_gain(100)
    g200 = diag_piecewise_gain(200)
    g400 = diag_piecewise_gain(400)
    chk(abs((c_new + g100) - 0.0767321410) < 1e-7 and abs((c_new + g200) - 0.0767319418) < 1e-7
        and abs((c_new + g400) - 0.0767318848) < 1e-7,
        "diagnostic withdrawn Selberg mesh match (monotone shrink toward thin margin)")

    # 2F. CATCH-2-7: Exact integer-product-key PL-all & true vs proxy nonsmooth singleton counts at 30k, 100k
    print(f"[Suite 2] UNCONDITIONAL ZFC floor (1-ln2)/4 = {c_new:.11f} ({c_new/hl_opt*100:.2f}% cond. HL, "
          f"{c_new/c_w10_raw:.2f}x W10-4, {c_new/c_w10_sealed:.2f}x w10_4_sealed) | "
          f"plateau={plateau_frac:.4f} (|G|_inf={max_abs_g:.3f}<1) | Selberg 0.0767318 WITHDRAWN (diag n=400: {c_new+g400:.8f}):", flush=True)
    primes_100k = sieve_primes(100005)
    for N, exp_pl, exp_true_s, exp_proxy_s, exp_len in (
        (30000, 0.075610794665, 1, 274, 9999),
        (100000, 0.077872160528, 9, 685, 33333),
    ):
        L = math.log(N)
        Y = math.isqrt(N + 2)
        keys, smooth = build_exact_z_keys(N + 2, Y, primes_100k)
        lo, hi = N // 3 + 1, (2 * N - 1) // 3 + 1
        m_len = hi - lo
        chk(m_len == exp_len, f"|I| mismatch at N={N}")

        x_val = [0.0] * (N + 3)
        k_fib = [0] * (N + 3)
        for q in primes_100k:
            if q > N + 2:
                break
            if q > Y:
                lq = math.log(q) / L
                for u in range(q, N + 3, q):
                    x_val[u] = lq
                    k_fib[u] = u // q

        lhs_ns_u2 = rhs_t1 = rhs_t2 = 0.0
        fib_xs: dict[int, list[float]] = defaultdict(list)
        grp_exact: dict[int, list[float]] = defaultdict(list)
        for m in range(lo, hi):
            u = x_val[m]
            t = x_val[m + 2]
            if t > 0.0:
                lhs_ns_u2 += u * u
                rhs_t1 += t * (1.0 - math.log(t)) * u
                fib_xs[k_fib[m + 2]].append(u)
            if u > 0.0:
                rhs_t2 += (u * math.log(u)) * t
            grp_exact[keys[m + 2]].append(math.log(keys[m]) / L)
        lhs_ns_u2 /= m_len
        rhs_t1 /= m_len
        rhs_t2 /= m_len
        chk(lhs_ns_u2 >= rhs_t1 + rhs_t2 - 1e-12, f"finite pointwise check failed at N={N}")

        freq = Counter(keys[m + 2] for m in range(lo, hi))
        true_ns_sing = sum(1 for m in range(lo, hi) if (not smooth[m + 2]) and freq[keys[m + 2]] == 1)
        proxy_ns_sing = sum(1 for k_key, cnt in freq.items() if cnt == 1 and 3 * k_key <= N + 3)
        chk(true_ns_sing == exp_true_s, f"true ns singletons mismatch at N={N}: {true_ns_sing}")
        chk(proxy_ns_sing == exp_proxy_s, f"proxy ns singletons mismatch at N={N}: {proxy_ns_sing}")

        mse_pl = math.fsum(
            math.fsum((y - (math.fsum(ys) / len(ys))) ** 2 for y in ys) for ys in grp_exact.values()
        ) / m_len
        chk(abs(mse_pl - exp_pl) < 1e-9, f"exact integer-key PL-all mismatch at N={N}: {mse_pl}")
        if N == 100000:
            chk(mse_pl > c_new, f"Expected N=100000 PL-all > {c_new}")

        l1_dev = 0.0
        bulk_cnt = 0
        fib_var_sum = 0.0
        for us in fib_xs.values():
            if len(us) >= 5:
                mu_k = math.fsum(us) / len(us)
                l1_dev += len(us) * abs(mu_k - 0.5)
                bulk_cnt += len(us)
                fib_var_sum += math.fsum((x - mu_k) ** 2 for x in us)
        l1_dev /= m_len
        fib_var_mse = fib_var_sum / m_len
        print(f"  N={N:6d} (|I|={m_len:5d}): LHS={lhs_ns_u2:.5f}>=RHS={rhs_t1+rhs_t2:.5f} | "
              f"bulk_L1={l1_dev:.4f} ({bulk_cnt/m_len:.3f}) | fibVar={fib_var_mse:.5f} | "
              f"PL-all(intKey)={mse_pl:.8f} | ns_sing true={true_ns_sing}/{m_len} proxy={proxy_ns_sing}/{m_len}", flush=True)
    print("[Suite 2 PASS] Part II (1-ln2)/4 & catches (CATCH-2-1, 2-2, 2-7; B4-W11-2-C) verified.", flush=True)


def suite3_full_period_fourier_and_dickman2() -> None:
    """Suite 3: Part IIIA -- Exact comb factorization, exact Fraction finite denominator tails
    (N=4 -> 0, N=60 -> 4/105, N=168 -> 13/385; B4-W11-2-A), exact closed-form DFT/Parseval on even N
    with outward error bounds (B4-W11-2-F), primorial split, and asymptotic even-N -> infty Dickman-2
    limiting tail 0.455456479971... (45.545648%, denominator classification only)."""
    primes = sieve_primes(10100)
    pset = set(primes)

    # B4-W11-2-A: Exact finite Fraction denominator-(D > N) energy fractions vs asymptotic limit
    f4 = exact_full_period_tail_fraction(4, primes)
    f60 = exact_full_period_tail_fraction(60, primes)
    f168 = exact_full_period_tail_fraction(168, primes)
    chk(f4 == Fraction(0, 1), f"N=4 finite tail must be exact 0, got {f4}")
    chk(f60 == Fraction(4, 105)
        and f60 == Fraction(1, 5) * Fraction(2, 7) * (Fraction(1, 2) + Fraction(1, 3) - Fraction(1, 6)),
        f"N=60 finite tail must be exact 4/105, got {f60}")
    chk(f168 == Fraction(13, 385), f"N=168 finite tail must be exact 13/385, got {f168}")

    print(f"[Suite 3] SV-91 Module D Full-Period Comb & Denominator-Tail Audit (NOT Nyquist; "
          f"exact finite D>N: N=4->{f4}, N=60->{f60}, N=168->{f168}):", flush=True)
    for N in (60, 210, 2310, 10000, 1001):
        sq = math.isqrt(N)
        ps = [p for p in primes if p <= sq]
        R_ps = [p for p in ps if N % p == 0]
        Q_ps = [p for p in ps if N % p != 0]
        R = 1
        for p in R_ps:
            R *= p
        hits = 0
        for x in range(sq + 1, N - sq):
            w_clear = 1 if all((x % p != 0) and ((N - x) % p != 0) for p in ps) else 0
            w_comb = 1 if (math.gcd(x, R) == 1 and all((x % p != 0) and ((N - x) % p != 0) for p in Q_ps)) else 0
            is_gp = 1 if (x in pset and (N - x) in pset) else 0
            chk(w_clear == w_comb == is_gp, f"comb mismatch at N={N}, x={x}")
            hits += w_clear
        if N % 2 == 1:
            chk(hits == 0 and 2 in Q_ps, f"odd N={N} must have empty G_Q*")
            print(f"  N={N:5d} (odd , hits=  0, 2 in Q_N => G_Q* = empty set)", flush=True)
        else:
            chk(hits > 0 and 2 in R_ps, f"even N={N} comb check")
            dp = {1: 1.0}
            tot_prod = 1.0
            for p in ps:
                w = (1.0 / (p - 1.0)) if (N % p == 0) else (2.0 / (p - 2.0))
                tot_prod *= (1.0 + w)
                new_dp = dict(dp)
                for d, val in dp.items():
                    nd = d * p
                    if nd <= N:
                        new_dp[nd] = new_dp.get(nd, 0.0) + val * w
                dp = new_dp
            frac_le = math.fsum(dp.values()) / tot_prod
            frac_gt = 1.0 - frac_le
            if N == 60:
                chk(abs(frac_gt - float(f60)) < 1e-15, f"N=60 DP vs Fraction(4,105) mismatch: {frac_gt}")
            log10_p = math.fsum(math.log10(p) for p in ps)
            print(f"  N={N:5d} (even, hits={hits:3d}, log10(P_sq)={log10_p:5.2f}) | "
                  f"full-period E(D<=N)/E={frac_le:.5f}, E(D>N)/E={frac_gt:.5f}", flush=True)

    # Full exact DFT & Parseval denominator-shell audit on Z/210Z (N=60) and Z/2310Z (N=168)
    for N, exp_frac in ((60, f60), (168, f168)):
        sq = math.isqrt(N)
        ps = [p for p in primes if p <= sq]
        R_ps = [p for p in ps if N % p == 0]
        Q_ps = [p for p in ps if N % p != 0]
        P = 1
        for p in ps:
            P *= p
        R = 1
        for p in R_ps:
            R *= p
        Q = P // R
        w_idx = [x for x in range(P) if all((x % p != 0) and ((N - x) % p != 0) for p in ps)]
        roots = [cmath.exp(-2j * math.pi * r / P) for r in range(P)]
        max_f_err = 0.0
        min_abs = 1e9
        e_by_d: dict[int, float] = defaultdict(float)
        for k in range(P):
            hat_dir = sum(roots[(k * x) % P] for x in w_idx) / P
            g = math.gcd(k, P)
            D = P // g
            s = k // g
            DR = R // math.gcd(k, R)
            DQ = Q // math.gcd(k, Q)
            fac = 1.0
            for p in R_ps:
                if DR % p != 0:
                    fac *= (1.0 - 1.0 / p)
            for p in Q_ps:
                if DQ % p != 0:
                    fac *= (1.0 - 2.0 / p)
            mu_d = -1 if (sum(1 for p in ps if D % p == 0) % 2 == 1) else 1
            dq_ps = [p for p in Q_ps if DQ % p == 0]
            divs = [1]
            for p in dq_ps:
                divs += [d * p for d in divs]
            klo = 0.0 + 0.0j
            for d1 in divs:
                d2 = DQ // d1
                if d2 == 1:
                    klo += 1.0
                else:
                    inv = pow(DR * d1, -1, d2)
                    klo += cmath.exp(-2j * math.pi * ((s * N * inv) % d2) / d2)
            hat_exact = fac * (mu_d / D) * klo
            max_f_err = max(max_f_err, abs(hat_dir - hat_exact))
            min_abs = min(min_abs, abs(hat_dir))
            e_by_d[D] += abs(hat_dir) ** 2
        base_e = 1.0
        for p in R_ps:
            base_e *= (1.0 - 1.0 / p) ** 2
        for p in Q_ps:
            base_e *= (1.0 - 2.0 / p) ** 2
        max_e_err = 0.0
        for D, ev in e_by_d.items():
            DR = math.gcd(D, R)
            DQ = math.gcd(D, Q)
            pred = base_e
            for p in R_ps:
                if DR % p == 0:
                    pred /= (p - 1.0)
            for p in Q_ps:
                if DQ % p == 0:
                    pred *= 2.0 / (p - 2.0)
            max_e_err = max(max_e_err, abs(ev - pred))
        e_tot = math.fsum(e_by_d.values())
        e_gt_frac = math.fsum(ev for D, ev in e_by_d.items() if D > N) / e_tot
        chk(abs(e_gt_frac - float(exp_frac)) < 1e-14, f"DFT shell tail mismatch at N={N}: {e_gt_frac} vs {exp_frac}")
        chk(max_f_err <= 2.0e-16 and max_e_err <= 5.0e-17 and min_abs > 0.0,
            f"full DFT/Parseval outward check at N={N}: f={max_f_err}, e={max_e_err}")
        print(f"  Full-period DFT Z/{P}Z (N={N}): max_F_err={max_f_err:.3e}<=2.0e-16, "
              f"max_E_err={max_e_err:.3e}<=5.0e-17, D>N={exp_frac}, 100% ({P}/{P}) nonzero", flush=True)

    # Primorial split at p = L: sum_{p|N} log(p)/p <= sum_{p<=L} log(p)/p + (log N)/L
    for prim_ps in ((2, 3, 5, 7), (2, 3, 5, 7, 11), (2, 3, 5, 7, 11, 13), (2, 3, 5, 7, 11, 13, 17)):
        n_pr = 1
        for p in prim_ps:
            n_pr *= p
        L_pr = math.log(n_pr)
        lhs_pr = sum(math.log(p) / p for p in prim_ps)
        rhs_pr = sum(math.log(p) / p for p in primes if p <= L_pr) + math.log(n_pr) / L_pr
        chk(lhs_pr <= rhs_pr + 1e-15, f"primorial split bound failed at N={n_pr}")

    # Asymptotic even-N -> infty Dickman-2 full-period denominator tail 1 - e^{-2*gamma}*(9/2 - 4*ln 2)
    gamma_e = 0.5772156649015329
    ln2 = math.log(2.0)
    p_le_2 = math.exp(-2.0 * gamma_e) * (4.5 - 4.0 * ln2)
    tail_exact = 1.0 - p_le_2
    chk(abs(tail_exact - 0.45545647997104444) < 1e-14, f"exact Dickman-2 tail mismatch: {tail_exact}")
    n_q = 4000
    h = 2.0 / n_q
    eg = math.exp(-gamma_e)
    f1 = lambda x: eg if x <= 1.0 else eg * (1.0 - math.log(x))
    F1 = lambda x: eg * x if x <= 1.0 else eg * (2.0 * x - 1.0 - x * math.log(x))
    conv = (0.5 * (f1(0.0) * F1(2.0) + f1(2.0) * F1(0.0)) + math.fsum(f1(i * h) * F1(2.0 - i * h) for i in range(1, n_q))) * h
    chk(abs(conv - p_le_2) <= 1.0e-8, f"Dickman-2 convolution error {abs(conv - p_le_2)}")
    print(f"  Asymptotic even-N->inf Dickman-2 D>N limit: 1 - e^(-2g)*(9/2-4ln2) = {tail_exact:.12f} "
          f"(conv_err={abs(conv - p_le_2):.2e}<=1.0e-8)", flush=True)
    print("[Suite 3 PASS] Full-period comb, exact Fraction finite tails, DFT/Parseval & asymptotic 45.545648% limit verified.", flush=True)


def suite4_scoped_softmin_and_counterexamples() -> None:
    """Suite 4: Part IIIB -- Scoped soft-min (nonempty interior N>=6 vs empty N=4,5; odd N=105 z=1 -> 84
    vs z=2 -> 0, B4-W11-2-D; uniform S_beta sufficiency beta > sqrt(N)*ln pi(sqrt N)), explicit
    counterexamples N=10 with exact d_3(5)=2/3 and high-precision 0.13947431153923 / -0.43838476885868
    (B2-W11-2-C / B4-W11-2-F), odd N, N=60 z=7<sqrt(60), shell (4,-4,0), & exact floor icbrt."""
    primes = sieve_primes(10100)
    _, lam = mobius_and_liouville(10100)

    def interior_window(N_val: int) -> list[int]:
        sq_v = math.isqrt(N_val)
        return [x for x in range(1, N_val) if (x * x > N_val) and ((N_val - x) * (N_val - x) > N_val)]

    # B4-W11-2-D: Interior window I_in = (sqrt(N), N - sqrt(N)) cap Z is empty at N=4,5 and nonempty for N>=6
    chk(len(interior_window(4)) == 0 and len(interior_window(5)) == 0, "N=4,5 must have empty interior I_in")
    chk(interior_window(6) == [3], "N=6 must be the smallest nonempty interior I_in={3}")

    # B4-W11-2-D: Odd N=105 truncation requires z >= 2 (z=1 leaves all 84 interior integers; z=2 leaves 0)
    i_in_105 = interior_window(105)
    chk(len(i_in_105) == 84, f"odd N=105 interior size must be 84, got {len(i_in_105)}")
    surv_105_z1 = sum(1 for x in i_in_105 if all((x % p != 0) and ((105 - x) % p != 0) for p in primes if p <= 1))
    surv_105_z2 = sum(1 for x in i_in_105 if all((x % p != 0) and ((105 - x) % p != 0) for p in primes if p <= 2))
    chk(surv_105_z1 == 84 and surv_105_z2 == 0,
        f"odd N=105 truncation mismatch: z=1->{surv_105_z1}, z=2->{surv_105_z2}")

    def lse_min_pr_max_co(N_val: int, beta_val: float) -> tuple[float, float]:
        sq_v = math.isqrt(N_val)
        ps_v = [p for p in primes if p <= sq_v]
        min_p, max_c = 1e9, -1e9
        for x in range(sq_v + 1, N_val // 2 + 1):
            dists = [min(x % p, (N_val - x) % p) / p for p in ps_v]
            val = -math.log(math.fsum(math.exp(-beta_val * d) for d in dists)) / beta_val
            if min(dists) > 0.0:
                if val < min_p:
                    min_p = val
            else:
                if val > max_c:
                    max_c = val
        return min_p, max_c

    # 4A. Even N=60 F_beta DFT (100% nonzero) vs Odd N=105 F_beta DFT (CATCH-2-5: ALL odd frequencies VANISH!)
    beta_chk = 1.5
    th = 1.0 - math.exp(-beta_chk)
    P60 = 210
    roots60 = [cmath.exp(-2j * math.pi * r / P60) for r in range(P60)]
    f60 = [math.exp(-beta_chk * sum(1 for p in (2, 3, 5, 7) if (x % p == 0) or ((60 - x) % p == 0))) for x in range(P60)]
    max_fb_err = 0.0
    min_fb_even = 1e9
    for k in range(P60):
        hat_dir = sum(f60[x] * roots60[(k * x) % P60] for x in range(P60)) / P60
        g = math.gcd(k, P60)
        D = P60 // g
        s = k // g
        DR = 30 // math.gcd(k, 30)
        DQ = 7 // math.gcd(k, 7)
        wD = sum(1 for p in (2, 3, 5, 7) if D % p == 0)
        fac = 1.0
        for p in (2, 3, 5):
            if DR % p != 0:
                fac *= (1.0 - th / p)
        if DQ == 1:
            fac *= (1.0 - 2.0 * th / 7.0)
        klo = 1.0 if DQ == 1 else (1.0 + cmath.exp(-2j * math.pi * ((s * 60 * pow(DR, -1, 7)) % 7) / 7))
        hat_ex = fac * (((-th) ** wD) / D) * klo
        max_fb_err = max(max_fb_err, abs(hat_dir - hat_ex))
        min_fb_even = min(min_fb_even, abs(hat_dir))
    chk(max_fb_err <= 5.0e-16 and min_fb_even > 0.0, f"even N=60 F_beta DFT outward check failed: {max_fb_err}")

    f_odd = [math.exp(-beta_chk * sum(1 for p in (2, 3, 5, 7) if (x % p == 0) or ((105 - x) % p == 0))) for x in range(P60)]
    max_odd_mode = max(
        abs(sum(f_odd[x] * roots60[(k * x) % P60] for x in range(P60)) / P60)
        for k in range(1, P60, 2)
    )
    chk(max_odd_mode <= 5.0e-17, f"odd N=105 must have ALL odd Fourier modes zero, got {max_odd_mode}")

    # 4B. CATCH-2-5, CATCH-2-6, B2-W11-2-C & B4-W11-2-F: Counterexample N=10
    i_in_10 = [4, 5, 6]
    w_10 = [1 - lam[x] * lam[10 - x] for x in i_in_10]
    chk(w_10 == [0, 0, 0], f"N=10 I_in={i_in_10} must have all w_- == 0, got {w_10}")
    d2_5 = min(5 % 2, (10 - 5) % 2) / 2.0
    d3_5 = min(5 % 3, (10 - 5) % 3) / 3.0
    chk(abs(d2_5 - 0.5) < 1e-15 and abs(d3_5 - (2.0 / 3.0)) < 1e-15, f"N=10 exact residues d2(5)={d2_5}, d3(5)={d3_5}")
    s5_half_sq10 = s4_half_sq10 = 0.0
    for beta_10 in (0.01, 0.5, 0.5 * math.sqrt(10), 5.0):
        r10 = [sum(1 for p in (2, 3) if (x % p == 0) or ((10 - x) % p == 0)) for x in i_in_10]
        ip_10 = sum(math.exp(-beta_10 * r) * w for r, w in zip(r10, w_10))
        chk(ip_10 == 0.0, f"N=10 <F_beta, w_-> must be 0 at beta={beta_10}")
        s_prime_10, s_comp_10 = lse_min_pr_max_co(10, beta_10)
        s_prime_closed = -math.log(math.exp(-beta_10 * 0.5) + math.exp(-beta_10 * (2.0 / 3.0))) / beta_10
        s_comp_closed = -math.log(2.0) / beta_10
        chk(abs(s_prime_10 - s_prime_closed) < 1e-14 and abs(s_comp_10 - s_comp_closed) < 1e-14,
            f"N=10 closed-form mismatch at beta={beta_10}: {s_prime_10} vs {s_prime_closed}")
        chk(s_prime_10 > s_comp_10, f"N=10 S_beta must separate at beta={beta_10}")
        if abs(beta_10 - 0.5 * math.sqrt(10)) < 1e-12:
            s5_half_sq10, s4_half_sq10 = s_prime_10, s_comp_10
    # B4-W11-2-F: High-precision reference constants verified to < 1e-13
    chk(abs(s5_half_sq10 - 0.13947431153923) < 1e-13 and abs(s4_half_sq10 - (-0.43838476885868)) < 1e-13
        and s5_half_sq10 > 0.0 > s4_half_sq10,
        f"N=10 at beta=sqrt(10)/2 mismatch: S(5)={s5_half_sq10:.14f}, S(4)={s4_half_sq10:.14f}")

    for N_sm_ce in (10, 12, 14, 16, 20):
        mp, mc = lse_min_pr_max_co(N_sm_ce, 0.5 * math.sqrt(N_sm_ce))
        chk(mp > mc, f"Expected N={N_sm_ce} counterexample to separate at 0.5*sqrt(N): {mp} vs {mc}")

    for N_suf in (10, 60, 210, 2310, 10000):
        sq_s = math.isqrt(N_suf)
        pi_sq = sum(1 for p in primes if p <= sq_s)
        beta_suff = math.sqrt(N_suf) * math.log(pi_sq) + 1e-6
        mp_s, mc_s = lse_min_pr_max_co(N_suf, beta_suff)
        chk(mp_s > 0.0 >= mc_s, f"Uniform sufficiency threshold 0 failed at N={N_suf}: {mp_s}, {mc_s}")

    # 4C. CATCH-2-5 & CATCH-2-7: Main audit on N = 60, 210, 2310, 10000, 1001 with EXACT icbrt & z=p_max counterexamples
    print(f"[Suite 4] F_beta even DFT err={max_fb_err:.3e}<=5.0e-16 | odd N=105 max_odd={max_odd_mode:.3e}<=5.0e-17 "
          f"(z=1:{surv_105_z1}, z=2:{surv_105_z2}) | I_in(4,5)=empty | "
          f"N=10 w_-={w_10}, d3(5)=2/3, S(5)={s5_half_sq10:+.14f}>S(4)={s4_half_sq10:+.14f}:", flush=True)
    for N, exp_z in ((60, 3), (210, 5), (2310, 13), (10000, 21), (1001, 10)):
        sq = math.isqrt(N)
        ps = [p for p in primes if p <= sq]
        xs = list(range(sq + 1, N - sq))
        r_vals = [sum(1 for p in ps if (x % p == 0) or ((N - x) % p == 0)) for x in xs]
        wm_vals = [1 - lam[x] * lam[N - x] for x in xs]
        is_gp = [1 if r == 0 else 0 for r in r_vals]

        chk(sum(g * w for g, w in zip(is_gp, wm_vals)) == 0, f"exact W_N on w_- != 0 at N={N}")
        mean_r = math.fsum(r_vals) / len(xs)
        row_parts = []
        for beta in (0.5, 2.0):
            f_vals = [math.exp(-beta * r) for r in r_vals]
            chk(math.fsum(f_vals) / len(xs) >= math.exp(-beta * mean_r) - 1e-12, f"Jensen failed at N={N}, b={beta}")
            s_pr = math.fsum(f for f, g in zip(f_vals, is_gp) if g == 1)
            s_co = math.fsum(f for f, g in zip(f_vals, is_gp) if g == 0)
            s_wm = math.fsum(f * w for f, w in zip(f_vals, wm_vals))
            if N % 2 == 0:
                row_parts.append(f"b={beta}:co/pr={s_co/s_pr:.2f}x,w-={s_wm:.1f}")
            else:
                chk(s_pr == 0.0, f"odd N={N} prime sum nonzero")
                row_parts.append(f"b={beta}:pr=0,co={s_co:.1f},w-={s_wm:.1f}")

        z_cut = icbrt(N)
        chk(z_cut == exp_z and z_cut ** 3 <= N < (z_cut + 1) ** 3, f"exact floor icbrt mismatch at N={N}: {z_cut}")
        ps_z = [p for p in ps if p <= z_cut]
        tz_surv = [w for x, w in zip(xs, wm_vals) if all((x % p != 0) and ((N - x) % p != 0) for p in ps_z)]
        tz_hits = len(tz_surv)
        tz_wm_pos = sum(1 for w in tz_surv if w > 0)

        z_max = ps[-1]
        chk(z_max < math.sqrt(N), f"z_max={z_max} must be < sqrt({N})")
        zm_surv = [w for x, w in zip(xs, wm_vals) if all((x % p != 0) and ((N - x) % p != 0) for p in ps if p <= z_max)]
        zm_wm_pos = sum(1 for w in zm_surv if w > 0)
        chk(zm_wm_pos == 0 and len(zm_surv) == sum(is_gp),
            f"z_max={z_max} < sqrt({N}) must match W_N with 0 w_- leakage, got {len(zm_surv)}/{sum(is_gp)}, w-={zm_wm_pos}")

        sh_msg = ""
        lse_msg = ""
        if N % 2 == 0:
            q_ps = [p for p in ps if N % p != 0]
            m0 = m1 = mge2 = 0
            for x, w in zip(xs, wm_vals):
                if math.gcd(x, N) != 1 or math.gcd(N - x, N) != 1:
                    continue
                rq = sum(1 for p in q_ps if (x % p == 0) or ((N - x) % p == 0))
                m0 += w
                m1 += -rq * w
                mge2 += ((1 if rq == 0 else 0) - 1 + rq) * w
            chk(m0 + m1 + mge2 == 0, f"shell conservation failed at N={N}")
            if N == 60:
                chk((m0, m1, mge2) == (4, -4, 0), f"N=60 shell counterexample expected (4,-4,0), got {(m0,m1,mge2)}")
            sh_msg = f" | shells=({m0},{m1},+{mge2})"
            mp_sub, mc_sub = lse_min_pr_max_co(N, 0.5 * math.sqrt(N))
            chk(mc_sub > mp_sub, f"Empirical overlap at 0.5*sqrt({N}) expected")
            lse_msg = f" | z_max={z_max}:0_leak | S_0.5sq:overlap"
        else:
            chk(tz_hits == 0 and tz_wm_pos == 0 and len(zm_surv) == 0, f"odd N={N} truncation must yield 0 survivors")
            lse_msg = " | odd:0_surv"

        print(f"  N={N:5d} | " + " | ".join(row_parts) + f" | W^(z={z_cut}):{tz_hits}({tz_wm_pos})" + sh_msg + lse_msg, flush=True)
    print("[Suite 4 PASS] Scoped soft-min & all counterexamples (CATCH-2-5, 2-6, 2-7; B2-W11-2-C; B4-W11-2-D, F) verified.", flush=True)


def main() -> None:
    t0 = time.perf_counter()
    suite1_multivariate_floors_and_catches()
    suite2_discontinuous_gn_sealed()
    suite3_full_period_fourier_and_dickman2()
    suite4_scoped_softmin_and_counterexamples()
    dt = time.perf_counter() - t0
    print(f"ALL 4 SUITES PASSED ({ASSERT_COUNT} assertions, 0 errors) in {dt:.2f} s.", flush=True)


if __name__ == "__main__":
    main()
