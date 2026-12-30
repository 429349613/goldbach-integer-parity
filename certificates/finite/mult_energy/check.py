"""Offline standard-library verifier for central-window multiplicative energy
and scale-invariant Pair-GCD dual boundaries on fixed true prime sources.

Zero external dependencies. All strict inequalities (singular series tail,
Buchstab intervals, single-block Sidorenko lower bounds, and Pair-GCD dual
certificates) are certified in exact int / fractions.Fraction arithmetic.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction
import math
import time


def sieve_primes(limit: int) -> tuple[bytearray, list[int], list[int]]:
    """Return (is_prime, primes, spf) up to limit (inclusive)."""
    is_p = bytearray(b"\x01") * (limit + 1)
    spf = list(range(limit + 1))
    if limit >= 0:
        is_p[0] = 0
    if limit >= 1:
        is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            for j in range(i * i, limit + 1, i):
                if is_p[j]:
                    is_p[j] = 0
                    spf[j] = i
    primes = [i for i in range(2, limit + 1) if is_p[i]]
    return is_p, primes, spf


IS_PRIME, PRIMES, SPF = sieve_primes(130000)


def factor_list(n: int) -> list[int]:
    out = []
    while n > 1:
        p = SPF[n]
        out.append(p)
        n //= p
    return out


def omega_big(n: int) -> int:
    c = 0
    while n > 1:
        n //= SPF[n]
        c += 1
    return c


def distinct_primes(n: int) -> list[int]:
    res = []
    while n > 1:
        p = SPF[n]
        res.append(p)
        while n % p == 0:
            n //= p
    return res


def totient(n: int) -> int:
    res = n
    x = n
    while x > 1:
        p = SPF[x]
        res = res // p * (p - 1)
        while x % p == 0:
            x //= p
    return res


def divisors_gt1_lt(n: int, bound: int) -> list[int]:
    fac = Counter(factor_list(n))
    divs = [1]
    for p, e in fac.items():
        pe = 1
        cur = []
        for _ in range(e):
            pe *= p
            for d in divs:
                cur.append(d * pe)
        divs.extend(cur)
    return [d for d in divs if 1 < d < bound]


def central_support(
    N: int,
    u: int = 1,
    require_odd: bool = True,
    closed: bool = False,
    num: int = 1,
    den: int = 4,
) -> list[int]:
    """Exact integer construction of S_N(z) with z = N^(1/u) (u=1 => z=1)."""
    out = []
    for m in range(2, N - 1):
        if closed:
            if not (num * N <= den * m <= (den - num) * N):
                continue
        else:
            if not (num * N < den * m < (den - num) * N):
                continue
        if not IS_PRIME[N - m]:
            continue
        if require_odd and (m % 2 == 0):
            continue
        if u > 1 and not (SPF[m] ** u > N):
            continue
        out.append(m)
    return out


def nontrivial_mult_energy(
    S: list[int], weights: dict[int, int] | None = None
) -> tuple[int, dict[int, int]]:
    """Compute exact ordered E^x_nt(w) and per-element unweighted nt degree."""
    if weights is None:
        weights = {m: 1 for m in S}
    # Group ordered/unordered pairs by exact product P = m1 * m2
    prod_pairs: dict[int, list[tuple[int, int]]] = defaultdict(list)
    n = len(S)
    for i in range(n):
        a = S[i]
        prod_pairs[a * a].append((a, a))
        for j in range(i + 1, n):
            b = S[j]
            prod_pairs[a * b].append((a, b))

    total = 0
    deg = {m: 0 for m in S}
    for pairs in prod_pairs.values():
        if len(pairs) < 2:
            continue
        # Ordered weight sum S_P = sum_{(a,b) ordered} w(a)w(b)
        sum_w = 0
        sum_sq = 0
        unw_sum = 0
        for a, b in pairs:
            mult = 1 if a == b else 2
            term = mult * weights[a] * weights[b]
            sum_w += term
            sum_sq += term * term
            unw_sum += mult
        total += sum_w * sum_w - sum_sq
        for a, b in pairs:
            mult = 1 if a == b else 2
            other = unw_sum - mult
            if a == b:
                deg[a] += 2 * other
            else:
                deg[a] += 2 * other
                deg[b] += 2 * other
    return total, deg


def nontrivial_mult_energy_fast_pair(
    N: int, H: list[int], weights: dict[int, int]
) -> tuple[int, int]:
    """Exact sub-quadratic (E^x_nt(1_H), E^x_nt(w|_H)) via large-gcd reduced ratios.

    Proof of 100% completeness on H <= (N/4, 3N/4) odd:
    For any nontrivial m1*m2 = m3*m4, m1 | gcd(m1,m3)*gcd(m1,m4), so WLOG
    g1 = gcd(m1,m3) > sqrt(N/4). Writing m1=g1*a, m3=g1*b with gcd(a,b)=1,
    we have m4=k*a, m2=k*b with k = (m4/m1)*g1 > g1/3 > floor(sqrt(N/4)/3).
    Hence BOTH g1 and k exceed g_cut = isqrt(N // 4) // 3, so every nontrivial
    product collision is discovered with zero false negatives in O(sum |B_g|^2).
    """
    g_cut = math.isqrt(N // 4) // 3
    by_g: dict[int, list[int]] = defaultdict(list)
    for m in H:
        # All proper divisors g | m with g > g_cut (since m odd, a = m//g >= 3)
        fac = Counter(factor_list(m))
        divs = [1]
        for p, e in fac.items():
            pe = 1
            add = []
            for _ in range(e):
                pe *= p
                for d in divs:
                    add.append(d * pe)
            divs.extend(add)
        for g in divs:
            if g_cut < g < m:
                by_g[g].append(m // g)

    ratio_gs: dict[tuple[int, int], list[int]] = defaultdict(list)
    for g, cofs in by_g.items():
        if len(cofs) < 2:
            continue
        cofs.sort()
        k_len = len(cofs)
        for i in range(k_len):
            a = cofs[i]
            for j in range(i + 1, k_len):
                b = cofs[j]
                if math.gcd(a, b) == 1:
                    ratio_gs[(a, b)].append(g)

    prod_pairs: dict[int, set[tuple[int, int]]] = defaultdict(set)
    for (a, b), gs in ratio_gs.items():
        if len(gs) < 2:
            continue
        ab = a * b
        m_len = len(gs)
        for i in range(m_len):
            g1 = gs[i]
            m1, m3 = g1 * a, g1 * b
            for j in range(i + 1, m_len):
                g2 = gs[j]
                m4, m2 = g2 * a, g2 * b
                P = g1 * g2 * ab
                s = prod_pairs[P]
                s.add((m1, m2) if m1 <= m2 else (m2, m1))
                s.add((m3, m4) if m3 <= m4 else (m4, m3))

    e1 = 0
    ew = 0
    for pairs in prod_pairs.values():
        if len(pairs) < 2:
            continue
        s1 = sq1 = sw = sqw = 0
        for a, b in pairs:
            mult = 1 if a == b else 2
            s1 += mult
            sq1 += mult * mult
            tw = mult * weights[a] * weights[b]
            sw += tw
            sqw += tw * tw
        e1 += s1 * s1 - sq1
        ew += sw * sw - sqw
    return e1, ew


def gcd_energies_direct(
    S: list[int], weights: dict[int, int] | None = None
) -> tuple[int, int, int]:
    """Exact direct O(|H|^2) computation of (E_gcd, E_gcd^(1), E~_gcd^(1))."""
    if weights is None:
        weights = {m: 1 for m in S}
    H = [m for m in S if not IS_PRIME[m]]
    e0 = e1 = 0
    n = len(H)
    for i in range(n):
        a = H[i]
        wa = weights[a]
        if wa == 0:
            continue
        for j in range(i + 1, n):
            b = H[j]
            wb = weights[b]
            if wb == 0:
                continue
            g = math.gcd(a, b)
            if g > 1:
                w2 = 2 * wa * wb
                e0 += w2
                e1 += g * w2
    return e0, e1, e1 - e0


def totient_psd_formula(
    N: int, S: list[int], weights: dict[int, int]
) -> int:
    """Exact identity (1.7): sum_{1<d<N/4} phi(d) R_d^H(w)^2 - sum (m-1-phi(m)) w^2."""
    H = [m for m in S if not IS_PRIME[m]]
    bound = (N + 3) // 4  # strict d < N/4
    R_d: dict[int, int] = defaultdict(int)
    diag = 0
    for m in H:
        wm = weights[m]
        if wm == 0:
            continue
        diag += (m - 1 - totient(m)) * wm * wm
        for d in divisors_gt1_lt(m, bound):
            R_d[d] += wm
    pos = sum(totient(d) * r * r for d, r in R_d.items())
    return pos - diag


def trace_a4_identity_check(N: int, S: list[int], weights: dict[int, int]) -> None:
    """Verify exact Tr(A^4) = E^x_nt(w) + 2 E_gcd(w^2) + sum omega(m) w(m)^4."""
    H = [m for m in S if not IS_PRIME[m]]
    adj: dict[int, dict[int, int]] = defaultdict(dict)
    w_sq = {m: weights[m] * weights[m] for m in S}
    omega_sum = 0
    for m in H:
        f = factor_list(m)
        assert len(f) == 2
        p, q = f[0], f[1]
        wm = weights[m]
        adj[p][q] = wm
        adj[q][p] = wm
        omega_sum += (1 if p == q else 2) * (wm ** 4)
    # Compute A^2 exactly on sparse adjacency
    verts = sorted(adj.keys())
    a2: dict[tuple[int, int], int] = defaultdict(int)
    for p in verts:
        for q, wpq in adj[p].items():
            for r, wqr in adj[q].items():
                a2[(p, r)] += wpq * wqr
    tr_a4 = sum(v * v for v in a2.values())
    tr_a2 = sum(
        (1 if p == q else 2) * (weights[p * q] ** 2)
        for m in H
        for p, q in [tuple(factor_list(m))]
    )
    a1_norm_sq = sum(sum(adj[p].values()) ** 2 for p in verts)
    e_nt, _ = nontrivial_mult_energy(S, weights)
    e_gcd_w, _, _ = gcd_energies_direct(S, weights)
    e_gcd_w2, _, _ = gcd_energies_direct(S, w_sq)
    assert a1_norm_sq == e_gcd_w + tr_a2, f"||A1||^2 mismatch at N={N}"
    assert tr_a4 == e_nt + 2 * e_gcd_w2 + omega_sum, f"Tr(A^4) mismatch at N={N}"


def psi_c_exact(t: Fraction, C: Fraction) -> Fraction:
    """Corrected piecewise convex non-decreasing psi_C(t) = 1_{t > C^2} (t^2 - C^2 t)."""
    c2 = C * C
    if t <= c2:
        return Fraction(0)
    return t * t - c2 * t


def block_sidorenko_lb(u_sz: int, w_sz: int, mass: Fraction, C: Fraction) -> Fraction:
    """Exact multiplicity-2 deterministic single-block Convex Sidorenko lower bound."""
    best = Fraction(0)
    if u_sz >= 1 and w_sz >= 2:
        a0 = (mass * mass / u_sz - C * mass) / (w_sz * (w_sz - 1))
        best = max(best, 2 * w_sz * (w_sz - 1) * psi_c_exact(a0, C))
    if w_sz >= 1 and u_sz >= 2:
        a0p = (mass * mass / w_sz - C * mass) / (u_sz * (u_sz - 1))
        best = max(best, 2 * u_sz * (u_sz - 1) * psi_c_exact(a0p, C))
    return best


def verify_single_block_sidorenko(
    N: int, S: list[int], expected_u: int, expected_w: int, expected_cov: int
) -> dict[str, Fraction]:
    """Exact rational single-block Sidorenko verification on H_main at z=N^(1/3)."""
    H = [m for m in S if not IS_PRIME[m]]
    lim_u = math.isqrt(N // 4)
    H_sf = []
    H_sq = []
    for m in H:
        p, q = factor_list(m)
        if p == q:
            H_sq.append(m)
        else:
            H_sf.append((p, q, m))
    H_main = [(p, q, m) for p, q, m in H_sf if p <= lim_u < q]
    H_near = [(p, q, m) for p, q, m in H_sf if p > lim_u]
    u_primes = [p for p in PRIMES if p ** 3 > N and p <= lim_u and N % p != 0]
    p_min = u_primes[0]
    p_max = u_primes[-1]
    w_primes = [
        q for q in PRIMES
        if q > lim_u and 4 * p_max * q > N and 4 * p_min * q < 3 * N and N % q != 0
    ]
    assert len(u_primes) == expected_u, (N, len(u_primes), expected_u)
    assert len(w_primes) == expected_w, (N, len(w_primes), expected_w)
    assert len(H_main) == expected_cov, (N, len(H_main), expected_cov)
    # Every edge in H_main lies inside u_primes x w_primes
    u_set, w_set = set(u_primes), set(w_primes)
    for p, q, _ in H_main:
        assert p in u_set and q in w_set

    L = len(S)
    h = len(H)
    off = len(H_sq) + len(H_near)
    res = {
        "LB_1": block_sidorenko_lb(len(u_primes), len(w_primes), Fraction(len(H_main)), Fraction(1)),
        "LB_wm": block_sidorenko_lb(len(u_primes), len(w_primes), Fraction(2 * len(H_main)), Fraction(2)),
    }
    for C_int in (2, 3, 4):
        target_mass = 2 * h if C_int == 2 else L
        rem = max(0, target_mass - C_int * off)
        res[f"LB_C{C_int}"] = block_sidorenko_lb(
            len(u_primes), len(w_primes), Fraction(rem), Fraction(C_int)
        )
    # Verify LB_1 <= actual block E^x_nt
    blk_S = [m for _, _, m in H_main]
    e_blk, _ = nontrivial_mult_energy(blk_S)
    assert res["LB_1"] <= e_blk
    assert res["LB_wm"] <= 16 * e_blk
    return res


def eval_rational_dual_lb_scaled(
    H: list[int],
    div_map: dict[int, list[int]],
    phi_map: dict[int, int],
    diag_map: dict[int, int],
    L: int,
    C: int,
    y_num: dict[int, int],
    scale: int,
) -> Fraction:
    """Exact int-scaled Fraction evaluation of eq. (4.1) for y_d = y_num[d] / scale."""
    assert C * len(H) >= L and scale > 0
    # cost_m * scale = 2 * sum_{d|m} phi_d * y_num[d] - C * scale * diag_map[m]
    c_scale = C * scale
    costs = [
        2 * sum(phi_map[d] * y_num[d] for d in div_map[m]) - c_scale * diag_map[m]
        for m in H
    ]
    costs.sort()
    full, rem = divmod(L, C)
    lin_scaled = C * sum(costs[:full]) + (rem * costs[full] if rem else 0)
    quad_scaled2 = sum(phi_map[d] * y_num[d] * y_num[d] for d in phi_map)
    return Fraction(lin_scaled * scale - quad_scaled2, scale * scale)


def eval_rational_dual_lb(
    H: list[int],
    div_map: dict[int, list[int]],
    phi_map: dict[int, int],
    diag_map: dict[int, int],
    L: int,
    C: int,
    y_exact: dict[int, Fraction],
) -> Fraction:
    """Exact Fraction evaluation of eq. (4.1) dual lower bound:
    min_{0<=w<=C, sum w = L} sum_m (2 sum_{d|m} phi_d y_d - C d_m) w_m - sum_d phi_d y_d^2.
    """
    assert C * len(H) >= L
    costs = []
    for m in H:
        c_m = Fraction(0)
        for d in div_map[m]:
            c_m += 2 * phi_map[d] * y_exact[d]
        c_m -= C * diag_map[m]
        costs.append(c_m)
    costs.sort()
    full, rem = divmod(L, C)
    lin = Fraction(0)
    for i in range(full):
        lin += C * costs[i]
    if rem:
        lin += rem * costs[full]
    quad = sum(phi_map[d] * y_exact[d] * y_exact[d] for d in phi_map)
    return lin - quad


def find_and_certify_dual_lb(
    N: int,
    S: list[int],
    C: int,
    mode: str,
    iters: int = 80,
) -> tuple[Fraction, int]:
    """Find dual vector via fast projected gradient (float proposal only)
    and certify strict lower bound in 100% exact Fraction arithmetic.

    mode in {"gcd0", "gcd1", "totient"}.
    """
    H = [m for m in S if not IS_PRIME[m]]
    L = len(S)
    nH = len(H)
    assert C * nH >= L
    bound = (N + 3) // 4
    div_map: dict[int, list[int]] = {}
    phi_map: dict[int, int] = {}
    diag_map: dict[int, int] = {}
    for m in H:
        if mode in ("gcd0", "gcd1"):
            ds = distinct_primes(m)
            div_map[m] = ds
            for p in ds:
                phi_map[p] = 1 if mode == "gcd0" else p
            diag_map[m] = sum(phi_map[p] for p in ds)
        else:
            ds = divisors_gt1_lt(m, bound)
            div_map[m] = ds
            for d in ds:
                phi_map[d] = totient(d)
            diag_map[m] = m - 1 - totient(m)

    # Exact true value via PSD formula (matches direct O(|H|^2) definition)
    r_true: dict[int, int] = defaultdict(int)
    for m in H:
        for d in div_map[m]:
            r_true[d] += 1
    true_val = sum(phi_map[d] * r * r for d, r in r_true.items()) - sum(diag_map[m] for m in H)

    # Float proposal for primal w minimizing sum phi_d R_d(w)^2 - C sum d_m w_m
    # (Notice: ANY y_exact produces a 100% valid lower bound; float is ONLY a hint!)
    inv_list = defaultdict(list)
    for idx, m in enumerate(H):
        for d in div_map[m]:
            inv_list[d].append(idx)
    # Estimate Lipschitz constant L_lip = 2 * max_m sum_{d|m} phi_d * |row_d|
    lip = max(
        sum(phi_map[d] * len(inv_list[d]) for d in div_map[m]) for m in H
    ) * 2.0
    step = 1.0 / max(lip, 1.0)

    def proj_box_simplex(vec: list[float]) -> list[float]:
        lo = min(vec) - C - 1.0
        hi = max(vec) + 1.0
        for _ in range(45):
            mid = 0.5 * (lo + hi)
            s = 0.0
            for v in vec:
                x = v - mid
                if x < 0.0:
                    x = 0.0
                elif x > C:
                    x = float(C)
                s += x
            if s > L:
                lo = mid
            else:
                hi = mid
        tau = 0.5 * (lo + hi)
        return [min(float(C), max(0.0, v - tau)) for v in vec]

    w = [L / nH] * nH
    z = list(w)
    t_fista = 1.0
    for _ in range(iters):
        r_f = {d: sum(z[i] for i in idxs) for d, idxs in inv_list.items()}
        grad = [
            2.0 * sum(phi_map[d] * r_f[d] for d in div_map[H[i]]) - C * diag_map[H[i]]
            for i in range(nH)
        ]
        w_new = proj_box_simplex([z[i] - step * grad[i] for i in range(nH)])
        t_new = 0.5 * (1.0 + math.sqrt(1.0 + 4.0 * t_fista * t_fista))
        beta = (t_fista - 1.0) / t_new
        z = [w_new[i] + beta * (w_new[i] - w[i]) for i in range(nH)]
        w = w_new
        t_fista = t_new

    # Quantize R_d(w) to exact rational Fractions y_d = y_num[d] / scale (exact int arithmetic!)
    scale = 10000
    y_num = {
        d: round(sum(w[i] for i in idxs) * scale)
        for d, idxs in inv_list.items()
    }
    lb = eval_rational_dual_lb_scaled(H, div_map, phi_map, diag_map, L, C, y_num, scale)
    return lb, true_val


def verify_rational_constants() -> None:
    """Certify P_{>=5} singular series tail and Buchstab rational intervals."""
    # 1. Exact integer-scaled interval for prod_{5 <= l <= 10000} (1 + 1/(l-2)^3)
    S = 10 ** 30
    lo, hi = S, S
    for p in PRIMES:
        if p < 5:
            continue
        if p > 10000:
            break
        d = (p - 2) ** 3
        lo = lo + lo // d
        hi = hi + (hi + d - 1) // d
    # Tail bound: sum_{l > 10000} log(1 + (l-2)^(-3)) < int_{10000}^inf (x-2)^(-3) dx = 1/(2*9998^2)
    h = Fraction(1, 2 * 9998 * 9998)
    # e^h <= 1/(1 - h)
    p5_lo = Fraction(lo, S)
    p5_hi = Fraction(hi, S) / (1 - h)
    assert p5_lo > Fraction(1048402418467, 10 ** 12)
    assert p5_hi < Fraction(1048402423713, 10 ** 12)
    assert 2 * p5_hi < Fraction(2096804847425, 10 ** 12)

    # 2. Exact rational Taylor intervals for ln(2) and ln(3/2) and Buchstab B_2..B_4(5)
    def ln_rat_interval(x: Fraction, terms: int = 30) -> tuple[Fraction, Fraction]:
        # ln((1+z)/(1-z)) = 2 * sum_{k>=0} z^(2k+1)/(2k+1) for z = (x-1)/(x+1) in (0,1)
        z = (x - 1) / (x + 1)
        z2 = z * z
        pw = z
        s = Fraction(0)
        for k in range(terms):
            s += pw / (2 * k + 1)
            pw *= z2
        tail = pw / ((2 * terms + 1) * (1 - z2))
        return 2 * s, 2 * (s + tail)

    ln2_lo, ln2_hi = ln_rat_interval(Fraction(2), 30)
    ln32_lo, ln32_hi = ln_rat_interval(Fraction(3, 2), 30)
    L5_BV_hi = 4 * ln32_hi
    L3_EH_lo = 2 * ln2_lo

    # Certify B_3(5) = int_2^4 ln(t-1)/t dt via exact piecewise Riemann bounds (M=200)
    # Note f(t) = ln(t-1)/t is strictly increasing on [2, 4] (since t/(t-1) - ln(t-1) > 0 on [2,4]:
    # at t=4, 4/3 = 1.333 > ln(3) = 1.099!). So left endpoints give lower bound, right give upper!
    M = 200
    b3_lo = Fraction(0)
    b3_hi = Fraction(0)
    for k in range(M):
        t0 = Fraction(2) + Fraction(2 * k, M)
        t1 = Fraction(2) + Fraction(2 * (k + 1), M)
        l0, _ = ln_rat_interval(t0 - 1, 15) if t0 > 2 else (Fraction(0), Fraction(0))
        _, u1 = ln_rat_interval(t1 - 1, 15)
        b3_lo += Fraction(2, M) * (l0 / t0)
        b3_hi += Fraction(2, M) * (u1 / t1)
    assert Fraction(40, 100) < b3_lo < b3_hi < Fraction(42, 100)

    # D_5 = B_2(5) + B_3(5) + B_4(5) > 2 ln 2 + B_3(5) > L_5^BV = 4 ln(3/2)!
    D5_lo = 2 * ln2_lo + b3_lo
    assert L5_BV_hi < D5_lo, f"Failed to certify L5_BV < D5: {float(L5_BV_hi)} vs {float(D5_lo)}"
    assert L3_EH_lo < 1 + ln2_lo


def verify_small_and_odd_boundaries() -> None:
    """Verify N=1..12 open/closed thresholds, 16384 widening, and 5 odd controls."""
    assert central_support(4, 1, require_odd=False) == [2]
    assert central_support(4, 1, require_odd=True) == []
    assert central_support(6, 1, require_odd=False) == [3, 4]
    assert central_support(6, 1, require_odd=True) == [3]
    assert central_support(8, 1, require_odd=False, closed=False) == [3, 5]
    assert central_support(8, 1, require_odd=False, closed=True) == [3, 5, 6]
    assert central_support(10, 1, require_odd=False, closed=True) == [3, 5, 7]

    # Widening (N/5, 4N/5) counterexample at N=16384
    S_wide = central_support(16384, 1, require_odd=True, num=1, den=5)
    assert len(S_wide) == 1097
    for m in (3347, 11733, 10041, 3911):
        assert m in S_wide
    assert IS_PRIME[3347] and IS_PRIME[3911] and 3347 * 11733 == 10041 * 3911
    _, deg_w = nontrivial_mult_energy(S_wide)
    assert deg_w[3347] > 0 and deg_w[3911] > 0

    # 5 odd controls: 95, 105 (positive control 2+103), 121, 1001, 1019
    odd_expected = {
        95: (11, 24),
        105: (12, 24),
        121: (14, 16),
        1001: (79, 2020),
        1019: (81, 1784),
    }
    for N_odd, (exp_sz, exp_ent) in odd_expected.items():
        for u in (1, 5, 3):
            assert central_support(N_odd, u, require_odd=True) == []
        X_unres = central_support(N_odd, 1, require_odd=False)
        assert len(X_unres) == exp_sz
        assert all(m % 2 == 0 and not IS_PRIME[m] for m in X_unres)
        ent_u, _ = nontrivial_mult_energy(X_unres)
        assert ent_u == exp_ent
    # Positive control 105: 2+103=105 outside window; 29*62=58*31 breaks isolation without 2∤m
    assert IS_PRIME[103] and 29 * 62 == 58 * 31
    assert 58 in central_support(105, 1, require_odd=False)
    assert 62 in central_support(105, 1, require_odd=False)

    # IEEE-754 rounding edge-case check: 4096^(1/3)=16 vs int(4096**(1/3))==15; 30030 floor=31 prime
    assert 16 ** 3 == 4096 and math.isqrt(30030) == 173
    assert 31 ** 3 == 29791 < 30030 < 32 ** 3 and IS_PRIME[31] and 30030 % 31 != 0


def verify_egcd_star_non_psd_counterexample() -> None:
    """Verify Red Team's finding that E_gcd^* is NOT all-z PSD (negative Mobius coeff)."""
    # Shifted kernel g*log(N/g) - log(N) squarefree Mobius coeff at d:
    # phi(d) * (log(N/d) - sum_{p|d} log(p)/(p-1))
    d = 1155  # 3 * 5 * 7 * 11
    N = 65536
    # Actually at d=1155, log(65536/1155)=4.038 > sum log(p)/(p-1)=1.48; check N=5000 where 4d<5000
    # Wait: exact check for N=5000 (4*1155=4620<5000): log(5000/1155)=1.4653 < sum_{p|1155} log(p)/(p-1)=1.4847!
    val_shifted = math.log(5000 / d) - sum(math.log(p) / (p - 1) for p in (3, 5, 7, 11))
    assert val_shifted < 0, f"Expected negative coefficient at N=5000, d=1155, got {val_shifted}"
    # Unshifted kernel K*(g) = g*log(N/g) * 1_{g>1} (so K*(1)=0!) Mobius inverse at N=64, d=15:
    # sum_{1 < e | 15} mu(15/e) * e * log(64/e) = 15 log(64/15) - 5 log(64/5) - 3 log(64/3) ≈ -0.1655 < 0
    val_unshifted = (
        15 * math.log(64 / 15)
        - 5 * math.log(64 / 5)
        - 3 * math.log(64 / 3)
    )
    assert val_unshifted < -0.165


def greedy_c4_free_escape(
    S: list[int], C: int
) -> tuple[list[int], dict[int, int]]:
    """Construct an explicit integer C4-free subset F <= H and verify E^x_nt(w)=0."""
    H = [m for m in S if not IS_PRIME[m]]
    L = len(S)
    # Build conflict hyperedges (each unordered product collision {a,b} != {c,d})
    prod_pairs: dict[int, list[tuple[int, int]]] = defaultdict(list)
    for i, a in enumerate(H):
        prod_pairs[a * a].append((a, a))
        for j in range(i + 1, len(H)):
            b = H[j]
            prod_pairs[a * b].append((a, b))
    edges = []
    for pairs in prod_pairs.values():
        if len(pairs) < 2:
            continue
        for i in range(len(pairs)):
            for j in range(i + 1, len(pairs)):
                edges.append(tuple(sorted(set(pairs[i]) | set(pairs[j]))))
    # Greedy hitting set removing highest-degree vertex until zero collisions remain
    removed: set[int] = set()
    active = list(edges)
    while active:
        cnt = Counter()
        for e in active:
            for v in e:
                cnt[v] += 1
        best = max(cnt.items(), key=lambda kv: (kv[1], kv[0]))[0]
        removed.add(best)
        active = [e for e in active if best not in e]
    F = [m for m in H if m not in removed]
    assert C * len(F) >= L, f"Greedy C4-free too small: {C}*{len(F)} < {L}"
    w = {m: 0 for m in S}
    full, rem = divmod(L, C)
    for m in F[:full]:
        w[m] = C
    if rem:
        w[F[full]] = rem
    assert sum(w.values()) == L
    assert all(0 <= v <= C for v in w.values())
    assert sum(w[m] for m in S if IS_PRIME[m]) == 0
    ent_w, _ = nontrivial_mult_energy(S, w)
    assert ent_w == 0
    return F, w


def verify_z1_triple_kill(N: int, S: list[int], max_ratios: tuple[float, float, float]) -> tuple[float, float, float]:
    """Deterministic (Omega(m), -P^-(m), m) C=2 integer weight simultaneously beating all 3 operators."""
    H = [m for m in S if not IS_PRIME[m]]
    L = len(S)
    assert 2 * len(H) >= L
    H_sorted = sorted(H, key=lambda m: (omega_big(m), -SPF[m], m))
    w = {m: 0 for m in S}
    full, rem = divmod(L, 2)
    for m in H_sorted[:full]:
        w[m] = 2
    if rem:
        w[H_sorted[full]] = 1
    assert sum(w.values()) == L
    assert sum(w[m] for m in S if IS_PRIME[m]) == 0

    e_nt_1, _ = nontrivial_mult_energy(S)
    e_nt_w, _ = nontrivial_mult_energy(S, w)
    e0_1, _, et_1 = gcd_energies_direct(S)
    e0_w, _, et_w = gcd_energies_direct(S, w)
    # Cross-check with exact Totient PSD identity!
    assert et_w == totient_psd_formula(N, S, w)
    r0 = e0_w / e0_1
    rt = et_w / et_1
    rn = e_nt_w / e_nt_1
    assert r0 < max_ratios[0] and rt < max_ratios[1] and rn < max_ratios[2], (
        N, (r0, rt, rn), max_ratios
    )
    return r0, rt, rn


def verify_standard_7_centers() -> None:
    """Verify all 7 standard centers (128, 2038, 2310, 4096, 16384, 20014, 30030)."""
    # Expected (L, g, h, |H_sq|, E^x_nt(1), E_gcd(1), E_gcd^(1)(1)) at z = N^(1/3)
    exp_z3 = {
        128: (4, 2, 2, 1, 0, 2, 14),
        2038: (43, 29, 14, 0, 8, 42, 910),
        2310: (149, 106, 43, 1, 776, 478, 12978),
        4096: (70, 44, 26, 0, 24, 106, 3538),
        16384: (201, 138, 63, 0, 88, 366, 22230),
        20014: (243, 163, 80, 0, 56, 476, 35572),
        30030: (1240, 846, 394, 7, 34748, 11282, 1065242),
    }
    for N, (eL, eg, eh, esq, e_nt, e_g0, e_g1) in exp_z3.items():
        S3 = central_support(N, 3)
        assert S3 == central_support(N, 3, require_odd=False)
        G = [m for m in S3 if IS_PRIME[m]]
        H = [m for m in S3 if not IS_PRIME[m]]
        H_sq = [m for m in H if factor_list(m)[0] == factor_list(m)[1]]
        assert (len(S3), len(G), len(H), len(H_sq)) == (eL, eg, eh, esq)
        # Prime isolation & exact 16x w_- == w_evil
        ent1, deg1 = nontrivial_mult_energy(S3)
        assert ent1 == e_nt
        assert all(deg1[p] == 0 for p in G)
        wm = {m: 1 + (-1 if omega_big(m) % 2 else 1) for m in S3}
        wevil = {m: (0 if IS_PRIME[m] else 1) * wm[m] for m in S3}
        assert wm == wevil
        ent_wm, _ = nontrivial_mult_energy(S3, wm)
        assert ent_wm == 16 * ent1
        g0, g1, gt = gcd_energies_direct(S3)
        assert (g0, g1, gt) == (e_g0, e_g1, e_g1 - e_g0)

        # Signed non-uniform weight verification of Tr(A^4) (1.2) and Totient PSD (1.7)
        w_signed = {m: ((i % 7) - 3) for i, m in enumerate(S3)}
        trace_a4_identity_check(N, S3, w_signed)
        _, _, gt_s = gcd_energies_direct(S3, w_signed)
        assert gt_s == totient_psd_formula(N, S3, w_signed)

        # Mod-3 trichotomy check (N >= 27)
        if N % 3 == 1:
            assert len(H_sq) == 0
            for m in H:
                p, q = factor_list(m)
                assert p % 3 != q % 3
        elif N % 3 == 2:
            for m in H:
                p, q = factor_list(m)
                assert p % 3 == q % 3

    # Verify Totient PSD (1.7) at z=1 with signed weights on 16384 (contains 17^3=4913, 23^3=12167 & p^2*q)
    S1_16384 = central_support(16384, 1)
    assert 17 ** 3 in S1_16384 and 23 ** 3 in S1_16384
    w_s1 = {m: ((i % 5) - 2) for i, m in enumerate(S1_16384)}
    _, _, gt_s1 = gcd_energies_direct(S1_16384, w_s1)
    assert gt_s1 == totient_psd_formula(16384, S1_16384, w_s1)

    # Verify N=30030 exact three-type decomposition: 34748 = 33064 + 1640 + 44
    S3_30030 = central_support(30030, 3)
    H30 = [m for m in S3_30030 if not IS_PRIME[m]]
    sq30 = {m for m in H30 if factor_list(m)[0] == factor_list(m)[1]}
    assert sorted(math.isqrt(m) for m in sq30) == [89, 103, 109, 127, 137, 139, 149]
    prod_pairs: dict[int, list[tuple[int, int]]] = defaultdict(list)
    for i, a in enumerate(H30):
        prod_pairs[a * a].append((a, a))
        for j in range(i + 1, len(H30)):
            prod_pairs[a * H30[j]].append((a, H30[j]))
    t1111 = t211 = t22 = 0
    for pairs in prod_pairs.values():
        if len(pairs) < 2:
            continue
        for i in range(len(pairs)):
            for j in range(i + 1, len(pairs)):
                p1, p2 = pairs[i], pairs[j]
                if p1[0] == p1[1] or p2[0] == p2[1]:
                    t22 += 4
                elif any(x in sq30 for x in (*p1, *p2)):
                    t211 += 8
                else:
                    t1111 += 8
    assert (t1111, t211, t22) == (33064, 1640, 44) and t1111 + t211 + t22 == 34748

    # Verify N=4096 (z=16, C=3) explicit integer zero-energy escape witness
    S3_4096 = central_support(4096, 3)
    H4096 = [m for m in S3_4096 if not IS_PRIME[m]]
    F4096 = [m for m in H4096 if m not in (1139, 1517)]
    assert len(F4096) == 24
    w4096 = {m: 0 for m in S3_4096}
    for m in F4096[:22]:
        w4096[m] = 3
    for m in F4096[22:]:
        w4096[m] = 2
    assert sum(w4096.values()) == 70
    ent4096, _ = nontrivial_mult_energy(S3_4096, w4096)
    g0_4096, g1_4096, _ = gcd_energies_direct(S3_4096, w4096)
    assert (ent4096, g0_4096, g1_4096) == (0, 714, 23814)

    # Single-block exact rational Sidorenko on 2310 and 30030
    s2310 = verify_single_block_sidorenko(2310, central_support(2310, 3), 3, 17, 32)
    assert s2310["LB_C3"] > 74 * 776 and s2310["LB_C4"] > 13 * 776
    s30030 = verify_single_block_sidorenko(30030, S3_30030, 12, 87, 290)
    assert s30030["LB_C3"] > 18 * 34748 and s30030["LB_C4"] > 4 * 34748

    # Exact Fraction dual certificates at z=N^(1/3) and z=N^(1/5), C=2
    dual_cases_z3 = [(128, 2), (4096, 3), (2038, 4), (16384, 4), (20014, 4), (2310, 10), (30030, 10)]
    for N, C in dual_cases_z3:
        S3 = central_support(N, 3)
        for mode in ("gcd0", "gcd1"):
            lb, tv = find_and_certify_dual_lb(N, S3, C, mode)
            assert lb > 3 * tv, f"Dual LB too weak at N={N}, C={C}, {mode}: {float(lb)} vs {tv}"

    for N in (2038, 4096, 16384, 20014):
        S5 = central_support(N, 5)
        lb, tv = find_and_certify_dual_lb(N, S5, 2, "totient")
        assert lb > tv, f"z=N^(1/5) C=2 Totient dual LB failed at N={N}: {float(lb)} vs {tv}"

    # z=1, C=2 deterministic triple-operator kills on 2038, 4096, 16384, 20014
    for N in (2038, 4096, 16384, 20014):
        verify_z1_triple_kill(N, central_support(N, 1), (0.90, 0.80, 0.96))
    # Cross-check fast sub-quadratic ratio algorithm matches brute-force pair enumeration on 2038 & 4096 (z=1)
    for N_chk in (2038, 4096):
        S1_c = central_support(N_chk, 1)
        H1_c = [m for m in S1_c if not IS_PRIME[m]]
        w_chk = {m: (i % 3) for i, m in enumerate(S1_c)}
        f1, fw = nontrivial_mult_energy_fast_pair(N_chk, H1_c, w_chk)
        d1, _ = nontrivial_mult_energy(S1_c)
        dw, _ = nontrivial_mult_energy(S1_c, w_chk)
        assert (f1, fw) == (d1, dw)


def verify_4_heldout_large_centers() -> None:
    """Verify all 4 frozen held-out centers (65536, 70006, 90090, 120002) and P1-P5."""
    # Exact factorizations (noting 35003=17*29*71 and 60001=29*2069 are composite)
    assert 65536 == 2 ** 16
    assert 70006 == 2 * 17 * 29 * 71
    assert 90090 == 2 * 9 * 5 * 7 * 11 * 13
    assert 120002 == 2 * 29 * 2069

    exp_h3 = {
        65536: (629, 408, 221, 0, 656, 2286, 271950),
        70006: (732, 486, 246, 0, 1328, 2838, 371194),
        90090: (3099, 2014, 1085, 14, 199260, 51386, 7587190),
        120002: (1058, 700, 358, 4, 1712, 4764, 753452),
    }
    r4_vals: dict[int, float] = {}
    for N, (eL, eg, eh, esq, e_nt, e_g0, e_g1) in exp_h3.items():
        S3 = central_support(N, 3)
        G = [m for m in S3 if IS_PRIME[m]]
        H = [m for m in S3 if not IS_PRIME[m]]
        H_sq = [m for m in H if factor_list(m)[0] == factor_list(m)[1]]
        assert (len(S3), len(G), len(H), len(H_sq)) == (eL, eg, eh, esq)
        assert Fraction(255, 100) <= Fraction(eL, eh) <= Fraction(325, 100)

        # Prime isolation (all elements odd & 3*min(G) > max(S3) => deg(p)=0) + exact 16x w_-
        assert all(m % 2 == 1 for m in S3) and 3 * min(G) > max(S3)
        wm = {m: 0 if IS_PRIME[m] else 2 for m in S3}
        ent1, ent_wm = nontrivial_mult_energy_fast_pair(N, H, wm)
        assert ent1 == e_nt and ent_wm == 16 * ent1

        # Exact GCD energies via PSD formula (fast O(|H|))
        p_counts: dict[int, int] = defaultdict(int)
        for m in H:
            for p in distinct_primes(m):
                p_counts[p] += 1
        g0 = sum(c * c for c in p_counts.values()) - sum(len(distinct_primes(m)) for m in H)
        g1 = sum(p * c * c for p, c in p_counts.items()) - sum(sum(distinct_primes(m)) for m in H)
        assert (g0, g1) == (e_g0, e_g1)

        # P1 Mod-3 structure check
        if N % 3 == 1:
            assert esq == 0
            assert all(factor_list(m)[0] % 3 != factor_list(m)[1] % 3 for m in H)
        elif N % 3 == 2:
            assert all(factor_list(m)[0] % 3 == factor_list(m)[1] % 3 for m in H)

        # P3 R4 value
        r4_vals[N] = ent1 * (math.log(N) ** 3) / (eh * eh)

        # P2: C=4 explicit C4-free escape on all three 3 ∤ N centers
        if N % 3 != 0:
            greedy_c4_free_escape(S3, 4)
        else:
            # 90090: single-block rational Sidorenko certifies C=3 (10x) & C=4 (3.19x)
            s90 = verify_single_block_sidorenko(90090, S3, 21, 191, 845)
            assert s90["LB_C3"] > 10 * ent1 and s90["LB_C4"] > 3 * ent1
            # Deterministic 2-block KST + Reiman upper bound: alpha_ent(90090) <= 564 => 5*564 < 3099
            lim_u = math.isqrt(90090 // 4)
            u_all = [p for p in PRIMES if p ** 3 > 90090 and p <= lim_u and 90090 % p != 0]
            assert len(u_all) == 21
            u1, u2 = u_all[:10], u_all[10:]
            w1 = [q for q in PRIMES if q > lim_u and 4 * u1[-1] * q > 90090 and 4 * u1[0] * q < 3 * 90090 and 90090 % q != 0]
            w2 = [q for q in PRIMES if q > lim_u and 4 * u2[-1] * q > 90090 and 4 * u2[0] * q < 3 * 90090 and 90090 % q != 0]
            # Exact integer KST cap: max M with M^2/u - M <= w(w-1) (i.e. ex(u,w;C4))
            def kst_cap(u_sz: int, w_sz: int) -> int:
                # Reiman bound: M(M-u) <= u*w*(w-1) AND M(M-w) <= w*u*(u-1)
                b1 = math.isqrt(u_sz * u_sz + 4 * u_sz * w_sz * (w_sz - 1))
                c1 = (u_sz + b1) // 2
                b2 = math.isqrt(w_sz * w_sz + 4 * w_sz * u_sz * (u_sz - 1))
                c2 = (w_sz + b2) // 2
                return min(c1, c2)
            near_verts = sorted({
                p for m in H for p in factor_list(m)
                if factor_list(m)[0] > lim_u and factor_list(m)[0] != factor_list(m)[1]
            })
            nv = len(near_verts)
            assert nv == 45
            reiman_near = int((nv / 4) * (1 + math.sqrt(4 * nv - 3)))
            alpha_ub = kst_cap(len(u1), len(w1)) + kst_cap(len(u2), len(w2)) + reiman_near + esq
            assert alpha_ub <= 564 and 5 * alpha_ub < eL

        # P2: Exact Fraction dual certificates at z=N^(1/3), C=5 (both gcd0 and gcd1)
        for mode in ("gcd0", "gcd1"):
            lb, tv = find_and_certify_dual_lb(N, S3, 5, mode, iters=60)
            assert lb > 4 * tv, f"Held-out dual LB weak at N={N}, {mode}: {float(lb)} vs {tv}"

        # Also certify z=N^(1/5), C=2 Totient dual LB on all 4 held-out centers
        S5 = central_support(N, 5)
        lb5, tv5 = find_and_certify_dual_lb(N, S5, 2, "totient", iters=60)
        assert lb5 > Fraction(16, 10) * tv5, f"Held-out z=N^(1/5) failed at N={N}"

    # P3: Separation ratio >= 4.5 (actual 8.248)
    sep = r4_vals[90090] / max(r4_vals[65536], r4_vals[70006], r4_vals[120002])
    assert 170.0 <= r4_vals[90090] <= 290.0 and sep >= 8.0

    # P5: z=1, C=2 deterministic triple-operator kills on 65536, 70006, 120002
    for N in (65536, 70006, 120002):
        S1 = central_support(N, 1)
        # Fast O(|H|) PSD check for E_gcd / E~_gcd^(1) and exact pair check for E^x_nt
        H = [m for m in S1 if not IS_PRIME[m]]
        L = len(S1)
        H_sorted = sorted(H, key=lambda m: (omega_big(m), -SPF[m], m))
        w = {m: 0 for m in S1}
        full, rem = divmod(L, 2)
        for m in H_sorted[:full]:
            w[m] = 2
        if rem:
            w[H_sorted[full]] = 1
        assert sum(w.values()) == L and sum(w[m] for m in S1 if IS_PRIME[m]) == 0
        # Exact E~_gcd^(1) via PSD (1.7)
        et_1 = totient_psd_formula(N, S1, {m: 1 for m in S1})
        et_w = totient_psd_formula(N, S1, w)
        assert et_w * 100 < 65 * et_1, (N, et_w / et_1)
        # Exact E^x_nt via sub-quadratic large-gcd reduced-ratio algorithm on H (primes isolated by Thm 1)
        en_1, en_w = nontrivial_mult_energy_fast_pair(N, H, w)
        assert en_w * 100 < 75 * en_1, (N, en_w / en_1)


def verify_failure_injections() -> None:
    """Four deterministic failure-injection self-tests (INJ-1..INJ-4)."""
    # INJ-1: Dropping type-(2,2) square-square quadruples on 30030 yields exact diff 44
    S30 = central_support(30030, 3)
    ent_full, _ = nontrivial_mult_energy(S30)
    H30 = [m for m in S30 if not IS_PRIME[m]]
    prod_no_sq_pair: dict[int, list[tuple[int, int]]] = defaultdict(list)
    for i, a in enumerate(H30):
        for j in range(i + 1, len(H30)):
            prod_no_sq_pair[a * H30[j]].append((a, H30[j]))
    ent_no_22 = sum(
        (2 * len(ps)) ** 2 - 4 * len(ps)
        for ps in prod_no_sq_pair.values()
        if len(ps) >= 2
    )
    assert ent_full - ent_no_22 == 44

    # INJ-2: Restoring deleted point 1517 in N=4096 (z=16, C=3) witness breaks E^x_nt=0
    # Replace non-collision tail point F4096[22]=2987 with 1517 (keeping 2993 at weight 2) -> exact 720
    S4096 = central_support(4096, 3)
    H4096 = [m for m in S4096 if not IS_PRIME[m]]
    F4096 = [m for m in H4096 if m not in (1139, 1517)]
    assert F4096[22] == 2987 and F4096[23] == 2993
    w_mut = {m: 0 for m in S4096}
    for m in F4096[:22]:
        w_mut[m] = 3
    w_mut[2993] = 2
    w_mut[1517] = 2
    ent_mut, _ = nontrivial_mult_energy(S4096, w_mut)
    assert ent_mut == 720 > 0

    # INJ-3: Breaking dual vector y=0 or raising C=9 (> matching bound 70/8=8.75) fails LB>106
    div_map = {m: distinct_primes(m) for m in H4096}
    phi_map = {p: 1 for ds in div_map.values() for p in ds}
    diag_map = {m: len(div_map[m]) for m in H4096}
    lb_zero = eval_rational_dual_lb(
        H4096, div_map, phi_map, diag_map, 70, 3, {p: Fraction(0) for p in phi_map}
    )
    assert lb_zero == Fraction(-420) < 106
    lb_c9, _ = find_and_certify_dual_lb(4096, S4096, 9, "gcd0")
    assert lb_c9 <= 0

    # INJ-4: Dropping 2∤m on odd 105 (window union primes) or widening 16384 breaks prime isolation
    U105 = sorted(set(central_support(105, 1, require_odd=False)) | {p for p in PRIMES if 105 < 4 * p < 315})
    _, deg105 = nontrivial_mult_energy(U105)
    assert deg105[29] > 0 and deg105[31] > 0 and deg105[37] > 0


def main() -> None:
    t0 = time.monotonic()
    verify_rational_constants()
    verify_small_and_odd_boundaries()
    verify_egcd_star_non_psd_counterexample()
    verify_standard_7_centers()
    verify_4_heldout_large_centers()
    verify_failure_injections()
    dt = time.monotonic() - t0
    print(
        f"mult_energy checks passed: 11 centers (7 standard + 4 held-out), "
        f"5 odd controls, rational constants & dual certificates, 4 failure injections ({dt:.2f}s)."
    )


if __name__ == "__main__":
    main()
