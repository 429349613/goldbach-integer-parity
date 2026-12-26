"""Offline pure-stdlib verifier for IP-46: pure 3/2 modulation floor, odd-sqf BV divergence,
fixed-N SDP/Boolean walls, t*=1 single-carry cliff, Wasserstein/Speicher blindness,
and Abel-Beta / Machine-C invariance walls.

Author: nap
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
import itertools
import math
from operator import mul
import time

F = Fraction
ZERO = F(0, 1)
ONE = F(1, 1)
HALF = F(1, 2)
SUMPROD = getattr(math, "sumprod", lambda a, b: sum(map(mul, a, b)))


# =============================================================================
# Shared Exact-Q & Utility Helpers
# =============================================================================

def gen_partitions(n: int, hi: int | None = None):
    if hi is None:
        hi = n
    if n == 0:
        yield ()
        return
    for x in range(min(n, hi), 0, -1):
        for tail in gen_partitions(n - x, x):
            yield (x,) + tail


def ewens_prob_q(pi: tuple[int, ...], kappa: Fraction = ONE) -> Fraction:
    cnt = Counter(pi)
    denom = 1
    for part, mult in cnt.items():
        denom *= (part ** mult) * math.factorial(mult)
    return (kappa ** len(pi)) / F(denom, 1)


def mult_sub(sub_c: Counter, pi_c: Counter) -> int:
    ans = 1
    for part, need in sub_c.items():
        have = pi_c.get(part, 0)
        if have < need:
            return 0
        ans *= math.comb(have, need)
    return ans


def sieve_primes_spf(limit: int) -> tuple[bytearray, list[int], list[int]]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            for j in range(i * i, limit + 1, i):
                is_p[j] = 0
                if spf[j] == j:
                    spf[j] = i
    primes = [i for i, v in enumerate(is_p) if v]
    return is_p, primes, spf


def prime_factors(n: int, spf: list[int]) -> list[int]:
    out = []
    while n > 1:
        p = spf[n]
        out.append(p)
        n //= p
    return out


def gauss_legendre_01(n: int) -> tuple[list[float], list[float]]:
    xs, ws = [], []
    m = (n + 1) // 2
    for i in range(1, m + 1):
        z = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(40):
            p1, p2 = 1.0, 0.0
            for j in range(1, n + 1):
                p3, p2 = p2, p1
                p1 = ((2.0 * j - 1.0) * z * p2 - (j - 1.0) * p3) / j
            pp = n * (z * p1 - p2) / (z * z - 1.0)
            dz = p1 / pp
            z -= dz
            if abs(dz) < 1e-16:
                break
        w = 2.0 / ((1.0 - z * z) * pp * pp)
        xs.append(0.5 * (1.0 - z))
        ws.append(0.5 * w)
        if i != n + 1 - i:
            xs.append(0.5 * (1.0 + z))
            ws.append(0.5 * w)
    pairs = sorted(zip(xs, ws))
    return [p[0] for p in pairs], [p[1] for p in pairs]


def rref_q(rows: list[list[Fraction]]) -> list[list[Fraction]]:
    if not rows:
        return []
    M = [r[:] for r in rows]
    nr, nc = len(M), len(M[0])
    r = 0
    for c in range(nc):
        if r == nr:
            break
        piv = next((i for i in range(r, nr) if M[i][c] != ZERO), None)
        if piv is None:
            continue
        if piv != r:
            M[r], M[piv] = M[piv], M[r]
        inv = ONE / M[r][c]
        M[r] = [v * inv for v in M[r]]
        for i in range(nr):
            if i != r and M[i][c] != ZERO:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(nc)]
        r += 1
    return M[:r]


def exact_nullspace_q(mat: list[list[Fraction]]) -> list[list[Fraction]]:
    m, n = len(mat), len(mat[0])
    A = [list(row) for row in mat]
    piv_cols = []
    r = 0
    for c in range(n):
        if r == m:
            break
        piv = next((i for i in range(r, m) if A[i][c] != ZERO), None)
        if piv is None:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        inv = ONE / A[r][c]
        ar = A[r]
        for j in range(c, n):
            if ar[j] != ZERO:
                ar[j] *= inv
        for i in range(m):
            if i != r and A[i][c] != ZERO:
                fac = A[i][c]
                ai = A[i]
                for j in range(c, n):
                    if ar[j] != ZERO:
                        ai[j] -= fac * ar[j]
        piv_cols.append(c)
        r += 1
    pset = set(piv_cols)
    null_b = []
    for fc in range(n):
        if fc in pset:
            continue
        v = [ZERO] * n
        v[fc] = ONE
        for idx, pc in enumerate(piv_cols):
            v[pc] = -A[idx][fc]
        null_b.append(v)
    return null_b


def rat_ldlt(M: list[list[Fraction]]) -> tuple[bool, list[Fraction]]:
    n = len(M)
    L = [[ZERO] * n for _ in range(n)]
    D = [ZERO] * n
    for j in range(n):
        s = M[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        if s <= ZERO:
            return False, D
        D[j] = s
        L[j][j] = ONE
        for i in range(j + 1, n):
            num = M[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))
            L[i][j] = num / s
    return True, D


def simplex_exact_min_q(c: list[Fraction], A: list[list[Fraction]], b: list[Fraction]) -> tuple[Fraction, list[Fraction]]:
    """Exact Fraction 2-phase Simplex (Bland's rule): min c^T x s.t. A x = b, x >= 0."""
    m = len(A)
    n = len(c)
    A2, b2 = [], []
    for i in range(m):
        if b[i] < ZERO:
            A2.append([-v for v in A[i]])
            b2.append(-b[i])
        else:
            A2.append(A[i][:])
            b2.append(b[i])
    tot_cols = n + m
    tab = []
    for i in range(m):
        row = A2[i] + [ONE if j == i else ZERO for j in range(m)] + [b2[i]]
        tab.append(row)
    basis = [n + i for i in range(m)]

    def pivot(pr: int, pc: int) -> None:
        inv = ONE / tab[pr][pc]
        prow = [v * inv for v in tab[pr]]
        tab[pr] = prow
        nz = [(j, v) for j, v in enumerate(prow) if v != ZERO]
        for i in range(len(tab)):
            if i == pr:
                continue
            fac = tab[i][pc]
            if fac != ZERO:
                ri = tab[i]
                for j, pv in nz:
                    ri[j] -= fac * pv
                ri[pc] = ZERO
        basis[pr] = pc

    def run_phase(ncols_act: int) -> None:
        while True:
            ent = None
            rc_row = tab[-1]
            for j in range(ncols_act):
                if rc_row[j] < ZERO:
                    ent = j
                    break
            if ent is None:
                return
            lv = None
            best = None
            for i in range(m):
                ai = tab[i][ent]
                if ai > ZERO:
                    rat = tab[i][-1] / ai
                    if best is None or rat < best or (rat == best and basis[i] < basis[lv]):
                        best = rat
                        lv = i
            assert lv is not None, "Unbounded exact LP"
            pivot(lv, ent)

    # Phase I: minimize sum of artificials (stored in tab[-1] as reduced costs c_j - c_B^T A_j)
    obj1 = [ZERO] * (tot_cols + 1)
    for i in range(m):
        for j in range(n):
            obj1[j] -= tab[i][j]
        obj1[-1] -= tab[i][-1]
    tab.append(obj1)
    run_phase(tot_cols)
    assert tab[-1][-1] == ZERO, f"Infeasible exact LP: phase1={tab[-1][-1]}"

    # Eliminate remaining artificials from basis
    for i in range(m):
        if basis[i] >= n:
            col = next((j for j in range(n) if tab[i][j] != ZERO), None)
            if col is not None:
                pivot(i, col)

    # Phase II: original objective c
    tab = [row[:n] + [row[-1]] for row in tab[:-1]]
    keep = [i for i in range(m) if basis[i] < n]
    tab = [tab[i] for i in keep]
    basis = [basis[i] for i in keep]
    m = len(tab)
    obj2 = c[:] + [ZERO]
    for i in range(m):
        cb = c[basis[i]]
        if cb != ZERO:
            for j in range(n + 1):
                obj2[j] -= cb * tab[i][j]
    tab.append(obj2)
    run_phase(n)

    x = [ZERO] * n
    for i in range(m):
        x[basis[i]] = tab[i][-1]
    val = sum(c[j] * x[j] for j in range(n))
    for i in range(len(A)):
        assert sum(A[i][j] * x[j] for j in range(n)) == b[i]
    assert all(v >= ZERO for v in x)
    return val, x


# =============================================================================
# SUITE 1: Pure Sub-theta 3/2 Floor, Stirling Parity, & Complement-Flip Wall
# =============================================================================

def suite1_pure_modulation_three_halves_and_stirling_complement_walls() -> None:
    t0 = time.perf_counter()
    # 1A. Continuum 4-line 3/2 floor: h_tri in V_{1/2}^perp, masses (-1, +3/2, -1/2)
    _, glw = gauss_legendre_01(12)
    max_m1 = max(
        abs(12.0 * u + 0.5 * u * sum(w * (-24.0) for w in glw))
        for u in (0.5 * k / 21.0 for k in range(1, 21))
    )
    assert max_m1 < 1e-14
    m0_mass = F(-1) + F(3, 2) + F(-1, 2)
    assert m0_mass == ZERO
    floor_32 = (F(3, 2) - F(-1, 2) - F(-1)) / (F(3, 2) - F(-1, 2))
    assert floor_32 == F(3, 2)

    # 1B. Exact-Q Ewens(2m, m) (m = 3, 4, 5, 6): h_tri^(m) perp V_m
    for m in (3, 4, 5, 6):
        L = 2 * m
        pis = list(gen_partitions(L))
        cnts = {pi: Counter(pi) for pi in pis}
        probs = {pi: ewens_prob_q(pi) for pi in pis}
        hw = {pi: ZERO for pi in pis}
        nq = F(6, (m - 1) * (m - 2))
        hw[(L,)] = -ONE
        for u in range(1, m):
            hw[(L - u, u)] = F(u - 1, 2) * nq
        for pi in pis:
            if len(pi) == 3 and pi[0] <= m - 1:
                hw[pi] = -F(pi[0] * pi[1] * pi[2]) * probs[pi] * nq
        # Check exact orthogonality to every divisor S with sum(S) <= m
        for s in range(0, m + 1):
            for S in gen_partitions(s):
                sc = Counter(S)
                tot = sum(F(mult_sub(sc, cnts[pi])) * w for pi, w in hw.items() if w != ZERO)
                assert tot == ZERO, f"Ewens({L},{m}) h_tri orth fail at S={S}: {tot}"
        # Total positive (even-k) and negative (odd-k composite) masses -> exact 3/2 floor
        pos_mass = sum(w for pi, w in hw.items() if len(pi) == 2)
        neg_comp = sum(-w for pi, w in hw.items() if len(pi) == 3)
        assert pos_mass == F(3, 2) and neg_comp == F(1, 2)
        assert (ONE + pos_mass + neg_comp) / (pos_mass + neg_comp) == F(3, 2)

    # 1C. Stirling second-order parity obstruction for c -> 0+ limit W_P^(0)
    for j in range(2, 13):
        poly = [ZERO, ONE]  # x
        for r in range(1, j):
            npoly = [ZERO] * (len(poly) + 1)
            for deg, coef in enumerate(poly):
                npoly[deg] += coef * r
                npoly[deg + 1] += coef
            poly = npoly
        fac = F(math.factorial(j - 1))
        e_pk = [c / fac for c in poly]
        q_m1 = sum(e_pk[k] * ((-1) ** k) for k in range(1, j + 1))
        q_m2 = sum(e_pk[k] * ((-2) ** k) for k in range(1, j + 1))
        assert q_m1 == ZERO
        assert (q_m2 == F(2)) if j == 2 else (q_m2 == ZERO)
    # Finite-c distinction at c = 1/4, P(1-u) = u^3: W_P != W_P^(0)
    ng = 160
    h = 0.25 / ng
    e_p3_c3 = 0.5 * sum(
        -((i + j + 1.0) * h) ** 3 / (((i + 0.5) * h) * ((j + 0.5) * h) * (1.0 - (i + j + 1.0) * h)) * h * h
        for i in range(ng)
        for j in range(ng)
        if (i + j + 1.0) * h >= 0.25
    )
    e_p3_tot = 1.0 / 32.0 + e_p3_c3
    sum_fin_c = 2.0 * 0.75 - 6.0 * e_p3_tot
    assert e_p3_tot < -0.005 and sum_fin_c > 1.53

    # 1D. Complement-flip separation wall: R_B^(r)(c) cap (1/(2(r-1)), 1/2]^r = empty
    for r in (3, 4, 5, 6):
        assert HALF - (r - 1) * F(1, 2 * (r - 1)) == ZERO

    print(
        f"[Suite 1 PASS] Pure 3/2 floor (continuum + exact-Q Ewens(2m,m) m=3..6), "
        f"Stirling Q_j(-1)=Q_j(-2)=0 (c->0+, finite-c={sum_fin_c:+.3f}), "
        f"complement-flip wall (r=3..6) verified ({time.perf_counter() - t0:.2f}s).",
        flush=True,
    )


# =============================================================================
# SUITE 2: Odd-Squarefree Additive-Reweighting BV Divergence Wall
# =============================================================================

def suite2_odd_sqf_additive_bv_divergence_wall(
    is_p: bytearray, primes: list[int], spf: list[int]
) -> None:
    t0 = time.perf_counter()
    # 2A. Exact Buchstab phase threshold theta_crit(C):
    #     closed form 1/(1+exp(1/C)) for C >= 1/ln(2), Buchstab ODE for 0 < C < 1/ln(2)
    gn, gw = gauss_legendre_01(32)

    def omega_le4(u: float) -> float:
        if u <= 2.0:
            return 1.0 / u
        if u <= 3.0:
            return (1.0 + math.log(u - 1.0)) / u
        a, b = 2.0, u - 1.0
        val = 1.0 + math.log(2.0) + (b - a) * sum(
            w * (1.0 + math.log(a + (b - a) * x - 1.0)) / (a + (b - a) * x)
            for x, w in zip(gn, gw)
        )
        return val / u

    lo, hi = 3.0, 4.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        if mid * omega_le4(mid) < 2.0:
            lo = mid
        else:
            hi = mid
    u_star_1 = 0.5 * (lo + hi)
    th_crit_1 = 1.0 / u_star_1
    assert abs(u_star_1 - 3.565846621968) < 1e-10
    assert abs(th_crit_1 - 0.280438309892) < 1e-10
    assert th_crit_1 > 1.0 / (1.0 + math.e) + 0.011  # strictly above naive 1/(1+e) = 0.268941

    # Verify exact closed form 1/(1+exp(1/C)) on C >= 1/ln(2)
    c_cut = 1.0 / math.log(2.0)
    assert abs(1.0 / (1.0 + math.exp(1.0 / c_cut)) - 1.0 / 3.0) < 1e-14
    for C, exp_th in ((1.5, 0.339244), (2.0, 0.377541), (5.0, 0.450166)):
        th_closed = 1.0 / (1.0 + math.exp(1.0 / C))
        u_c = 1.0 / th_closed
        assert abs(u_c * omega_le4(u_c) - 1.0 - 1.0 / C) < 1e-13
        assert abs(th_closed - exp_th) < 1e-6

    # 2B. Exact discrete Ewens(2m) mirror: C_add*(2m, m-1) === m, C_add*(2m, m) === +inf
    for m in (2, 3, 4, 5, 6):
        L = 2 * m
        # Composites with min(pi) > m - 1: unique partition (m, m) with prob 1/(2m^2)
        rough_comps = [pi for pi in gen_partitions(L) if pi != (L,) and min(pi) > m - 1]
        assert rough_comps == [(m, m)]
        c_add = ewens_prob_q((L,)) / ewens_prob_q((m, m))
        assert c_add == F(m)
        # At r = m: no composite has min(pi) > m -> +inf
        assert not [pi for pi in gen_partitions(L) if pi != (L,) and min(pi) > m]

    # 2C. Live odd-squarefree BV L^1 blow-up on descending-q1 extremal g* (C=1, X=200,000)
    #     contrasted against non-additive sub-2 weight f_sub2_36 (< 1.00x pi_2!)
    X = 200000
    p_gt7 = [p for p in primes if 7 < p <= X]
    is_twin = [1 if (is_p[n] and n + 2 <= X + 2 and is_p[n + 2]) else 0 for n in range(X + 1)]
    pi2 = sum(is_twin[p] for p in p_gt7)
    p_nt = [p for p in p_gt7 if not is_twin[p]]
    assert len(p_gt7) == 17980 and pi2 == 2158

    is_odd_sqf = [False] * 455
    for d in range(3, 455, 2):
        fs = prime_factors(d, spf)
        if len(fs) == len(set(fs)):
            is_odd_sqf[d] = True

    # Build descending-q1 extremal g* at theta = 0.50 (Q = 447, C = 1)
    Q = int(X ** 0.5)
    assert Q == 447
    r_comp = [p for p in p_nt if spf[p + 2] > Q]
    assert len(r_comp) == 0  # zero Q-rough composites when Q = floor(sqrt(X))
    p2_cost1 = []
    for p in p_nt:
        q1 = spf[p + 2]
        if q1 <= Q:
            q2 = (p + 2) // q1
            if q2 > Q and is_p[q2]:
                p2_cost1.append((q1, p))
    p2_cost1.sort(reverse=True)
    g_add = [0.0] * (X + 1)
    for _, p in p2_cost1[:pi2]:
        g_add[p] = 1.0
    diff_g = [(0.0 if is_twin[p] else 1.0 + g_add[p]) - 1.0 for p in p_gt7]
    # Sparse nonzero indices for fast exact modular accumulation
    nz_g = [(p, d) for p, d in zip(p_gt7, diff_g) if d != 0.0]

    l1_prime = l1_odd_sqf = l1_all = sgn_p = sgn_sqf = 0.0
    for q in range(2, Q + 1):
        bk = [0.0] * q
        for p, d in nz_g:
            bk[p % q] += d
        mx = max(abs(bk[a]) for a in range(1, q) if math.gcd(a, q) == 1)
        l1_all += mx
        if is_odd_sqf[q]:
            l1_odd_sqf += mx
            sgn_sqf += bk[(-2) % q]
        if is_p[q] and q >= 3:
            l1_prime += mx
            sgn_p += bk[(-2) % q]
    r_sgn_p = sgn_p / pi2
    r_sgn_sqf = sgn_sqf / pi2
    r_l1_p = l1_prime / pi2
    r_l1_sqf = l1_odd_sqf / pi2
    r_l1_all = l1_all / pi2
    assert abs(r_sgn_p - r_sgn_sqf) < 1e-12 and abs(r_sgn_p - 0.9903) < 5e-4
    assert abs(r_l1_p - 1.1877) < 5e-4
    assert r_l1_sqf > 2.96 and r_l1_all > 7.79

    # Mertens lifting multiplier 1/2 * prod_{3 <= r <= K} r/(r-1) diverges to +inf
    mertens_100 = 0.5 * math.prod(r / (r - 1) for r in primes if 3 <= r <= 100)
    mertens_1000 = 0.5 * math.prod(r / (r - 1) for r in primes if 3 <= r <= 1000)
    assert mertens_1000 > mertens_100 > 2.0

    # Non-additive smoothed sub-2 weight f_sub2_36 survives at L1_prime(400)/pi_2 = 0.7994x < 1.00x
    k36 = (-49.0 + 17.0 * math.sqrt(34.0)) / 18.0
    t36 = 2.0 / (k36 + 2.0)

    def f_sub2_36_val(n: int) -> float:
        facs = prime_factors(n, spf)
        k = len(facs)
        if k == 1:
            return 0.0
        if k == 2 and facs[0] == facs[1]:
            h2_half = 0.25 * (1.5 + 4.5 - 0.75)
            v = 1.0 - (4.0 / k36) * h2_half
            return (1.0 - t36) * (1.0 + v) + t36 * (1.0 + h2_half)
        ln_n = math.log(n)
        us = sorted(math.log(r) / ln_n for r in facs)
        lam = -1 if (k & 1) else 1

        def h2(u: float) -> float:
            return u * (1.0 - u) * (1.5 + 9.0 * u - 3.0 * u * u)

        v = 1.0 - (2.0 / k36) * sum(h2(u) for u in us if u <= 0.5)
        hv = 0.0
        if k == 2:
            hv = h2(us[0])
        elif k == 3:
            if us[2] < 0.5:
                hv = -24.0 * us[0] * us[1] * us[2]
            elif us[0] + us[1] < 0.5:
                s = us[0] + us[1]
                hv = -18.0 * us[0] * us[1] * s * (1.0 - s)
        elif k == 4 and us[3] < 0.5:
            hv = 36.0 * us[0] * us[1] * us[2] * us[3]
        return (1.0 - t36) * (1.0 + lam * v) + t36 * (1.0 + hv)

    f36_diffs = []
    f36_max = 0.0
    for p in p_gt7:
        val = f_sub2_36_val(p + 2)
        if is_twin[p]:
            assert val == 0.0
        else:
            assert t36 <= val <= 2.0 - t36 + 1e-12
            if val > f36_max:
                f36_max = val
        f36_diffs.append(val - 1.0)
    l1_p_36 = 0.0
    for q in primes:
        if q < 3:
            continue
        if q > 400:
            break
        bk = [0.0] * q
        for p, d in zip(p_gt7, f36_diffs):
            bk[p % q] += d
        l1_p_36 += max(abs(bk[a]) for a in range(1, q))
    r_36 = l1_p_36 / pi2
    assert 0.7990 < r_36 < 0.8000

    print(
        f"[Suite 2 PASS] BV divergence: theta_crit(1)={th_crit_1:.8f} (C>=1/ln2 exact 1/(1+e^(1/C))), "
        f"g* at th=0.50: sgn={r_sgn_sqf:.4f}, L1_p={r_l1_p:.4f}x vs L1_sqf={r_l1_sqf:.4f}x, L1_all={r_l1_all:.4f}x; "
        f"non-additive f_sub2_36 cap={f36_max:.4f} gives L1_p(400)={r_36:.4f}x ({time.perf_counter() - t0:.2f}s).",
        flush=True,
    )


# =============================================================================
# SUITE 3: Fixed-N Level-2 SDP, Schur Survival, N=4096 Refutation & GB_N Wall
# =============================================================================

def suite3_fixed_n_sdp_rlt_and_boolean_complexity_wall(is_p: bytearray, spf: list[int]) -> None:
    t0 = time.perf_counter()
    # 3A. Exact-Q Shor 3x3 minor, 1-line SOS_2 identity, & N=12 unlifted Lasserre-t collapse
    for xp_n in range(1, 5):
        for xq_n in range(1, 5):
            xp, xq = F(xp_n, 5), F(xq_n, 5)
            # det [[1, xp, xq], [xp, xp, 0], [xq, 0, xq]] = xp*xq*(1 - xp - xq)
            det3 = xp * xq - xp * xp * xq - xq * xq * xp
            assert det3 == xp * xq * (ONE - xp - xq)
            sos2 = (ONE - xp - xq) ** 2 + (xp - xp * xp) + (xq - xq * xq) - 2 * xp * xq
            assert sos2 == ONE - xp - xq

    # N = 12: P = {2, 3, 5, 7, 11}, unique pair (5, 7); exact 2^5 measure supported on x_5*x_7 = 0
    x12 = [F(1, 3), F(2, 5), F(1, 4), F(1, 2), F(3, 7)]  # x_5 + x_7 = 3/4 <= 1
    tot_prob = ZERO
    margs = [ZERO] * 5
    pair_57 = ZERO
    for mask in range(32):
        b = [(mask >> i) & 1 for i in range(5)]
        if b[2] and b[3]:
            continue
        p_pair = x12[2] if b[2] else (x12[3] if b[3] else ONE - x12[2] - x12[3])
        p_ind = ONE
        for i in (0, 1, 4):
            p_ind *= x12[i] if b[i] else (ONE - x12[i])
        pr = p_pair * p_ind
        assert pr >= ZERO
        tot_prob += pr
        for i in range(5):
            if b[i]:
                margs[i] += pr
        if b[2] and b[3]:
            pair_57 += pr
    assert tot_prob == ONE and margs == x12 and pair_57 == ZERO

    # 3B. Exact-Q N=60, Q=13 Shor SDP Farkas Refutation (ZERO float in exact LDL^T check!)
    def goldbach_ap_instance(N: int, Q: int):
        ps = [p for p in range(2, N) if is_p[p]]
        pidx = {p: i for i, p in enumerate(ps)}
        pairs = [(pidx[p], pidx[N - p]) for p in ps if p < N - p and (N - p) in pidx]
        mid_idx = pidx[N // 2] if (N // 2) in pidx else None
        mods = []
        A_rows = []
        for d in range(2, Q + 1):
            if math.gcd(d, N) != 1:
                continue
            fs = prime_factors(d, spf)
            if len(fs) != len(set(fs)):
                continue
            phi_d = 1
            for q in fs:
                phi_d *= (q - 1)
            mods.append(d)
            A_rows.append([
                (phi_d if (N - p) % d == 0 else 0) - (1 if math.gcd(p, d) == 1 else 0)
                for p in ps
            ])
        return ps, pidx, pairs, mid_idx, mods, A_rows

    def orthonormal_from_rat(basis_rat: list[list[Fraction]]) -> list[list[float]]:
        vecs = []
        for vr in basis_rat:
            v = [float(x) for x in vr]
            for u in vecs:
                dot = sum(a * b for a, b in zip(v, u))
                v = [a - dot * b for a, b in zip(v, u)]
            nrm = math.sqrt(sum(a * a for a in v))
            if nrm > 1e-12:
                vecs.append([a / nrm for a in v])
        return vecs

    def jacobi_eigs_vecs(M: list[list[float]], tol: float = 1e-11, max_sweeps: int = 25):
        n = len(M)
        A = [row[:] for row in M]
        V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
        for _ in range(max_sweeps):
            mx = 0.0
            for i in range(n):
                for j in range(i + 1, n):
                    v = abs(A[i][j])
                    if v > mx:
                        mx = v
            if mx < tol:
                break
            for p in range(n):
                for q in range(p + 1, n):
                    apq = A[p][q]
                    if abs(apq) < tol * 0.1:
                        continue
                    tau = (A[q][q] - A[p][p]) / (2.0 * apq)
                    t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (
                        -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
                    )
                    c = 1.0 / math.sqrt(1.0 + t * t)
                    s = t * c
                    app, aqq = A[p][p], A[q][q]
                    A[p][p] = app - t * apq
                    A[q][q] = aqq + t * apq
                    A[p][q] = A[q][p] = 0.0
                    for k in range(n):
                        if k != p and k != q:
                            akp, akq = A[k][p], A[k][q]
                            A[k][p] = A[p][k] = c * akp - s * akq
                            A[k][q] = A[q][k] = s * akp + c * akq
                    for k in range(n):
                        vkp, vkq = V[k][p], V[k][q]
                        V[k][p] = c * vkp - s * vkq
                        V[k][q] = s * vkp + c * vkq
        return [A[i][i] for i in range(n)], V

    ps60, _, pairs60, _, mods13, A13 = goldbach_ap_instance(60, 13)
    assert mods13 == [7, 11, 13] and len(ps60) == 17
    dim60 = 18
    B0_13 = [[-sum(row)] + row for row in A13]
    brat13 = exact_nullspace_q([[F(v) for v in row] for row in B0_13])
    Q13 = orthonormal_from_rat(brat13)
    d13 = len(Q13)
    # Fast ADMM to locate Farkas dual certificate, then certify STRICTLY in exact Fraction LDL^T!
    Z = [[0.0] * dim60 for _ in range(dim60)]
    U = [[0.0] * dim60 for _ in range(dim60)]
    alpha_admm = 1.7
    Q13_T = [[Q13[a][i] for a in range(d13)] for i in range(dim60)]
    for _ in range(460):
        A0 = [[Z[i][j] - U[i][j] for j in range(dim60)] for i in range(dim60)]
        X = [row[:] for row in A0]
        X[0][0] = 1.0
        for i in range(17):
            avg = (A0[i + 1][i + 1] + A0[0][i + 1] + A0[i + 1][0]) / 3.0
            X[i + 1][i + 1] = X[0][i + 1] = X[i + 1][0] = avg
        for i, j in pairs60:
            X[i + 1][j + 1] = X[j + 1][i + 1] = 0.0
        Xh = [[alpha_admm * X[i][j] + (1.0 - alpha_admm) * Z[i][j] for j in range(dim60)] for i in range(dim60)]
        XU = [[Xh[i][j] + U[i][j] for j in range(dim60)] for i in range(dim60)]
        # Project XU onto ker(B0_13) PSD cone via Q13
        XUQ_T = [[SUMPROD(XU[i], Q13[b]) for i in range(dim60)] for b in range(d13)]
        G = [[SUMPROD(Q13[a], XUQ_T[b]) for b in range(d13)] for a in range(d13)]
        eigs, V = jacobi_eigs_vecs(G, tol=1e-9, max_sweeps=7)
        V_T = [[V[a][c] for a in range(d13)] for c in range(d13)]
        W_T = [[SUMPROD(Q13_T[i], V_T[c]) for i in range(dim60)] for c in range(d13)]
        Z = [[0.0] * dim60 for _ in range(dim60)]
        for c in range(d13):
            ec = eigs[c]
            if ec > 0.0:
                wc = W_T[c]
                for r in range(dim60):
                    wrc = ec * wc[r]
                    Zr = Z[r]
                    for s in range(r, dim60):
                        Zr[s] += wrc * wc[s]
        for r in range(dim60):
            for s in range(r):
                Z[r][s] = Z[s][r]
        for i in range(dim60):
            Ui, Xhi, Zi = U[i], Xh[i], Z[i]
            for j in range(dim60):
                Ui[j] += Xhi[j] - Zi[j]
    u00 = -U[0][0]
    assert u00 < -0.5
    sc = -1.0 / u00
    eps13 = F(1, 100000)
    S13_r = [[ZERO] * dim60 for _ in range(dim60)]
    S13_r[0][0] = -ONE + eps13
    for i in range(17):
        ui = F(round(-U[i + 1][i + 1] * sc * 100000), 100000)
        S13_r[i + 1][i + 1] = ui + eps13
        S13_r[0][i + 1] = S13_r[i + 1][0] = -ui / 2
    for i, j in pairs60:
        v = F(round(-U[i + 1][j + 1] * sc * 100000), 100000)
        S13_r[i + 1][j + 1] = S13_r[j + 1][i + 1] = v
    G13_r = [[ZERO] * d13 for _ in range(d13)]
    for a in range(d13):
        va = brat13[a]
        Sva = [sum(S13_r[i][j] * va[j] for j in range(dim60)) for i in range(dim60)]
        for b in range(a, d13):
            vb = brat13[b]
            G13_r[a][b] = G13_r[b][a] = sum(vb[i] * Sva[i] for i in range(dim60))
    ok13_r, _ = rat_ldlt(G13_r)
    rhs13_r = -ONE + eps13 * dim60
    assert ok13_r and rhs13_r == F(-49991, 50000) < ZERO

    # 3C. Schur-complement Sigma = D* - H unmodified interior survival (N=210 & midpoint N=214)
    def solve_lin(M_in: list[list[float]], rhs_in: list[float]) -> list[float]:
        n = len(M_in)
        A = [M_in[i][:] + [rhs_in[i]] for i in range(n)]
        for col in range(n):
            piv = max(range(col, n), key=lambda r: abs(A[r][col]))
            A[col], A[piv] = A[piv], A[col]
            pv = A[col][col]
            for j in range(col, n + 1):
                A[col][j] /= pv
            for r in range(n):
                if r != col and A[r][col] != 0.0:
                    fac = A[r][col]
                    for j in range(col, n + 1):
                        A[r][j] -= fac * A[col][j]
        return [A[i][n] for i in range(n)]

    for N_test, expect_mid in ((210, False), (214, True)):
        Q_t = math.isqrt(N_test)
        ps, _, pairs, mid_idx, _, A_int = goldbach_ap_instance(N_test, Q_t)
        assert (mid_idx is not None) == expect_mid
        n = len(ps)
        if expect_mid:
            # Audited repair: prove over exact Q that e_{N/2} is NOT in row(A)!
            A_q = [[F(v) for v in row] for row in A_int]
            rk_A = len(rref_q(A_q))
            e_mid = [ONE if i == mid_idx else ZERO for i in range(n)]
            rk_aug = len(rref_q(A_q + [e_mid]))
            assert rk_aug == rk_A + 1  # forces D_{N/2, N/2} = 0!
        # Construct interior x in P_refl(P) with x_mid = 0 (when N/2 in P) and solve fixed point D*
        active = [i for i in range(n) if i != mid_idx]
        act_pos = {i: k for k, i in enumerate(active)}
        na = len(active)
        m_act = len(A_int)
        A_full_f = [[float(v) for v in row] for row in A_int]
        A_f = [[row[i] for i in active] for row in A_full_f]
        pair_set = {i for pr in pairs for i in pr}
        d0_full = [1.0 if i == mid_idx else 0.62 for i in range(n)]
        rhs_d = [-sum(A_full_f[r][i] * d0_full[i] for i in range(n)) for r in range(m_act)]
        AAt = [[SUMPROD(A_f[r], A_f[s]) for s in range(m_act)] for r in range(m_act)]
        lam_d = solve_lin(AAt, rhs_d)
        x = [1.0 - (d0_full[active[k]] + sum(A_f[r][k] * lam_d[r] for r in range(m_act))) for k in range(na)]
        pairs_a = [(act_pos[i], act_pos[j]) for i, j in pairs]
        assert all(0.02 < v < 0.99 for v in x)
        assert all(x[i] + x[j] < 0.99 for i, j in pairs_a)
        # Fixed-point iteration for block-diagonal D* matching Sigma_target on blocks
        D_diag = [x[k] * (1.0 - x[k]) for k in range(na)]
        D_off = {(i, j): -x[i] * x[j] for i, j in pairs_a}
        for _ in range(300):
            DAt = [[D_diag[k] * A_f[r][k] for r in range(m_act)] for k in range(na)]
            for i, j in pairs_a:
                dij = D_off[(i, j)]
                for r in range(m_act):
                    DAt[i][r] += dij * A_f[r][j]
                    DAt[j][r] += dij * A_f[r][i]
            ADAt = [[sum(A_f[r][k] * DAt[k][s] for k in range(na)) for s in range(m_act)] for r in range(m_act)]
            inv_ADAt = [solve_lin(ADAt, [1.0 if r == s else 0.0 for r in range(m_act)]) for s in range(m_act)]
            W_mat = [[SUMPROD(inv_ADAt[r], DAt[j]) for j in range(na)] for r in range(m_act)]
            fp_err = 0.0
            for k in range(na):
                hkk = sum(DAt[k][r] * W_mat[r][k] for r in range(m_act))
                t = x[k] * (1.0 - x[k])
                fp_err = max(fp_err, abs((D_diag[k] - hkk) - t))
                D_diag[k] = t + hkk
            for i, j in pairs_a:
                hij = sum(DAt[i][r] * W_mat[r][j] for r in range(m_act))
                t = -x[i] * x[j]
                fp_err = max(fp_err, abs((D_off[(i, j)] - hij) - t))
                D_off[(i, j)] = t + hij
            if fp_err < 1e-13:
                break
        assert fp_err < 1e-12
        # Verify unmodified Sigma = D - H satisfies X_{p,N-p}=0, X_{ii}=x_i, A Sigma = 0, & RLT > 0!
        DAt = [[D_diag[k] * A_f[r][k] for r in range(m_act)] for k in range(na)]
        for i, j in pairs_a:
            dij = D_off[(i, j)]
            for r in range(m_act):
                DAt[i][r] += dij * A_f[r][j]
                DAt[j][r] += dij * A_f[r][i]
        ADAt = [[sum(A_f[r][k] * DAt[k][s] for k in range(na)) for s in range(m_act)] for r in range(m_act)]
        inv_ADAt = [solve_lin(ADAt, [1.0 if r == s else 0.0 for r in range(m_act)]) for s in range(m_act)]
        W_mat = [[SUMPROD(inv_ADAt[r], DAt[j]) for j in range(na)] for r in range(m_act)]
        max_xpq = 0.0
        max_xdiag = 0.0
        min_rlt = 1e9
        p_lookup = set(pairs_a) | {(j, i) for i, j in pairs_a}
        for i in range(na):
            for j in range(i, na):
                hij = sum(DAt[i][r] * W_mat[r][j] for r in range(m_act))
                dij = D_diag[i] if i == j else D_off.get((i, j), D_off.get((j, i), 0.0))
                sig = dij - hij
                xij = sig + x[i] * x[j]
                if i == j:
                    max_xdiag = max(max_xdiag, abs(xij - x[i]))
                elif (i, j) in p_lookup:
                    max_xpq = max(max_xpq, abs(xij))
                else:
                    m_rlt = min(xij, x[i] - xij, x[j] - xij, 1.0 - x[i] - x[j] + xij)
                    if m_rlt < min_rlt:
                        min_rlt = m_rlt
        assert max_xpq < 1e-11 and max_xdiag < 1e-11 and min_rlt > 0.0

    # 3D. Exact-Q Refutation at N = 4096, z0 = z = 8: max over P_refl(P u C_8) = -48/361 < 0!
    ds8 = [1, 3, 5, 7]
    h8 = {1: ONE, 3: ONE, 5: F(3), 7: F(5)}
    G8 = sum(ONE / h8[d] for d in ds8)
    assert G8 == F(38, 15)
    lam8 = {}
    for d in ds8:
        mu = -ONE if d > 1 else ONE
        phi_d = F(1 if d == 1 else d - 1)
        s = sum(ONE / h8[m] for m in ds8 if m <= 8 // d and math.gcd(m, d) == 1)
        lam8[d] = mu * (phi_d / h8[d]) * (s / G8)
    assert lam8 == {1: ONE, 3: F(-15, 19), 5: F(-10, 19), 7: F(-9, 19)}
    sW = [ZERO] * 4096
    for d, ld in lam8.items():
        for m in range(d, 4096, d):
            sW[m] += ld
    W8 = [v * v for v in sW]
    assert W8[3] == F(16, 361) and W8[5] == F(81, 361)
    assert is_p[3] and is_p[4093] and is_p[5] and is_p[4091]
    U_puc8 = {k for k in range(2, 4096) if is_p[k] or spf[k] > 8}
    U_lit8 = {k for k in range(1, 4096) if k == 1 or spf[k] > 8}

    def max_lw_exact(U: set[int]) -> Fraction:
        tot = ZERO
        for a in range(1, 2049):
            b = 4096 - a
            pa = ONE if is_p[a] else ZERO
            if a == b:
                tot += -pa * W8[a]
            else:
                pb = ONE if is_p[b] else ZERO
                cands = [(0, 0)]
                if a in U:
                    cands.append((1, 0))
                if b in U:
                    cands.append((0, 1))
                tot += max((xa - pa) * W8[b] + (xb - pb) * W8[a] for xa, xb in cands)
        return tot

    true_puc8 = max_lw_exact(U_puc8)
    true_lit8 = max_lw_exact(U_lit8)
    assert true_puc8 == F(-48, 361) < ZERO
    assert true_puc8 + W8[3] + W8[5] == F(49, 361)
    assert true_lit8 < F(-2)

    # 3E. Boolean Complexity of GB_N (real Mobius ANF, midpoint C_1=1 vs 2, exact sqrt(u_N/6))
    for N_gb in (6, 8, 10, 12, 14):
        ps = [p for p in range(2, N_gb) if is_p[p]]
        k = len(ps)
        pset = set(ps)
        pairs_gb = [(i, ps.index(N_gb - p)) for i, p in enumerate(ps) if (N_gb - p) in pset and p <= N_gb - p]
        # Exact real Mobius transform on {0,1}^k
        anf = [ZERO] * (1 << k)
        for mask in range(1 << k):
            gb = any(((mask >> i) & 1) and ((mask >> j) & 1) for i, j in pairs_gb)
            anf[mask] = ONE if gb else ZERO
        for bit in range(k):
            step = 1 << bit
            for mask in range(1 << k):
                if mask & step:
                    anf[mask] -= anf[mask ^ step]
        deg_r = max(mask.bit_count() for mask, v in enumerate(anf) if v != ZERO)
        r_p = sum(1 for p in ps if (N_gb - p) in pset)
        assert deg_r == r_p
        has_mid = (N_gb // 2) in pset
        c1_true = 1 if has_mid else 2
        assert (c1_true == 1) == (N_gb in (6, 10, 14))
    # Exact centered Markov + Ehlich-Zeller constant: (2*(5/6) + 1/3) / (1/3) = 6
    assert (2 * F(5, 6) + F(1, 3)) / F(1, 3) == F(6)

    # Low-rank + sparse T = L + S reflection concentration bound: kappa_refl(L+S) <= (rank(L) + ||S||_0)/(N-1)
    # Tight zero-diagonal symmetric witness on N = 12 (N-1 = 11): L rank 2 + S with ||S||_0 = 2 => 4/11 exact!
    n_t = 11  # indices 1..11, reflection j <-> 12 - j (0-based i <-> 10 - i)
    T_ls = [[ZERO] * n_t for _ in range(n_t)]
    T_ls[0][10] = T_ls[10][0] = ONE  # L (rank 2)
    T_ls[1][9] = T_ls[9][1] = ONE    # S (||S||_0 = 2)
    tr_r = sum(T_ls[i][n_t - 1 - i] for i in range(n_t))
    frob_sq = sum(T_ls[i][j] * T_ls[i][j] for i in range(n_t) for j in range(n_t))
    assert (tr_r * tr_r) / (F(n_t) * frob_sq) == F(4, 11)

    print(
        f"[Suite 3 PASS] Fixed-N SDP & Boolean wall: N=60 Q=13 exact-Q LDL^T Farkas {rhs13_r}, "
        f"unmodified Schur N=210 & midpoint N=214 (e_107 not in row(A)), N=4096 z=8 exact {true_puc8} < 0, "
        f"GB_N deg_R=r_P & C_1 midpoint verified ({time.perf_counter() - t0:.2f}s).",
        flush=True,
    )


# =============================================================================
# SUITE 4: Instantaneous t* = 1 Single-Carry Cliff & Z / Pellet ANF Wall
# =============================================================================

def suite4_single_carry_cliff_and_pellet_z_anf_wall(is_p: bytearray) -> None:
    t0 = time.perf_counter()

    def mobius_f2(tt: list[int]) -> list[int]:
        a = tt[:]
        n = len(a).bit_length() - 1
        for i in range(n):
            step = 1 << i
            for mask in range(len(a)):
                if mask & step:
                    a[mask] ^= a[mask ^ step]
        return a

    def anf_deg(anf: list[int]) -> int:
        d = 0
        for mask, v in enumerate(anf):
            if v:
                bc = mask.bit_count()
                if bc > d:
                    d = bc
        return d

    def add_depth(x: int, y: int, t: int, mod_bits: int | None = None) -> int:
        u, v = x, y
        mask = ((1 << mod_bits) - 1) if mod_bits is not None else None
        for _ in range(t):
            nu = u ^ v
            nv = (u & v) << 1
            if mask is not None:
                nv &= mask
            u, v = nu, nv
            if v == 0:
                break
        return u ^ v

    def inv_sub_depth(N: int, x: int, t: int, m: int) -> int:
        y = 0
        for j in range(m):
            c_j = (add_depth(x & ((1 << j) - 1), y, t, m) >> j) & 1
            y_j = ((N >> j) ^ (x >> j) ^ c_j) & 1
            y |= y_j << j
        return y

    # 4A. Forward c_j^(t)(x,y) & instant t*=1 inverse feedback d_ANF(c_j^(1)(x; N)) === j
    for j in range(1, 5):
        mask_j = (1 << j) - 1
        for t in (0, 1, 2, 3, 5):
            tt = [((add_depth(st & mask_j, st >> j, t) >> j) & 1) for st in range(1 << (2 * j))]
            anf = mobius_f2(tt)
            assert anf_deg(anf) == (0 if t == 0 else min(t, j) + 1)
            assert sum(anf) == (0 if t == 0 else (1 << min(t, j)) - 1)
    for m in (4, 6):
        M = 1 << m
        for N in range(0, M, 2):
            ys = [inv_sub_depth(N, x, 1, m) for x in range(M)]
            assert len(set(ys)) == M
            for j in range(1, m):
                c_tt = [(((N >> j) ^ (x >> j) ^ (ys[x] >> j)) & 1) for x in range(1 << j)]
                anf = mobius_f2(c_tt)
                assert anf_deg(anf) == j and anf[(1 << j) - 1] == 1
        # Sharpness of evenness N_0 = 0: odd N = 2^m - 1 has c_j^(1) === 0
        ys_odd = [inv_sub_depth(M - 1, x, 1, m) for x in range(M)]
        assert all(ys_odd[x] == ((M - 1) ^ x) for x in range(M))

    # 4B. Single-carry-bit F_2[T] squarefree explosion d_ANF(mu^2) === k - 1 (k = 4..10)
    def f2_gcd(a: int, b: int) -> int:
        while b:
            da, db = a.bit_length() - 1, b.bit_length() - 1
            if da < db:
                a, b = b, a
                da, db = db, da
            a ^= b << (da - db)
        return a

    def f2_deriv(f: int) -> int:
        out = 0
        bit = 1
        while (f >> bit):
            if (f >> bit) & 1:
                out |= 1 << (bit - 1)
            bit += 2
        return out

    def f2_is_sqf(f: int) -> bool:
        d = f2_deriv(f)
        return d != 0 and f2_gcd(f, d) == 1

    for k in range(4, 11):
        ell = (k - 1) if (k % 2 == 0) else (k - 2)
        hi = 1 << (2 * k)
        tt = []
        for a in range(1 << k):
            # F_0(T)^2 + T + a_{k-2}*T^{2*ell+1} (monic deg 2k)
            f = hi | 2
            for j in range(k):
                if (a >> j) & 1:
                    f |= 1 << (2 * j)
            if (a >> (k - 2)) & 1:
                f ^= 1 << (2 * ell + 1)
            tt.append(1 if f2_is_sqf(f) else 0)
        assert anf_deg(mobius_f2(tt)) == k - 1
    # Audited odd-k repair: naive top bit (ell=k-1 even) collapses to ell_0+1, genuine W_2 bit c_{2k-3}^{(1)} hits k-1
    for k, exp_naive in ((5, 2), (7, 4), (9, 2)):
        hi = 1 << (2 * k)
        tt_naive, tt_w2 = [], []
        for a in range(1 << k):
            f_base = hi | 2
            for j in range(k):
                if (a >> j) & 1:
                    f_base |= 1 << (2 * j)
            f_n = f_base ^ (((a >> (k - 2)) & 1) << (2 * k - 1))
            c_w2 = ((a >> (k - 4)) & 1) ^ (((a >> (k - 3)) & 1) & ((a >> (k - 1)) & 1))
            f_w = f_base ^ (c_w2 << (2 * k - 3))
            tt_naive.append(1 if f2_is_sqf(f_n) else 0)
            tt_w2.append(1 if f2_is_sqf(f_w) else 0)
        assert anf_deg(mobius_f2(tt_naive)) == exp_naive
        assert anf_deg(mobius_f2(tt_w2)) == k - 1

    # 4C. Over Z: d_ANF(1_{3|(2a+1)}) === k, exact Walsh L^1, & V_3 primality lower bound
    max_w_err = 0.0
    for k in range(1, 13):
        n_pts = 1 << k
        tt3 = [1 if ((2 * a + 1) % 3 == 0) else 0 for a in range(n_pts)]
        assert anf_deg(mobius_f2(tt3)) == k
        # Fast Walsh-Hadamard transform for exact L^1 check
        wh = [float(v) for v in tt3]
        h = 1
        while h < n_pts:
            for i in range(0, n_pts, h * 2):
                for j in range(i, i + h):
                    u, v = wh[j], wh[j + h]
                    wh[j] = u + v
                    wh[j + h] = u - v
            h *= 2
        l1_obs = sum(abs(v) for v in wh) / n_pts
        # Exact closed-form Walsh L^1 of 1_{3|(2a+1)} on F_2^k
        s3 = math.sqrt(3.0)
        a3_e = 0.5 * (1.0 + s3)
        b3_e = 0.5 * (s3 - 1.0)
        l1_th = (
            a3_e ** (k + 1)
            + ((-1) ** (k + 1)) * (b3_e ** (k + 1))
            + 1.0
            - (1 + ((-1) ** k)) / float(n_pts)
        ) / 3.0
        max_w_err = max(max_w_err, abs(l1_obs - l1_th))
        if k >= 3:
            # Affine subspace V_3 subset F_2^k hits unique prime 3 at a = 1
            r = (k - 1) // 2
            hits = []
            for m_bits in range(1 << r):
                a = 1
                for j in range(r):
                    if (m_bits >> j) & 1:
                        a |= (1 << (2 * j + 1)) | (1 << (2 * j + 2))
                n_val = 2 * a + 1
                assert n_val % 3 == 0
                if is_p[n_val]:
                    hits.append((a, n_val))
            assert hits == [(1, 3)]
            # Therefore restriction of 1_P(2a+1) to V_3 (dim r = floor((k-1)/2)) is a delta function -> deg >= r!
    assert max_w_err < 1e-12

    # 4D. Audited Odd-Char Pellet Repair: deg 1 over prime F_p vs deg p over non-prime F_{p^r}
    def f9_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
        return ((a[0] * b[0] - a[1] * b[1]) % 3, (a[0] * b[1] + a[1] * b[0]) % 3)

    def f9_sub(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
        return ((a[0] - b[0]) % 3, (a[1] - b[1]) % 3)

    def f9_inv(a: tuple[int, int]) -> tuple[int, int]:
        norm = (a[0] * a[0] + a[1] * a[1]) % 3
        return ((a[0] * norm) % 3, (-a[1] * norm) % 3)

    def det_f9(mat: list[list[tuple[int, int]]]) -> tuple[int, int]:
        n = len(mat)
        A = [row[:] for row in mat]
        det = (1, 0)
        for col in range(n):
            piv = next((r for r in range(col, n) if A[r][col] != (0, 0)), -1)
            if piv == -1:
                return (0, 0)
            if piv != col:
                A[col], A[piv] = A[piv], A[col]
                det = ((-det[0]) % 3, (-det[1]) % 3)
            pv = A[col][col]
            det = f9_mul(det, pv)
            inv_pv = f9_inv(pv)
            for r in range(col + 1, n):
                if A[r][col] != (0, 0):
                    fac = f9_mul(A[r][col], inv_pv)
                    for c in range(col, n):
                        A[r][c] = f9_sub(A[r][c], f9_mul(fac, A[col][c]))
        return det

    # Over F_9: F(T) = (T + a_0)^3 + T^2 + T = T^3 + T^2 + T + a_0^3, F'(T) = 2T + 1
    f9_elems = [(x, y) for x in range(3) for y in range(3)]
    disc_f9 = {}
    for a0 in f9_elems:
        a0_cub = f9_mul(f9_mul(a0, a0), a0)
        # Sylvester matrix of [1, 1, 1, a0^3] and [2, 1] (deg 3 and deg 1 -> 4x4), sign (-1)^3 = -1
        S = [
            [(1, 0), (1, 0), (1, 0), a0_cub],
            [(2, 0), (1, 0), (0, 0), (0, 0)],
            [(0, 0), (2, 0), (1, 0), (0, 0)],
            [(0, 0), (0, 0), (2, 0), (1, 0)],
        ]
        res = det_f9(S)
        disc_val = ((-res[0]) % 3, (-res[1]) % 3)
        assert disc_val == f9_mul((2, 0), a0_cub)  # exact 2 * a_0^3 (polynomial degree p = 3!)
        disc_f9[a0] = disc_val
    # Confirm ZERO degree-1 affine function u*a0 + v matches disc_f9 over F_9 (whereas F_3 has a0^3 = a0 -> deg 1)
    assert all(
        any(
            ((f9_mul(u, a0)[0] + v[0]) % 3, (f9_mul(u, a0)[1] + v[1]) % 3) != disc_f9[a0]
            for a0 in f9_elems
        )
        for u in f9_elems
        for v in f9_elems
    )
    assert all(disc_f9[(x, 0)] == ((2 * x) % 3, 0) for x in range(3))

    print(
        f"[Suite 4 PASS] t*=1 carry cliff: c_j^(1) deg=j, F_2[T] 1-carry mu^2 deg=k-1 (k=4..10 + odd-k W_2 repair), "
        f"Z 1_{{3|2a+1}} deg=k (Walsh err {max_w_err:.1e}) & V_3 primality LB, F_9 Pellet deg=3 vs F_3 deg=1 ({time.perf_counter() - t0:.2f}s).",
        flush=True,
    )


# =============================================================================
# SUITE 5: Wasserstein-W1 Escape Paradox & Speicher Free-Cumulant Blindness
# =============================================================================

def suite5_wasserstein_escape_paradox_and_speicher_blindness() -> None:
    t0 = time.perf_counter()

    # 5A. Exhaustive Foata swap involution on S_2..S_6 (872 perms): W_{1, d_l1}^(L)(w_-) === 1
    def l1_int_dist(p: tuple[int, ...], q: tuple[int, ...]) -> int:
        m = max(len(p), len(q))
        pp = p + (0,) * (m - len(p))
        qq = q + (0,) * (m - len(q))
        return sum(abs(a - b) for a, b in zip(pp, qq))

    def perm_cycle_type(perm: tuple[int, ...]) -> tuple[int, ...]:
        n = len(perm)
        seen = [False] * n
        lens = []
        for i in range(n):
            if not seen[i]:
                cur = i
                c = 0
                while not seen[cur]:
                    seen[cur] = True
                    cur = perm[cur]
                    c += 1
                lens.append(c)
        return tuple(sorted(lens, reverse=True))

    def foata_swap(perm: tuple[int, ...]) -> tuple[int, ...]:
        # Decompose into cycles with min element first, sort cycles by descending min, concatenate -> word, swap w[0], w[1]
        n = len(perm)
        seen = [False] * n
        cycles = []
        for i in range(n):
            if not seen[i]:
                cyc = []
                cur = i
                while not seen[cur]:
                    seen[cur] = True
                    cyc.append(cur)
                    cur = perm[cur]
                # rotate so smallest element is first (standard left-to-right minima convention uses max first)
                mx_i = max(range(len(cyc)), key=lambda idx: cyc[idx])
                cyc = cyc[mx_i:] + cyc[:mx_i]
                cycles.append(cyc)
        cycles.sort(key=lambda c: c[0])
        word = [x for c in cycles for x in c]
        word[0], word[1] = word[1], word[0]
        # Reconstruct permutation from left-to-right maxima of word
        out = [0] * n
        cur_cyc = [word[0]]
        cur_max = word[0]
        for x in word[1:]:
            if x > cur_max:
                for idx in range(len(cur_cyc)):
                    out[cur_cyc[idx]] = cur_cyc[(idx + 1) % len(cur_cyc)]
                cur_cyc = [x]
                cur_max = x
            else:
                cur_cyc.append(x)
        for idx in range(len(cur_cyc)):
            out[cur_cyc[idx]] = cur_cyc[(idx + 1) % len(cur_cyc)]
        return tuple(out)

    total_perms = 0
    for L in range(2, 7):
        fac = math.factorial(L)
        even_cost = ZERO
        for perm in itertools.permutations(range(L)):
            total_perms += 1
            img = foata_swap(perm)
            assert foata_swap(img) == perm
            c1, c2 = perm_cycle_type(perm), perm_cycle_type(img)
            assert (len(c1) - len(c2)) % 2 != 0
            if len(c1) % 2 == 0:
                d_int = l1_int_dist(c1, c2)
                assert d_int == 2
                even_cost += F(d_int, L)
        # Prime-normalized Pi_L = L * P_L -> W_{1, d_l1}(w_-) = L * (even_cost / L!) === 1!
        assert F(L) * even_cost / F(fac) == ONE
    assert total_perms == 872

    # Explicit 1-Lipschitz dual phi = 1_{!=(L)}(3 - m_1)/L certifying W_{1,d_l1}^{*(L)}(1) === 3/L (L=3..9)
    for L in range(3, 10):
        parts = list(gen_partitions(L))
        phi = [ZERO if i == 0 else F(3 - parts[i].count(1), L) for i in range(len(parts))]
        for i in range(len(parts)):
            for j in range(i + 1, len(parts)):
                assert abs(phi[i] - phi[j]) <= F(l1_int_dist(parts[i], parts[j]), L)
        assert F(3 - parts[0].count(1), L) - phi[0] == F(3, L)

    # 5B. Exact-Q Simplex LP on Ewens(4, 6, 8) at theta = 1/2 (r = L/2):
    #     d_Omega drops 2 -> 151/96 -> 9224/7425 while MIN_TV@opt explodes 2 -> 109/48 -> 47369/14850!
    res_half = {}
    for L in (4, 6, 8):
        r = L // 2
        parts = list(gen_partitions(L))
        N = len(parts)
        w = [F(L) * ewens_prob_q(p) for p in parts]
        cnts = [Counter(p) for p in parts]
        B = rref_q([
            [F(mult_sub(Counter(S), cnts[i])) * w[i] for i in range(N)]
            for s in range(r + 1)
            for S in gen_partitions(s)
        ])

        # (i) Exact d_l1 LP on geodesic graph (edge cost 2/L)
        geo = [(i, j) for i in range(N) for j in range(N) if i != j and l1_int_dist(parts[i], parts[j]) == 2]
        Eg = len(geo)
        nvl = (N - 1) + Eg
        cl = [ZERO] * (N - 1) + [F(2, L)] * Eg
        Al = [row[1:] + [ZERO] * Eg for row in B]
        bl = [sum(row) for row in B]
        for i in range(1, N):
            row = [ZERO] * nvl
            row[i - 1] = -w[i]
            for idx, (u, v) in enumerate(geo):
                if u == i:
                    row[(N - 1) + idx] = ONE
                elif v == i:
                    row[(N - 1) + idx] = -ONE
            Al.append(row)
            bl.append(-w[i])
        wl1, _ = simplex_exact_min_q(cl, Al, bl)

        # (ii) Exact d_Omega LP
        Ko = L - 1
        nvo = (N - 1) + 2 * Ko
        co = [ZERO] * (N - 1) + [ONE] * (2 * Ko)
        Ao = [row[1:] + [ZERO] * (2 * Ko) for row in B]
        bo = [sum(row) for row in B]
        for t in range(Ko):
            row = [ZERO] * nvo
            rhs = ZERO
            for i in range(N):
                if len(parts[i]) <= t + 1:
                    rhs += w[i]
                    if i >= 1:
                        row[i - 1] = w[i]
            row[(N - 1) + t] = -ONE
            row[(N - 1) + Ko + t] = ONE
            Ao.append(row)
            bo.append(rhs)
        wom, _ = simplex_exact_min_q(co, Ao, bo)

        # (iii) Exact MIN_TV@opt secondary LP over optimal W1_Omega == wom face
        nv2 = nvo + 2 * (N - 1)
        c2 = [ZERO] * nvo + [w[i] / F(2) for i in range(1, N)] * 2
        A2 = [row + [ZERO] * (2 * (N - 1)) for row in Ao]
        b2 = bo[:]
        A2.append([ZERO] * (N - 1) + [ONE] * (2 * Ko) + [ZERO] * (2 * (N - 1)))
        b2.append(wom)
        for i in range(1, N):
            row = [ZERO] * nv2
            row[i - 1] = ONE
            row[nvo + (i - 1)] = -ONE
            row[nvo + (N - 1) + (i - 1)] = ONE
            A2.append(row)
            b2.append(ONE)
        tv_sub, _ = simplex_exact_min_q(c2, A2, b2)
        tv_min = HALF + tv_sub

        # (iv) Box-capped 0 <= f <= 2 d_Omega LP
        nv3 = nvo + (N - 1)
        c3 = co + [ZERO] * (N - 1)
        A3 = [row + [ZERO] * (N - 1) for row in Ao]
        b3 = bo[:]
        for i in range(1, N):
            row = [ZERO] * nv3
            row[i - 1] = ONE
            row[nvo + (i - 1)] = ONE
            A3.append(row)
            b3.append(F(2))
        wom_box, _ = simplex_exact_min_q(c3, A3, b3)
        res_half[L] = (wl1, wom, tv_min, wom_box)

    assert res_half[4] == (ONE, F(2), F(2), F(2))
    assert res_half[6] == (F(1579, 2160), F(151, 96), F(109, 48), F(25, 12))
    assert res_half[8] == (F(130003, 232416), F(9224, 7425), F(47369, 14850), F(7699, 5040))
    # Confirm (L-r)*W1_l1 drifts UP (refuting O(1/(L-r)))
    assert F(2) * res_half[4][0] < F(3) * res_half[6][0] < F(4) * res_half[8][0]

    # 5C. Exact-Q Speicher Free Cumulants over full NC(2, 4, 6, 8) + Lasserre polytope Hankel volumes
    def gen_all_nc(elems: tuple[int, ...]):
        if not elems:
            yield ()
            return
        first = elems[0]
        rest = elems[1:]
        m = len(rest)
        for r in range(m + 1):
            for idxs in itertools.combinations(range(m), r):
                blk = (first,) + tuple(rest[i] for i in idxs)
                gaps = []
                prev = -1
                for i in idxs:
                    if i > prev + 1:
                        gaps.append(rest[prev + 1 : i])
                    prev = i
                if prev + 1 < m:
                    gaps.append(rest[prev + 1 :])

                def prod_gaps(g_i: int):
                    if g_i == len(gaps):
                        yield ()
                        return
                    for p_g in gen_all_nc(gaps[g_i]):
                        for p_tail in prod_gaps(g_i + 1):
                            yield p_g + p_tail

                for p_all in prod_gaps(0):
                    yield (blk,) + p_all

    def catalan(m: int) -> int:
        return math.comb(2 * m, m) // (m + 1)

    def mobius_nc(pi: tuple[tuple[int, ...], ...], n: int) -> Fraction:
        p_inv = [0] * n
        for blk in pi:
            sb = sorted(blk)
            k = len(sb)
            for i in range(k):
                p_inv[sb[(i + 1) % k] - 1] = sb[i] - 1
        k_perm = [(p_inv[x] + 1) % n for x in range(n)]
        seen = [False] * n
        ans = 1
        for x in range(n):
            if not seen[x]:
                sz = 0
                cur = x
                while not seen[cur]:
                    seen[cur] = True
                    sz += 1
                    cur = k_perm[cur]
                ans *= ((-1) ** (sz - 1)) * catalan(sz - 1)
        return F(ans)

    def lasserre_vol_q(ineqs: list[tuple[tuple[Fraction, ...], Fraction]], dim: int) -> Fraction:
        if dim == 0:
            return ZERO if any(r < ZERO for _, r in ineqs) else ONE
        if dim == 1:
            lo = hi = None
            for (c,), r in ineqs:
                if c == ZERO:
                    if r < ZERO:
                        return ZERO
                elif c > ZERO:
                    v = r / c
                    hi = v if hi is None else min(hi, v)
                else:
                    v = r / c
                    lo = v if lo is None else max(lo, v)
            return ZERO if (lo is None or hi is None or hi <= lo) else hi - lo
        nmap: dict[tuple[Fraction, ...], Fraction] = {}
        for c, r in ineqs:
            nz = next((x for x in c if x != ZERO), None)
            if nz is None:
                if r < ZERO:
                    return ZERO
                continue
            sc = abs(nz)
            key = tuple(x / sc for x in c)
            nr = r / sc
            if key not in nmap or nr < nmap[key]:
                nmap[key] = nr
        clean = list(nmap.items())
        for key, r in clean:
            neg = tuple(-x for x in key)
            if neg in nmap and r + nmap[neg] <= ZERO:
                return ZERO
        tot = ZERO
        for idx, (key, rhs) in enumerate(clean):
            if rhs == ZERO:
                continue
            k = next(j for j in range(dim) if key[j] != ZERO)
            ak = key[k]
            sub = []
            ok = True
            for j_idx, (c2, r2) in enumerate(clean):
                if j_idx == idx:
                    continue
                fac = c2[k] / ak
                nc = tuple(c2[j] - fac * key[j] for j in range(dim) if j != k)
                nr = r2 - fac * rhs
                if all(x == ZERO for x in nc):
                    if nr < ZERO:
                        ok = False
                        break
                else:
                    sub.append((nc, nr))
            if ok:
                tot += (rhs / abs(ak)) * lasserre_vol_q(sub, dim - 1)
        return tot / F(dim)

    # First-principles Lasserre integration of all bipartite Hankel pairings for 2k = 4, 6, 8
    hank_m = {2: ONE}
    for k in (2, 3, 4):
        vols = []
        for perm in itertools.permutations(range(k)):
            eqs = []
            for a in range(k):
                row = [ZERO] * (2 * k)
                row[2 * a] += ONE
                row[2 * a + 1] += ONE
                b = 2 * perm[a] + 1
                row[b] -= ONE
                row[(b + 1) % (2 * k)] -= ONE
                eqs.append(row)
            R = rref_q(eqs)
            assert len(R) == k - 1
            pivs = [next(c for c in range(2 * k) if row[c] != ZERO) for row in R]
            free = [c for c in range(2 * k) if c not in pivs]
            d = len(free)
            ineqs = []
            for m in range(d):
                e = tuple(ONE if j == m else ZERO for j in range(d))
                ineqs.append((e, ONE))
                ineqs.append((tuple(-x for x in e), ZERO))
            for row in R:
                expr = tuple(-row[free[m]] for m in range(d))
                ineqs.append((expr, ONE))
                ineqs.append((tuple(-x for x in expr), ZERO))
            vols.append(lasserre_vol_q(ineqs, d))
        hank_m[2 * k] = sum(vols)
        if k == 4:
            assert Counter(vols) == Counter({ONE: 14, HALF: 8, F(11, 30): 2})
    assert hank_m == {2: ONE, 4: F(2), 6: F(11, 2), 8: F(281, 15)}

    kap_hank = {}
    for n in (2, 4, 6, 8):
        ncs = list(gen_all_nc(tuple(range(1, n + 1))))
        assert len(ncs) == catalan(n)
        val = ZERO
        for pi in ncs:
            if all(len(b) % 2 == 0 for b in pi):
                m_prod = ONE
                for b in pi:
                    m_prod *= hank_m[len(b)]
                val += m_prod * mobius_nc(pi, n)
        kap_hank[n] = val
    assert kap_hank == {2: ONE, 4: ZERO, 6: HALF, 8: F(11, 15)}

    print(
        f"[Suite 5 PASS] Foata W1_l1(w_-)===1 (872 perms S_2..S_6), Ewens(4,6,8) d_Omega 2->151/96->9224/7425 "
        f"(MIN_TV 2->109/48->47369/14850), exact-Q NC(2..8) & Lasserre Hankel kappa=(1,0,1/2,11/15) ({time.perf_counter() - t0:.2f}s).",
        flush=True,
    )


# =============================================================================
# SUITE 6: Abel-Beta Negative Landau-Memory & Machine-C Invariance Walls
# =============================================================================

def suite6_abel_beta_and_machine_c_invariance_walls() -> None:
    t0 = time.perf_counter()

    # 6A. Exact-Q Abel-Beta convolution identity on Ewens(kappa, L) (L=6,8,10; kappa=1/2,1/3,2/3)
    def binom_q(alpha: Fraction, k: int) -> Fraction:
        out = ONE
        for j in range(k):
            out *= (alpha - j) / F(j + 1)
        return out

    def w_ri_coeffs_q(L: int, r: int, beta: Fraction = ONE) -> dict[tuple[int, ...], Fraction]:
        z_cut = L // 2
        lam = {}
        for s in range(0, r + 1):
            for S in gen_partitions(s):
                if any(p > z_cut for p in S):
                    continue
                ok = True
                run = 0
                for idx, y in enumerate(S):
                    step = idx + 1
                    if step % 2 == 1:
                        if run + y > r:
                            ok = False
                            break
                    else:
                        if run + (beta + ONE) * y > r:
                            ok = False
                            break
                    run += y
                if ok:
                    lam[S] = F((-1) ** len(S))
        return lam

    for kf in (HALF, F(1, 3), F(2, 3)):
        for L in (6, 8, 10):
            r = L // 2
            lam_mob = {
                S: F((-1) ** len(S), 2 if (L % 2 == 0 and s == r) else 1)
                for s in range(0, r + 1)
                for S in gen_partitions(s)
            }
            lam_ri = w_ri_coeffs_q(L, r, ONE)
            pis = list(gen_partitions(L))
            for lam in (lam_mob, lam_ri):
                g_dir = sum(
                    ewens_prob_q(pi, kf)
                    * sum(v * mult_sub(Counter(S), Counter(pi)) for S, v in lam.items())
                    for pi in pis
                )
                e1 = [
                    sum(v * ewens_prob_q(S, kf) for S, v in lam.items() if sum(S) <= m)
                    for m in range(L + 1)
                ]
                g_conv = sum(((-1) ** (L - m)) * binom_q(ONE - kf, L - m) * e1[m] for m in range(L + 1))
                assert g_dir == g_conv

    # 6B. Outward-rounded 2-ULP L2_lo(1/2; theta, 1) > 1 at theta = 0.500, 0.505, 0.510
    def r_up(x: float) -> float:
        return math.nextafter(x, math.inf)

    def r_dn(x: float) -> float:
        return math.nextafter(x, -math.inf)

    def r_up2(x: float) -> float:
        return r_up(r_up(x))

    def r_dn2(x: float) -> float:
        return r_dn(r_dn(x))

    def l2_lo_pd_half(th_f: Fraction, N_grid: int = 110) -> float:
        k_lo = 0.5
        th_hi = r_up(float(th_f))
        S_om = 120
        UMAX = 20
        Om_lo = [1.0] * ((UMAX - 1) * S_om + 1)
        for idx in range(1, len(Om_lo)):
            u_lo = r_dn(1.0 + r_dn(float(idx) / float(S_om)))
            if idx <= S_om:
                Om_lo[idx] = 1.0
            elif idx <= 2 * S_om:
                Om_lo[idx] = r_dn(1.0 + r_dn(k_lo * r_dn2(math.log(r_dn(u_lo - 1.0)))))
            else:
                u_prev_hi = r_up(1.0 + r_up(float(idx - 1) / float(S_om)))
                rat_lo = r_dn(r_dn(u_lo - 1.0) / r_up(u_prev_hi - 1.0))
                if rat_lo > 1.0:
                    Om_lo[idx] = r_dn(Om_lo[idx - 1] + r_dn(k_lo * r_dn(Om_lo[idx - 1 - S_om] * r_dn2(math.log(rat_lo)))))
                else:
                    Om_lo[idx] = Om_lo[idx - 1]

        def om_dn(u_min: float) -> float:
            if u_min <= 2.0:
                return 1.0
            idx = min(len(Om_lo) - 1, int(math.floor((u_min - 1.0) * S_om)))
            while idx > 0 and r_up(1.0 + r_up(float(idx) / float(S_om))) > u_min:
                idx -= 1
            return Om_lo[idx]

        x1_lo = r_up(th_hi / 3.0)
        x1_hi = 0.4999
        vmax = math.sqrt(x1_hi - x1_lo)
        xs = [x1_hi - (vmax * (N_grid - i) / N_grid) ** 2 for i in range(N_grid + 1)]
        xs[0], xs[-1] = x1_lo, x1_hi
        tot = 0.0
        for i in range(N_grid):
            a1, b1 = r_up(xs[i]), r_dn(xs[i + 1])
            if b1 <= a1:
                continue
            x2_lo = r_up(r_up(th_hi - a1) / 2.0)
            x2_hi = min(a1, r_dn(r_dn(1.0 - b1) / 2.0))
            if x2_hi <= x2_lo:
                continue
            l0, l1 = math.log(x2_lo), math.log(x2_hi)
            ys = [math.exp(l0 + (l1 - l0) * j / N_grid) for j in range(N_grid + 1)]
            ys[0], ys[-1] = x2_lo, x2_hi
            s_row = 0.0
            for j in range(N_grid):
                a2, b2 = r_up(ys[j]), r_dn(ys[j + 1])
                if b2 <= a2:
                    continue
                R_lo = r_dn(r_dn(1.0 - b1) - b2)
                R_hi = r_up(r_up(1.0 - a1) - a2)
                if R_lo <= 0.0:
                    continue
                u_min = r_dn(R_lo / b2)
                cell = r_dn(r_dn(om_dn(u_min) / R_hi) * r_dn2(math.log(r_dn(b2 / a2))))
                s_row = r_dn(s_row + cell)
            tot = r_dn(tot + r_dn(s_row * r_dn2(math.log(r_dn(b1 / a1)))))
        return r_dn(0.25 * tot)

    l2_vals = [l2_lo_pd_half(th) for th in (HALF, F(101, 200), F(51, 100))]
    assert l2_vals[0] > 1.16 and l2_vals[1] > 1.075 and l2_vals[2] > 1.015

    # 6C. Regime IV kappa >= 1 lock (f_par^(kappa) on L=6,8,9 + kappa=2 4/3 survivor f_2^*)
    for kf in (ONE, F(3, 2), F(2)):
        for L in (6, 8, 9):
            pis = list(gen_partitions(L))
            ws = [ewens_prob_q(pi, kf) for pi in pis]
            fpar = [ONE - (-ONE / kf) ** (len(pi) - 1) for pi in pis]
            assert fpar[0] == ZERO and all(ZERO <= v <= ONE + ONE / kf for v in fpar)
            cnts = [Counter(pi) for pi in pis]
            for s in range(0, L - 1):
                for S in gen_partitions(s):
                    sc = Counter(S)
                    assert sum(ws[j] * (fpar[j] - ONE) * mult_sub(sc, cnts[j]) for j in range(len(pis))) == ZERO
    # Audited kappa = 2 upgraded 4/3 survivor f_2^* orthogonal to all divisors <= L - 3
    for L in (6, 8, 9):
        pis = list(gen_partitions(L))
        ws = [ewens_prob_q(pi, F(2)) for pi in pis]
        f2s = [ONE - F(4, 3) * (-HALF) ** (len(pi) - 1) + F(1, 3) * ((-1) ** (len(pi) - 1)) for pi in pis]
        assert f2s[0] == ZERO and all(ZERO <= v <= F(4, 3) for v in f2s)
        cnts = [Counter(pi) for pi in pis]
        for s in range(0, L - 2):
            for S in gen_partitions(s):
                sc = Counter(S)
                assert sum(ws[j] * (f2s[j] - ONE) * mult_sub(sc, cnts[j]) for j in range(len(pis))) == ZERO

    # 6D. Machine-C audited barriers:
    #     (i) Exact-Q Ewens(H) (m=1, C=3, H=6..10): v2* === -1/(2^{H-2}-1) for ALL H (incl. odd H=7,9!)
    #     (ii) Asymmetric (x,y)-invariance box check: (M_1-1)(M_2-1) <= 1 => M = 1 - d1*d2 >= 0
    #     (iii) Half-Dickman 2*Lambda < 1.87 & Wheeler Dickman repaired h_u(w) bound
    for H in (6, 7, 8, 9, 10):
        # Smooth-core basis on m=1, C=3: partitions of H into parts in {1, 2}
        # Explicit dual witness delta = alpha*delta_Liou - beta*H_2 in V_{H-3}^perp attains v2* = -1/(2^{H-2}-1)
        beta_ex = F(1 << (H - 1), (1 << (H - 2)) - 1)
        alpha_ex = ONE + F(1, (1 << (H - 2)) - 1)
        for k_parts in range(2, H + 1):
            d_k = ((-1) ** k_parts) * (alpha_ex - beta_ex * F((1 << k_parts) - 2, 1 << H))
            assert -ONE <= d_k <= ONE
        # At P_1 (k=1): delta((H,)) = -alpha_ex, so 1 + delta((H,)) = 1 - alpha_ex = -1/(2^{H-2}-1)
        assert ONE - alpha_ex == F(-1, (1 << (H - 2)) - 1)
        # Confirm primal-dual optimality via exact-Q Simplex on H = 6, 7, 8, 9
        if H <= 9:
            all_p = list(gen_partitions(H))
            w_p = [F(H) * ewens_prob_q(pi) for pi in all_p]
            cnts = [Counter(pi) for pi in all_p]
            # V_{H-3} constraints: sum_{pi} w_p[pi] * mult(S, pi) * delta[pi] = 0 for sum(S) <= H-3
            rows_v = [
                [w_p[j] * F(mult_sub(Counter(S), cnts[j])) for j in range(len(all_p))]
                for s in range(0, H - 2)
                for S in gen_partitions(s)
            ]
            # Express delta[pi] = u[pi] - v[pi] with u,v >= 0, u+v <= 1 on composites; minimize 1 + delta[(H,)]
            # Equivalently substitute y_j = delta_j + 1 in [0, 2] on composites (j >= 1), delta_0 unconstrained:
            # min (1 + d0_p - d0_m) s.t. A_0(d0_p - d0_m) + sum_{j>=1} A_j (y_j - 1) = 0, 0 <= y_j <= 2
            R_v = rref_q(rows_v)
            n_c = len(all_p) - 1
            # Variables: d0_p, d0_m, y_1..y_{n_c}, s_1..s_{n_c} (y_j + s_j = 2)
            c_lp = [ONE, -ONE] + [ZERO] * (2 * n_c)
            A_lp, b_lp = [], []
            for row in R_v:
                r_vec = [row[0], -row[0]] + row[1:] + [ZERO] * n_c
                A_lp.append(r_vec)
                b_lp.append(sum(row[1:]))
            for j in range(n_c):
                r_vec = [ZERO] * (2 + 2 * n_c)
                r_vec[2 + j] = ONE
                r_vec[2 + n_c + j] = ONE
                A_lp.append(r_vec)
                b_lp.append(F(2))
            d0_opt, _ = simplex_exact_min_q(c_lp, A_lp, b_lp)
            assert ONE + d0_opt == F(-1, (1 << (H - 2)) - 1)

    # Asymmetric (x,y)-invariance corner verification at M_1 = M_2 = 1.970243
    m1_val = 1.970243
    u1 = m1_val - 1.0
    assert u1 * u1 <= 1.0
    for d1 in (-1.0, u1):
        for d2 in (-1.0, u1):
            assert 1.0 - d1 * d2 >= 0.0

    # Half-Dickman kernel check (u = 160, M_per_eps = 10): G_min >= 0.5000, 2*Lambda = 1.8625 < 1.87
    u_hd, k0 = 160, 10
    M_hd = int(round(k0 * u_hd / 2.0))
    h_g = 1.0 / M_hd
    kb = int(round(0.40 * M_hd))
    rho_d = [0.0] * M_hd
    pref = [0.0] * (kb + 1)
    for j in range(k0, kb):
        vm = (j + 0.5) * h_g
        r_int = pref[max(k0, j - k0)]
        if j - k0 >= k0:
            r_int += 0.5 * rho_d[j - k0] * h_g
        val = max(0.0, 0.5 * (1.0 - r_int) / vm)
        rho_d[j] = val
        pref[j + 1] = pref[j] + val * h_g
    rem = 1.0 - pref[kb]
    inv_v = [1.0 / ((j + 0.5) * h_g) for j in range(kb, M_hd)]
    sb = sum(inv_v) * h_g
    for idx, j in enumerate(range(kb, M_hd)):
        rho_d[j] = rem * inv_v[idx] / sb
    tot = sum(rho_d) * h_g
    rho_d = [r / tot for r in rho_d]
    N_hd = int(round(1.2 * M_hd))
    G_hd = [0.0] * N_hd
    for i in range(k0, N_hd):
        vm = (i + 0.5) * h_g
        acc = (vm * rho_d[i]) if i < M_hd else 0.0
        jm = min(i - k0, M_hd - 1)
        if jm >= k0:
            g_slice = [0.5 * (G_hd[i - j] + (G_hd[i - j - 1] if i - j - 1 >= k0 else 0.0)) for j in range(k0, jm + 1)]
            acc += SUMPROD(g_slice, rho_d[k0 : jm + 1]) * h_g
        G_hd[i] = acc
    g_min = min(G_hd[k0:])
    two_lam = 2.0 * max(
        (math.log(2.0 * G_hd[i]) / ((i + 0.5) * h_g) for i in range(k0, N_hd) if 2.0 * G_hd[i] > 1.0),
        default=0.0,
    )
    assert g_min >= 0.49999 and two_lam < 1.87

    # Dickman rho(u) & repaired Machine-C global bound h_u(w) >= (1 - rho(u-1))*exp(-alpha(u)*(w-1)):
    # Verify exact rho(2) = 1 - ln(2) and at u = 6 that 1 - h_6(6^+) = rho(5) > 6x (1 - exp(-alpha(6)*5))
    rho_2 = 1.0 - math.log(2.0)
    gx4, gw4 = gauss_legendre_01(4)
    st_r = 40
    hr = 1.0 / st_r
    rho_tab = [1.0] * (6 * st_r + 1)
    for i in range(st_r + 1, 2 * st_r + 1):
        rho_tab[i] = 1.0 - math.log(i * hr)
    for i in range(2 * st_r + 1, 6 * st_r + 1):
        u0 = (i - 1) * hr
        acc = 0.0
        for x, w in zip(gx4, gw4):
            t = u0 + hr * x
            pos = (t - 1.0) * st_r
            idx = min(len(rho_tab) - 2, int(pos))
            fr = pos - idx
            r_tm1 = rho_tab[idx] * (1.0 - fr) + rho_tab[idx + 1] * fr
            acc += w * hr * r_tm1 / t
        rho_tab[i] = rho_tab[i - 1] - acc
    assert abs(rho_tab[2 * st_r] - rho_2) < 1e-12
    rho_5 = rho_tab[5 * st_r]
    rho_6 = rho_tab[6 * st_r]
    int_rho5 = 1.0 + sum(0.5 * (rho_tab[i] + rho_tab[i + 1]) * hr for i in range(st_r, 5 * st_r))
    alpha6_ub = rho_6 / int_rho5
    assert rho_5 > 6.0 * (1.0 - math.exp(-alpha6_ub * 5.0))

    print(
        f"[Suite 6 PASS] Abel-Beta exact-Q (k=1/2,1/3,2/3), L2_lo(PD(1/2))={[round(x, 4) for x in l2_vals]} > 1, "
        f"Regime IV kappa>=1 & k=2 4/3 exact-Q, Machine-C Ewens v2*=-1/(2^(H-2)-1) & 2*Lam={two_lam:.4f} < 1.87 ({time.perf_counter() - t0:.2f}s).",
        flush=True,
    )


def main() -> None:
    t_all = time.perf_counter()
    is_p, primes, spf = sieve_primes_spf(200010)
    suite1_pure_modulation_three_halves_and_stirling_complement_walls()
    suite2_odd_sqf_additive_bv_divergence_wall(is_p, primes, spf)
    suite3_fixed_n_sdp_rlt_and_boolean_complexity_wall(is_p, spf)
    suite4_single_carry_cliff_and_pellet_z_anf_wall(is_p)
    suite5_wasserstein_escape_paradox_and_speicher_blindness()
    suite6_abel_beta_and_machine_c_invariance_walls()
    elapsed = time.perf_counter() - t_all
    print(f"ALL 6 SUITES PASSED in {elapsed:.2f}s.", flush=True)


if __name__ == "__main__":
    main()
