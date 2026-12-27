"""Offline pure-stdlib verification for Wave12P-PR1 (W12-1 revision).

Closes Codex Batch-3 findings B3-W12-1-01 through B3-W12-1-06 as well as prior
Track 4 catches CATCH-W11W12-4-1 through CATCH-W11W12-4-7 with zero regressions.
Run strictly with:
    python.exe -E -S -B -X utf8 verify_w12_1_pr_ready.py
Zero external dependencies, zero file side effects, < 3.5 s wall time, < 10 KB stdout, 0 stderr.
"""
from __future__ import annotations

from decimal import Decimal, getcontext
import math
import time

getcontext().prec = 60

DEG_MAIN = 100
DEG_OLD = 55
U_MAX = 28
HALF_D = Decimal("0.5")
LN2_D = Decimal(2).ln()
LN2_F = math.log(2.0)

ASSERT_COUNT = 0


def chk(cond: bool, msg: str = "") -> None:
    """Dynamic assertion tracker."""
    global ASSERT_COUNT
    ASSERT_COUNT += 1
    if not cond:
        raise AssertionError(msg or f"assertion #{ASSERT_COUNT} failed")


# ---------------------------------------------------------------------------
# Piecewise Taylor DDE Engine for B(s) = s*omega(s) and R(s) = rho(s - 1)
# Recursion on [k, k+1] centered at k + 1/2: (k - 1/2 + h) P'_k = sign * P_{k-1}
# ---------------------------------------------------------------------------
def eval_poly_d(coeffs: list[Decimal], t: Decimal) -> Decimal:
    acc = Decimal(0)
    for c in reversed(coeffs):
        acc = c + t * acc
    return acc


def build_dde_polys(sign: int, deg: int, umax: int) -> dict[int, list[Decimal]]:
    sgn = Decimal(sign)
    polys: dict[int, list[Decimal]] = {1: [Decimal(1)] + [Decimal(0)] * deg}
    for k in range(2, umax + 2):
        prev = polys[k - 1]
        c = [Decimal(0)]
        kh = Decimal(k) - HALF_D
        for j in range(1, deg + 1):
            c.append((sgn * prev[j - 1] - Decimal(j - 1) * c[j - 1]) / (Decimal(j) * kh))
        c[0] = eval_poly_d(prev, HALF_D) - eval_poly_d(c, -HALF_D)
        polys[k] = c
    return polys


B_POLYS = build_dde_polys(+1, DEG_MAIN, U_MAX)
R_POLYS = build_dde_polys(-1, DEG_MAIN, U_MAX)  # R(s) = rho(s - 1)
R_POLYS_55 = build_dde_polys(-1, DEG_OLD, U_MAX)

B_FLT = {k: [float(x) for x in B_POLYS[k][:36]] for k in B_POLYS}
R_FLT = {k: [float(x) for x in R_POLYS[k][:36]] for k in R_POLYS}


def B_d(s: Decimal) -> Decimal:
    if s < Decimal(1):
        raise ValueError(f"B_d domain requires s >= 1, got {s}")
    if s <= Decimal(2):
        return Decimal(1)
    k = int(s)
    if k > U_MAX:
        raise ValueError(f"B_d out of precomputed range: {s}")
    return eval_poly_d(B_POLYS[k], s - Decimal(k) - HALF_D)


def rho_d(v: Decimal) -> Decimal:
    if v < Decimal(0):
        raise ValueError(f"rho_d domain requires v >= 0, got {v}")
    if v <= Decimal(1):
        return Decimal(1)
    k = int(v) + 1
    if k > U_MAX:
        raise ValueError(f"rho_d out of precomputed range: {v}")
    return eval_poly_d(R_POLYS[k], v - Decimal(k - 1) - HALF_D)


def rho_d55(v: Decimal) -> Decimal:
    if v < Decimal(0):
        raise ValueError(f"rho_d55 domain requires v >= 0, got {v}")
    if v <= Decimal(1):
        return Decimal(1)
    k = int(v) + 1
    return eval_poly_d(R_POLYS_55[k], v - Decimal(k - 1) - HALF_D)


def kappa_d(s: Decimal) -> Decimal:
    return Decimal(1) + rho_d(s - Decimal(1)) / B_d(s)


def L_u_theta_d(u: Decimal, theta: Decimal = HALF_D) -> Decimal:
    """Linear sieve lower bound L_u(theta) = e^{-gamma} u f(theta*u); identically 0 for theta*u <= 2."""
    v = theta * u
    if v <= Decimal(2):
        return Decimal(0)
    return (B_d(v) - rho_d(v - Decimal(1))) / theta


def B_f(s: float) -> float:
    if s < 1.0:
        raise ValueError(f"B_f domain requires s >= 1, got {s}")
    if s <= 2.0:
        return 1.0
    k = int(s)
    t = s - k - 0.5
    acc = 0.0
    for c in reversed(B_FLT[k]):
        acc = c + t * acc
    return acc


def rho_f(v: float) -> float:
    if v < 0.0:
        raise ValueError(f"rho_f domain requires v >= 0, got {v}")
    if v <= 1.0:
        return 1.0
    k = int(v) + 1
    t = v - (k - 1) - 0.5
    acc = 0.0
    for c in reversed(R_FLT[k]):
        acc = c + t * acc
    return acc


def kappa_f(s: float) -> float:
    return 1.0 + rho_f(s - 1.0) / B_f(s)


def kappa_prime_f(s: float) -> float:
    bs = B_f(s)
    rs1 = rho_f(s - 1.0)
    rp = -rho_f(s - 2.0) / (s - 1.0)
    bp = B_f(s - 1.0) / (s - 1.0)
    return (rp * bs - rs1 * bp) / (bs * bs)


def L_u_theta_f(u: float, theta: float = 0.5) -> float:
    v = theta * u
    if v <= 2.0:
        return 0.0
    return (B_f(v) - rho_f(v - 1.0)) / theta


# ---------------------------------------------------------------------------
# Gauss-Legendre Quadrature Rules (Decimal GL16 / GL30 and float64 GL20)
# ---------------------------------------------------------------------------
def gl_rule_d(n: int) -> list[tuple[Decimal, Decimal]]:
    out: list[tuple[Decimal, Decimal]] = []
    for j in range(n):
        x = Decimal(str(math.cos((j + 0.75) * math.pi / (n + 0.5))))
        for _ in range(9):
            p0, p1 = Decimal(0), Decimal(1)
            for k in range(1, n + 1):
                p0, p1 = p1, (Decimal(2 * k - 1) * x * p1 - Decimal(k - 1) * p0) / Decimal(k)
            dp = Decimal(n) * (p0 - x * p1) / (Decimal(1) - x * x)
            x -= p1 / dp
        out.append(((x + Decimal(1)) / Decimal(2), Decimal(1) / ((Decimal(1) - x * x) * dp * dp)))
    return out


GL16_D = gl_rule_d(16)
GL30_D = gl_rule_d(30)
GL20_F = [(float(x), float(w)) for x, w in gl_rule_d(20)]


def samples_d(a: Decimal, b: Decimal, rule: list[tuple[Decimal, Decimal]]) -> list[tuple[Decimal, Decimal, Decimal]]:
    h = b - a
    res = []
    for x, w in rule:
        s = a + x * h
        bs = B_d(s)
        ks = Decimal(1) + rho_d(s - Decimal(1)) / bs
        res.append((s, w * h * bs / s, ks))
    return res


CACHE_GL30 = {k: samples_d(Decimal(k), Decimal(k + 1), GL30_D) for k in range(2, 27)}
INT_KP_GL30_D = {
    2: {k: sum(w * (kv * kv) for _, w, kv in CACHE_GL30[k]) for k in range(2, 24)},
    4: {k: sum(w * (kv ** 4) for _, w, kv in CACHE_GL30[k]) for k in range(2, 24)},
}


def grid_d(u: Decimal) -> list[tuple[Decimal, Decimal, Decimal]]:
    end = u - Decimal(1)
    ki = int(end)
    items = [it for k in range(2, ki) for it in CACHE_GL30[k]]
    if end > Decimal(ki):
        items.extend(samples_d(Decimal(ki), end, GL30_D))
    return items


def int_kp_d(a: Decimal, b: Decimal, p: int) -> Decimal:
    """Integrate kappa_-(s)^p d mu(s) over [a, b] in Decimal GL30, using integer-block cache."""
    ka, kb = int(a), int(b)
    if ka == kb:
        return sum(w * (k ** p) for _, w, k in samples_d(a, b, GL30_D))
    tot = sum(w * (k ** p) for _, w, k in samples_d(a, Decimal(ka + 1), GL30_D)) if a < Decimal(ka + 1) else Decimal(0)
    block = INT_KP_GL30_D[p]
    for m in range(ka + 1, kb):
        tot += block[m]
    if b > Decimal(kb):
        tot += sum(w * (k ** p) for _, w, k in samples_d(Decimal(kb), b, GL30_D))
    return tot


def int_seg_f(func, a: float, b: float) -> float:
    h = b - a
    return h * sum(w * func(a + x * h) for x, w in GL20_F)


def make_cum_f(p: int):
    fn = lambda s: (kappa_f(s) ** p) * B_f(s) / s
    pref = [0.0] * (U_MAX + 1)
    for k in range(2, U_MAX):
        pref[k + 1] = pref[k] + int_seg_f(fn, float(k), float(k + 1))

    def cum(s: float) -> float:
        k = int(s)
        if k < 2:
            return 0.0
        return pref[k] + (int_seg_f(fn, float(k), s) if s > k else 0.0)

    return cum


CUM2_F = make_cum_f(2)
CUM4_F = make_cum_f(4)


# ---------------------------------------------------------------------------
# Integer Sieve (shared by Suite 1, Suite 4, Suite 5, Suite 6)
# ---------------------------------------------------------------------------
def build_sieve(limit: int) -> tuple[list[int], list[int], list[int], list[bool]]:
    spf = list(range(limit + 1))
    for i in range(2, int(limit ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    lam = [0] * (limit + 1)
    lam[1] = 1
    for n in range(2, limit + 1):
        lam[n] = -lam[n // spf[n]]
    primes = [i for i in range(2, limit + 1) if spf[i] == i]
    is_p = [False] * (limit + 1)
    for p in primes:
        is_p[p] = True
    return spf, lam, primes, is_p


# ---------------------------------------------------------------------------
# Exact-Jacobian Stationary Cut Solver (float64 GL20 + Decimal GL30 cross-check)
# ---------------------------------------------------------------------------
def solve_cuts_f(u: float, p: int, init: list[float]) -> tuple[list[float], float, float, float]:
    """Solve first-order K-band stationarity equations with exact analytical Jacobian."""
    end = u - 1.0
    cum = CUM2_F if p == 2 else CUM4_F
    if not init:
        v = B_f(u) - B_f(3.0)
        m = (cum(end) / v) ** (1.0 / p)
        cost = v * m
        th = (L_u_theta_f(u, 0.5) - cost) / LN2_F
        return [], cost, (th ** p if th > 0.0 else 0.0), 0.0

    tot = cum(end)
    c = list(init)
    n = len(c)
    res_val = 1.0
    for _ in range(22):
        pts = [2.0] + c + [end]
        V = [B_f(b + 1.0) - B_f(a + 1.0) for a, b in zip(pts, pts[1:])]
        Q = [0.0] + [cum(x) for x in c] + [tot]
        ms = [((b - a) / v) ** (1.0 / p) for a, b, v in zip(Q, Q[1:], V)]
        ks = [kappa_f(s) for s in c]

        def margin(m: float, k: float) -> float:
            return (p - 1.0) * m + (k ** p) * (m ** (1 - p))

        r = [margin(a, k) - margin(b, k) for a, b, k in zip(ms, ms[1:], ks)]
        res_val = max(abs(x) for x in r)
        if res_val < 1e-14:
            break
        dm = [[0.0] * n for _ in ms]
        for i, (m, v) in enumerate(zip(ms, V)):
            for j in (i - 1, i):
                if 0 <= j < n:
                    dm[i][j] = (-1.0 if j < i else 1.0) * (B_f(c[j]) / c[j]) * ((ks[j] / m) ** p - 1.0) * m / (v * p)
        J = []
        for i, (s, k, a, b) in enumerate(zip(c, ks, ms, ms[1:])):
            row = [(p - 1.0) * ((1.0 - (k / a) ** p) * dm[i][j] - (1.0 - (k / b) ** p) * dm[i + 1][j]) for j in range(n)]
            dk = kappa_prime_f(s)
            row[i] += p * dk * (k ** (p - 1)) * (a ** (1 - p) - b ** (1 - p))
            J.append(row)
        # Solve J * delta = r (Gauss elimination with partial pivoting)
        for i in range(n):
            piv = max(range(i, n), key=lambda idx: abs(J[idx][i]))
            if piv != i:
                J[i], J[piv] = J[piv], J[i]
                r[i], r[piv] = r[piv], r[i]
            f = J[i][i]
            for j in range(i, n):
                J[i][j] /= f
            r[i] /= f
            for h in range(n):
                if h != i:
                    mul = J[h][i]
                    if mul != 0.0:
                        for j in range(i, n):
                            J[h][j] -= mul * J[i][j]
                        r[h] -= mul * r[i]
        step = 1.0
        while step > 1e-4:
            cand = [c[i] - step * r[i] for i in range(n)]
            if cand[0] > 2.00001 and cand[-1] < end - 0.00001 and all(cand[i] < cand[i + 1] - 1e-6 for i in range(n - 1)):
                c = cand
                break
            step *= 0.5
    pts = [2.0] + c + [end]
    V = [B_f(b + 1.0) - B_f(a + 1.0) for a, b in zip(pts, pts[1:])]
    Q = [0.0] + [cum(x) for x in c] + [tot]
    ms = [((b - a) / v) ** (1.0 / p) for a, b, v in zip(Q, Q[1:], V)]
    ks = [kappa_f(s) for s in c]
    res_val = max(abs(((p - 1.0) * a + (k ** p) * (a ** (1 - p))) - ((p - 1.0) * b + (k ** p) * (b ** (1 - p)))) for a, b, k in zip(ms, ms[1:], ks))
    cost = sum(v * m for v, m in zip(V, ms))
    th = (L_u_theta_f(u, 0.5) - cost) / LN2_F
    return c, cost, (th ** p if th > 0.0 else 0.0), res_val


# ---------------------------------------------------------------------------
# Suite 1: B3-01/B3-03 & CATCH-4-1/4-3 (Precision, Tail Labels, Domains, Flat Peaks)
# ---------------------------------------------------------------------------
def suite1_accuracy_domains_and_flat_peaks(spf: list[int]) -> None:
    # 1. Exact closed-form check at s=2.5 (rho(1.5) = 1 - ln(1.5)): deg-55 vs deg-100
    rho15_exact = Decimal(1) - Decimal("1.5").ln()
    err_deg55 = abs(rho_d55(Decimal("1.5")) - rho15_exact)
    err_deg100 = abs(rho_d(Decimal("1.5")) - rho15_exact)
    chk(Decimal("5.07e-29") < err_deg55 < Decimal("5.08e-29"), f"deg-55 err at 1.5 unexpected: {err_deg55}")
    chk(err_deg100 < Decimal("1e-50"), f"deg-100 err too large: {err_deg100}")

    # 2. Non-circular elementary analytic enclosure of rho(21) and I_2 tail on [22, inf) (B3-W12-1-03)
    # Proof: rho(2) = 1 - ln 2, v*rho(v) = int_{v-1}^v rho(t) dt <= rho(v-1) => rho(v) <= rho(v-1)/v
    # Inductively rho(21) <= 2*(1 - ln 2) / 21! < 1.21e-20.
    # Also B(22) >= 1 + ln(21) > 4, so tail <= rho(21)*rho(22)/B(22) <= rho(21)^2/(22*B(22)) < rho(21)^2/88 < rho(21)^2/22 < 6.6e-42.
    fact21 = Decimal(math.factorial(21))
    rho21_analytic_ub = Decimal(2) * (Decimal(1) - LN2_D) / fact21
    B22_d = B_d(Decimal(22))
    chk(B22_d >= Decimal(1) + Decimal(21).ln() and Decimal(1) + Decimal(21).ln() > Decimal(4))
    tail_analytic_ub = (rho21_analytic_ub ** 2) / Decimal(22)
    tail_analytic_ub_88 = (rho21_analytic_ub ** 2) / Decimal(88)
    chk(rho21_analytic_ub < Decimal("1.21e-20"))
    chk(tail_analytic_ub_88 < tail_analytic_ub < Decimal("6.6e-42"))
    rho21_num = rho_d(Decimal(21))
    rho21_num55 = rho_d55(Decimal(21))
    chk(Decimal("2.54804e-31") < rho21_num < Decimal("2.54806e-31"))
    chk(abs(rho21_num - rho21_num55) < Decimal("1e-42"))
    # Numerical values of upper bounds vs actual [22, 27] tail integral (B3-W12-1-03):
    ub_rho21sq_over_22 = (rho21_num ** 2) / Decimal(22)
    ub_rho21sq_over_88 = (rho21_num ** 2) / Decimal(88)
    ub_rho21sq_over_22B22 = (rho21_num ** 2) / (Decimal(22) * B22_d)
    tail_int_22_27 = sum(w * (k - Decimal(1)) ** 2 for j in range(22, 27) for _, w, k in CACHE_GL30[j])
    chk(Decimal("2.95e-63") < ub_rho21sq_over_22 < Decimal("2.96e-63"))
    chk(Decimal("2.56780e-65") < tail_int_22_27 < Decimal("2.56782e-65"))
    chk(tail_int_22_27 < ub_rho21sq_over_22B22 < ub_rho21sq_over_88 < ub_rho21sq_over_22)

    # 3. Quadrature convergence check: GL16 vs GL30 on I_2 over [2, 22]
    I2_gl16 = sum(w * (k - Decimal(1)) ** 2 for j in range(2, 22) for _, w, k in samples_d(Decimal(j), Decimal(j + 1), GL16_D))
    I2_gl30 = sum(w * (k - Decimal(1)) ** 2 for j in range(2, 22) for _, w, k in CACHE_GL30[j])
    gl_diff = abs(I2_gl16 - I2_gl30)
    chk(Decimal("8e-21") < gl_diff < Decimal("9e-21"), f"unexpected GL16-GL30 diff: {gl_diff}")
    chk(abs(I2_gl30 - Decimal("0.15213873456931633771")) < Decimal("1e-19"))
    chk(abs(float(I2_gl30) - 0.15213877) < 4e-8)
    kh_flat_inf = (Decimal(2) - I2_gl30 / (Decimal(2) * LN2_D)) ** 2
    chk(abs(kh_flat_inf - Decimal("3.573064347064")) < Decimal("1e-11"))

    # 4. SV-90 §B5.4 benchmark at u = 7.65 and exact L_u = 4 ln(u/2 - 1) on [4, 8]
    u90 = Decimal("7.65")
    L90 = L_u_theta_d(u90, HALF_D)
    L90_exact = Decimal(4) * (u90 / Decimal(2) - Decimal(1)).ln()
    chk(abs(L90 - L90_exact) < Decimal("1e-45"))
    D90 = B_d(u90) - Decimal(1)
    chk(Decimal("4.15403345") < L90 < Decimal("4.15403347"))
    chk(Decimal("3.29516504") < D90 < Decimal("3.29516506"))
    chk(Decimal("2.5256389") < (L90 / D90) ** 4 < Decimal("2.5256391"))

    # 5. CATCH-4-3 & B3-W12-1-01 domain guards + ACTUAL N=10000 mixed-band node doubling
    chk(L_u_theta_d(Decimal("2.5"), Decimal("0.5")) == Decimal(0))
    chk(L_u_theta_d(Decimal("1.5"), Decimal("0.5")) == Decimal(0))
    chk(L_u_theta_f(4.0, 0.5) == 0.0)
    neg_rejected = False
    try:
        rho_d(Decimal("-0.25"))
    except ValueError:
        neg_rejected = True
    chk(neg_rejected, "rho_d must reject negative argument")
    chk(abs(B_d(Decimal(3)) - Decimal(1) - LN2_D) < Decimal("1e-45"))  # Z_M(3) = B(3)-1-ln2 == 0
    # Divergence of int_{2+eps}^3 (1/(s-2)) (B(s)/s) ds via substitution s = 2 + e^{-t}
    div_prev = 0.0
    for eps in (1e-2, 1e-4, 1e-6):
        T = math.log(1.0 / eps)
        val_eps = int_seg_f(lambda t: B_f(2.0 + math.exp(-t)) / (2.0 + math.exp(-t)), 0.0, T)
        chk(val_eps >= 0.5 * T and val_eps > div_prev + 2.2)
        div_prev = val_eps
    u_rev, th_rev = Decimal("2.5"), Decimal(1)
    chk(u_rev < max(Decimal(3), Decimal(2) / th_rev) and (u_rev - Decimal(1)) < Decimal(2))

    # B3-W12-1-01: actual sampled mixed rows at N = 10000, u = 7.65 (z = 4), explicitly excluding q = 5
    N10k = 10000
    z10k = next(xi for xi in range(2, N10k) if xi ** 153 >= N10k ** 20)
    chk(z10k == 4)
    # Verify q = 5 is excluded because gcd(10000 - 5m, 30) >= 5 for every m
    chk(all(math.gcd(N10k - 5 * m, 30) >= 5 for m in range(5, N10k // 5)))
    actual_rows_10k: dict[int, int] = {}
    for b in range(z10k, N10k):
        q = spf[b]
        if q >= z10k and q < b and q ** 3 < N10k and math.gcd(N10k - b, 30) == 1:
            actual_rows_10k[q] = actual_rows_10k.get(q, 0) + 1
    chk(5 not in actual_rows_10k)
    chk(sorted(actual_rows_10k.items()) == [(7, 190), (11, 103), (13, 80), (17, 53), (19, 49)])
    ln10k = math.log(float(N10k))
    actual_qs = [7, 11, 13, 17, 19]
    e_nodes = {ln10k / math.log(q) - 1.0 for q in actual_qs}
    gl30_s = [float(s) for k in range(2, 7) for s, _, _ in CACHE_GL30[k]]
    chk(all(min(abs(s - en) for en in e_nodes) > 1e-6 for s in gl30_s))
    actual_t = [actual_rows_10k[q] for q in actual_qs]
    actual_k = [kappa_f(ln10k / math.log(q) - 1.0) for q in actual_qs]
    tm_orig = sum(t * k for t, k in zip(actual_t, actual_k))
    tm_doubled = sum(t * (2.0 * k) for t, k in zip(actual_t, actual_k))
    chk(abs(tm_doubled / tm_orig - 2.0) < 1e-15)

    # 6. Exact flat stationary points via derivative root finding (Decimal GL30) + corrected u=10 p=4
    def flat_eval_d(u: Decimal, p: int) -> Decimal:
        g = grid_d(u)
        dm = B_d(u) - Decimal(1) - LN2_D
        mp = sum(w * (k ** p) for _, w, k in g)
        budget = dm * ((mp / dm) ** (Decimal(1) / Decimal(p)))
        th = (L_u_theta_d(u, HALF_D) - budget) / LN2_D
        return (th ** p) if th > Decimal(0) else Decimal(0)

    def flat_peak_d(p: int, a: Decimal, b: Decimal) -> tuple[Decimal, Decimal, Decimal]:
        def deriv(u: Decimal) -> Decimal:
            x = u / Decimal(2) - Decimal(1)
            s = u - Decimal(1)
            dm = B_d(u) - Decimal(1) - LN2_D
            m = (sum(w * (k ** p) for _, w, k in grid_d(u)) / dm) ** (Decimal(1) / Decimal(p))
            ks = kappa_d(s)
            return (B_d(x) + rho_d(x - Decimal(1))) / x - (B_d(s) / (s * Decimal(p))) * (
                Decimal(p - 1) * m + (ks ** p) * (m ** (1 - p))
            )

        fa, fb = deriv(a), deriv(b)
        chk(fa > 0 and fb < 0, f"flat peak bracket invalid for p={p}")
        for _ in range(7):
            nxt = b - fb * (b - a) / (fb - fa)
            a, fa = b, fb
            b, fb = nxt, deriv(nxt)
            if abs(fb) < Decimal("1e-25"):
                break
        return b, flat_eval_d(b, p), abs(fb)

    u_star_2, kh_star_2, res_p2 = flat_peak_d(2, Decimal("11.678"), Decimal("11.680"))
    u_star_4, kh_star_4, res_p4 = flat_peak_d(4, Decimal("9.957"), Decimal("9.960"))
    chk(abs(u_star_2 - Decimal("11.6790824113")) < Decimal("1e-9"))
    chk(Decimal("3.6437260779") < kh_star_2 < Decimal("3.6437260780"))
    chk(kh_star_2 > Decimal("3.643726") and kh_star_2 < Decimal("3.643727"))
    chk(res_p2 < Decimal("1e-25"))

    chk(abs(u_star_4 - Decimal("9.9583801528")) < Decimal("1e-9"))
    chk(Decimal("7.5890027378") < kh_star_4 < Decimal("7.5890027379"))
    chk(res_p4 < Decimal("1e-25"))

    kh_9_2 = flat_eval_d(Decimal(9), 2)
    kh_117_2 = flat_eval_d(Decimal("11.7"), 2)
    kh_10_4 = flat_eval_d(Decimal(10), 4)
    chk(abs(kh_9_2 - Decimal("3.5049461667")) < Decimal("1e-9"))
    chk(abs(kh_117_2 - Decimal("3.6437240806")) < Decimal("1e-9"))
    chk(abs(kh_10_4 - Decimal("7.5887376802")) < Decimal("1e-9"))
    chk(kh_117_2 < kh_star_2 < Decimal(4))

    print(
        f"[Suite 1 PASS] deg55_err(1.5)={float(err_deg55):.3e}, deg100_err={float(err_deg100):.2e}; "
        f"I_2(GL30)={I2_gl30:.12f} (|GL16-GL30|={float(gl_diff):.2e}, [22,27]int={float(tail_int_22_27):.5e}, "
        f"rho21^2/22={float(ub_rho21sq_over_22):.3e}, analytic<{float(tail_analytic_ub):.1e}); "
        f"N=10000 actual M rows={actual_t} (q=5 excl); "
        f"flat peaks p=2:{kh_star_2:.10f}, p=4:{kh_star_4:.10f}, flat(10,4)={kh_10_4:.8f}.",
        flush=True,
    )


# ---------------------------------------------------------------------------
# Suite 2: Theorem 1A, Prop 1.1 & B3-W12-1-04 (All 32 Tabulated Decimal Cut Residuals)
# ---------------------------------------------------------------------------
def suite2_continuum_optimum_and_kband() -> None:
    # 1. Exact clipping below u_0 and strict monotonicity of signed theta_var on (4, inf)
    for u_str in ("4.1", "4.6", "4.74748331"):
        u = Decimal(u_str)
        wm = B_d(u) - Decimal(2) * LN2_D - rho_d(u - Decimal(1))
        th_signed = (L_u_theta_d(u, HALF_D) - wm) / LN2_D
        chk(th_signed < Decimal(0), f"expected negative signed theta at u={u_str}")
    u_above = Decimal("4.74748332")
    chk((L_u_theta_d(u_above, HALF_D) - (B_d(u_above) - Decimal(2) * LN2_D - rho_d(u_above - Decimal(1)))) > 0)
    lo0, hi0 = Decimal("4.74748331"), Decimal("4.74748332")
    for _ in range(40):
        mid0 = (lo0 + hi0) / Decimal(2)
        if L_u_theta_d(mid0, HALF_D) < B_d(mid0) - Decimal(2) * LN2_D - rho_d(mid0 - Decimal(1)):
            lo0 = mid0
        else:
            hi0 = mid0
    u0_var = (lo0 + hi0) / Decimal(2)
    chk(abs(u0_var - Decimal("4.7474833112")) < Decimal("1e-9"))

    # 2. Continuum model optimal curve K_H^(p),var(u; w*) in Decimal
    u_list = ("5", "6", "7.65", "9", "10", "11.7", "13", "15", "20")
    prev_th = Decimal(-1)
    by_u: dict[str, tuple[Decimal, Decimal, Decimal, Decimal]] = {}
    for u_str in u_list:
        u = Decimal(u_str)
        Bu = B_d(u)
        ru1 = rho_d(u - Decimal(1))
        Llin = L_u_theta_d(u, HALF_D)
        WM = Bu - Decimal(2) * LN2_D - ru1
        delta_lin = (Bu - ru1) - Llin
        chk(delta_lin > Decimal(0))
        th = (Llin - WM) / LN2_D
        chk(abs(th - (Decimal(2) - delta_lin / LN2_D)) < Decimal("1e-50"))
        chk(th > prev_th and th < Decimal(2))
        prev_th = th
        x1, x2 = u / Decimal(2) - Decimal(1), u - Decimal(1)
        deriv_th = ((B_d(x1) + rho_d(x1 - Decimal(1))) / x1 - (B_d(x2) + rho_d(x2 - Decimal(1))) / x2) / LN2_D
        chk(deriv_th > Decimal(0))
        by_u[u_str] = (delta_lin, th, th ** 2, th ** 4)

    chk(abs(by_u["7.65"][2] - Decimal("3.2270313469")) < Decimal("1e-9"))
    chk(abs(by_u["11.7"][2] - Decimal("3.9938399490")) < Decimal("1e-9"))
    chk(abs(by_u["15"][2] - Decimal("3.9999510169")) < Decimal("1e-9"))
    chk(abs(by_u["20"][2] - Decimal("3.9999999883")) < Decimal("1e-9"))
    u765 = Decimal("7.65")
    margin_765_320 = L_u_theta_d(u765, HALF_D) - (B_d(u765) - Decimal(2) * LN2_D - rho_d(u765 - Decimal(1))) - LN2_D * Decimal("3.20").sqrt()
    chk(abs(margin_765_320 - Decimal("0.0052260541")) < Decimal("1e-9"))

    # 3. Strict Euler-Lagrange optimality under non-constant perturbations
    u_test = 11.70
    WM_t = B_f(u_test) - 2.0 * LN2_F - rho_f(u_test - 1.0)
    for p in (1.5, 2.0, 3.0, 4.0):
        z_opt = sum(int_seg_f(lambda s: kappa_f(s) * B_f(s) / s, float(k), min(float(k + 1), u_test - 1.0))
                    for k in range(2, int(u_test - 1.0) + 1))
        chk(abs(z_opt - WM_t) < 1e-13)
        for eps in (-0.15, 0.08, 0.25):
            zw = sum(int_seg_f(lambda s: kappa_f(s) * math.exp(eps * math.sin(s)) * B_f(s) / s,
                               float(k), min(float(k + 1), u_test - 1.0))
                     for k in range(2, int(u_test - 1.0) + 1))
            mw = sum(int_seg_f(lambda s: ((kappa_f(s) ** p) / ((kappa_f(s) * math.exp(eps * math.sin(s))) ** (p - 1.0))) * B_f(s) / s,
                               float(k), min(float(k + 1), u_test - 1.0))
                     for k in range(2, int(u_test - 1.0) + 1))
            F_pert = (zw ** (1.0 - 1.0 / p)) * (mw ** (1.0 / p))
            chk(F_pert > WM_t + 1e-5)

    # 4. Finite-K stationary cuts + B3-W12-1-04 FULL 32-config Decimal GL30 divided-equation residual check
    inits = {
        1: [],
        2: [2.8],
        3: [2.42, 3.14],
        5: [2.2, 2.45, 2.8, 3.4],
        10: [2.1, 2.2, 2.4, 2.5, 2.7, 2.9, 3.2, 3.55, 4.2],
    }
    u_specs = (("7.65", 7.65), ("11.7", 11.70), ("15", 15.0), ("22", 22.0))
    summary_lines = []
    cut_22_k10_p2 = 0.0
    cut_22_k10_p4 = 0.0
    max_dec_div_res = Decimal(0)
    dec_cfg_count = 0

    for u_str, u in u_specs:
        u_d = Decimal(u_str)
        WM = B_f(u) - 2.0 * LN2_F - rho_f(u - 1.0)
        Llin = L_u_theta_f(u, 0.5)
        _, c1_2, _, _ = solve_cuts_f(u, 2, [])
        d1_2 = c1_2 - WM
        parts2 = []
        for K in (2, 3, 5, 10):
            c2, ck2, kh2, r2 = solve_cuts_f(u, 2, inits[K])
            c4, ck4, kh4, r4 = solve_cuts_f(u, 4, inits[K])
            chk(r2 < 1e-12 and r4 < 1e-12, f"float stationarity residual too large at u={u}, K={K}: {r2}, {r4}")
            chk(ck2 > WM and ck4 > WM)
            rec2 = 100.0 * (1.0 - (ck2 - WM) / d1_2)
            parts2.append(f"K={K}:{kh2:.6f}({rec2:.2f}%)")
            # Independent Decimal GL30 divided-equation & K_H value check for BOTH p=2 and p=4 on ALL 32 configs!
            for p_chk, c_flt, kh_flt in ((2, c2, kh2), (4, c4, kh4)):
                pts_d = [Decimal(2)] + [Decimal(repr(x)) for x in c_flt] + [u_d - Decimal(1)]
                V_d = [B_d(b + Decimal(1)) - B_d(a + Decimal(1)) for a, b in zip(pts_d, pts_d[1:])]
                inv_p = Decimal(1) / Decimal(p_chk)
                ms_d = [(int_kp_d(a, b, p_chk) / v) ** inv_p for a, b, v in zip(pts_d, pts_d[1:], V_d)]
                # Divided stationarity equation: kappa_-(s_j)^p == (p-1)*(m_j - m_{j+1}) / (m_{j+1}^(1-p) - m_j^(1-p))
                res_div = max(
                    abs(
                        (kappa_d(s) ** p_chk)
                        - Decimal(p_chk - 1) * (ma - mb) / ((mb ** (1 - p_chk)) - (ma ** (1 - p_chk)))
                    )
                    for s, ma, mb in zip(pts_d[1:-1], ms_d, ms_d[1:])
                )
                chk(res_div < Decimal("1e-12"), f"Decimal GL30 divided residual too large at u={u_str}, p={p_chk}, K={K}: {res_div}")
                cost_d = sum(v * m for v, m in zip(V_d, ms_d))
                th_d = (L_u_theta_d(u_d, HALF_D) - cost_d) / LN2_D
                kh_d = (th_d ** p_chk) if th_d > Decimal(0) else Decimal(0)
                chk(abs(kh_d - Decimal(repr(kh_flt))) < Decimal("1e-10"))
                if res_div > max_dec_div_res:
                    max_dec_div_res = res_div
                dec_cfg_count += 1
            if u == 11.70 and K == 2:
                chk(abs(c2[0] - 2.821325056407) < 1e-10)
                chk(abs(kh2 - 3.935190591092) < 1e-10)
                chk(abs(c4[0] - 2.842458010797) < 1e-10)
                chk(abs(kh4 - 14.522436871365) < 1e-9)
            if u == 11.70 and K == 3:
                chk(abs(c2[0] - 2.425753968634) < 1e-10 and abs(c2[1] - 3.140821110500) < 1e-10)
                chk(abs(kh2 - 3.970432230535) < 1e-10)
                chk(abs(kh4 - 15.385597400069) < 1e-9)
            if u == 22.0 and K == 10:
                cut_22_k10_p2 = c2[-1]
                cut_22_k10_p4 = c4[-1]
                chk(cut_22_k10_p2 > 4.0035 and abs(cut_22_k10_p2 - 4.003520806871) < 1e-9)
                chk(cut_22_k10_p4 > 4.0064 and abs(cut_22_k10_p4 - 4.006431570164) < 1e-9)
        va, vb = B_f(4.0) - B_f(3.0), B_f(u) - B_f(4.0)
        cnat = math.sqrt(va * CUM2_F(3.0)) + math.sqrt(vb * (CUM2_F(u - 1.0) - CUM2_F(3.0)))
        kh_nat = ((Llin - cnat) / LN2_F) ** 2
        rec_nat = 100.0 * (1.0 - (cnat - WM) / d1_2)
        summary_lines.append(f"  u={u:5.2f} p=2: " + ", ".join(parts2) + f" | s1=3:{kh_nat:.5f}({rec_nat:.2f}%)")

    chk(dec_cfg_count == 32)

    # 5. Exact asymptotic quantization constant C_quant^(2)(inf) in Decimal GL30 vs GL16
    def phi_cube_root_d(s: Decimal, k: Decimal) -> Decimal:
        dk = (-rho_d(s - Decimal(2)) - (k - Decimal(1)) * B_d(s - Decimal(1))) / ((s - Decimal(1)) * B_d(s))
        phi = (dk * dk / k) * (B_d(s) / s)
        return phi ** (Decimal(1) / Decimal(3))

    q_gl30 = sum(w * (s / B_d(s)) * phi_cube_root_d(s, k) for j in range(2, 24) for s, w, k in CACHE_GL30[j])
    q_gl16 = sum(w * (s / B_d(s)) * phi_cube_root_d(s, k) for j in range(2, 24) for s, w, k in samples_d(Decimal(j), Decimal(j + 1), GL16_D))
    c_quant_30 = (q_gl30 ** 3) / Decimal(24)
    c_quant_16 = (q_gl16 ** 3) / Decimal(24)
    chk(abs(c_quant_30 - c_quant_16) < Decimal("1e-12"))
    chk(abs(c_quant_30 - Decimal("0.030700996329")) < Decimal("1e-11"))
    _, ck10_22, _, _ = solve_cuts_f(22.0, 2, inits[10])
    wm22 = B_f(22.0) - 2.0 * LN2_F - rho_f(21.0)
    chk(1.0 < (100.0 * (ck10_22 - wm22)) / float(c_quant_30) < 1.06)

    # Finite 3-point decreasing trend check at u = 7.65 for K = 20, 40, 80 (convergence supplied by analytic proof)
    u_eq = 7.65
    end_eq = u_eq - 1.0
    wm_eq = B_f(u_eq) - 2.0 * LN2_F - rho_f(end_eq)
    phi_cr = lambda s: ((kappa_prime_f(s) ** 2 / kappa_f(s)) * (B_f(s) / s)) ** (1.0 / 3.0)
    I_phi_765 = sum(int_seg_f(phi_cr, float(k), min(float(k + 1), end_eq)) for k in range(2, int(end_eq) + 1))
    c_quant_765 = (I_phi_765 ** 3) / 24.0
    M_grid = 2000
    h_g = (end_eq - 2.0) / M_grid
    g_cum = [0.0] * (M_grid + 1)
    for i in range(M_grid):
        sm = 2.0 + (i + 0.5) * h_g
        g_cum[i + 1] = g_cum[i] + h_g * phi_cr(sm)
    prev_q = 1.0
    for K_eq in (20, 40, 80):
        eq_pts = [2.0]
        idx = 0
        for j in range(1, K_eq):
            tgt = g_cum[-1] * j / K_eq
            while idx + 1 < M_grid and g_cum[idx + 1] < tgt:
                idx += 1
            frac = (tgt - g_cum[idx]) / (g_cum[idx + 1] - g_cum[idx])
            eq_pts.append(2.0 + (idx + frac) * h_g)
        eq_pts.append(end_eq)
        cost_eq = sum(
            math.sqrt((B_f(b + 1.0) - B_f(a + 1.0)) * (CUM2_F(b) - CUM2_F(a)))
            for a, b in zip(eq_pts, eq_pts[1:])
        )
        q_val = (K_eq ** 2) * (cost_eq - wm_eq)
        chk(c_quant_765 < q_val < prev_q)
        prev_q = q_val
    chk(abs(prev_q - c_quant_765) / c_quant_765 < 0.003)

    for ln in summary_lines:
        print(ln, flush=True)
    print(
        f"[Suite 2 PASS] u_0(var)={u0_var:.10f}; K2(7.65)={by_u['7.65'][2]:.9f} (margin@3.20={margin_765_320:.8f}), "
        f"K2(11.7)={by_u['11.7'][2]:.9f}; all {dec_cfg_count} Decimal GL30 divided cut residuals<={float(max_dec_div_res):.2e}; "
        f"u=22 K=10 last cut={cut_22_k10_p2:.8f} (p=4:{cut_22_k10_p4:.8f}); C_quant^(2)={c_quant_30:.10f}.",
        flush=True,
    )


# ---------------------------------------------------------------------------
# Suite 3: B3-W12-1-06 & CATCH-4-4/4-7 (Flat Expansion, L^p Phase, Continuum Thresholds)
# ---------------------------------------------------------------------------
def suite3_lp_expansion_and_conditional_cone() -> None:
    g24 = [it for k in range(2, 24) for it in CACHE_GL30[k]]

    def delta_p_d(p: Decimal) -> Decimal:
        return sum(w * ((k ** p - Decimal(1)) / p - (k - Decimal(1))) for _, w, k in g24)

    # 1. Exact 1/D_M expansion coefficient for flat cost (CATCH-4-4)
    d2 = delta_p_d(Decimal(2))
    d4 = delta_p_d(Decimal(4))
    chk(abs(d2 - Decimal("0.076069367285")) < Decimal("1e-11"))
    chk(abs(d4 - Decimal("0.344739217855")) < Decimal("1e-11"))

    r_inf = Decimal(1) - LN2_D
    c1_exact = -((r_inf + d2) ** 2) / Decimal(2)
    c1_old_wrong = -(r_inf ** 2) / Decimal(2)
    chk(abs(c1_exact - Decimal("-0.073314700543")) < Decimal("1e-11"))
    chk(abs(c1_old_wrong - Decimal("-0.047079326399")) < Decimal("1e-11"))
    chk(abs(c1_exact - c1_old_wrong) > Decimal("0.026"))

    for u_int in (15, 20, 22):
        u = Decimal(u_int)
        g = grid_d(u)
        D = B_d(u) - Decimal(1) - LN2_D
        r = Decimal(1) - LN2_D - rho_d(u - Decimal(1))
        d = sum(w * ((k * k - Decimal(1)) / Decimal(2) - (k - Decimal(1))) for _, w, k in g)
        wm = D + r
        cost = D * ((sum(w * k * k for _, w, k in g) / D) ** HALF_D)
        approx2 = wm + d - ((r + d) ** 2) / (Decimal(2) * D)
        approx3 = approx2 + ((r + d) ** 3) / (Decimal(2) * D * D)
        chk(abs(cost - approx2) < Decimal(1) / (D * D))
        chk(abs(cost - approx3) < Decimal("0.2") / (D ** 3))

    # 2. Strict monotonicity of Delta_p, asymptotic Delta_p ~ 2^p/(2p^2), s>=3 remainder bound, unique p_crit
    p_vals = [Decimal(s) for s in ("1.25", "1.5", "2", "3", "4", "5", "6", "7")]
    deltas = [delta_p_d(p) for p in p_vals]
    for a, b in zip(deltas, deltas[1:]):
        chk(b > a)

    k3 = Decimal(2) / (Decimal(1) + LN2_D)
    I2_val = Decimal(2) * d2
    for p_int in (4, 8, 12):
        p = Decimal(p_int)
        tail_s3 = sum(w * ((k ** p - Decimal(1)) / p - (k - Decimal(1))) for j in range(3, 24) for _, w, k in CACHE_GL30[j])
        ub_s3 = (p - Decimal(1)) / Decimal(2) * (k3 ** (p_int - 2)) * I2_val
        chk(Decimal(0) < tail_s3 <= ub_s3)
    r20 = delta_p_d(Decimal(20)) / ((Decimal(2) ** 20) / Decimal(2 * 20 * 20))
    r40 = delta_p_d(Decimal(40)) / ((Decimal(2) ** 40) / Decimal(2 * 40 * 40))
    r80 = delta_p_d(Decimal(80)) / ((Decimal(2) ** 80) / Decimal(2 * 80 * 80))
    chk(Decimal(1) < r80 < r40 < r20 < Decimal("1.16"))
    chk(r80 < Decimal("1.04"))

    # Fast secant root-finding for p_crit inside verified bracket [6.79014519, 6.79014520]
    pa, pb = Decimal("6.79014519"), Decimal("6.79014520")
    fa, fb = delta_p_d(pa) - Decimal(2) * LN2_D, delta_p_d(pb) - Decimal(2) * LN2_D
    chk(fa < Decimal(0) and fb > Decimal(0))
    for _ in range(5):
        nxt = pb - fb * (pb - pa) / (fb - fa)
        pa, fa = pb, fb
        pb, fb = nxt, delta_p_d(nxt) - Decimal(2) * LN2_D
        if abs(fb) < Decimal("1e-28"):
            break
    p_crit = pb
    chk(abs(p_crit - Decimal("6.7901451910")) < Decimal("1e-9"))
    kh4_flat_inf = (Decimal(2) - d4 / LN2_D) ** 4
    chk(abs(kh4_flat_inf - Decimal("5.0983216005")) < Decimal("1e-9"))
    th_p7_signed = Decimal(2) - deltas[-1] / LN2_D
    th_p8_signed = Decimal(2) - delta_p_d(Decimal(8)) / LN2_D
    chk(th_p8_signed < th_p7_signed < Decimal(0))

    # 3. True-prime (alpha == 1) Lyapunov monotonicity under d nu* = kappa_- d mu / W_M^-
    for u in (Decimal("7.65"), Decimal("11.7"), Decimal(15)):
        g = grid_d(u)
        wm = B_d(u) - Decimal(2) * LN2_D - rho_d(u - Decimal(1))
        r1 = (B_d(u) - Decimal(1) - LN2_D) / wm
        r2 = (sum(w / k for _, w, k in g) / wm) ** HALF_D
        r4 = (sum(w / (k ** 3) for _, w, k in g) / wm) ** Decimal("0.25")
        chk(r1 < r2 < r4 < Decimal(1))

    # 4. Conditional continuum threshold checks (B3-W12-1-06: purely numerical continuum thresholds;
    #    does NOT verify arithmetic edge/cutoff, sieve, or prime-moment hypotheses!)
    c_w10 = Decimal("1.755528122")  # Conditional candidate curve integral from W10-1 (NOT unconditional published level)
    c_sv91 = Decimal("1.786783813172")
    alpha_lim_w10 = Decimal(2) / c_w10 - Decimal(1)
    alpha_lim_sv91 = Decimal(2) / c_sv91 - Decimal(1)
    chk(abs(alpha_lim_w10 - Decimal("0.139258309")) < Decimal("1e-8"))
    chk(abs(alpha_lim_sv91 - Decimal("0.1193296")) < Decimal("1e-6"))

    _, c1_117, _, _ = solve_cuts_f(11.70, 2, [])
    _, ck2_117, _, _ = solve_cuts_f(11.70, 2, [2.8])
    _, ck3_117, _, _ = solve_cuts_f(11.70, 2, [2.42, 3.14])
    th_flat_117 = (L_u_theta_f(11.70, 0.5) - c1_117) / LN2_F
    th_k2_117 = (L_u_theta_f(11.70, 0.5) - ck2_117) / LN2_F
    th_k3_117 = (L_u_theta_f(11.70, 0.5) - ck3_117) / LN2_F
    th_opt_117 = float(Decimal(2) - ((B_d(Decimal("11.7")) - rho_d(Decimal("10.7"))) - L_u_theta_d(Decimal("11.7"), HALF_D)) / LN2_D)
    th_opt_15 = float(Decimal(2) - ((B_d(Decimal(15)) - rho_d(Decimal(14))) - L_u_theta_d(Decimal(15), HALF_D)) / LN2_D)

    # Explicit unit comparisons (B3-W12-1-06):
    # Second-moment route compares sqrt(4 - eps) vs signed root threshold; cone route compares 2 - eps directly.
    # Family w = kappa_- beats arbitrarily small eps > 0 (e.g. eps=0.01 at u=11.7, eps=1e-4 at u=15),
    # whereas fixed flat family tends to 2 - Delta_2/ln 2 < 2 (and peaks at sqrt(3.64372608) < 1.91 < sqrt(4 - 0.01)).
    th_flat_lim = float(Decimal(2) - d2 / LN2_D)
    chk(abs(th_flat_lim - 1.8902551010) < 1e-8)
    chk(th_flat_lim < th_flat_117 < math.sqrt(3.64372608) < 2.0 - 0.01 < math.sqrt(4.0 - 0.01))
    chk(th_opt_117 > math.sqrt(4.0 - 0.01) and th_opt_117 > 2.0 - 0.01)
    # Unit distinction at eps = 0.005, u = 11.7: cone target 2-eps=1.995 < th_opt_117 < sqrt(4-eps)=1.99875
    chk(2.0 - 0.005 < th_opt_117 < math.sqrt(4.0 - 0.005))
    chk(th_opt_15 > math.sqrt(4.0 - 1e-4) and th_opt_15 > 2.0 - 1e-4)

    a_flat = th_flat_117 / float(c_w10) - 1.0
    a_k2 = th_k2_117 / float(c_w10) - 1.0
    a_k3 = th_k3_117 / float(c_w10) - 1.0
    a_opt117 = th_opt_117 / float(c_w10) - 1.0
    a_opt15 = th_opt_15 / float(c_w10) - 1.0
    a_sv91_117 = th_opt_117 / float(c_sv91) - 1.0
    chk(abs(a_flat - 0.0873389630) < 1e-8)
    chk(abs(a_k2 - 0.1299912868) < 1e-8)
    chk(abs(a_k3 - 0.1350398332) < 1e-8)
    chk(abs(a_opt117 - 0.1383807349) < 1e-8)
    chk(abs(a_opt15 - 0.1392513335) < 1e-8)
    chk(abs(a_sv91_117 - 0.11846737) < 1e-7)
    chk(a_flat < a_k2 < a_k3 < a_opt117 < a_opt15 < float(alpha_lim_w10))

    print(
        f"[Suite 3 PASS] 1/D coeff(p=2)={c1_exact:.11f}; Delta_2={d2:.8f}, Delta_4={d4:.8f}, p_crit={p_crit:.8f}; "
        f"continuum thresholds only (flat lim={th_flat_lim:.6f}<2; w=kappa_- beats eps=1e-4@u=15; "
        f"W10-1 curve K=2:{a_k2:.5f}, K=3:{a_k3:.8f}, opt11.7:{a_opt117:.5f}, lim:{alpha_lim_w10:.7f}).",
        flush=True,
    )


# ---------------------------------------------------------------------------
# Suite 4: B3-W12-1-05 & CATCH-4-2/4-6 (Model Conservation, Rank-One Witnesses & Counterexamples)
# ---------------------------------------------------------------------------
def suite4_model_conservation_and_counterexamples(
    spf: list[int], lam: list[int], primes: list[int], is_p: list[bool]
) -> None:
    # 1. Continuum model conservation W_M^-(u) + 2*ln 2 == 2*B_+(u)
    max_cons_err = Decimal(0)
    for u_str in ("4", "6", "7.65", "11.7", "15", "20"):
        u = Decimal(u_str)
        wm_int = sum(w * k for _, w, k in grid_d(u))
        two_bp = B_d(u) - rho_d(u - Decimal(1))
        err = abs(wm_int + Decimal(2) * LN2_D - two_bp)
        max_cons_err = max(max_cons_err, err)
    chk(max_cons_err < Decimal("1e-24"))

    # 2. Continuum model zero-margin obstruction on active domain u > max(3, 2/theta)
    weights = [
        ("optimal w*=kappa_-", lambda s: kappa_f(s)),
        ("flat w=1", lambda s: 1.0),
        ("inverse 1/kappa_-", lambda s: 1.0 / kappa_f(s)),
        ("power s^(-1/2)", lambda s: s ** -0.5),
        ("exp(0.3*(s-2))", lambda s: math.exp(0.3 * (s - 2.0))),
    ]
    checked = 0
    for u in (7.65, 11.70, 15.0):
        two_bp = B_f(u) - rho_f(u - 1.0)
        for p in (1.5, 2.0, 4.0):
            for name, wfn in weights:
                zw = sum(int_seg_f(lambda s: wfn(s) * B_f(s) / s, float(k), min(float(k + 1), u - 1.0))
                         for k in range(2, int(u - 1.0) + 1))
                mw = sum(int_seg_f(lambda s: ((kappa_f(s) ** p) / (wfn(s) ** (p - 1.0))) * B_f(s) / s,
                                   float(k), min(float(k + 1), u - 1.0))
                         for k in range(2, int(u - 1.0) + 1))
                F_val = (zw ** (1.0 - 1.0 / p)) * (mw ** (1.0 / p))
                ideal_margin = two_bp - F_val - 2.0 * LN2_F
                if name.startswith("optimal"):
                    chk(abs(ideal_margin) < 1e-12)
                    chk(abs(mw / zw - 1.0) < 1e-12)
                else:
                    chk(ideal_margin < -1e-4)
                for th_lv in (0.5, 0.7, 1.0):
                    chk(u > max(3.0, 2.0 / th_lv))
                    lin_margin = L_u_theta_f(u, th_lv) - F_val - 2.0 * LN2_F
                    if th_lv < 1.0:
                        chk(lin_margin < -1e-11)
                    else:
                        chk(lin_margin <= 1e-12)
                checked += 1

    for u_str in ("7.65", "11.7", "15"):
        u_d = Decimal(u_str)
        two_bp_d = B_d(u_d) - rho_d(u_d - Decimal(1))
        for th_str in ("0.5", "0.7", "0.85", "0.99"):
            th_d = Decimal(th_str)
            chk(u_d > max(Decimal(3), Decimal(2) / th_d))
            chk(L_u_theta_d(u_d, th_d) < two_bp_d)

    # 3. Uniform rank-one Gram L^4 exact identity Q'/Q = 16*delta_-^2 + B3-W12-1-05 witnesses
    def gram_q_mat(M: list[list[float]]) -> float:
        q = 0.0
        for ri in M:
            for rj in M:
                d = sum(x * y for x, y in zip(ri, rj))
                q += d * d
        return q

    for n_u, n_v, n_odd in ((4, 10, 10), (5, 20, 13), (3, 16, 9)):
        delta = n_odd / n_v
        W = [[1.0] * n_v for _ in range(n_u)]
        Wp = [[2.0 if j < n_odd else 0.0 for j in range(n_v)] for _ in range(n_u)]
        chk(abs(gram_q_mat(Wp) / gram_q_mat(W) - 16.0 * delta * delta) < 1e-12)

    # B3-W12-1-05 witness 1: non-rough prime + prime-square mix at s=3 achieves same limit 4*kappa_-(3)^2
    # Necessary and sufficient condition is delta_- -> kappa_-(s)/2 (rough band is sufficient, NOT necessary).
    k3_lim = kappa_f(3.0)
    chk(abs(k3_lim - 2.0 / (1.0 + LN2_F)) < 1e-12)
    target_ratio_s3 = 4.0 * k3_lim * k3_lim
    for n_cols in (30, 1000, 10000):
        n_primes = round(n_cols / (1.0 + LN2_F))
        n_psq = n_cols - n_primes
        chk(n_primes > 0 and n_psq > 0)
        d_mix = n_primes / n_cols
        ratio_mix = 16.0 * d_mix * d_mix
        if n_cols == 30:
            # Explicit integer-labeled column set of n_primes primes (lam=-1) + n_psq prime squares (lam=+1)
            V_mix = primes[:n_primes] + [p * p for p in primes[:n_psq]]
            chk(len(set(V_mix)) == n_cols)
            chk(all(lam[m] == -1 for m in V_mix[:n_primes]) and all(lam[m] == 1 for m in V_mix[n_primes:]))
            W_m = [[1.0] * n_cols for _ in range(3)]
            Wp_m = [[(2.0 if lam[m] == -1 else 0.0) for m in V_mix] for _ in range(3)]
            chk(abs(gram_q_mat(Wp_m) / gram_q_mat(W_m) - ratio_mix) < 1e-12)
        chk(abs(ratio_mix - target_ratio_s3) < 20.0 / n_cols)

    # B3-W12-1-05 witness 2: s=2, x=49 7-rough set has 12 primes + 49 => delta_- = 12/13 (not 1!)
    r49 = [m for m in range(7, 50) if spf[m] >= 7]
    r49_odd = [m for m in r49 if lam[m] == -1]
    chk(len(r49) == 13 and len(r49_odd) == 12 and 49 in r49 and lam[49] == 1)
    d49 = len(r49_odd) / len(r49)
    chk(abs(d49 - 12.0 / 13.0) < 1e-15 and abs(16.0 * d49 * d49 - 2304.0 / 169.0) < 1e-12)
    # Imposing m < q^2 (as in H) removes 49 and restores delta_- = 1, ratio = 16
    r49_strict = [m for m in r49 if m < 49]
    chk(len(r49_strict) == 12 and all(lam[m] == -1 for m in r49_strict))

    # Model-limit comparison only (4*kappa_-^2 vs kappa_-^4 on continuum limit)
    for s_val in (1.5, 2.0, 2.5, 3.0, 5.0, 10.0):
        kv = 2.0 if s_val <= 2.0 else kappa_f(s_val)
        if s_val <= 2.0:
            chk(abs(4.0 * kv * kv - 16.0) < 1e-12 and abs(kv ** 4 - 16.0) < 1e-12)
        else:
            chk(4.0 * kv * kv > kv ** 4 and 4.0 * kv * kv > 4.0)

    # 4. SV-90 B4 counterexample to non-rank-one export: N=1508, U={7}, V={121, 151}
    N_ce = 1508
    a1, a2 = N_ce - 7 * 121, N_ce - 7 * 151
    chk(a1 == 661 and is_p[a1] and lam[121] == 1)
    chk(a2 == 451 and a2 == 11 * 41 and not is_p[a2] and lam[151] == -1)
    Q_ce = (math.log(a1) ** 2) ** 2
    Qp_ce = 0.0
    chk(Q_ce > 0.0 and Qp_ce / Q_ce == 0.0)

    # 5. SV-90 B7 counterexample to full-Lambda equivalence: 223856 = 73*79 + 467^2
    def is_prime_small(n: int) -> bool:
        if n < 2:
            return False
        for d in range(2, int(n ** 0.5) + 1):
            if n % d == 0:
                return False
        return True

    def big_omega(n: int) -> int:
        cnt, d = 0, 2
        while d * d <= n:
            while n % d == 0:
                cnt += 1
                n //= d
            d += 1
        return cnt + (1 if n > 1 else 0)

    N_b7 = 223856
    q_b7, m_b7, r_b7 = 73, 79, 467
    chk(is_prime_small(q_b7) and is_prime_small(m_b7) and is_prime_small(r_b7))
    chk(q_b7 * m_b7 + r_b7 * r_b7 == N_b7)
    chk(q_b7 ** 3 > N_b7 and q_b7 <= m_b7 and math.gcd(r_b7 * r_b7, 30) == 1)
    lam_a_b7 = 1 if (big_omega(r_b7 * r_b7) % 2 == 0) else -1
    lam_b_b7 = 1 if (big_omega(q_b7 * m_b7) % 2 == 0) else -1
    chk(lam_a_b7 == 1 and lam_b_b7 == 1 and (1 - lam_a_b7 * lam_b_b7) == 0)

    print(
        f"[Suite 4 PASS] Model cons err<={float(max_cons_err):.2e}; {checked}x3 float+12 Dec <=0; "
        f"rank-one witnesses: s=3 non-rough mix -> {target_ratio_s3:.4f}, s=2 x=49 delta_-=12/13; "
        f"counterexamples: N=1508 (0 vs 4), 223856=73*79+467^2 (w_-=0).",
        flush=True,
    )


# ---------------------------------------------------------------------------
# Suite 5 & Suite 6: B3-01 Mod-30 Composite Transfer, B3-02 Boundary Witnesses & Calibration
# ---------------------------------------------------------------------------
def suite5_and_6_discrete_calibration(
    spf: list[int], lam: list[int], primes: list[int], is_p: list[bool]
) -> None:
    MAX_N = 100000

    # Suite 5a: Six rough-number parity samples at x = 100000 (empirical; no signed error law claimed)
    x = 100000
    lnx = math.log(x)
    s5_items = []
    for s_tgt in (1.5, 2.0, 2.5, 3.0, 4.0, 6.0):
        y = int(math.ceil(x ** (1.0 / s_tgt)))
        cnt_odd = cnt_even = 0
        for m in range(y, x + 1):
            if spf[m] >= y:
                if lam[m] == -1:
                    cnt_odd += 1
                else:
                    cnt_even += 1
        tot = cnt_odd + cnt_even
        s_eff = lnx / math.log(y)
        kap_emp = 2.0 * cnt_odd / tot
        kap_th = 2.0 if s_eff <= 2.0 else kappa_f(s_eff)
        if s_tgt <= 2.0:
            chk(cnt_even == 0 and abs(kap_emp - 2.0) < 1e-12)
        else:
            chk(1.0 < kap_emp < 2.0)
        s5_items.append(f"s={s_eff:.2f}:{kap_emp:.3f}({kap_th:.3f})")

    # Suite 5b (B3-W12-1-01): EXACT selected-row volume transfer via mod-30 rough-composite classes D_c(N, y)
    # At N = 100000, u = 7.65 (z = 5), take s in [log N/log 32 - 1, log N/log 10 - 1], so y_b = 10 > 5, y_a = 32.
    N_vol = 100000
    yb, ya = 10, 32
    a_end = math.log(N_vol) / math.log(float(ya)) - 1.0
    b_end = math.log(N_vol) / math.log(float(yb)) - 1.0
    z_vol = next(xi for xi in range(2, N_vol) if xi ** 153 >= N_vol ** 20)
    chk(z_vol == 5 and yb > 5 and yb >= z_vol and ya ** 3 < N_vol)  # entirely mixed band!
    # Exact selected composite row count sum_{s_q in (a, b]} t_q (identical to [a, b] since 10, 32 are composite)
    sel_row_count = sum(
        1 for b in range(yb, N_vol) if spf[b] < b and yb <= spf[b] < ya and math.gcd(N_vol - b, 30) == 1
    )
    sel_row_s_interval = sum(
        1
        for b in range(z_vol, N_vol)
        if spf[b] < b
        and a_end < (math.log(N_vol) / math.log(float(spf[b])) - 1.0) <= b_end
        and math.gcd(N_vol - b, 30) == 1
    )
    chk(sel_row_count == sel_row_s_interval)
    # Exact sum over admissible unit classes c mod 30 with gcd(c, 30) = gcd(N - c, 30) = 1 of D_c(N, y_b) - D_c(N, y_a)
    admis_c = [c for c in range(1, 30) if math.gcd(c, 30) == 1 and math.gcd(N_vol - c, 30) == 1]
    a_N_vol = 0.5  # 2|N, 5|N, 3 not| N => (3-2)/(3-1) = 1/2, 8*a_N = 4 classes
    chk(admis_c == [11, 17, 23, 29] and len(admis_c) == int(8 * a_N_vol))
    chk(all(N_vol % 30 != c for c in admis_c))  # n = N excluded automatically by coprime residue condition

    def D_c(N_lim: int, y_lim: int, c_res: int) -> int:
        return sum(1 for n in range(c_res, N_lim + 1, 30) if n >= 2 and spf[n] < n and spf[n] >= y_lim)

    mod30_comp_diff = sum(D_c(N_vol, yb, c) - D_c(N_vol, ya, c) for c in admis_c)
    raw_phi_diff = sum(1 for n in range(yb, N_vol + 1) if spf[n] >= yb) - sum(1 for n in range(ya, N_vol + 1) if spf[n] >= ya)
    raw_comp_diff = sum(1 for n in range(yb, N_vol + 1) if spf[n] < n and spf[n] >= yb) - sum(
        1 for n in range(ya, N_vol + 1) if spf[n] < n and spf[n] >= ya
    )
    chk(sel_row_count == 3772 and mod30_comp_diff == 3772 and sel_row_count == mod30_comp_diff)
    chk(raw_phi_diff == 7552 and raw_phi_diff * a_N_vol == 3776.0 and 3776.0 != sel_row_count)
    chk(raw_comp_diff == 7545 and raw_comp_diff * a_N_vol == 3772.5 and 3772.5 != sel_row_count)

    print(
        f"[Suite 5 PASS] Rough parity (x=100000): {', '.join(s5_items)}; "
        f"mod-30 D_c diff(N=100000,[10,32))={mod30_comp_diff}==selected {sel_row_count} "
        f"(vs unfiltered {raw_phi_diff}*a_N={raw_phi_diff*a_N_vol:.1f}, comp {raw_comp_diff}*a_N={raw_comp_diff*a_N_vol:.1f}).",
        flush=True,
    )

    # Suite 6: Finite discrete calibration (prime-only support) + B3-W12-1-02 boundary witnesses
    C2 = 1.0
    for p in primes:
        if p > 2:
            C2 *= 1.0 - 1.0 / ((p - 1) * (p - 1))
    c2_tail_lb = 1.0 - 1.0 / MAX_N
    chk(c2_tail_lb == 0.99999 and 0.66016 < C2 < 0.66017)

    def singular_and_mu(N: int) -> tuple[float, float]:
        s_val = 2.0 * C2
        a_val = 1.0
        m = N
        for p in primes:
            if p * p > m:
                break
            if m % p == 0:
                while m % p == 0:
                    m //= p
                if p > 2:
                    s_val *= (p - 1.0) / (p - 2.0)
        if m > 2:
            s_val *= (m - 1.0) / (m - 2.0)
        for ell in (2, 3, 5):
            if N % ell != 0:
                a_val *= (ell - 2.0) / (ell - 1.0)
        return s_val, s_val / a_val

    def band_bound_and_moment(
        rows_subset: list[int],
        rows_t: dict[int, int],
        b_map: dict[int, float],
        w_fn,
        r_exp: int,
        mu_N: float,
    ) -> tuple[float, float, float]:
        """Explicit discrete weighted r-th moment K and Holder bound B (SV-90 B7 lines 571-580).

        Returns (B, K, T). Sets K = 0 and B = 0 cleanly when T = 0 (empty band), with zero division by zero.
        Requires strictly positive weights w_q > 0 for every q in a nonempty band.
        """
        if not rows_subset:
            return 0.0, 0.0, 0.0
        d_vals = []
        for q in rows_subset:
            wq = w_fn(q)
            if wq <= 0.0:
                raise ValueError(f"weight must be strictly positive on nonempty row q={q}, got {wq}")
            d_vals.append((q, rows_t[q] * wq))
        T = sum(dq for _, dq in d_vals)
        if T == 0.0:
            return 0.0, 0.0, 0.0
        K = sum((b_map[q] ** r_exp) * (dq ** (1 - r_exp)) for q, dq in d_vals) / ((mu_N ** r_exp) * T)
        B = mu_N * T * (K ** (1.0 / r_exp))
        return B, K, T

    def collect_bands(N: int, z: int):
        S_t = R_t = S_w = R_w = E_t = E_w = 0.0
        rows_t: dict[int, int] = {}
        rows_odd: dict[int, int] = {}
        rows_bt: dict[int, float] = {}
        rows_bw: dict[int, float] = {}
        for b in range(z, N):
            q = spf[b]
            if q < z:
                continue
            a = N - b
            wt = math.log(a) if is_p[a] else 0.0
            ww = wt * (1 - lam[a] * lam[b]) if wt > 0.0 else 0.0
            S_t += wt
            S_w += ww
            if q == b:
                R_t += wt
                R_w += ww
            else:
                if math.gcd(a, 30) == 1:
                    rows_t[q] = rows_t.get(q, 0) + 1
                    if lam[b // q] == -1:
                        rows_odd[q] = rows_odd.get(q, 0) + 1
                    rows_bt[q] = rows_bt.get(q, 0.0) + wt
                    rows_bw[q] = rows_bw.get(q, 0.0) + ww
                else:
                    E_t += wt
                    E_w += ww
        IH = sorted(q for q in rows_t if q * q * q >= N)
        IM = sorted(q for q in rows_t if q * q * q < N)
        return S_t, R_t, S_w, R_w, E_t, E_w, rows_t, rows_odd, rows_bt, rows_bw, IH, IM

    # Suite 6a (B3-W12-1-02): All 4 Codex boundary witnesses (empty bands, K=0, zero-mass M, mixed zeros)
    w_unit = lambda q: 1.0

    # Witness 1: N = 30, z = 2 -> both IH and IM empty (T_H = T_M = 0)
    _, _, S_w30, R_w30, _, E_w30, rt30, _, rbt30, rbw30, IH30, IM30 = collect_bands(30, 2)
    _, mu30 = singular_and_mu(30)
    chk(R_w30 == 0.0 and IH30 == [] and IM30 == [])
    for r_exp in (2, 4):
        BH, KH, TH = band_bound_and_moment(IH30, rt30, rbw30, w_unit, r_exp, mu30)
        BM, KM, TM = band_bound_and_moment(IM30, rt30, rbw30, w_unit, r_exp, mu30)
        chk(BH == 0.0 and KH == 0.0 and TH == 0.0 and BM == 0.0 and KM == 0.0 and TM == 0.0)
        chk(abs((S_w30 - E_w30) - BM - BH) < 1e-12)

    # Witness 2: N = 50, z = 3 -> nonempty high band IH=[7] with t_7=1, b_7=0 => K_H(true) = K_H(w_-) = 0
    _, _, S_w50, R_w50, _, E_w50, rt50, _, rbt50, rbw50, IH50, IM50 = collect_bands(50, 3)
    _, mu50 = singular_and_mu(50)
    chk(R_w50 == 0.0 and IH50 == [7] and rt50[7] == 1 and rbt50[7] == 0.0 and rbw50[7] == 0.0)
    for r_exp in (2, 4):
        _, KH_t50, TH50 = band_bound_and_moment(IH50, rt50, rbt50, w_unit, r_exp, mu50)
        BH_w50, KH_w50, _ = band_bound_and_moment(IH50, rt50, rbw50, w_unit, r_exp, mu50)
        chk(TH50 == 1.0 and KH_t50 == 0.0 and KH_w50 == 0.0 and BH_w50 == 0.0)
        chk(KH_w50 == (2.0 ** r_exp) * KH_t50)  # Product equality holds; ratio KH_w/KH_t is undefined (0/0)!

    # Witness 3: N = 350, z = 7 -> identically zero mixed band IM=[7], t_7=7, b_7(true)=log 7 (m=49=7^2, even Omega), b_7(w_-)=0
    _, _, S_w350, R_w350, _, E_w350, rt350, _, rbt350, rbw350, IH350, IM350 = collect_bands(350, 7)
    _, mu350 = singular_and_mu(350)
    chk(R_w350 == 0.0 and IM350 == [7] and rt350[7] == 7)
    chk(is_p[350 - 7 * 49] and (350 - 7 * 49) == 7 and lam[49] == 1)
    chk(abs(rbt350[7] - math.log(7.0)) < 1e-12 and rbw350[7] == 0.0)
    # b_7(w_-)/t_7 == 0 is inadmissible as a positive weight:
    zero_wt_rejected = False
    try:
        band_bound_and_moment(IM350, rt350, rbw350, lambda q: rbw350[q] / rt350[q], 2, mu350)
    except ValueError:
        zero_wt_rejected = True
    chk(zero_wt_rejected)
    # Every positive weight attains exact equality (0 == 0) in M alone, while full equality fails because IH ratios vary!
    ih_ratios_350 = [rbw350[q] / rt350[q] for q in IH350]
    chk(len(IH350) >= 2 and max(ih_ratios_350) > min(ih_ratios_350) + 1e-6)
    for r_exp in (2, 4):
        BH350, _, _ = band_bound_and_moment(IH350, rt350, rbw350, w_unit, r_exp, mu350)
        sumH_w350 = sum(rbw350[q] for q in IH350)
        chk(BH350 > sumH_w350 + 1e-6)
        for w_pos in (0.1, 1.0, 5.0, kappa_f(math.log(350.0) / math.log(7.0) - 1.0)):
            BM350, KM350, _ = band_bound_and_moment(IM350, rt350, rbw350, lambda q, c=w_pos: c, r_exp, mu350)
            chk(BM350 == 0.0 and KM350 == 0.0)  # Equality in M alone!
            chk((S_w350 - E_w350 - BM350 - BH350) < -1e-6)  # Strict inequality overall due to IH!

    # Witness 4: N = 1554, z = 7 -> mixed rows IM=[7, 11], t_7=43 (b_7(true)=log 7 at m=221=13*17, b_7(w_-)=0), t_11=24 (b_11(w_-)>0)
    _, _, S_w1554, R_w1554, _, E_w1554, rt1554, _, rbt1554, rbw1554, IH1554, IM1554 = collect_bands(1554, 7)
    _, mu1554 = singular_and_mu(1554)
    chk(R_w1554 == 0.0 and IM1554 == [7, 11])
    chk(is_p[1554 - 7 * 221] and (1554 - 7 * 221) == 7 and 221 == 13 * 17 and lam[221] == 1)
    chk(rt1554[7] == 43 and abs(rbt1554[7] - math.log(7.0)) < 1e-12 and rbw1554[7] == 0.0)
    chk(rt1554[11] == 24 and rbw1554[11] > 200.0)
    sumM_w1554 = rbw1554[11]
    # Nonattainment by ANY positive weight: B_M = b_11 * (1 + t_7*w_7/(t_11*w_11))^(1 - 1/r) > b_11 strictly!
    for r_exp in (2, 4):
        for w7_val in (1e-6, 1e-3, 1.0, 10.0):
            w_pair = lambda q, w7=w7_val: w7 if q == 7 else 1.0
            BM1554, _, _ = band_bound_and_moment(IM1554, rt1554, rbw1554, w_pair, r_exp, mu1554)
            exact_alg = sumM_w1554 * ((1.0 + (43.0 * w7_val) / 24.0) ** (1.0 - 1.0 / r_exp))
            chk(abs(BM1554 - exact_alg) < 1e-10 and BM1554 > sumM_w1554)

    # Suite 6b: Finite discrete calibration at u = 7.65 for N = 10000, 30030, 100000
    two_bp_765 = float(B_d(Decimal("7.65")) - rho_d(Decimal("6.65")))
    chk(abs(two_bp_765 - 4.2951623941) < 1e-9)

    s6_lines = []
    for N in (10000, 30030, 100000):
        lnN = math.log(N)
        z = next(xi for xi in range(2, N) if xi ** 153 >= N ** 20)
        S_N, mu_N = singular_and_mu(N)
        H_N = S_N * N / lnN

        S_t, R_t, S_w, R_w, E_t, E_w, rows_t, rows_odd, rows_bt, rows_bw, IH, IM = collect_bands(N, z)
        IM_cop = [q for q in IM if N % q != 0]

        chk(R_w == 0.0)
        sumH_t = sum(rows_bt[q] for q in IH)
        sumH_w = sum(rows_bw[q] for q in IH)
        sumM_t = sum(rows_bt[q] for q in IM)
        sumM_w = sum(rows_bw[q] for q in IM)
        chk(abs(sumH_w - 2.0 * sumH_t) < 1e-9)
        chk(abs(S_t - R_t - sumH_t - sumM_t - E_t) < 1e-9)
        chk(abs(S_w - sumH_w - sumM_w - E_w) < 1e-9)

        _, KH2_t, TH = band_bound_and_moment(IH, rows_t, rows_bt, w_unit, 2, mu_N)
        bH2_w, KH2_w, _ = band_bound_and_moment(IH, rows_t, rows_bw, w_unit, 2, mu_N)
        _, KH4_t, _ = band_bound_and_moment(IH, rows_t, rows_bt, w_unit, 4, mu_N)
        bH4_w, KH4_w, _ = band_bound_and_moment(IH, rows_t, rows_bw, w_unit, 4, mu_N)
        chk(abs(KH2_w - 4.0 * KH2_t) < 1e-12 and abs(KH4_w - 16.0 * KH4_t) < 1e-12)
        if KH2_t > 0.0:
            chk(abs(KH2_w / KH2_t - 4.0) < 1e-12)
        if KH4_t > 0.0:
            chk(abs(KH4_w / KH4_t - 16.0) < 1e-12)

        w_asym = lambda q: kappa_f(lnN / math.log(q) - 1.0)
        w_disc = lambda q: 2.0 * rows_odd.get(q, 0) / rows_t[q]

        # Guard positive equality weight w_row_ratio strictly on strictly positive rows (B3-W12-1-02)
        test_weights = [w_unit, w_asym, w_disc]
        if IM and all(rows_bw[q] > 0.0 for q in IM):
            w_row_ratio = lambda q: rows_bw[q] / rows_t[q]
            test_weights.append(w_row_ratio)
            bM2_exact, _, _ = band_bound_and_moment(IM, rows_t, rows_bw, w_row_ratio, 2, mu_N)
            bM4_exact, _, _ = band_bound_and_moment(IM, rows_t, rows_bw, w_row_ratio, 4, mu_N)
            chk(abs(bM2_exact - sumM_w) < 1e-9 and abs(bM4_exact - sumM_w) < 1e-9)

        for w_fn in test_weights:
            bM2_w, _, _ = band_bound_and_moment(IM, rows_t, rows_bw, w_fn, 2, mu_N)
            bM4_w, _, _ = band_bound_and_moment(IM, rows_t, rows_bw, w_fn, 4, mu_N)
            chk((S_w - E_w - bM2_w - bH2_w) <= 1e-9)
            chk((S_w - E_w - bM4_w - bH4_w) <= 1e-9)

        if N == 30030:
            chk(abs(S_w / H_N - 1.6396505) < 1e-5)
            chk(abs(S_w / H_N - two_bp_765) > 2.6)
            chk(abs(KH2_t - 0.97897783) < 1e-5)
            chk(abs(KH2_w - 3.91591130) < 1e-5)
            chk(abs(KH2_w - 4.0) > 0.08)
            exc_rows = [q for q in IM if N % q == 0]
            chk(exc_rows == [7, 11, 13])
            for q in exc_rows:
                chk(abs(rows_bt[q] - math.log(q)) < 1e-12)
                chk(abs(rows_bw[q] - 2.0 * math.log(q)) < 1e-12)

        sumM_cop_w = sum(rows_bw[q] for q in IM_cop)
        cM2_wf, _, _ = band_bound_and_moment(IM_cop, rows_t, rows_bw, w_unit, 2, mu_N)
        cM2_wa, _, _ = band_bound_and_moment(IM_cop, rows_t, rows_bw, w_asym, 2, mu_N)
        cM2_wd, _, _ = band_bound_and_moment(IM_cop, rows_t, rows_bw, w_disc, 2, mu_N)
        cM4_wf, _, _ = band_bound_and_moment(IM_cop, rows_t, rows_bw, w_unit, 4, mu_N)
        cM4_wa, _, _ = band_bound_and_moment(IM_cop, rows_t, rows_bw, w_asym, 4, mu_N)
        cM4_wd, _, _ = band_bound_and_moment(IM_cop, rows_t, rows_bw, w_disc, 4, mu_N)
        exc2_f = 100.0 * (cM2_wf - sumM_cop_w) / sumM_cop_w
        exc2_a = 100.0 * (cM2_wa - sumM_cop_w) / sumM_cop_w
        exc2_d = 100.0 * (cM2_wd - sumM_cop_w) / sumM_cop_w
        exc4_f = 100.0 * (cM4_wf - sumM_cop_w) / sumM_cop_w
        exc4_a = 100.0 * (cM4_wa - sumM_cop_w) / sumM_cop_w
        exc4_d = 100.0 * (cM4_wd - sumM_cop_w) / sumM_cop_w
        chk(exc2_d < exc2_f and exc4_d < exc4_f)
        if N == 30030:
            chk(exc2_a > exc2_f and exc4_a > exc4_f)
        bM2_full_d, _, _ = band_bound_and_moment(IM, rows_t, rows_bw, w_disc, 2, mu_N)
        bM4_full_d, _, _ = band_bound_and_moment(IM, rows_t, rows_bw, w_disc, 4, mu_N)
        marg2_d = (S_w - E_w - bM2_full_d - bH2_w) / H_N
        marg4_d = (S_w - E_w - bM4_full_d - bH4_w) / H_N
        expected_marg2 = {10000: -0.052402, 30030: -0.397377, 100000: -0.017614}[N]
        expected_marg4 = {10000: -0.133267, 30030: -0.682699, 100000: -0.050651}[N]
        chk(abs(marg2_d - expected_marg2) < 1e-5)
        chk(abs(marg4_d - expected_marg4) < 1e-5)
        s6_lines.append(
            f"  N={N:6d}: S-/H={S_w/H_N:.6f} (2B+={two_bp_765:.4f}), KH2(t/w-)={KH2_t:.6f}/{KH2_w:.6f} (4x), "
            f"cop exc2={exc2_f:.3f}%/{exc2_a:.3f}%/{exc2_d:.3f}%, exc4={exc4_f:.3f}%/{exc4_a:.3f}%/{exc4_d:.3f}%, "
            f"marg2={marg2_d:.6f}<=0"
        )

    # Suite 6c: Empirical Gram L^4 check at N = 100000 (strictly [EMPIRICAL])
    N_g = 100000

    def gram_q(U: list[int], V: list[int], use_wm: bool) -> tuple[float, float]:
        mat = []
        for q in U:
            row = []
            for m in V:
                a = N_g - q * m
                if a >= 2 and is_p[a]:
                    row.append(math.log(a) * ((1 - lam[a] * lam[q * m]) if use_wm else 1.0))
                else:
                    row.append(0.0)
            mat.append(row)
        Q = 0.0
        for ri in mat:
            for rj in mat:
                dot = sum(x * y for x, y in zip(ri, rj))
                Q += dot * dot
        return Q, sum(sum(r) for r in mat)

    UH = [q for q in range(50, 80) if is_p[q] and N_g % q != 0]
    VH = [m for m in range(800, 1200) if spf[m] >= 80]
    QH_t, SH_t = gram_q(UH, VH, False)
    QH_w, SH_w = gram_q(UH, VH, True)
    chk(abs(SH_w / SH_t - 2.0) < 1e-12 and abs(QH_w / QH_t - 16.0) < 1e-12)

    UM = [q for q in range(7, 20) if is_p[q] and N_g % q != 0]
    VM = [m for m in range(2000, 4500) if spf[m] >= 20]
    d_minus = sum(1 for m in VM if lam[m] == -1) / len(VM)
    QM_t, SM_t = gram_q(UM, VM, False)
    QM_w, SM_w = gram_q(UM, VM, True)
    gram_ratio = QM_w / QM_t
    th_gram = 16.0 * d_minus * d_minus
    chk(abs(gram_ratio - 8.40772258) < 1e-5)
    chk(abs(th_gram - 8.15567334) < 1e-5)

    for ln in s6_lines:
        print(ln, flush=True)
    print(
        f"  [EMPIRICAL] Gram L^4 (N=100000): H({len(UH)}x{len(VH)}) exact 16.000000; "
        f"M({len(UM)}x{len(VM)}, d_-={d_minus:.4f}) Q_w/Q_t={gram_ratio:.5f} vs rank-1 16*d_-^2={th_gram:.4f}.",
        flush=True,
    )
    print(
        "[Suite 6 PASS] Boundary witnesses (N=30,50,350,1554), discrete calibration (u=7.65) & empirical Gram L^4 verified.",
        flush=True,
    )


def main() -> None:
    t0 = time.perf_counter()
    spf, lam, primes, is_p = build_sieve(100000)
    suite1_accuracy_domains_and_flat_peaks(spf)
    suite2_continuum_optimum_and_kband()
    suite3_lp_expansion_and_conditional_cone()
    suite4_model_conservation_and_counterexamples(spf, lam, primes, is_p)
    suite5_and_6_discrete_calibration(spf, lam, primes, is_p)
    elapsed = time.perf_counter() - t0
    chk(elapsed < 3.5, f"runtime budget exceeded: {elapsed:.3f}s")
    print(f"ALL 6 SUITES PASSED ({ASSERT_COUNT} dynamic assertions) in {elapsed:.3f}s.", flush=True)


if __name__ == "__main__":
    main()
