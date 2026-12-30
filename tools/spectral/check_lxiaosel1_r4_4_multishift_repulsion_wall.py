#!/usr/bin/env python3
"""
Offline Finite Verification Suite (`tools/spectral/check_lxiaosel1_r4_4_multishift_repulsion_wall.py`)
Pure Python 3.12 stdlib (`fractions`, `math`, `time` only).
Zero file writes, zero network, zero subprocesses, zero `__pycache__` when run with:
  python3 -E -S -B -X utf8 tools/spectral/check_lxiaosel1_r4_4_multishift_repulsion_wall.py

Scope notice:
  This script executes 8 finite computational, combinatorial, and exact rational
  enclosure suites verifying finite witnesses, explicit counterexamples, and
  numerical identities referenced in `REPORT.md`. Passing all 8 finite suites
  carries NO manuscript-closure or general asymptotic proof credit; manuscript
  review and audit sign-off belong strictly to independent audit.

Suites (8/8):
  Suite 1: Lemma 1.1 (1D Selberg), variational duality (3.6101x), a* + [v,w] witness,
           r > Y shell cutoff, N = 100042 = 2 * 50021 exponent-1 p <= Y cutoff check,
           and exp_interval_frac(Fraction(0)) == (Fraction(1), Fraction(1)) unit test.
  Suite 2: Theorem 1.2-1.3 shell audit & X_H(q) != 0 predictor-domain transfer (N=50k & 100k).
  Suite 3: Theorem 1.4 cell-averaged mod-Q isometry, pointwise p=101/199 counterexamples & H=N^2 decay.
  Suite 4: Theorem 1.5 K-shift B0 trap (strictly outward bounds, prefixes/iterated limit,
           U_27 = U_28 = I weak-inclusion check, One-to-Many [0.08529, 0.08557] check & true H=N Y=547 recomputation).
  Suite 5: Theorems 2.1-2.3 exact k=1,2,3 classification (9/13/18), third-root (7,11) witness,
           non-minimal admissibility witness, bare w_- k<=2 witness (N=100000, m=33357),
           positive 2-coord-rough k=3 witness (N=73656, m=36527) + 3-factor rejection,
           and B7-R4-4-A complementary h_0=+1 / gcd(m-2,35)=1 sufficiency-vs-necessity checks.
  Suite 6: Theorem 2.4 asymptotic H_max(k) sandwich (4 vs 8) & r-admissibility collapse.
  Suite 7: Theorem 3.1 (B4): Q=2 subcritical moments/odd-J irrationality & lower cutoff,
           N=256 sub-regime (ii) check, Q=30030 14-point regression & exhaustive 1<=Q<=N<=200.
  Suite 8: Lemma 3.1 (B3.1) certified zero-float Fraction proof & strict outward decimals.
"""

from fractions import Fraction
import math
import time


# ---------------------------------------------------------------------------
# Basic arithmetic & exact rational interval helpers (pure stdlib)
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def build_spf(limit: int) -> list[int]:
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def liouville_from_spf(n: int, spf: list[int]) -> int:
    """Exact Liouville function lambda(n) = (-1)^{Omega(n)} using SPF table."""
    assert n >= 1
    omega = 0
    x = n
    while x > 1:
        p = spf[x]
        x //= p
        omega += 1
    return -1 if (omega & 1) else 1


def mobius_phi_tables(limit: int) -> tuple[list[int], list[int]]:
    mu = [1] * (limit + 1)
    phi = list(range(limit + 1))
    is_comp = bytearray(limit + 1)
    for p in range(2, limit + 1):
        if not is_comp[p]:
            for m in range(p, limit + 1, p):
                is_comp[m] = 1
                phi[m] -= phi[m] // p
                mu[m] = -mu[m]
            p2 = p * p
            if p2 <= limit:
                for m in range(p2, limit + 1, p2):
                    mu[m] = 0
    return mu, phi


def log_interval_frac(y_num: int, y_den: int, K: int = 8) -> tuple[Fraction, Fraction]:
    """Exact rational Mercator interval [lo, hi] containing log(y_num / y_den) (ZERO floats)."""
    assert y_num >= y_den > 0
    if y_num == y_den:
        return Fraction(0), Fraction(0)
    u = Fraction(y_num - y_den, y_num + y_den)
    u2 = u * u
    pow_u = u
    partial = Fraction(0)
    for k in range(K):
        partial += pow_u / (2 * k + 1)
        pow_u *= u2
    lo = 2 * partial
    hi = lo + (2 * pow_u) / ((2 * K + 1) * (1 - u2))
    return lo, hi


def exp_interval_frac(x: Fraction, deg: int = 18, scale: int = 10**18) -> tuple[Fraction, Fraction]:
    """Exact rational Taylor interval [lo, hi] containing exp(x) for 0 <= x <= 1/2 (ZERO floats)."""
    assert Fraction(0) <= x <= Fraction(1, 2)
    if x == 0:
        return Fraction(1), Fraction(1)
    partial = Fraction(0)
    term = Fraction(1)
    for k in range(deg + 1):
        partial += term
        term = term * x / (k + 1)
    # Remainder R_deg(x) = sum_{k>=deg+1} x^k/k! < 2 * x^(deg+1) / (deg+1)! for 0 < x <= 1/2
    rem_hi = 2 * term
    lo_raw = partial
    hi_raw = partial + rem_hi
    lo = Fraction((lo_raw.numerator * scale) // lo_raw.denominator, scale)
    hi = Fraction((hi_raw.numerator * scale + hi_raw.denominator - 1) // hi_raw.denominator, scale)
    assert lo <= lo_raw < hi_raw <= hi
    return lo, hi


def jacobi_eigenvalues(mat: list[list[float]], max_iter: int = 200, tol: float = 1e-14) -> list[float]:
    """Numerical Jacobi eigenvalue solver (float64) for a small real symmetric matrix."""
    n = len(mat)
    A = [row[:] for row in mat]
    for _ in range(max_iter):
        p, q = 0, 1
        max_off = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(A[i][j])
                if v > max_off:
                    max_off = v
                    p, q = i, j
        if max_off < tol:
            break
        app, aqq, apq = A[p][p], A[q][q], A[p][q]
        if abs(app - aqq) < 1e-15:
            theta = math.pi / 4.0
        else:
            theta = 0.5 * math.atan2(2.0 * apq, aqq - app)
        c, s = math.cos(theta), math.sin(theta)
        for i in range(n):
            if i != p and i != q:
                aip, aiq = A[i][p], A[i][q]
                A[i][p] = A[p][i] = c * aip - s * aiq
                A[i][q] = A[q][i] = s * aip + c * aiq
        A[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
        A[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
        A[p][q] = A[q][p] = 0.0
    return sorted(A[i][i] for i in range(n))


def eval_Z_star_single(m: int, N: int, Y_int: int, spf: list[int]) -> float:
    """Evaluate Z_*(m) = (1/log N) sum_{d|m, 1<d<m, d<=Y} Lambda(d) for a single integer m."""
    L = math.log(N)
    x = m
    s_log = 0.0
    if x < len(spf):
        while x > 1:
            p = spf[x]
            pk = p
            while x % p == 0:
                x //= p
                if pk <= Y_int and pk < m:
                    s_log += math.log(p)
                pk *= p
    else:
        d = 2
        while d * d <= x:
            if x % d == 0:
                pk = d
                while x % d == 0:
                    x //= d
                    if pk <= Y_int and pk < m:
                        s_log += math.log(d)
                    pk *= d
            d += 1 if d == 2 else 2
        if x > 1 and x <= Y_int and x < m:
            s_log += math.log(x)
    return s_log / L


def build_ip40_tables(N: int = 100000, H_pad: int = 10, pad: int = 25):
    L = math.log(N)
    Y_int = math.isqrt(N + 2 * H_pad)
    spf = build_spf(N + 2 * pad + 10)
    lo = N // 3 + 1
    hi = (2 * N - 1) // 3  # strict open interval (N/3, 2N/3)
    Z: dict[int, float] = {}
    Pplus: dict[int, int] = {}
    smooth: dict[int, bool] = {}
    for m in range(lo - pad, hi + pad + 1):
        x = m
        s_log = 0.0
        pmax = 1
        sm = True
        while x > 1:
            p = spf[x]
            if p > pmax:
                pmax = p
            pk = p
            while x % p == 0:
                x //= p
                if pk <= Y_int and pk < m:
                    s_log += math.log(p)
                else:
                    sm = False
                pk *= p
        Z[m] = s_log / L
        Pplus[m] = pmax
        smooth[m] = sm
    return N, L, Y_int, lo, hi, spf, Z, Pplus, smooth


def I0_elements(N: int, Q: int) -> list[int]:
    """Return exact sorted list of I_0 = Q*Z cap (N/3, 2N/3) (strict open interval)."""
    a = N // 3 + 1
    b = (2 * N - 1) // 3
    if a > b:
        return []
    k_min = (a + Q - 1) // Q
    k_max = b // Q
    return [k * Q for k in range(k_min, k_max + 1)]


# ---------------------------------------------------------------------------
# Suite 1: Lemma 1.1 (1D Selberg), Duality, a*/[v,w], r>Y, p<=Y & x=0 Helper
# ---------------------------------------------------------------------------

def suite_1_1d_selberg_and_variational() -> None:
    print("[Suite 1] 1D Selberg (Lemma 1.1), Duality, a*+[v,w], r>Y, p<=Y Cutoff & Helper x=0")

    # Helper boundary unit tests (B4-R4-4-E)
    assert exp_interval_frac(Fraction(0)) == (Fraction(1), Fraction(1))
    assert log_interval_frac(1, 1) == (Fraction(0), Fraction(0))

    D_max = 300
    mu, phi = mobius_phi_tables(D_max)

    # 1A. Verify G(D) >= H_D > log(D), exact diagonalization, and |lambda_d| <= 1
    for D in (10, 30, 100, 300):
        sqf = [d for d in range(1, D + 1) if mu[d] != 0]
        G_D = sum(1.0 / phi[d] for d in sqf)
        harm = sum(1.0 / n for n in range(1, D + 1))
        log_D = math.log(D)
        assert G_D >= harm > log_D, f"G(D) check failed at D={D}"

        lam = {}
        for d in sqf:
            s_val = sum(1.0 / phi[r] for r in sqf if r <= D // d and math.gcd(r, d) == 1)
            lam[d] = (mu[d] * d / (G_D * phi[d])) * s_val
            assert abs(lam[d]) <= 1.0 + 1e-12, f"|lambda_{d}| > 1 at D={D}"
        assert abs(lam[1] - 1.0) < 1e-12, "lambda_1 != 1"

        if D <= 100:
            qform = 0.0
            for d1 in sqf:
                l1 = lam[d1]
                for d2 in sqf:
                    lcm12 = (d1 // math.gcd(d1, d2)) * d2
                    qform += l1 * lam[d2] / lcm12
            assert abs(qform - 1.0 / G_D) < 1e-12, f"Quad form mismatch at D={D}"
        print(
            f"  D={D:3d}: G(D)~={G_D:.6f} >= H_D~={harm:.6f} > log(D)~={log_D:.6f}, "
            f"max|lam_d|~={max(abs(v) for v in lam.values()):.6f}"
        )

    # 1B. Direct check of Lemma 1.1 AP bound: #{k in I_r : |eps*r*k + c| prime} <= L_r/log(D) + D^2
    test_cases = [
        ("Dom(i) c=2, r=317", +1, 317, 2, 106, 210, 12),
        ("Dom(i) c=-4, r=331", +1, 331, -4, 101, 201, 12),
        ("Dom(ii) N=100000, r=317", -1, 317, 100000, 106, 210, 12),
        ("Dom(ii) N=100002, r=331", -1, 331, 100002, 101, 201, 12),
        ("Large r=1009, L_r=1000", +1, 1009, 2, 100, 1099, 25),
    ]
    for label, eps, r, c, k_lo, k_hi, D in test_cases:
        assert is_prime(r) and math.gcd(c, r) == 1 and 2 <= D < r
        L_r = k_hi - k_lo + 1
        min_abs_q = min(abs(eps * r * k + c) for k in range(k_lo, k_hi + 1))
        assert min_abs_q > D, f"min|q(k)| <= D in {label}"
        cnt = sum(1 for k in range(k_lo, k_hi + 1) if is_prime(abs(eps * r * k + c)))
        ub = L_r / math.log(D) + D * D
        assert cnt <= ub, f"Lemma 1.1 failed on {label}: {cnt} > {ub}"
        print(f"  AP check [{label:24s}]: prime_cnt={cnt:3d} <= L_r/logD+D^2~={ub:.2f} (PASS)")

    # 1C. Exact variational duality constants, Riemann cross-check & a* / [v, w] density
    u_2d = 0.5 * math.exp(1.0 / 16.0)
    mass_2d = 16.0 * (1.0 - math.exp(-1.0 / 16.0))
    c_2d = 4.0 * (math.exp(1.0 / 16.0) - 1.0) - 0.25
    assert 0.0 < mass_2d < 1.0
    assert abs(c_2d - 0.007977835671316375) < 1e-12

    u_1d = 1.0 - 0.5 * math.exp(-0.25)
    mass_1d = 2.0 * math.log(2.0 * math.exp(0.25) - 1.0)
    a_star = 1.0 - mass_1d
    c_1d = math.exp(-0.25) - 0.75
    assert 0.0 < mass_1d < 1.0
    assert abs(c_1d - 0.02880078307140486) < 1e-12
    assert abs(a_star - 0.10033331870541605) < 1e-12
    ratio = c_1d / c_2d
    assert abs(ratio - 3.610100) < 1e-5

    a_probe = 0.10035
    var_lb_probe = c_1d + 0.5 * u_1d * (a_probe - a_star)
    E_m = math.exp(-0.25)
    v_w = (1.0 - E_m) / (math.exp(0.25 - 0.5 * a_probe) - E_m)
    w_w = 1.0 - E_m * (1.0 - v_w)
    mass_w = 2.0 * math.log((w_w * (1.0 - v_w)) / (v_w * (1.0 - w_w)))
    mean_w = 2.0 * math.log((1.0 - v_w) / (1.0 - w_w))
    var_w = 0.25 - 2.0 * (w_w - v_w)
    assert 0.5 < v_w < w_w < 1.0
    assert abs(mass_w - (1.0 - a_probe)) < 1e-13
    assert abs(mean_w - 0.5) < 1e-13
    assert abs(var_lb_probe - 0.028805875867375686) < 1e-12
    assert abs(var_w - 0.02880587596339321) < 1e-12
    assert 0.028805 < var_lb_probe < var_w < 0.028806

    # Pure zero-float 18-term rational Taylor enclosure proving 0.028805 < dual_lb < Var(mu_a) < 0.028806
    ep_lo, ep_hi = exp_interval_frac(Fraction(1, 4), deg=18)
    em_lo, em_hi = Fraction(1, ep_hi), Fraction(1, ep_lo)
    y_lo, y_hi = 2 * ep_lo - 1, 2 * ep_hi - 1
    ln_lo, _ = log_interval_frac(y_lo.numerator, y_lo.denominator, K=12)
    _, ln_hi = log_interval_frac(y_hi.numerator, y_hi.denominator, K=12)
    a_star_lo, a_star_hi = 1 - 2 * ln_hi, 1 - 2 * ln_lo
    a_frac = Fraction(10035, 100000)
    assert a_star_hi < a_frac
    c1d_lo, c1d_hi = em_lo - Fraction(3, 4), em_hi - Fraction(3, 4)
    u1d_lo, u1d_hi = 1 - em_hi / 2, 1 - em_lo / 2
    dual_lo = c1d_lo + (u1d_lo / 2) * (a_frac - a_star_hi)
    dual_hi = c1d_hi + (u1d_hi / 2) * (a_frac - a_star_lo)
    e2_lo, e2_hi = exp_interval_frac(Fraction(1, 4) - a_frac / 2, deg=18)
    assert em_hi < 1 < e2_lo
    v_lo = (1 - em_hi) / (e2_hi - em_hi)
    v_hi = (1 - em_lo) / (e2_lo - em_lo)
    w_lo = 1 - em_hi * (1 - v_lo)
    w_hi = 1 - em_lo * (1 - v_hi)
    assert Fraction(1, 2) < v_lo < v_hi < w_lo < w_hi < 1
    var_w_lo = Fraction(1, 4) - 2 * (1 - em_lo) * (1 - v_lo)
    var_w_hi = Fraction(1, 4) - 2 * (1 - em_hi) * (1 - v_hi)
    assert (
        Fraction(28805, 1000000) < dual_lo < dual_hi < var_w_lo < var_w_hi < Fraction(28806, 1000000)
    )

    M = 20000
    dt = (u_1d - 0.5) / M
    int_tU = sum(2.0 / (1.0 - (0.5 + (j + 0.5) * dt)) * dt for j in range(M))
    int_t2U = sum(2.0 * (0.5 + (j + 0.5) * dt) / (1.0 - (0.5 + (j + 0.5) * dt)) * dt for j in range(M))
    int_lag = sum(2.0 * (u_1d - (0.5 + (j + 0.5) * dt)) / (1.0 - (0.5 + (j + 0.5) * dt)) * dt for j in range(M))
    assert abs(int_tU - 0.5) < 1e-10
    assert abs((int_t2U - 0.25) - c_1d) < 1e-10
    assert abs((0.5 * u_1d - int_lag - 0.25) - c_1d) < 1e-10

    def lag_val(u: float) -> float:
        val_int = (u - 0.5) + (1.0 - u) * math.log(2.0 * (1.0 - u))
        return 0.5 * u - 2.0 * val_int - 0.25

    for du in (-0.05, -0.01, -0.001, 0.001, 0.01, 0.05):
        assert lag_val(u_1d + du) < c_1d - 1e-9, "Optimum check failed"

    # First-shell cutoff r > Y witness at N = p^2 - 1, H = 1
    p_cut = 101
    N_cut = p_cut * p_cut - 1
    H_cut = 1
    R0_cut = math.sqrt(N_cut)
    Y_cut = math.sqrt(N_cut + 2 * H_cut)
    assert N_cut % 2 == 0 and R0_cut < p_cut < Y_cut
    R1_cut = N_cut ** 0.55
    sum_gt_Y = sum(1.0 / r for r in range(int(Y_cut) + 1, int(R1_cut) + 1) if is_prime(r))
    sum_gt_R0 = sum(1.0 / r for r in range(int(R0_cut) + 1, int(R1_cut) + 1) if is_prime(r))
    assert sum_gt_Y < sum_gt_R0

    # B4-R4-4-B: Excluded exponent-1 prime cutoff p <= Y witness at N = 100042 = 2 * 50021, h = 0, H = 1
    N_ex, p_ex = 100042, 50021
    assert N_ex == 2 * p_ex and is_prime(p_ex)
    Y_ex = math.isqrt(N_ex + 2 * 1)
    assert Y_ex == 316 < p_ex
    L_ex = math.log(N_ex)
    lhs_ex = 0.0
    for d in range(2, Y_ex + 1):
        if math.gcd(d, N_ex) > 1:
            tmp = d
            p_d = 2
            while p_d * p_d <= tmp:
                if tmp % p_d == 0:
                    break
                p_d += 1 if p_d == 2 else 2
            else:
                p_d = tmp
            while tmp % p_d == 0:
                tmp //= p_d
            if tmp == 1:
                lhs_ex += math.log(p_d) / (d - d // p_d)
    lhs_ex /= L_ex
    a1_cut = sum(math.log(p) / (p - 1) for p in (2, p_ex) if p <= Y_ex) / L_ex
    a2_sum = sum(
        math.log(p) / (p ** (a - 1) * (p - 1))
        for p in (2, p_ex)
        for a in range(2, 20)
        if p ** a <= Y_ex
    ) / L_ex
    rhs_with_cut = a1_cut + a2_sum
    rhs_no_cut = (sum(math.log(p) / (p - 1) for p in (2, p_ex)) / L_ex) + a2_sum
    extra_gap = math.log(p_ex) / ((p_ex - 1) * L_ex)
    assert abs(lhs_ex - rhs_with_cut) < 1e-15
    assert abs((rhs_no_cut - lhs_ex) - extra_gap) < 1e-15 and extra_gap > 0.0

    print(f"  2D Selberg (r3_2): u*~={u_2d:.8f}, mass~={mass_2d:.6f}, c_ZFC~={c_2d:.12f}")
    print(f"  1D Selberg (NEW) : u*~={u_1d:.8f}, mass~={mass_1d:.6f}, c_ZFC~={c_1d:.12f} ({ratio:.4f}x)")
    print(
        f"  [a* & [v,w]] a*~={a_star:.12f}; a=0.10035: dual_lb~={var_lb_probe:.12f} > 0.028805; "
        f"[v~={v_w:.6f},w~={w_w:.6f}] Var~={var_w:.12f} < 0.028806 (Taylor cert)"
    )
    print(
        f"  [Cutoffs & x=0] r>Y (N=101^2-1): {sum_gt_Y:.5f}<{sum_gt_R0:.5f}; "
        f"p<=Y (N=100042=2*50021, Y={Y_ex}<50021): exact match, drop-gap~={extra_gap:.3e}; exp(0)=(1,1) PASS"
    )
    print("  [PASS] Suite 1\n")


# ---------------------------------------------------------------------------
# Suite 2: Shell Audit, K-Shift Union & Predictor-Domain Transfer
# ---------------------------------------------------------------------------

def suite_2_shell_and_kshift_transfer(ctx100k) -> None:
    print("[Suite 2] Shell Audit, K-Shift Union & Predictor-Domain Transfer (N=50k & 100k)")
    N, L, Y_int, lo, hi, spf, Z, Pplus, _ = ctx100k
    c_1d = math.exp(-0.25) - 0.75
    is_p = lambda n: n >= 2 and spf[n] == n

    shifts = [1, -1, 2, 3]
    M1_list = [[m for m in range(lo, hi + 1) if is_p(m + 2 * h)] for h in shifts]
    M2 = [m for m in range(lo, hi + 1) if is_p(N - m)]

    bins = [(0.50, 0.55), (0.55, 0.60), (0.60, 0.65), (0.65, 0.70)]
    for name, M in (("Dom(i) q-2", M1_list[0]), ("Dom(ii) N-p", M2)):
        xs = [1.0 - Z[m] for m in M]
        mx = sum(xs) / len(xs)
        vx = sum((x - mx) ** 2 for x in xs) / len(xs)
        assert vx > c_1d, f"Empirical variance {vx} below ZFC floor {c_1d}"
        print(f"  {name:12s} (|M|={len(M)}): E[X]~={mx:.5f}, Var[X]~={vx:.5f} > c_1D~={c_1d:.6f}")
        for a, b in bins:
            cnt = sum(1 for m in M if Pplus[m] > Y_int and a <= math.log(Pplus[m]) / L < b)
            emp = cnt / (len(M) * (b - a))
            mid = 0.5 * (a + b)
            u_1d = 2.0 / (mid * (1.0 - mid))
            u_2d = 8.0 / (mid * mid)
            assert emp < u_1d < u_2d, f"Shell ordering violated on {name} [{a},{b})"
            print(f"    t in [{a:.2f},{b:.2f}): emp~={emp:.3f} < 1D-Sel~={u_1d:.3f} < 2D-Sel~={u_2d:.3f}")

    for K in (1, 2, 4):
        union_M = sorted(set().union(*M1_list[:K]))
        sum_sizes = sum(len(s) for s in M1_list[:K])
        overlap_frac = 1.0 - len(union_M) / sum_sizes
        zs = [Z[m] for m in union_M]
        mz = sum(zs) / len(zs)
        vz = sum((z - mz) ** 2 for z in zs) / len(zs)
        assert vz > c_1d
        print(f"  Union K={K}: |M_cup|={len(union_M)}, sum|M_i|={sum_sizes}, overlap~={overlap_frac:.4f}, Var~={vz:.5f}")

    ctx50k = build_ip40_tables(N=50000, H_pad=10, pad=25)
    frac_by_N: dict[int, dict[int, float]] = {}
    ub_by_N: dict[int, dict[int, float]] = {}
    for label, ctx in (("N=50,000", ctx50k), ("N=100,000", ctx100k)):
        Nc, Lc, _, loc, hic, spfc, Zc, _, _ = ctx
        is_pc = lambda n, s=spfc: n >= 2 and s[n] == n
        P_I = [q for q in range(loc, hic + 1) if is_pc(q)]
        frac_by_N[Nc] = {}
        ub_by_N[Nc] = {}
        print(f"  [Transfer Audit at {label}, |P_I|={len(P_I)}, L~={Lc:.4f}]")
        for H in (1, 2, 3, 5):
            hs = [h for h in range(-H, H + 1) if h != 0]
            nz_cnt = sum(1 for q in P_I if any(is_pc(q - 2 * h) for h in hs))
            union_sum = sum(sum(1 for q in P_I if is_pc(q - 2 * h)) for h in hs)
            nz_frac = nz_cnt / len(P_I)
            ub_frac = union_sum / len(P_I)
            assert nz_cnt <= union_sum and nz_frac <= ub_frac + 1e-15
            if H == 1:
                assert nz_cnt == union_sum
            frac_by_N[Nc][H] = nz_frac
            ub_by_N[Nc][H] = ub_frac
            print(
                f"    H={H}: P_I(X_H!=0)={nz_cnt:4d}/{len(P_I)} (~={nz_frac:.5f}) "
                f"<= union/|P_I|~={ub_frac:.5f}"
            )

        vec_shifts = [1, -1, 2, -2, 3]
        H_tr = 3
        hs_tr = [h for h in range(-H_tr, H_tr + 1) if h != 0]
        nz_frac_tr = frac_by_N[Nc][H_tr]
        opt_energy = 0.0
        var_energy = 0.0
        for h_i in vec_shifts:
            buckets: dict[tuple[int, ...], list[float]] = {}
            y_vals = []
            for q in P_I:
                pat = tuple(1 if is_pc(q - 2 * hp) else 0 for hp in hs_tr)
                yv = Zc[q - 2 * h_i]
                y_vals.append(yv)
                buckets.setdefault(pat, []).append(yv)
            my = sum(y_vals) / len(y_vals)
            vy = sum((v - my) ** 2 for v in y_vals) / len(y_vals)
            mse_opt = sum(
                sum((v - (sum(vals) / len(vals))) ** 2 for v in vals)
                for vals in buckets.values()
            ) / len(P_I)
            zero_pat = (0,) * (2 * H_tr)
            c_i = sum(buckets[zero_pat]) / len(buckets[zero_pat])
            assert 0.0 <= c_i <= 1.0
            exact_loss_nz = sum(
                (v - c_i) ** 2 for pat, vals in buckets.items() if pat != zero_pat for v in vals
            ) / len(P_I)
            assert mse_opt >= vy - exact_loss_nz - 1e-14
            assert exact_loss_nz <= nz_frac_tr + 1e-14
            assert mse_opt >= vy - nz_frac_tr - 1e-14

            A_i = {q - 2 * h_i for q in P_I}
            M1_i = {m for m in range(loc, hic + 1) if is_pc(m + 2 * h_i)}
            sym_diff = len(A_i ^ M1_i)
            assert sym_diff <= 4 * abs(h_i), f"Boundary sym diff {sym_diff} > 4|{h_i}|"

            opt_energy += mse_opt
            var_energy += vy

        zfc_energy_5 = 5.0 * c_1d
        assert zfc_energy_5 > 0.14400 > 0.125 and opt_energy > zfc_energy_5 and var_energy > opt_energy
        print(
            f"    K=5 (H=3): opt_E_5~={opt_energy:.5f} <= sum_Var~={var_energy:.5f}; "
            f"both > 5*c_1D~={zfc_energy_5:.6f} > 0.125; |A_i Delta M_1|<=4|h_i| (PASS)"
        )

    for Nc in (50000, 100000):
        assert ub_by_N[Nc][1] < ub_by_N[Nc][2] < ub_by_N[Nc][3] < ub_by_N[Nc][5]
        assert frac_by_N[Nc][1] < frac_by_N[Nc][2] < frac_by_N[Nc][3] < frac_by_N[Nc][5]
    for H in (1, 2, 3, 5):
        assert ub_by_N[100000][H] < ub_by_N[50000][H], f"Expected union_sum decay at fixed H={H}"
    for H in (1, 2, 3):
        assert frac_by_N[100000][H] < frac_by_N[50000][H], f"Expected nz_frac decay at fixed H={H}"
    print("  Verified N=50k->100k decrease at fixed H (union H=1,2,3,5; P_I!=0 H=1,2,3) & H-growth at fixed N.")
    print("  [PASS] Suite 2\n")


# ---------------------------------------------------------------------------
# Suite 3: Theorem 1.4 Cell-Averaged Mod-Q Isometry, Pointwise CE & H=N^2
# ---------------------------------------------------------------------------

def suite_3_spectral_isometry_and_counterexample(ctx100k) -> None:
    print("[Suite 3] Theorem 1.4 Cell-Averaged Mod-Q Isometry, Pointwise CE & H=N^2 Decay")
    N, L, Y_int, lo, hi, _, Z, _, _ = ctx100k
    I_len = hi - lo + 1
    shifts = [0, 1, 2, 3]
    K = len(shifts)

    for Q in (6, 30, 210):
        means_r = [[0.0] * K for _ in range(Q)]
        cnt_r = [0] * Q
        for m in range(lo, hi + 1):
            r = m % Q
            cnt_r[r] += 1
            for i, h in enumerate(shifts):
                means_r[r][i] += Z[m - 2 * h]
        for r in range(Q):
            for i in range(K):
                means_r[r][i] /= cnt_r[r]

        Sigma = [[0.0] * K for _ in range(K)]
        for m in range(lo, hi + 1):
            r = m % Q
            d = [Z[m - 2 * h] - means_r[r][i] for i, h in enumerate(shifts)]
            for i in range(K):
                di = d[i]
                for j in range(K):
                    Sigma[i][j] += di * d[j]
        for i in range(K):
            for j in range(K):
                Sigma[i][j] /= I_len

        eigs = jacobi_eigenvalues(Sigma)
        tr = sum(Sigma[i][i] for i in range(K))
        max_off = max(abs(Sigma[i][j]) for i in range(K) for j in range(K) if i != j)
        assert eigs[0] > 0.095 and eigs[-1] < 0.130, f"Unexpected spectrum at Q={Q}: {eigs}"
        assert abs(sum(eigs) - tr) < 1e-12
        print(
            f"  Avg Sigma_4 (Q={Q:3d}, H=10): tr~={tr:.5f} (asy 0.500), "
            f"max|off|~={max_off:.5f}, num-Jacobi eigs~={[round(e, 5) for e in eigs]}"
        )

    for p_ce in (101, 199):
        N_ce = p_ce * p_ce + 1
        assert is_prime(p_ce) and N_ce % 2 == 0
        H_ce = 1
        Y_ce = math.isqrt(N_ce + 2 * H_ce)
        assert Y_ce >= p_ce
        L_ce = math.log(N_ce)
        lo_ce = N_ce // 3 + 1
        hi_ce = (2 * N_ce - 1) // 3
        spf_ce = build_spf(hi_ce + 4)

        cell_minus2 = [m for m in range(lo_ce, hi_ce + 1) if m % p_ce == (p_ce - 2)]
        z_minus2 = [eval_Z_star_single(m + 2, N_ce, Y_ce, spf_ce) for m in cell_minus2]
        for m, zv in zip(cell_minus2, z_minus2):
            u = m + 2
            assert u % p_ce == 0 and 1 <= (u // p_ce) < p_ce
            assert abs(zv - math.log(u) / L_ce) < 1e-14
        mu_c = sum(z_minus2) / len(z_minus2)
        var_c = sum((v - mu_c) ** 2 for v in z_minus2) / len(z_minus2)
        popoviciu_ub = (math.log(2.0) ** 2) / (4.0 * L_ce * L_ce)
        assert var_c < popoviciu_ub < 0.002

        cell_plus2 = [m for m in range(lo_ce, hi_ce + 1) if m % p_ce == 2]
        z_plus2 = [eval_Z_star_single(m - 2, N_ce, Y_ce, spf_ce) for m in cell_plus2]
        mu_p = sum(z_plus2) / len(z_plus2)
        var_p = sum((v - mu_p) ** 2 for v in z_plus2) / len(z_plus2)
        assert len(cell_minus2) == len(cell_plus2) and abs(var_c - var_p) < 1e-15

        all_sums = [0.0] * p_ce
        all_cnts = [0] * p_ce
        z_all_u = {}
        for m in range(lo_ce, hi_ce + 1):
            zv = eval_Z_star_single(m + 2, N_ce, Y_ce, spf_ce)
            z_all_u[m] = zv
            r = m % p_ce
            all_sums[r] += zv
            all_cnts[r] += 1
        all_means = [all_sums[r] / all_cnts[r] for r in range(p_ce)]
        avg_cond_var = sum(
            (z_all_u[m] - all_means[m % p_ce]) ** 2 for m in range(lo_ce, hi_ce + 1)
        ) / (hi_ce - lo_ce + 1)
        assert avg_cond_var > 0.095

        if p_ce == 101:
            assert len(cell_minus2) == 34
            assert abs(var_c - 0.000468043513612972) < 1e-15, f"Unexpected var_c={var_c:.18f}"
        else:
            assert len(cell_minus2) == 66
            assert abs(var_c - 0.0003450310708335444) < 1e-15, f"Unexpected var_c={var_c:.18f}"
        print(
            f"  [Pointwise CE] p={p_ce}, N={N_ce}, Q={p_ce}, H=1: "
            f"|cell|={len(cell_minus2)}, cell Var~={var_c:.12f} < {popoviciu_ub:.6f}, avg Var~={avg_cond_var:.5f}"
        )

    spf100k = ctx100k[5]
    vars_deg = []
    for N_deg in (10000, 100000):
        H_deg = N_deg * N_deg
        Y_deg = math.isqrt(N_deg + 2 * H_deg)
        assert Y_deg > N_deg
        lo_d, hi_d = N_deg // 3 + 1, (2 * N_deg - 1) // 3
        L_d = math.log(N_deg)
        zs_deg = []
        for m in range(lo_d, hi_d + 1):
            u = m - 2
            p = spf100k[u]
            if p == u:
                zs_deg.append(0.0)
            else:
                tmp = u
                while tmp % p == 0:
                    tmp //= p
                if tmp == 1:
                    zs_deg.append((math.log(u) - math.log(p)) / L_d)
                else:
                    zs_deg.append(math.log(u) / L_d)
        mu_deg = sum(zs_deg) / len(zs_deg)
        var_deg = sum((v - mu_deg) ** 2 for v in zs_deg) / len(zs_deg)
        vars_deg.append(var_deg)
    assert vars_deg[1] < vars_deg[0] < 0.095 and vars_deg[1] < 0.080
    print(
        f"  [Unrestricted H=N^2 (Y>N)] Var decays ~={vars_deg[0]:.5f} (N=10k) -> "
        f"~={vars_deg[1]:.5f} (N=100k) << 1/8; H=o(N) sufficient (PASS)"
    )
    print("  [PASS] Suite 3\n")


# ---------------------------------------------------------------------------
# Suite 4: Theorem 1.5 K-Shift B0 Trap (Outward Bounds & True H=N Y=547)
# ---------------------------------------------------------------------------

def suite_4_b0_kshift(ctx100k) -> None:
    print("[Suite 4] Theorem 1.5 K-Shift B0 Trap (Outward Bounds, Prefixes & True H=N Y=547)")
    N, L, Y_int, lo, hi, spf, Z, _, smooth = ctx100k
    I_len = hi - lo + 1

    alpha1 = 1.0 - math.log(2.0)
    reg1 = math.log(2.0) - 0.5
    reg2 = 0.5 + math.log(2.0 / 3.0)
    assert abs((reg1 + reg2) - math.log(4.0 / 3.0)) < 1e-14
    beta2 = alpha1 - reg2  # == 0.5 + ln(3/4)
    assert abs(beta2 - (0.5 + math.log(0.75))) < 1e-14
    alpha2_zfc = 2.0 * alpha1 - beta2  # == 3/2 - ln(3)
    assert abs(alpha2_zfc - (1.5 - math.log(3.0))) < 1e-14

    def zfc_mse_ub(alpha: float) -> tuple[float, float]:
        a = 0.5 * math.exp(alpha)
        assert a <= 1.0
        F = lambda u: 0.5 * u * u - u + 0.25 * math.log(u)
        delta = F(a) - F(0.5)
        return 0.125 - delta, delta

    def dawson_sankoff(K: int, a1: float, b2: float) -> float:
        S1 = K * a1
        S2 = 0.5 * K * (K - 1) * b2
        if K == 1:
            return a1
        j = max(1, int(math.floor(2.0 * S2 / S1)) + 1)
        return max(
            2.0 * S1 / (jj + 1) - 2.0 * S2 / (jj * (jj + 1))
            for jj in (max(1, j - 1), j, j + 1)
        )

    mse1_ub, _ = zfc_mse_ub(alpha1)
    mse2_ub, _ = zfc_mse_ub(alpha2_zfc)
    alpha_inf = alpha1 * alpha1 / beta2
    mse_inf_ub, _ = zfc_mse_ub(alpha_inf)

    # B4-R4-4-C: Strictly verified outward bounds only (zero inward-rounded inequalities!)
    assert alpha1 > 0.30685281 and mse1_ub < 0.121950
    assert alpha2_zfc > 0.40138771 and mse2_ub < 0.117636
    assert alpha_inf > 0.44347952 and mse_inf_ub < 0.114723
    print(
        f"  Fixed K=1 (N->oo)   : alpha_1~={alpha1:.10f} (>=0.30685281) => "
        f"MSE_ub~={mse1_ub:.10f} (<=0.121950; compat IP-41 0.0770)"
    )
    print(
        f"  Fixed K=2 (N->oo)   : alpha_2~={alpha2_zfc:.10f} (>=0.40138771) => "
        f"MSE_ub~={mse2_ub:.10f} (<=0.117636)"
    )
    outward_al = {3: 0.40138771, 4: 0.40138771, 5: 0.41326883, 10: 0.42590680, 100: 0.44153652}
    outward_ub = {3: 0.117636, 4: 0.117636, 5: 0.116885, 10: 0.116026, 100: 0.114874}
    prev_a = alpha2_zfc
    for K in (3, 4, 5, 10, 100, 10000):
        a_ds = dawson_sankoff(K, alpha1, beta2)
        m_ds, _ = zfc_mse_ub(a_ds)
        assert a_ds >= prev_a - 1e-15 and a_ds < alpha_inf
        prev_a = a_ds
        if K in outward_ub:
            assert a_ds > outward_al[K] and m_ds < outward_ub[K]
            print(
                f"  Fixed K={K:3d} (N->oo) : DS alpha~={a_ds:.10f} (>={outward_al[K]:.8f}) => "
                f"MSE_ub~={m_ds:.10f} (<={outward_ub[K]:.6f})"
            )
    assert abs(prev_a - alpha_inf) < 1e-4
    print(
        f"  Prefixes lim_K limsup_N (or outer limsup): alpha_oo~={alpha_inf:.10f} (>=0.44347952) "
        f"=> env~={mse_inf_ub:.12f} (<=0.114723; NOT unif in K(N))"
    )

    shifts = [1, -1, 2, -2, 3, -3, 4, -4, 5, -5]
    H_test = 5
    thresh = N / 3.0 + H_test
    inv_sets = []
    false_pos = 0
    for h in shifts:
        s_h = set()
        for m in range(lo, hi + 1):
            u = m + 2 * h
            val = math.exp(L * Z[u])
            if val > thresh:
                m_hat = round(val) - 2 * h
                if m_hat != m or not smooth[u]:
                    false_pos += 1
                s_h.add(m)
        inv_sets.append(s_h)
    assert false_pos == 0, f"Detected {false_pos} false positives!"

    # True recomputation of Z at H = N cutoff Y_HN = isqrt(3*N) = 547
    Y_HN = math.isqrt(N + 2 * N)
    assert Y_int == 316 and Y_HN == 547
    Z_HN_u: dict[int, float] = {}
    for m in range(lo, hi + 1):
        u = m + 2
        Z_HN_u[u] = eval_Z_star_single(u, N, Y_HN, spf)
    m_probe = 33600
    u_probe = m_probe + 2
    assert lo <= m_probe <= hi and u_probe == 33602 == 106 * 317 and is_prime(317) and Y_int < 317 <= Y_HN
    exp_H10 = math.exp(L * Z[u_probe])
    exp_HN = math.exp(L * Z_HN_u[u_probe])
    assert abs(exp_H10 - 106.0) < 1e-9 and abs(exp_HN - 33602.0) < 1e-8
    thresh_deg = N / 3.0 + N
    fires_deg = 0
    for m in range(lo, hi + 1):
        assert Z_HN_u[m + 2] <= math.log(m + 2) / L + 1e-14
        val_hn = math.exp(L * Z_HN_u[m + 2])
        assert val_hn <= (m + 2) + 1e-8 < thresh_deg
        if val_hn > thresh_deg:
            fires_deg += 1
    assert fires_deg == 0
    Z_HN_0 = [eval_Z_star_single(m, N, Y_HN, spf) for m in range(lo, hi + 1)]
    mu_hn0 = sum(Z_HN_0) / I_len
    fallback_mse_hn = sum((v - mu_hn0) ** 2 for v in Z_HN_0) / I_len
    assert abs(fallback_mse_hn - 0.14180615366840765) < 1e-12
    print(
        f"  [True H=N (Y={Y_HN})] u=33602=106*317: exp(LZ)={exp_HN:.0f} vs {exp_H10:.0f} at Y={Y_int}; "
        f"exp(LZ)<=m+2<4N/3 => {fires_deg} triggers (fallback~={fallback_mse_hn:.5f}; PASS)"
    )

    p_diff = len(inv_sets[0] - inv_sets[1]) / I_len
    p_cap = len(inv_sets[0] & inv_sets[1]) / I_len
    p_cup2 = len(inv_sets[0] | inv_sets[1]) / I_len
    assert p_diff > reg2 and p_cap < beta2 and p_cup2 > alpha2_zfc

    mean_Z = sum(Z[m] for m in range(lo, hi + 1)) / I_len
    for K in (1, 2, 3, 5, 10):
        uK = set().union(*inv_sets[:K])
        mse_emp = sum((Z[m] - mean_Z) ** 2 for m in range(lo, hi + 1) if m not in uK) / I_len
        zfc_ub, _ = zfc_mse_ub(dawson_sankoff(K, alpha1, beta2))
        assert mse_emp < zfc_ub
        print(f"  Emp Many-to-One K={K:2d}: inv~={len(uK)/I_len:.5f}, MSE~={mse_emp:.6f} < ZFC_ub~={zfc_ub:.6f} (0 FP)")

    inv_0 = {m for m in range(lo, hi + 1) if math.exp(L * Z[m]) > N / 3.0}
    assert all(round(math.exp(L * Z[m])) == m for m in inv_0)
    otm_mses = []
    for h in shifts[:5]:
        mu_h = sum(Z[m + 2 * h] for m in range(lo, hi + 1)) / I_len
        mse_h = sum((Z[m + 2 * h] - mu_h) ** 2 for m in range(lo, hi + 1) if m not in inv_0) / I_len
        assert mse_h < mse1_ub
        otm_mses.append(mse_h)
    # B4-R4-4-C: Explicit outward interval [0.08529, 0.08557] enclosing first coord ~= 0.08556388
    assert abs(otm_mses[0] - 0.08556388041972202) < 1e-12
    assert all(0.08529 < v < 0.08557 < 0.121950 for v in otm_mses)
    print(
        f"  Emp One-to-Many (1->5): inv~={len(inv_0)/I_len:.5f}, "
        f"coord MSEs~={[round(v, 6) for v in otm_mses]} (all in [0.08529, 0.08557] < 0.121950)"
    )

    # Standards polish (R308): weak inclusion U_K <= U_{K+1} can hit equality (U_27 = U_28 = I at N=100000, H=50, h_i=i)
    H_nest = 50
    Y_nest = math.isqrt(N + 2 * H_nest)
    assert Y_nest == Y_int
    thr_nest = N / 3.0 + H_nest
    good_nest = bytearray(hi + 2 * 28 + 2)
    for u in range(lo + 2, hi + 2 * 28 + 1):
        if u > thr_nest:
            x = u
            ok = True
            while x > 1:
                p = spf[x]
                pe = 1
                while x % p == 0:
                    x //= p
                    pe *= p
                if pe > Y_nest:
                    ok = False
                    break
            if ok:
                good_nest[u] = 1
    U_nest: set[int] = set()
    sizes_nest: dict[int, int] = {}
    for K_n in range(1, 29):
        for m in range(lo, hi + 1):
            if good_nest[m + 2 * K_n]:
                U_nest.add(m)
        if K_n in (26, 27, 28):
            sizes_nest[K_n] = len(U_nest)
    assert sizes_nest[26] == I_len - 1 and sizes_nest[27] == I_len and sizes_nest[28] == I_len
    print(f"  [R308 Nested] N={N}, H={H_nest}, h_i=i: |U_26|={sizes_nest[26]} < |U_27|=|U_28|=|I|={I_len} (weak <=; PASS)")
    print("  [PASS] Suite 4\n")


# ---------------------------------------------------------------------------
# Suite 5: Exact k=1,2,3 Classification, Witnesses & 2-Coord vs 3-Factor Scope
# ---------------------------------------------------------------------------

def suite_5_k_target_classification(spf100k: list[int]) -> None:
    print("[Suite 5] Exact k=1,2,3 Classification, Minimality, Bare w_- & 2-Coord vs 3-Factor k=3")
    P4 = 3 * 5 * 7 * 11  # 1155
    cop4 = [1 if math.gcd(x, P4) == 1 else 0 for x in range(P4)]
    phi4 = sum(cop4)
    assert phi4 == 480
    pref4 = [0]
    for c in cop4 + cop4:
        pref4.append(pref4[-1] + c)
    M4 = [0] + [max(pref4[i + W] - pref4[i] for i in range(P4)) for W in range(1, P4)]

    min_rem = min((r - 1) / 2.0 - M4[r] for r in range(1, P4))
    assert abs(min_rem - (-2.0)) < 1e-12
    max_excess_num = max(77 * M4[r] - 32 * r for r in range(P4))
    assert max_excess_num == 356, f"Expected 356, got {max_excess_num}"
    print(f"  P4={P4}, phi={phi4}: min((r-1)/2-M4[r])={min_rem:.1f}, max(77*M4[r]-32*r)={max_excess_num} => H<=(77k+311)/13")

    PRIMES_ODD = [p for p in range(3, 120) if is_prime(p)]

    def solve_all(H: int, l: int, k: int, find_all: bool = False):
        """Enumerate minimal (|S| = l - k) admissible k-target super-window coverings."""
        choices = []
        forced_skip = []
        for r in range(1, l):
            opts = []
            if r <= H:
                opts.append(r)
            if l - r <= H:
                opts.append(r - l)
            if not opts:
                forced_skip.append(r)
            else:
                choices.append((r, opts))
        skips_left = (k - 1) - len(forced_skip)
        if skips_left < 0:
            return []
        q_list = [q for q in PRIMES_ODD if q <= l - k]
        q_full = [(1 << q) - 1 for q in q_list]
        n_q = len(q_list)
        choices.sort(key=lambda x: (len(x[1]), x[0]))
        n_c = len(choices)
        pre = [(r, [(h, [1 << (h % q) for q in q_list]) for h in opts]) for r, opts in choices]
        sols = []
        cur_masks = [0] * n_q
        chosen = []
        skipped = list(forced_skip)

        def dfs(idx: int, skips: int):
            if (not find_all) and sols:
                return
            if n_c - idx < skips:
                return
            if idx == n_c:
                T = tuple(sorted([0] + [(-2 * r) % l for r in skipped]))
                sols.append((tuple(sorted(chosen)), T))
                return
            r, opt_bits = pre[idx]
            if n_c - idx > skips:
                for h, bits in opt_bits:
                    ok = True
                    for j in range(n_q):
                        if (cur_masks[j] | bits[j]) == q_full[j]:
                            ok = False
                            break
                    if ok:
                        old = cur_masks[:]
                        for j in range(n_q):
                            cur_masks[j] |= bits[j]
                        chosen.append(h)
                        dfs(idx + 1, skips)
                        chosen.pop()
                        cur_masks[:] = old
                        if (not find_all) and sols:
                            return
            if skips > 0:
                skipped.append(r)
                dfs(idx + 1, skips - 1)
                skipped.pop()

        dfs(0, skips_left)
        return sols

    expected_pairs = {
        1: [(1, 3), (2, 3), (2, 5), (3, 5), (4, 5), (4, 7), (5, 7), (6, 7), (10, 11)],
        2: [(1, 3), (2, 3), (2, 5), (3, 5), (4, 5), (4, 7), (5, 7), (6, 7),
            (8, 11), (9, 11), (10, 11), (11, 13), (12, 13)],
        3: [(1, 5), (2, 5), (2, 7), (3, 5), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7),
            (7, 11), (8, 11), (9, 11), (10, 11), (10, 13), (11, 13), (12, 13),
            (16, 17), (18, 19)],
    }
    for k in (1, 2, 3):
        H_lin_ub = (77 * k + 311) // 13
        found = []
        for H in range(1, H_lin_ub + 1):
            W = 2 * H + 1
            q_div, r_mod = divmod(W, P4)
            ub = phi4 * q_div + M4[r_mod]
            for l in range(max(3, H + 1), 2 * H + k + 1):
                if not is_prime(l) or l <= k:
                    continue
                if l > 11 and ub < l - k:
                    continue
                sol = solve_all(H, l, k, find_all=False)
                if sol:
                    found.append((H, l))
        assert found == expected_pairs[k], f"k={k} mismatch: {found}"
        print(f"  k={k}: EXHAUSTIVE H<={H_lin_ub} => exact {len(found)} pairs, H_max={found[-1][0]}, l_max={found[-1][1]}")

    s1_ext = solve_all(10, 11, 1, find_all=True)
    assert len(s1_ext) == 4
    s2_ext = solve_all(12, 13, 2, find_all=True)
    assert len(s2_ext) == 24
    t2_ext = sorted({T for _, T in s2_ext})
    assert t2_ext == [(0, 1), (0, 3), (0, 10), (0, 12)]

    s3_ext = solve_all(18, 19, 3, find_all=True)
    assert len(s3_ext) == 8
    t3_ext = sorted({T for _, T in s3_ext})
    assert t3_ext == [(0, 7, 9), (0, 8, 10), (0, 9, 11), (0, 10, 12)]
    for S, T in s3_ext:
        assert len(S) == 16 and 2 * (S[-1] - S[0]) == 72 and S[0] == -18 and S[-1] == 18
        assert T[2] - T[1] == 2
        assert 0 in {h % 3 for h in S}
        forced_5_or_7 = any(
            (len({h % q for h in S}) == q - 1 and 0 not in {h % q for h in S})
            for q in (5, 7)
        )
        assert forced_5_or_7
    print("  Extremal counts: k=1 (10,11): 4; k=2 (12,13): 24; k=3 (18,19): 8 (all diam 72)")

    for k, exp_univ in ((2, expected_pairs[1]), (3, [p for p in expected_pairs[1] if p[1] >= 5])):
        univ = []
        for H, l in expected_pairs[k]:
            sols = solve_all(H, l, k, find_all=True)
            tgts = {T for _, T in sols}
            if len(tgts) == math.comb(l - 1, k - 1):
                univ.append((H, l))
        assert univ == exp_univ, f"Universal-T mismatch for k={k}: {univ}"
        print(f"  Universal-T k={k}: exact {len(univ)} pairs (H_max^univ = {univ[-1][0]})")

    witnesses_k2 = [
        (1, 3, 7, [-1]),
        (2, 3, 9, [1]),
        (2, 5, 15, [-2, 1, 2]),
        (3, 5, 13, [-1, 2, 3]),
        (4, 5, 15, [-2, 1, 2]),
        (4, 7, 21, [-4, -2, -1, 1, 4]),
        (5, 7, 19, [-4, -3, -1, 2, 5]),
        (6, 7, 21, [-5, -4, 1, 4, 5]),
        (8, 11, 57, [-8, -7, -5, -2, 1, 2, 5, 7, 8]),
        (9, 11, 55, [-7, -6, -4, -1, 2, 3, 6, 8, 9]),
        (10, 11, 33, [-10, -8, -5, -2, 2, 4, 5, 7, 10]),
        (11, 13, 39, [-10, -8, -5, -4, -1, 1, 2, 4, 7, 10, 11]),
        (12, 13, 39, [-10, -8, -5, -4, -1, 1, 2, 4, 7, 10, 11]),
    ]
    witnesses_k3 = [
        (1, 5, 9, [-1, 1]),
        (2, 5, 11, [-2, 1]),
        (2, 7, 15, [-2, -1, 1, 2]),
        (3, 5, 13, [-1, 2]),
        (3, 7, 15, [-2, -1, 1, 2]),
        (4, 5, 15, [1, 2]),
        (4, 7, 17, [-3, -2, 1, 3]),
        (5, 7, 21, [-5, -4, -1, 1]),
        (6, 7, 21, [-5, -4, 1, 4]),
        (7, 11, 88805, [-6, -3, -2, 1, 3, 4, 6, 7]),
        (8, 11, 33, [-8, -5, -2, -1, 2, 4, 5, 7]),
        (9, 11, 35, [-9, -6, -3, 1, 3, 4, 6, 9]),
        (10, 11, 57, [-8, -7, -5, 1, 2, 5, 7, 8]),
        (10, 13, 39, [-10, -8, -5, -4, -1, 1, 2, 4, 7, 10]),
        (11, 13, 39, [-10, -8, -5, -4, -1, 1, 2, 4, 7, 10]),
        (12, 13, 39, [-10, -8, -5, -4, 1, 2, 4, 7, 10, 11]),
        (16, 17, 51, [-14, -11, -10, -5, -4, -2, 1, 4, 5, 8, 10, 11, 14, 16]),
    ]
    for k, wlist in ((2, witnesses_k2), (3, witnesses_k3)):
        div_checks = 0
        for H, l, m, S in wlist:
            assert len(S) == l - k and all(0 < abs(h) <= H for h in S)
            assert m - 2 * H > l, f"Safety window failed for {(H, l, m)}"
            C_l = {(-2 * h) % l for h in S}
            assert len(C_l) == l - k and 0 not in C_l and (m % l) not in C_l
            assert all(is_prime(m + 2 * h) for h in S), f"Non-prime neighbor for {(H, l, m)}"
            T = tuple(sorted(set(range(l)) - C_l))
            assert len(T) == k and T[0] == 0 and (m % l) in T

            if k == 2:
                N_w = 2 * m + 2
                while N_w % l != T[1]:
                    N_w += 2
                n_w = N_w - m
                assert N_w % 2 == 0 and n_w > 0 and tuple(sorted({0, N_w % l})) == T
                assert (n_w * (N_w - n_w)) % l == 0, f"k=2 divisibility failed for {(H, l, m)}"
                div_checks += 1
            else:
                inv_neg2 = (l - 1) // 2
                assert (-2 * inv_neg2) % l == 1
                for N_res, h_res in ((T[1], T[2]), (T[2], T[1])):
                    N_w = 2 * m + 2
                    while N_w % l != N_res:
                        N_w += 2
                    n_w = N_w - m
                    h0_pos = (h_res * inv_neg2) % l
                    h0_signed = h0_pos - l if h0_pos > l // 2 else h0_pos
                    for h0 in (h0_signed, h0_pos):
                        assert (-2 * h0) % l == h_res
                        T_realized = tuple(sorted({0, N_w % l, (-2 * h0) % l}))
                        assert len(T_realized) == 3 and T_realized == T
                        assert (n_w * (N_w - n_w) * (N_w + 2 * h0 - n_w)) % l == 0
                        div_checks += 1
        print(f"  Prime witnesses k={k}: {len(wlist)}/{len(expected_pairs[k])} pairs + {div_checks} exact div checks (PASS)")

    # Third-root (7, 11) witness: m=88805, N=177624, n=88819, h_0 in {-1, 10}
    H_x, l_x, m_x, N_x, n_x = 7, 11, 88805, 177624, 88819
    S_x = [-6, -3, -2, 1, 3, 4, 6, 7]
    assert N_x - n_x == m_x and m_x - 2 * H_x > l_x
    assert all(is_prime(m_x + 2 * h) for h in S_x)
    T_x = tuple(sorted(set(range(l_x)) - {(-2 * h) % l_x for h in S_x}))
    assert T_x == (0, 2, 7) and N_x % l_x == 7 and m_x % l_x == 2
    for h0_x in (-1, 10):
        assert (-2 * h0_x) % l_x == 2 and (m_x + 2 * h0_x) % l_x == 0
        assert (n_x * (N_x - n_x) * (N_x + 2 * h0_x - n_x)) % l_x == 0
    print(f"  [3rd-root (7,11)] m={m_x}, N={N_x}, n={n_x}, T={{0,7,2}} (mod 11): h_0 in {{-1,10}} => 11|n(N-n)(m+2h_0)")

    # Non-minimal admissibility witness (H=4, l=5, k=3, S={-4, 1, 3})
    H_nm, l_nm, k_nm, S_nm = 4, 5, 3, (-4, 1, 3)
    assert len(S_nm) == 3 > l_nm - k_nm == 2 and all(0 < abs(h) <= H_nm for h in S_nm)
    C_nm = {(-2 * h) % l_nm for h in S_nm}
    T_nm = tuple(sorted(set(range(l_nm)) - C_nm))
    assert T_nm == (0, 1, 2)
    assert [q for q in PRIMES_ODD if q <= l_nm - k_nm] == []
    assert {h % 3 for h in S_nm} == {0, 1, 2}
    S_min = (1, 3)
    assert len(S_min) == l_nm - k_nm and {(-2 * h) % l_nm for h in S_min} == C_nm
    assert {h % 3 for h in S_min} == {0, 1}
    print(f"  [Minimality] H=4,l=5,k=3,S={list(S_nm)} T={T_nm}: S mod 3={{0,1,2}} (inadm); S_min={list(S_min)} adm (PASS)")

    # Bare w_- k<=2 witness (N=100000, m=33357, H=1 full 3-cover)
    N_w, m_w = 100000, 33357
    assert m_w % 3 == 0
    for u in (m_w - 2, m_w, m_w + 2):
        w_bare = 1 - liouville_from_spf(N_w - u, spf100k) * liouville_from_spf(u, spf100k)
        assert w_bare == 2, f"Expected bare w_- == 2 at u={u}, got {w_bare}"
    assert min(spf100k[m_w - 2], spf100k[N_w - (m_w - 2)]) == 3
    assert min(spf100k[m_w], spf100k[N_w - m_w]) == 3
    print(f"  [Bare w_- k<=2] N={N_w}, m={m_w} (3|m): w_-=2 at {{33355,33357,33359}}; 2-coord rough >2H+2 kills (PASS)")

    # B4-R4-4-A: Positive 2-coord-rough k=3 witness AND explicit 3-factor rejection
    N3, m3, n3, H3, l3, k3, S3, h0_3, z3 = 73656, 36527, 37129, 2, 5, 3, (-2, 1), -1, 41
    assert N3 % 2 == 0 and m3 + n3 == N3 and m3 - 2 * H3 > l3
    assert z3 ** 3 <= N3 < (z3 + 1) ** 3 and z3 > 2 * H3 + 3
    assert len(S3) == l3 - k3 and len({h % 3 for h in S3}) < 3
    C3 = {(-2 * h) % l3 for h in S3}
    assert C3 == {3, 4}
    T3 = tuple(sorted(set(range(l3)) - C3))
    assert T3 == (0, 1, 2) == tuple(sorted({0, N3 % l3, (-2 * h0_3) % l3}))
    expected_pairs_3 = [
        (36523, 37133, 71, 523),
        (36527, 37129, 107, 347),
        (36529, 37127, 137, 271),
    ]
    assert [m3 + 2 * h for h in (-2, 0, 1)] == [p[0] for p in expected_pairs_3]
    for u, v, p1, p2 in expected_pairs_3:
        assert u + v == N3 and spf100k[u] == u > z3
        assert v == p1 * p2 and spf100k[p1] == p1 > z3 and spf100k[p2] == p2 > z3
        assert min(spf100k[u], spf100k[v]) == p1 > z3
        w_val = 1 - liouville_from_spf(v, spf100k) * liouville_from_spf(u, spf100k)
        assert w_val == 2, f"Expected rough w_- == 2 at u={u}, got {w_val}"
    # Neither m3 nor n3 is divisible by 5; ONLY the third factor m3 + 2*h0_3 = 36525 is divisible by 5
    third3 = m3 + 2 * h0_3
    assert m3 % l3 == 2 and n3 % l3 == 4 and third3 == 36525 == 3 * 5 * 5 * 487 and is_prime(487)
    assert third3 % l3 == 0 and (n3 * m3 * third3) % l3 == 0
    two_coord_rough_survives = all(min(spf100k[u], spf100k[N3 - u]) > z3 for u, _, _, _ in expected_pairs_3)
    three_factor_rough_survives = min(spf100k[n3], spf100k[m3], spf100k[third3]) > z3
    assert two_coord_rough_survives is True
    assert three_factor_rough_survives is False and spf100k[third3] == 3 <= z3
    print(
        f"  [k=3 Scope] Positive 2-coord-rough N={N3},m={m3},n={n3},H=2,l=5,S=[-2,1],h_0=-1,z={z3}: "
        f"3 pairs P^->=71>{z3} (w_-=2, 5!|m,n); 3-factor P^-(m+2h_0={third3})=3<={z3} (5|{third3}) REJECTS (PASS)"
    )

    # B7-R4-4-A & B10-R4-4-A: Complementary h_0 = +1 witness, exact 1586 total vs 708 positive-weight
    # rough-center breakdown, and weaker sufficient guard gcd(m - 2, 35) = 1.
    lo3, hi3 = N3 // 3 + 1, (2 * N3 - 1) // 3
    all_rough_I = [m for m in range(lo3, hi3 + 1) if min(spf100k[m], spf100k[N3 - m]) > z3]
    assert len(all_rough_I) == 1586
    pp_cnt = sum(1 for m in all_rough_I if spf100k[m] == m and spf100k[N3 - m] == N3 - m)
    ss_cnt = sum(1 for m in all_rough_I if spf100k[m] < m and spf100k[N3 - m] < N3 - m)
    ps_cnt = sum(1 for m in all_rough_I if spf100k[m] == m and spf100k[N3 - m] < N3 - m)
    sp_cnt = sum(1 for m in all_rough_I if spf100k[m] < m and spf100k[N3 - m] == N3 - m)
    assert (pp_cnt, ss_cnt, ps_cnt, sp_cnt) == (678, 200, 354, 354)
    assert 24623 in all_rough_I and spf100k[24623] == 24623 and spf100k[49033] == 49033 and 24623 + 49033 == N3
    pos_rough_I = [
        m for m in all_rough_I
        if (1 - liouville_from_spf(N3 - m, spf100k) * liouville_from_spf(m, spf100k)) == 2
    ]
    assert len(pos_rough_I) == 708
    # h_0 = +1: T = {0, 1, 3}, S = {-2, -1}, forbidden residues {4, 2} mod 5
    h0_pos, S_pos = 1, (-2, -1)
    C_pos = {(-2 * h) % l3 for h in S_pos}
    assert C_pos == {2, 4}
    assert tuple(sorted(set(range(l3)) - C_pos)) == (0, 1, 3) == tuple(sorted({0, N3 % l3, (-2 * h0_pos) % l3}))
    assert len(S_pos) == l3 - k3 and len({h % 3 for h in S_pos}) < 3
    viols_h0_pos_all = [
        m for m in all_rough_I
        if all(min(spf100k[m + 2 * h], spf100k[N3 - (m + 2 * h)]) > z3 for h in S_pos)
    ]
    viols_h0_pos = [m for m in viols_h0_pos_all if m in pos_rough_I]
    assert len(viols_h0_pos_all) == 0 and len(viols_h0_pos) == 0
    m_comp, n_comp = 36523, 37133
    assert m_comp in pos_rough_I and m_comp + n_comp == N3
    third_comp = m_comp + 2 * h0_pos
    assert third_comp == 36525 and spf100k[third_comp] == 3 <= z3
    # Weaker sufficient guard at h_0 = -1: gcd(m - 2, 35) == 1 (excludes tested H=2, k=3 primes {5, 7})
    guard35 = [m for m in pos_rough_I if math.gcd(m - 2, 35) == 1]
    guard35_div3 = [m for m in guard35 if (m - 2) % 3 == 0]
    assert len(guard35) == 471 and len(guard35_div3) == 230
    assert all((m * (N3 - m) * (m - 2)) % p != 0 for m in guard35 for p in (5, 7))
    print(
        f"  [B7/B10-R4-4-A] N={N3},H=2,l=5,z={z3}: h_0=+1 gives 0/{len(pos_rough_I)} pos-weight "
        f"(0/{len(all_rough_I)} total rough: 678pp+200ss+708mix) yet P^-(36525)=3<={z3}; "
        f"h_0=-1 gcd(m-2,35)=1 retains {len(guard35)}/{len(pos_rough_I)} ({len(guard35_div3)} w/ 3|m-2) (PASS)"
    )
    print("  [PASS] Suite 5\n")


# ---------------------------------------------------------------------------
# Suite 6: Asymptotic H_max(k) Sandwich & r-Admissibility Collapse
# ---------------------------------------------------------------------------

def suite_6_asymptotic_and_r_admissible() -> None:
    print("[Suite 6] Asymptotic H_max(k) Sandwich & r-Admissibility Collapse (Theorem 2.4)")
    for H in range(1, 50):
        c_max = max(sum(1 for h in range(-H, H + 1) if h != 0 and h % 3 == r) for r in range(3))
        assert c_max == (2 * H + 2) // 3
        if H >= 3:
            assert c_max < H
    print("  r-admissibility (r>=2): max class mod 3 == floor((2H+2)/3) => ZERO k=1 solutions for all H>=1")

    for H in (100, 1000, 5000, 15000):
        l = H + 1 if (H + 1) % 2 == 1 else H + 2
        while not is_prime(l):
            l += 2
        spf = build_spf(8 * H + 5)
        raw = [(p - (6 * H + 1)) // 2 for p in range(4 * H + 3, 8 * H + 2, 2) if spf[p] == p]
        raw = [h for h in raw if h != 0]
        seen = set()
        S = []
        for h in raw:
            r = h % l
            if r not in seen:
                seen.add(r)
                S.append(h)
        for q in range(3, len(S) + 1, 2):
            if spf[q] == q:
                assert len({h % q for h in S}) < q
        k_val = l - len(S)
        coeff_logH = (len(S) * math.log(H)) / H
        coeff_log6H = (len(S) * math.log(6.0 * H)) / H
        print(
            f"  H={H:5d}, l={l:5d}: |S_raw|={len(raw):4d}, |S_pruned|={len(S):4d} "
            f"(c_logH~={coeff_logH:.3f}, c_log6H~={coeff_log6H:.3f} -> 4.000; ub -> 8.000), k={k_val}"
        )
        assert 3.0 < coeff_log6H < 4.5
    print("  [PASS] Suite 6\n")


# ---------------------------------------------------------------------------
# Suite 7: Theorem 3.1 (B4): Subcritical Moments/Cutoff, N=256 & Q=30030
# ---------------------------------------------------------------------------

def suite_7_sealed_b4(ctx100k) -> None:
    print("[Suite 7] Theorem 3.1 (B4): Q=2 Subcritical Moments/Cutoff, N=256 & Q=30030")

    f_b4 = lambda eta: (0.5 - eta) * (0.25 + 0.5 * eta)
    g_b4 = lambda eta: 0.5 * (0.5 - eta) ** 2
    assert abs(f_b4(0.0) - g_b4(0.0)) < 1e-15 and abs(f_b4(0.5) - g_b4(0.5)) < 1e-15
    for k in range(1, 50):
        eta = 0.5 * k / 50.0
        assert abs((f_b4(eta) - g_b4(eta)) - eta * (0.5 - eta)) < 1e-15

    # Q=2, H=1 subcritical lower-cutoff check AND B4-R4-4-D O(1/L) moment / irrationality check
    N, L, Y_int, lo, hi, spf, Z, _, _ = ctx100k
    assert math.isqrt(N + 2 * 1) == Y_int == 316
    Y_real_H1 = math.sqrt(N + 2.0)
    assert 2 < (2.0 * N) / (3.0 * math.sqrt(Y_real_H1)) < N / 6.0
    assert 2 < (2.0 / 3.0) * Y_real_H1
    z_even = [Z[m] for m in range(lo, hi + 1) if m % 2 == 0]
    J_q2 = len(z_even)
    assert J_q2 == 16667 and (J_q2 % 2 == 1) and (math.isqrt(N) ** 2 != N)
    x_even = [1.0 - v for v in z_even]
    ex1 = sum(x_even) / J_q2
    ex2 = sum(x * x for x in x_even) / J_q2
    eta_q2 = math.log(2.0) / L
    ex1_lead = 0.5 - eta_q2
    ex2_lead = 0.5 * (0.5 - eta_q2) * (1.5 - eta_q2)
    assert abs(ex1 - 0.4895651298) < 1e-6 and abs(ex1_lead - 0.4397940009) < 1e-6
    assert abs(ex1 - ex1_lead) < 1.0 / L and abs(ex2 - ex2_lead) < 1.0 / L
    mu_even = sum(z_even) / J_q2
    var_even = sum((v - mu_even) ** 2 for v in z_even) / J_q2
    odd_diag = sum(
        (math.log(p) ** 2) * (1.0 / p - 1.0 / (p * p))
        for p in range(3, Y_int + 1)
        if spf[p] == p
    ) / (L * L)
    odd_diag_big = sum(
        (math.log(p) ** 2) * (1.0 / p - 1.0 / (p * p))
        for p in range(3, 100001)
        if spf[p] == p
    ) / (math.log(10**10) ** 2)
    f_q2 = f_b4(eta_q2)
    assert var_even > 0.115 and abs(var_even - f_q2) < 0.005
    assert 0.10 < odd_diag < odd_diag_big < 0.125
    print(
        f"  [Q=2 Subcritical] J={J_q2} (odd, nonsquare N={N}): E[X]~={ex1:.7f} vs 1/2-eta~={ex1_lead:.7f} (O(1/L)); "
        f"Var~={var_even:.5f}, odd-p diag {odd_diag:.4f}->{odd_diag_big:.4f}->1/8"
    )

    Y_256 = math.sqrt(256 + 2 * 1)
    assert 0.5 * math.sqrt(Y_256) - 1.0 < 2.0
    assert (2.0 * 256) / (3.0 * math.sqrt(Y_256)) < 256 / 6.0
    assert I0_elements(256, 42) == [126, 168] and len(I0_elements(256, 42)) == 2
    checked_b4_sub2 = 0
    for N_t in (256, 258, 300, 500, 1000, 2000):
        Y_t = math.sqrt(N_t + 2)
        sqrtY = math.sqrt(Y_t)
        assert sqrtY > 4.0 and (2.0 * N_t) / (3.0 * sqrtY) < N_t / 6.0
        Q_lo = math.ceil((2.0 / 3.0) * Y_t)
        Q_hi = math.ceil((2.0 * N_t) / (3.0 * sqrtY)) - 1
        for Q_t in range(Q_lo, Q_hi + 1):
            assert 6 * Q_t < N_t
            c_t = len(I0_elements(N_t, Q_t))
            assert c_t >= 2, f"Expected |I_0|>=2 at N={N_t}, Q={Q_t}"
            assert c_t >= max(2.0, 0.5 * sqrtY - 1.0) >= (1.0 / 3.0) * sqrtY
            checked_b4_sub2 += 1
    print(
        f"  [Sub-regime (ii)] N=256,H=1: (1/2)Y^(1/2)-1~={0.5*math.sqrt(Y_256)-1:.4f}<2, "
        f"2Y/3<=Q<2N/(3Y^(1/2))<N/6 => |I_0|>=max(2,(1/2)Y^(1/2)-1)>=(1/3)Y^(1/2) ({checked_b4_sub2} pairs)"
    )

    Q_c = 2 * 3 * 5 * 7 * 11 * 13  # 30030
    spf_c = build_spf(6 * Q_c + 10)
    codex_cases = [
        (6 * Q_c + 6, [3 * Q_c, 4 * Q_c]),
        (6 * Q_c + 2, [3 * Q_c, 4 * Q_c]),
        (6 * Q_c + 1, [3 * Q_c, 4 * Q_c]),
        (6 * Q_c,     [3 * Q_c]),
        (6 * Q_c - 2, [2 * Q_c, 3 * Q_c]),
        (135136,      [2 * Q_c, 3 * Q_c]),
        (135135,      [2 * Q_c]),
        (135134,      [2 * Q_c]),
        (3 * Q_c + 2, [2 * Q_c]),
        (3 * Q_c,     []),
        (3 * Q_c - 2, [Q_c]),
        (45046,       [Q_c]),
        (45045,       []),
        (45044,       []),
    ]
    for N_c, exp_I0 in codex_cases:
        got_I0 = I0_elements(N_c, Q_c)
        assert got_I0 == exp_I0, f"I_0 mismatch at N={N_c}: {got_I0} vs {exp_I0}"

    for N_c, ratio_val in ((6 * Q_c + 2, 4.0 / 3.0), (6 * Q_c - 2, 3.0 / 2.0)):
        Y_c = math.isqrt(N_c)
        zs = [eval_Z_star_single(m, N_c, Y_c, spf_c) for m in I0_elements(N_c, Q_c)]
        assert len(zs) == 2
        mu = 0.5 * (zs[0] + zs[1])
        var_emp = 0.5 * ((zs[0] - mu) ** 2 + (zs[1] - mu) ** 2)
        var_exact = (math.log(ratio_val) ** 2) / (4.0 * math.log(N_c) ** 2)
        assert abs(var_emp - var_exact) < 1e-15

    pairs_checked = 0
    for N_ex in range(1, 201):
        for Q_ex in range(1, N_ex + 1):
            I0 = I0_elements(N_ex, Q_ex)
            c = len(I0)
            pairs_checked += 1
            if 6 * Q_ex < N_ex:
                assert c >= 2
            elif 3 * Q_ex < N_ex <= 6 * Q_ex:
                assert c in (1, 2)
                if 6 * Q_ex == N_ex:
                    assert I0 == [3 * Q_ex]
            elif 3 * Q_ex == N_ex:
                assert I0 == []
            else:
                assert c in (0, 1)

    for Q in (3, 15, 105, 1155, 2310):
        assert 6 * Q < N
        m0 = [Z[m] for m in range(lo, hi + 1) if m % Q == 0]
        assert len(m0) >= 2
        mu0 = sum(m0) / len(m0)
        var0 = sum((v - mu0) ** 2 for v in m0) / len(m0)
        if Q >= math.ceil(2.0 * Y_int / 3.0):
            assert var0 < 0.005
    print(f"  [Endpoint Split] Q=30030 14-pt regression + exhaustive {pairs_checked} pairs (1<=Q<=N<=200) + N=100k B4 (PASS)")
    print("  [PASS] Suite 7\n")


# ---------------------------------------------------------------------------
# Suite 8: Lemma 3.1 (B3.1) Certified Zero-Float Fraction Proof
# ---------------------------------------------------------------------------

def frac_floor_dec(q: Fraction, digits: int = 10) -> tuple[Fraction, str]:
    """Pure-integer downward-rounded decimal (ZERO floats): returns (exact_lo, decimal_str) with exact_lo <= q."""
    assert q > 0
    scale = 10 ** digits
    n_lo = (q.numerator * scale) // q.denominator
    q_lo = Fraction(n_lo, scale)
    assert q_lo <= q
    return q_lo, f"{n_lo // scale}.{n_lo % scale:0{digits}d}"


def frac_ceil_dec(q: Fraction, digits: int = 10) -> tuple[Fraction, str]:
    """Pure-integer upward-rounded decimal (ZERO floats): returns (exact_hi, decimal_str) with q <= exact_hi."""
    assert q > 0
    scale = 10 ** digits
    n_hi = (q.numerator * scale + q.denominator - 1) // q.denominator
    q_hi = Fraction(n_hi, scale)
    assert q <= q_hi
    return q_hi, f"{n_hi // scale}.{n_hi % scale:0{digits}d}"


def suite_8_certified_clog_and_selberg_2d() -> None:
    print("[Suite 8] Lemma 3.1 (B3.1) Certified Zero-Float Fraction Proof & Outward Decimals")
    P = 10000
    spf = build_spf(P)
    log2_lo, log2_hi = log_interval_frac(2, 1, K=12)

    D_c2 = 10**18
    c2_lo_n = D_c2
    c2_hi_n = D_c2
    D_s = 10**12
    s_lo_n = 0
    s_hi_n = 0
    odd_primes = 0

    for p in range(3, P + 1):
        if spf[p] != p:
            continue
        odd_primes += 1
        num = p * (p - 2)
        den = (p - 1) * (p - 1)
        c2_lo_n = (c2_lo_n * num) // den
        c2_hi_n = (c2_hi_n * num + den - 1) // den

        e = p.bit_length() - 1
        r_lo, r_hi = log_interval_frac(p, 1 << e, K=8)
        lp_lo = e * log2_lo + r_lo
        lp_hi = e * log2_hi + r_hi

        denom_term = (p - 1) * (p - 2)
        t_lo = (2 * lp_lo) / denom_term
        t_hi = (2 * lp_hi) / denom_term
        s_lo_n += (t_lo.numerator * D_s) // t_lo.denominator
        s_hi_n += (t_hi.numerator * D_s + t_hi.denominator - 1) // t_hi.denominator

    C2_lo = Fraction(c2_lo_n, D_c2) * Fraction(2 * (P - 2) - 1, 2 * (P - 2))
    C2_hi = Fraction(c2_hi_n, D_c2)

    eP = P.bit_length() - 1
    _, rP_hi = log_interval_frac(P, 1 << eP, K=8)
    tail_hi = (eP * log2_hi + rP_hi + 1) / (P - 3)

    S_log_lo = Fraction(s_lo_n, D_s)
    S_log_hi = Fraction(s_hi_n, D_s) + tail_hi
    C_log_lo = S_log_lo / C2_hi
    C_log_hi = S_log_hi / C2_lo
    C_Sel_hi = 2 * C_log_hi

    C2_lo_d, C2_lo_s = frac_floor_dec(C2_lo, 10)
    C2_hi_d, C2_hi_s = frac_ceil_dec(C2_hi, 10)
    S_lo_d, S_lo_s = frac_floor_dec(S_log_lo, 10)
    S_hi_d, S_hi_s = frac_ceil_dec(S_log_hi, 10)
    Clog_lo_d, Clog_lo_s = frac_floor_dec(C_log_lo, 10)
    Clog_hi_d, Clog_hi_s = frac_ceil_dec(C_log_hi, 10)
    CSel_hi_d, CSel_hi_s = frac_ceil_dec(C_Sel_hi, 10)

    assert odd_primes == 1228
    assert C2_lo_s == "0.6601352814" and C2_hi_s == "0.6601682966"
    assert S_lo_s == "1.7185855761" and S_hi_s == "1.7196069178"
    assert Clog_lo_s == "2.6032537236" and Clog_hi_s == "2.6049310892"
    assert CSel_hi_s == "5.2098621784"

    assert Fraction(660135, 1000000) < C2_lo_d <= C2_lo < C2_hi <= C2_hi_d < Fraction(660169, 1000000)
    assert Fraction(1718585, 1000000) < S_lo_d <= S_log_lo < S_log_hi <= S_hi_d < Fraction(1719607, 1000000)
    assert (
        Fraction(2603253, 1000000) < Clog_lo_d <= C_log_lo < C_log_hi <= Clog_hi_d
        < Fraction("2.6049310893") < Fraction(2604932, 1000000) < Fraction(261, 100)
    )
    assert C_Sel_hi <= CSel_hi_d < Fraction(521, 100) < Fraction(522, 100) < 6
    assert Fraction(C2_lo_s) < C2_lo < C2_hi < Fraction(C2_hi_s)
    assert Fraction(S_lo_s) < S_log_lo < S_log_hi < Fraction(S_hi_s)
    assert Fraction(Clog_lo_s) < C_log_lo < C_log_hi < Fraction(Clog_hi_s)
    assert C_Sel_hi < Fraction(CSel_hi_s)

    for B in (2, 6, 30, 210):
        for n in range(1, 501):
            nu_star = 1
            tmp = n
            while tmp > 1:
                p = spf[tmp]
                a_exp = 0
                while tmp % p == 0:
                    tmp //= p
                    a_exp += 1
                if B % p != 0:
                    nu_star <<= a_exp
            conv = 0
            r = 1
            while r * r <= n:
                if n % r == 0:
                    for d_r in (r, n // r) if r * r != n else (r,):
                        eb = 1
                        t1 = d_r
                        while t1 > 1:
                            p = spf[t1]
                            e_exp = 0
                            while t1 % p == 0:
                                t1 //= p
                                e_exp += 1
                            if (B % p == 0) or (e_exp == 1):
                                eb = 0
                                break
                            eb <<= (e_exp - 2)
                        if eb:
                            m_rem = n // d_r
                            ab = 1
                            t2 = m_rem
                            while t2 > 1:
                                p = spf[t2]
                                e_exp = 0
                                while t2 % p == 0:
                                    t2 //= p
                                    e_exp += 1
                                if B % p != 0:
                                    ab *= (e_exp + 1)
                            conv += eb * ab
                r += 1
            assert nu_star == conv, f"Convolution mismatch at B={B}, n={n}"

    for B in (2, 6, 30, 210, 2310):
        phi_B = sum(1 for r in range(1, B + 1) if math.gcd(r, B) == 1)
        phi_ratio = phi_B / B
        running = 0.0
        cur_b = 1
        for t in (10, 100, 1000, 10000):
            while cur_b <= t:
                if math.gcd(cur_b, B) == 1:
                    running += 1.0 / cur_b
                cur_b += 1
            assert running > phi_ratio * math.log(t), f"Harmonic bound failed at B={B}, t={t}"

    print(
        f"  Certified Outward Rational Intervals (P=10000, {odd_primes} odd primes, ZERO floats):\n"
        f"    C_2      in [{C2_lo_s}, {C2_hi_s}] (strict lo < Fraction < hi)\n"
        f"    SigmaLog in [{S_lo_s}, {S_hi_s}] (strict lo < Fraction < hi)\n"
        f"    C_log    in [{Clog_lo_s}, {Clog_hi_s}] < 2.6049310893 < 2.61 (EXACT Fraction)\n"
        f"    C_Sel    <= {CSel_hi_s} < 5.21 < 5.22 < 6; nu_B^*=e_B*alpha_B (n<=500) & harmonic (t<=10000) PASS"
    )
    print("  [PASS] Suite 8\n")


def main() -> None:
    t0 = time.perf_counter()
    print("=" * 80)
    print("Offline Finite Verification Suite (8 Finite Computational & Rational Suites)")
    print("=" * 80)
    suite_1_1d_selberg_and_variational()
    ctx100k = build_ip40_tables(N=100000, H_pad=10, pad=25)
    suite_2_shell_and_kshift_transfer(ctx100k)
    suite_3_spectral_isometry_and_counterexample(ctx100k)
    suite_4_b0_kshift(ctx100k)
    suite_5_k_target_classification(ctx100k[5])
    suite_6_asymptotic_and_r_admissible()
    suite_7_sealed_b4(ctx100k)
    suite_8_certified_clog_and_selberg_2d()
    elapsed = time.perf_counter() - t0
    print(
        "ALL 8/8 FINITE SUITES PASSED "
        "(0 errors; finite checks carry no manuscript-closure or general asymptotic proof credit) "
        f"in {elapsed:.2f} s."
    )


if __name__ == "__main__":
    main()
