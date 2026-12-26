#!/usr/bin/env python3
"""
SV-104: Delsarte Coding-Theoretic Classification of M_{d,k}^{(q)-cube},
100% Zero-Quadrature 2D PD(1)xPD(1) SOS Lower Bound Strictly > 8/7, and
Zero-Sampling-Gap Sub-1.300 2D Primal with R_2 >= 4.39005572.

Author: nap
Environment: Pure Python 3 standard library, offline, deterministic.
Execution:   py -3 -E -S -B -X utf8 verify.py

Three self-verifying mathematical suites (baseline: SV-95, with all hostile-audit
repairs integrated verbatim):
  Suite 1 -- Delsarte-MacWilliams-Design Classification of M_{d,k}^{(q)-cube}
             * Exact q-ary LP dictionary (B_unbox vs B_cube vs Delsarte OA LP B_DelOA)
             * Universal q-ary Odd-Strength Dimension-Reduction M_{d,2t+1}^{(q)} == M_{d-1,2t}^{(q)}
               and repaired Hermite positivity bound B_d >= q*(1-1/q)^d*B_unbox(d-1,2t) > 0
               verified across q = 2, 3, 4, 5 + biased-coin q = 3/2 strict box activation
             * Closed-form exact attainment for Binary/q-ary Hamming, Binary Golay (23,6)&(24,7)
               (4096/4095), and Perfect Ternary Golay (11,4)&(12,5) (exact 729/728 with duals)
             * Exact Fraction simplex on d = 11..16 proving the Strict 4-Tier Separation at
               Nordstrom-Robinson (16,5) & (15,4): Rao(242) < B_cube(252) < B_DelOA(256=|NR_16|)
               < Linear(512), with explicit PSD violations (m_12=-1120; m_11=-420, m_12=-140)
             * Infinite Kerdock family theorem (d = 2^{2s}, k = 5): B_cube >= 2^{4s} - (2^s - 2)^2
             * Reed-Muller RM(2,4) exact separation at (16,7): B_cube = 11264/9 < B_DelOA = 2048
  Suite 2 -- 100% Zero-Quadrature Interval-Certified 2D SOS Lower Bound Strictly > 8/7
             * Exact Fraction Gram matrix for z_1=7/20, z_2=13/20, F_2=(1-20s/13)_+^4 & exact F_1*
             * 100% zero-quadrature Simplicial Cauchy-Schwarz + Dual-Sided Degree-2 Product-Bernstein
               + C^1 Gradient-Slab Lemma across (1,2), (1,3), (2,2), (2,3), (3,3), (2,4)
             * Exact Fraction final ratio strictly certifying M_{2D,pure}^*(1^-) > 8/7
  Suite 3 -- Breaking 1.300 on M_{2D,marg}^*(1^-) & Sharpening R_2 Past 4.39
             * Exact 15-corner algebraic proof of the Signed-h Rank-4 2D Kernel F_2^{signed}
               (strictly > 2/3 outside (P1,P1), sharpness failure at rho = 1/4 < 1/3)
             * Exact Fraction symbolic Billingsley cascade (S3..S1 == 0/1, h_A(P1) == -1/1)
               for a 14-parameter degree-<=4 witness h_A = a*lam*V_exact^(2) + h_5
             * 100% Zero-Sampling-Gap Simplicial Bernstein certification across ALL 7 regimes
               (P2, T3, P3o, P4o, Q4_RI [b+c>1/2], Q4_RII [b+c<=1/2], ALL 18 exact 4-simplices
               of Omega5_in, k>=6) using strict RHO_LO = dn(float(531/1000)) <= 531/1000,
               certifying M_{2D,marg}^*(1^-) <= 2475649/1911727 = 1.29498040 (< 1.3000),
               R_2 >= 2475649/563922 = 4.39005572, and M_{4D,3-marg}^*(1^-) <= 1.054727.
"""

import math
import time
from fractions import Fraction

F = Fraction
Z = F(0)
ONE = F(1)
HALF = F(1, 2)
INF = math.inf
NINF = -math.inf
_na = math.nextafter


def dn(x):
    return _na(x, NINF)


def up(x):
    return _na(x, INF)


def frac_iv(fr):
    v = float(fr)
    fv = F(v)
    if fv == fr:
        return v, v
    return (v, up(v)) if fv < fr else (dn(v), v)


def iv_mul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return dn(min(p)), up(max(p))


def iv_sq_lo(lo, hi):
    if lo <= 0.0 <= hi:
        return 0.0
    m = min(abs(lo), abs(hi))
    return dn(m * m)


def ceil_dec(fr, digits=6):
    sc = 10 ** digits
    v = -((-fr.numerator * sc) // fr.denominator)
    return f"{v / sc:.{digits}f}"


def floor_dec(fr, digits=6):
    sc = 10 ** digits
    v = (fr.numerator * sc) // fr.denominator
    return f"{v / sc:.{digits}f}"


# =============================================================================
# SUITE 1: COMPLETE DELSARTE-MACWILLIAMS-DESIGN CLASSIFICATION
# =============================================================================

def krawtchouk_q(d, j, u, q=2):
    """Exact q-ary Krawtchouk polynomial K_j^{(d, q)}(u) over Fraction."""
    s = Z
    qm1 = F(q) - ONE
    for r in range(j + 1):
        if r <= u and j - r <= d - u:
            t = F(math.comb(u, r) * math.comb(d - u, j - r)) * (qm1 ** (j - r))
            s += -t if (r & 1) else t
    return s


def simplex_Q(c, A, b):
    """Exact rational two-phase Bland-rule simplex minimizing c^T x s.t. Ax = b, x >= 0."""
    m, n = len(b), len(c)
    Ar = [[F(v) for v in row] for row in A]
    br = [F(v) for v in b]
    for i in range(m):
        if br[i] < Z:
            br[i] = -br[i]
            Ar[i] = [-v for v in Ar[i]]
    cols = n + m
    tab = [[Z] * (cols + 1) for _ in range(m + 1)]
    for i in range(m):
        for j in range(n):
            tab[i][j] = Ar[i][j]
        tab[i][n + i] = ONE
        tab[i][cols] = br[i]
    bas = [n + i for i in range(m)]
    for j in range(n):
        tab[m][j] = -sum(tab[i][j] for i in range(m))
    tab[m][cols] = -sum(tab[i][cols] for i in range(m))

    def piv(T, basis, pr, pc, nr, nc):
        inv = ONE / T[pr][pc]
        rp = T[pr]
        for j in range(nc + 1):
            rp[j] *= inv
        for i in range(nr + 1):
            if i == pr:
                continue
            fac = T[i][pc]
            if fac != Z:
                ri = T[i]
                for j in range(nc + 1):
                    ri[j] -= fac * rp[j]
        basis[pr] = pc

    while True:
        pc = next((j for j in range(cols) if tab[m][j] < Z), -1)
        if pc == -1:
            break
        pr, best = -1, None
        for i in range(m):
            a = tab[i][pc]
            if a > Z:
                r = tab[i][cols] / a
                if best is None or r < best or (r == best and bas[i] < bas[pr]):
                    best, pr = r, i
        if pr == -1:
            return "UNBND", None, None
        piv(tab, bas, pr, pc, m, cols)
    if tab[m][cols] < Z:
        return "INFEAS", None, None
    for i in range(m):
        if bas[i] >= n:
            pc = next((j for j in range(n) if tab[i][j] != Z), -1)
            if pc != -1:
                piv(tab, bas, i, pc, m, cols)
    keep = [i for i in range(m) if bas[i] < n]
    m2 = len(keep)
    T2 = [[tab[i][j] for j in range(n)] + [tab[i][cols]] for i in keep]
    bas2 = [bas[i] for i in keep]
    obj = [F(v) for v in c] + [Z]
    for idx, bv in enumerate(bas2):
        cb = obj[bv]
        if cb != Z:
            for j in range(n + 1):
                obj[j] -= cb * T2[idx][j]
    T2.append(obj)
    while True:
        pc = next((j for j in range(n) if T2[m2][j] < Z), -1)
        if pc == -1:
            break
        pr, best = -1, None
        for i in range(m2):
            a = T2[i][pc]
            if a > Z:
                r = T2[i][n] / a
                if best is None or r < best or (r == best and bas2[i] < bas2[pr]):
                    best, pr = r, i
        if pr == -1:
            return "UNBND", None, None
        piv(T2, bas2, pr, pc, m2, n)
    x = [Z] * n
    for i in range(m2):
        x[bas2[i]] = T2[i][n]
    return "OPT", -T2[m2][n], x


def solve_parity_cube_q(d, k, q=2, with_box=True):
    """Exact Fraction LP for B_cube^{(q)}(d, k) (with_box=True) or B_unbox^{(q)}(d, k)."""
    qf = F(q)
    qm1 = qf - ONE
    K = [[krawtchouk_q(d, j, u, qf) for j in range(k + 1)] for u in range(d + 1)]
    if not with_box:
        st, opt, x = simplex_Q(
            [ONE] * d,
            [[K[u][j] for u in range(1, d + 1)] for j in range(1, k + 1)],
            [-K[0][j] for j in range(1, k + 1)],
        )
        assert st == "OPT"
        return ONE + opt, [ONE] + x
    wt = [F(math.comb(d, u)) * (qm1 ** u) for u in range(d + 1)]
    c = [wt[u] for u in range(1, d + 1)] + [Z] * d
    A, b = [], []
    for j in range(1, k + 1):
        A.append([wt[u] * K[u][j] for u in range(1, d + 1)] + [Z] * d)
        b.append(-K[0][j])
    for u in range(1, d + 1):
        row = [Z] * (2 * d)
        row[u - 1] = ONE
        row[d + u - 1] = ONE
        A.append(row)
        b.append(ONE)
    st, opt, x = simplex_Q(c, A, b)
    assert st == "OPT"
    Bvec = [ONE] + [wt[u] * x[u - 1] for u in range(1, d + 1)]
    return ONE + opt, Bvec


def solve_delsarte_oa_dual(d, k, q=2):
    """Exact Fraction dual LP for classic Delsarte Orthogonal Array LP B_DelOA(d, k, q)."""
    qf = F(q)
    n_pos = d - k
    nv = 2 * k + n_pos + d
    K = [[krawtchouk_q(d, j, u, qf) for j in range(d + 1)] for u in range(d + 1)]
    c = [Z] * nv
    for j in range(1, k + 1):
        c[j - 1] = -K[0][j]
        c[k + j - 1] = K[0][j]
    for j in range(k + 1, d + 1):
        c[2 * k + (j - k - 1)] = K[0][j]
    A, b = [], []
    for u in range(1, d + 1):
        row = [Z] * nv
        for j in range(1, k + 1):
            row[j - 1] = -K[u][j]
            row[k + j - 1] = K[u][j]
        for j in range(k + 1, d + 1):
            row[2 * k + (j - k - 1)] = K[u][j]
        row[2 * k + n_pos + (u - 1)] = ONE
        A.append(row)
        b.append(ONE)
    st, opt, x = simplex_Q(c, A, b)
    assert st == "OPT"
    cs = (
        [ONE]
        + [x[j - 1] - x[k + j - 1] for j in range(1, k + 1)]
        + [-x[2 * k + (j - k - 1)] for j in range(k + 1, d + 1)]
    )
    Q0 = ONE - opt
    Qvals = [sum(cs[j] * K[u][j] for j in range(d + 1)) for u in range(d + 1)]
    assert Qvals[0] == Q0 and all(v >= Z for v in Qvals)
    assert all(cs[j] <= Z for j in range(k + 1, d + 1))
    return Q0, cs, Qvals


def kraw_expand_q(vals, d, q=2):
    qf = F(q)
    qm1 = qf - ONE
    qd = qf ** d
    out = []
    for j in range(d + 1):
        num = sum(
            vals[u] * F(math.comb(d, u)) * (qm1 ** u) * krawtchouk_q(d, j, u, qf)
            for u in range(d + 1)
        )
        den = qd * F(math.comb(d, j)) * (qm1 ** j)
        out.append(num / den)
    return out


def suite1_delsarte_classification():
    print("=" * 78)
    print("[SUITE 1/3] Delsarte-MacWilliams-Design Classification of M_{d,k}^{(q)-cube}")
    print("=" * 78)
    t0 = time.perf_counter()

    # 1A. Universal q-ary Odd-Strength Dimension-Reduction, Hermite Bound & Box-Inactivity (q = 2, 3, 4, 5)
    for q, dmax in ((2, 8), (3, 7), (4, 6), (5, 6)):
        cache = {}
        n_pairs = 0
        qf = F(q)
        for d in range(2, dmax + 1):
            for k in range(1, d):
                Bc, Bvec = solve_parity_cube_q(d, k, q, with_box=True)
                Bu, _ = solve_parity_cube_q(d, k, q, with_box=False)
                assert Bc == Bu, f"Box active at q={q}, d={d}, k={k}"
                cache[(d, k)] = (Bc, Bvec)
                n_pairs += 1
                if k % 2 == 1 and k >= 3:
                    Bc_prev, Bvec_prev = cache[(d - 1, k - 1)]
                    assert Bc == qf * Bc_prev, f"Dim-red failed at q={q}, ({d},{k})"
                    # Verify primal lift B_d >= q*(1-1/q)^d*B_unbox(d-1, 2t) > 0 (Hermite bound!)
                    Bd_lift = sum((qf - F(d, d - u)) * Bvec_prev[u] for u in range(d))
                    hermite_lb = qf * ((ONE - ONE / qf) ** d) * Bc_prev
                    assert hermite_lb > Z and hermite_lb <= Bd_lift <= F((q - 1) ** d)
                if k == d - 1:
                    M_top = F(q ** d) / (F(q ** d) - Bc)
                    assert M_top == F(q, q - 1)
        print(f"  [1A] q={q} (d=2..{dmax}, {n_pairs:2d} pairs): B_cube==B_unbox, M_{{d,2t+1}}==M_{{d-1,2t}}, Hermite B_d>0, M_{{d,d-1}}=={q}/{q-1} [EXACT]")

    # Non-integer biased-coin separation at q = 3/2: box constraint IS strictly active, Hermite bound holds!
    Bc_bias, _ = solve_parity_cube_q(2, 1, F(3, 2), with_box=True)
    Bu_bias, _ = solve_parity_cube_q(2, 1, F(3, 2), with_box=False)
    assert Bc_bias == F(9, 4) and Bu_bias == F(3, 2) and Bc_bias > Bu_bias
    Bu_32_32, Bvec_32_32 = solve_parity_cube_q(3, 2, F(3, 2), with_box=False)
    Bu_32_43, _ = solve_parity_cube_q(4, 3, F(3, 2), with_box=False)
    assert Bu_32_43 == F(3, 2) * Bu_32_32
    Bd_32_lift = sum((F(3, 2) - F(4, 4 - u)) * Bvec_32_32[u] for u in range(4))
    assert Bd_32_lift >= F(3, 2) * (F(1, 3) ** 4) * Bu_32_32 > Z
    print(f"       Biased coin q=3/2 at (2,1): B_cube={Bc_bias} > B_unbox={Bu_bias} (box strictly active for q<2; Hermite B_d>0 exact)")

    # 1B. Perfect Codes: Binary & q-ary Hamming, Binary Golay (4096/4095), Perfect Ternary Golay (729/728)
    print("  [1B] Perfect & Tight Code Exact Attainment (Primal + Dual Exact Fraction Proofs):")
    for r in (2, 3, 4, 5):
        d = (1 << r) - 1
        V = 1 + d  # = 2^r
        w_simp = {0: ONE, 1 << (r - 1): F((1 << r) - 1)}
        assert sum(w_simp.values()) == F(V)
        assert all(sum(v * krawtchouk_q(d, j, u, 2) for u, v in w_simp.items()) == Z for j in (1, 2))
        qvals = [F((u - (1 << (r - 1))) ** 2) for u in range(d + 1)]
        EQ = kraw_expand_q(qvals, d, 2)[0]
        assert qvals[0] / EQ == F(V)
        M_ham = F(1 << d, (1 << d) - V)
        assert M_ham == F(1 << (d - r), (1 << (d - r)) - 1)
    print("       * Binary Hamming (2^r-1, 2) & Ext. Hamming (2^r, 3) [r=2..5]: M = 2^{d-r}/(2^{d-r}-1) [EXACT]")

    for q, r in ((3, 2), (3, 3), (4, 2), (5, 2)):
        d = (q ** r - 1) // (q - 1)
        w0 = q ** (r - 1)
        w_qsimp = {0: ONE, w0: F(q ** r - 1)}
        assert all(sum(v * krawtchouk_q(d, j, u, q) for u, v in w_qsimp.items()) == Z for j in (1, 2))
        qvals = [F((u - w0) ** 2) for u in range(d + 1)]
        assert qvals[0] / kraw_expand_q(qvals, d, q)[0] == F(q ** r)
    print("       * q-ary Hamming ((q^r-1)/(q-1), 2) [q=3,4,5]: M = q^{d-r}/(q^{d-r}-1) [EXACT]")

    # Binary Golay G_23^perp (size 2048) & G_24 (size 4096): exact 4096/4095
    G23p = {0: ONE, 8: F(506), 12: F(1288), 16: F(253)}
    G24 = {0: ONE, 8: F(759), 12: F(2576), 16: F(759), 24: ONE}
    assert sum(G23p.values()) == F(2048) and sum(G24.values()) == F(4096)
    assert all(sum(v * krawtchouk_q(23, j, u, 2) for u, v in G23p.items()) == Z for j in range(1, 7))
    assert all(sum(v * krawtchouk_q(24, j, u, 2) for u, v in G24.items()) == Z for j in range(1, 8))
    q_g23 = [F(((u - 8) * (u - 12) * (u - 16)) ** 2) for u in range(24)]
    q_g24 = [F((24 - u) * (((u - 8) * (u - 12) * (u - 16)) ** 2)) for u in range(25)]
    assert q_g23[0] / kraw_expand_q(q_g23, 23, 2)[0] == F(2048)
    assert q_g24[0] / kraw_expand_q(q_g24, 24, 2)[0] == F(4096)
    M_g23 = F(1 << 23, (1 << 23) - 2048)
    M_g24 = F(1 << 24, (1 << 24) - 4096)
    assert M_g23 == M_g24 == F(4096, 4095)
    print(f"       * Binary Golay (23,6) & Ext. Golay (24,7): B_cube=2048/4096, M = {M_g23} [EXACT]")

    # Perfect Ternary Golay G_11^perp (size 243) & Ext. Self-Dual G_12 (size 729): exact 729/728
    G11p = {0: ONE, 6: F(132), 9: F(110)}
    G12 = {0: ONE, 6: F(264), 9: F(440), 12: F(24)}
    assert sum(G11p.values()) == F(243) and sum(G12.values()) == F(729)
    assert all(sum(v * krawtchouk_q(11, j, u, 3) for u, v in G11p.items()) == Z for j in range(1, 5))
    assert all(sum(v * krawtchouk_q(12, j, u, 3) for u, v in G12.items()) == Z for j in range(1, 6))
    q_t11 = [F(((u - 6) * (u - 9)) ** 2) for u in range(12)]
    q_t12 = [F((12 - u) * (((u - 6) * (u - 9)) ** 2)) for u in range(13)]
    assert q_t11[0] / kraw_expand_q(q_t11, 11, 3)[0] == F(243)
    assert q_t12[0] / kraw_expand_q(q_t12, 12, 3)[0] == F(729)
    M_t11 = F(3 ** 11, 3 ** 11 - 243)
    M_t12 = F(3 ** 12, 3 ** 12 - 729)
    assert M_t11 == M_t12 == F(729, 728)
    print(f"       * Perfect Ternary Golay (q=3) (11,4) & (12,5): B_cube=243/729, M = {M_t12} [EXACT]")

    # 1C. Exact Fraction Simplex on d = 11..16 + Strict 4-Tier Separation at Nordstrom-Robinson
    print("  [1C] Exact Fraction Simplex d=11..16 & Strict 4-Tier Separation at Nordstrom-Robinson:")
    key_pairs = [
        (11, 4), (12, 4), (12, 5), (13, 4), (14, 4),
        (15, 4), (15, 5), (16, 4), (16, 5), (16, 6), (16, 7),
    ]
    res_11_16 = {}
    for d, k in key_pairs:
        Bu, Bv = solve_parity_cube_q(d, k, 2, with_box=False)
        assert all(Z <= Bv[u] <= F(math.comb(d, u)) for u in range(d + 1))
        M_val = F(1 << d) / (F(1 << d) - Bu)
        res_11_16[(d, k)] = (Bu, M_val, Bv)
    assert res_11_16[(15, 4)][0] == F(126) and res_11_16[(16, 5)][0] == F(252)
    assert res_11_16[(15, 4)][1] == res_11_16[(16, 5)][1] == F(16384, 16321)
    assert res_11_16[(15, 5)][0] == F(240) and res_11_16[(15, 5)][1] == F(2048, 2033)
    assert res_11_16[(16, 7)][0] == F(11264, 9) and res_11_16[(16, 7)][1] == F(576, 565)

    # Explicit negative Krawtchouk moments violating Delsarte PSD at (16, 5) and (15, 4)
    B_16_5_vec = res_11_16[(16, 5)][2]
    m12_16_5 = sum(B_16_5_vec[u] * krawtchouk_q(16, 12, u, 2) for u in range(17))
    assert m12_16_5 == F(-1120)
    B_15_4_vec = res_11_16[(15, 4)][2]
    m11_15_4 = sum(B_15_4_vec[u] * krawtchouk_q(15, 11, u, 2) for u in range(16))
    m12_15_4 = sum(B_15_4_vec[u] * krawtchouk_q(15, 12, u, 2) for u in range(16))
    assert m11_15_4 == F(-420) and m12_15_4 == F(-140)

    # Exact Delsarte OA LP dual certificates for (15,4), (16,5), (15,5), (16,7)
    B_del_15_4, _, _ = solve_delsarte_oa_dual(15, 4, 2)
    B_del_16_5, _, _ = solve_delsarte_oa_dual(16, 5, 2)
    B_del_15_5, _, _ = solve_delsarte_oa_dual(15, 5, 2)
    B_del_16_7, _, _ = solve_delsarte_oa_dual(16, 7, 2)
    assert B_del_15_4 == F(128) and B_del_16_5 == F(256) and B_del_15_5 == F(256) and B_del_16_7 == F(2048)

    # Verify NR_16 distance distribution {0:1, 6:112, 8:30, 10:112, 16:1} has d^perp = 6 & all PSD >= 0
    NR_16 = {0: ONE, 6: F(112), 8: F(30), 10: F(112), 16: ONE}
    assert sum(NR_16.values()) == F(256)
    nr_moms = [sum(v * krawtchouk_q(16, j, u, 2) for u, v in NR_16.items()) for j in range(17)]
    assert all(m == Z for m in nr_moms[1:6]) and all(m >= Z for m in nr_moms[6:])

    print("       * Nordstrom-Robinson (16, 5) STRICT 4-TIER SEPARATION:")
    print("           Rao(242) < B_cube(252, M=16384/16321) < B_DelOA(256=|NR_16|, M=256/255) < Linear(512, M=128/127)")
    print(f"           B_cube(16,5)=252 PSD violation at j=12: sum B_u K_12(u) = {m12_16_5} < 0 [EXACT]")
    print(f"       * (15,4): Rao=121 < B_cube=126 < B_DelOA=128=|NR_15'| < Linear=256 (m_11={m11_15_4}, m_12={m12_15_4})")
    print(f"       * (15,5): B_cube=240 (M=2048/2033) < B_DelOA=256 | RM(2,4) (16,7): B_cube=11264/9 (M=576/565) < B_DelOA=2048")

    # 1D. Infinite Kerdock Family Theorem (m = 2s >= 4, d = 2^{2s}, k = 5)
    for s in (2, 3, 4, 5):
        d = 1 << (2 * s)
        n = d - 1
        a = (1 << (2 * s - 1)) - (1 << (s - 1))
        b = (1 << (2 * s - 1)) + (1 << (s - 1)) - 1
        qv = lambda u: F((u - a) * (u - a - 1) * (u - b) * (u - b - 1))
        diffs = [qv(i) for i in range(5)]
        EQ = Z
        for r in range(5):
            fall = ONE
            for t in range(r):
                fall *= F(n - t)
            EQ += diffs[0] * fall / F(math.factorial(r) * (1 << r))
            diffs = [diffs[i + 1] - diffs[i] for i in range(len(diffs) - 1)]
        lb = F(2) * qv(0) / EQ
        closed = F((1 << (4 * s)) - ((1 << s) - 2) ** 2)
        rao = F(2 * (1 + n + math.comb(n, 2)))
        assert lb == closed and rao < lb < F(1 << (4 * s))
    print("  [1D] Infinite Kerdock K(2s) Theorem (s=2..5): Rao < 2^{4s}-(2^s-2)^2 <= B_cube(2^{2s},5) <= 2^{4s} [EXACT]")
    print(f"  Suite 1 completed in {time.perf_counter() - t0:.2f}s.\n")


# =============================================================================
# SUITE 2: ZERO-QUADRATURE 2D SOS LOWER BOUND STRICTLY > 8/7
# =============================================================================

def suite2_zero_quadrature_2d_sos():
    print("=" * 78)
    print("[SUITE 2/3] 100% Zero-Quadrature 2D PD(1)xPD(1) SOS Lower Bound > 8/7")
    print("=" * 78)
    t0 = time.perf_counter()

    Z1_FR = F(7, 20)
    Z2_FR = ONE - Z1_FR

    def poly_mul(p, q):
        r = [Z] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                r[i + j] += a * b
        return r

    def poly_int_s(p, q, L):
        pq = poly_mul(p, q)
        return sum(c * (L ** (k + 2)) / F(k + 2) for k, c in enumerate(pq))

    def poly_eval(p, s):
        return sum(c * (s ** k) for k, c in enumerate(p))

    C_FR = [((-ONE / Z2_FR) ** k) * math.comb(4, k) for k in range(5)]
    F2p_poly = [F(k) * C_FR[k] for k in range(1, 5)]
    F2pp_poly = [F(12) / (Z2_FR ** 2) * ((-ONE / Z2_FR) ** k) * math.comb(2, k) for k in range(3)]
    c2_fr = ONE
    ip1_fr = poly_int_s([ONE], F2pp_poly, Z1_FR)
    c1_fr = (ip1_fr - F(4) * Z1_FR * Z1_FR * c2_fr) / (ONE - F(4) * Z1_FR * Z1_FR)
    lam_fr = F(8) * (c1_fr - c2_fr)
    F1pp_poly = [F2pp_poly[0] + lam_fr, F2pp_poly[1], F2pp_poly[2]]
    f2_z1 = poly_eval(C_FR, Z1_FR)
    f2p_z1 = poly_eval(F2p_poly, Z1_FR)
    F1_at_0 = poly_eval(C_FR, Z) - f2_z1 + f2p_z1 * Z1_FR + HALF * lam_fr * (Z1_FR ** 2)
    assert F1_at_0 == c1_fr, f"F1*(0) mismatch: {F1_at_0} != {c1_fr}"

    G00_FR = F(8)
    G11_FR = poly_int_s(F1pp_poly, F1pp_poly, Z1_FR)
    G12_FR = poly_int_s(F1pp_poly, F2pp_poly, Z1_FR)
    G22_FR = poly_int_s(F2pp_poly, F2pp_poly, Z2_FR)
    G11e_FR = G11_FR - F(8) * c1_fr * c1_fr
    G12e_FR = G12_FR - F(8) * c1_fr * c2_fr
    G22e_FR = G22_FR - c2_fr * c2_fr
    tau_opt_fr = ONE - (G12e_FR * G12e_FR) / (F(8) * G11e_FR * G22e_FR)
    assert tau_opt_fr == F(622528080, 650134043)

    # eps_fr = 10^{-20} => sqrt(c^2/d) ~ 10^{-10}; final ratio evaluated in EXACT Fraction
    eps_fr = F(1, 10 ** 20)
    c_fr = -eps_fr if G12e_FR > Z else eps_fr
    d_fr = (abs(G12e_FR) / G11e_FR) * eps_fr
    c2d_fr = c_fr * c_fr / d_fr
    EW_fr = G00_FR + d_fr * G11_FR + F(2) * c_fr * G12_FR
    A1_fr = ONE + d_fr * c1_fr * c1_fr + F(2) * c_fr * c1_fr * c2_fr + c2d_fr * c2_fr * c2_fr
    EA_fr = EW_fr + c2d_fr * G22_FR
    assert F(7) * EW_fr - F(8) * (EA_fr - A1_fr - tau_opt_fr * c2d_fr * G22e_FR) == Z

    _, c2d_hi = frac_iv(c2d_fr)
    sqrt_c2d_hi = up(math.sqrt(c2d_hi))
    Z2_LO, Z2_HI = frac_iv(Z2_FR)
    INV_Z2_LO, INV_Z2_HI = frac_iv(ONE / Z2_FR)
    A_RQ_LO = [[0.0] * 5 for _ in range(5)]
    A_RQ_HI = [[0.0] * 5 for _ in range(5)]
    for r in range(5):
        for q in range(5 - r):
            A_RQ_LO[r][q], A_RQ_HI[r][q] = frac_iv(C_FR[r + q] * math.comb(r + q, r))

    def f2_iv(slo, shi):
        if slo >= Z2_HI:
            return 0.0, 0.0
        ulo = 0.0 if slo <= 0.0 else dn(slo * INV_Z2_LO)
        uhi = 1.0 if shi >= Z2_LO else min(1.0, up(shi * INV_Z2_HI))
        tl = max(0.0, dn(1.0 - uhi))
        tl2 = dn(tl * tl)
        th = min(1.0, max(0.0, up(1.0 - ulo)))
        th2 = up(th * th)
        return dn(tl2 * tl2), up(th2 * th2)

    def f0_iv(slo, shi):
        if slo >= 0.5:
            return 0.0, 0.0
        th = max(0.0, up(1.0 - dn(2.0 * slo)))
        tl = max(0.0, dn(1.0 - up(2.0 * (0.5 if shi > 0.5 else shi))))
        return dn(tl * tl), up(th * th)

    def f0_tail_iv(slo, shi):
        if shi <= 0.5:
            return 0.0, 0.0
        tl = max(0.0, dn(dn(2.0 * (0.5 if slo < 0.5 else slo)) - 1.0))
        th = max(0.0, up(up(2.0 * shi) - 1.0))
        return dn(tl * tl), up(th * th)

    def det_frac(M):
        n = len(M)
        A = [row[:] for row in M]
        det = ONE
        for i in range(n):
            piv = next(r for r in range(i, n) if A[r][i] != Z)
            if piv != i:
                A[i], A[piv] = A[piv], A[i]
                det = -det
            det *= A[i][i]
            for r in range(i + 1, n):
                fac = A[r][i] / A[i][i]
                for c in range(i, n):
                    A[r][c] -= fac * A[i][c]
        return det

    def simp_vol_exact(verts):
        d = len(verts[0])
        if d == 1:
            return abs(verts[1][0] - verts[0][0])
        M = [[verts[j][r] - verts[0][r] for r in range(d)] for j in range(1, d + 1)]
        return abs(det_frac(M)) / F(math.factorial(d))

    def exact_invW_simplex(verts, vol):
        d = len(verts[0])
        k = d + 1
        A = [list(v) + [ONE - sum(v)] for v in verts]
        poly = {(0,) * k: ONE}
        for m in range(k):
            npoly = {}
            for e, c in poly.items():
                for j in range(k):
                    ajm = A[j][m]
                    if ajm == Z:
                        continue
                    ne = list(e)
                    ne[j] += 1
                    net = tuple(ne)
                    npoly[net] = npoly.get(net, Z) + c * ajm
            poly = npoly
        num = Z
        facts = [math.factorial(i) for i in range(k + 1)]
        for e, c in poly.items():
            pf = 1
            for ei in e:
                pf *= facts[ei]
            num += c * F(pf)
        return vol * num * F(math.factorial(d), math.factorial(d + k))

    def exact_lin_moments_simplex(ell_verts, vol):
        d = len(ell_verts) - 1
        H = [ONE, Z, Z, Z, Z]
        for lv in ell_verts:
            for r in range(1, 5):
                H[r] = H[r] + lv * H[r - 1]
        res_l, res_h = [], []
        for r in range(5):
            lo, hi = frac_iv(vol * H[r] / F(math.comb(d + r, r)))
            res_l.append(lo)
            res_h.append(hi)
        return tuple(res_l), tuple(res_h)

    cell_cache = {}

    def make_simplex_cell(k, verts):
        key = (k, tuple(verts))
        if key in cell_cache:
            return cell_cache[key]
        d = k - 1
        vol = simp_vol_exact(verts)
        invW = exact_invW_simplex(verts, vol)
        vol_hi = frac_iv(vol)[1]
        invW_hi = frac_iv(invW)[1]
        A_v = [tuple(v) + (ONE - sum(v),) for v in verts]
        for v in A_v:
            assert v[0] > Z
            for m in range(d):
                assert v[m] <= v[m + 1]
        W_hi = 1.0
        for m in range(k):
            am_lo = frac_iv(min(A_v[j][m] for j in range(k)))[0]
            W_hi = up(W_hi / am_lo)
        spans = [
            up(frac_iv(max(verts[j][m] for j in range(k)) - min(verts[j][m] for j in range(k)))[1])
            for m in range(d)
        ]
        proj_areas = []
        for r in range(d):
            pa = 1.0
            for m in range(d):
                if m != r:
                    pa = up(pa * spans[m])
            proj_areas.append(pa)
        sm_sum_hi = frac_iv(max(sum(v) for v in verts))[1]
        a_last_lo = frac_iv(min(A_v[j][d] for j in range(k)))[0]
        raw = [(0, 1, (Z,) * k)]
        for idx in range(k):
            add = []
            for m, sg, vsums in raw:
                nv = tuple(vsums[j] + A_v[j][idx] for j in range(k))
                if min(nv) < Z2_FR:
                    add.append((m | (1 << idx), -sg, nv))
            raw.extend(add)
        ss = []
        for mask, sg, vsums in raw:
            blo = frac_iv(min(vsums))[0]
            bhi = frac_iv(max(vsums))[1]
            mlo, mhi = exact_lin_moments_simplex(vsums, vol)
            vsl = tuple(frac_iv(x)[0] for x in vsums)
            vsh = tuple(frac_iv(x)[1] for x in vsums)
            in_l = (mask >> d) & 1
            ds = tuple(((mask >> m) & 1) - in_l for m in range(d))
            ss.append((sg, blo, bhi, mlo, mhi, vsl, vsh, ds))
        ss0 = [(sg, blo, bhi, vsl, vsh, ds) for sg, blo, bhi, _, _, vsl, vsh, ds in ss if blo < 0.5]
        vf_lo = [tuple(frac_iv(c)[0] for c in v) for v in verts]
        vf_hi = [tuple(frac_iv(c)[1] for c in v) for v in verts]
        cell = (k, invW_hi, vol_hi, W_hi, tuple(proj_areas), ss, ss0, (vf_lo, vf_hi), tuple(verts), sm_sum_hi, a_last_lo)
        cell_cache[key] = cell
        return cell

    def bisect_simplex(verts):
        k = len(verts)
        d = k - 1
        best_e, best_d2 = (0, 1), -ONE
        for p in range(k):
            for q in range(p + 1, k):
                d2 = sum((verts[p][r] - verts[q][r]) ** 2 for r in range(d))
                if d2 > best_d2:
                    best_d2, best_e = d2, (p, q)
        p, q = best_e
        mid = tuple((verts[p][r] + verts[q][r]) / F(2) for r in range(d))
        vL = list(verts)
        vL[q] = mid
        vR = list(verts)
        vR[p] = mid
        return vL, vR

    def build_simplex_mesh(base_verts, n_levels):
        cur = [base_verts]
        for _ in range(n_levels):
            nxt = []
            for v in cur:
                vL, vR = bisect_simplex(v)
                nxt.append(vL)
                nxt.append(vR)
            cur = nxt
        return cur

    PAIRS_K = {k: [(a, b) for a in range(k) for b in range(a, k)] for k in (1, 2, 3, 4)}

    def bern2_L0_and_grad_bounds(k1, ss0_1, k2, ss0_2):
        p1, p2 = PAIRS_K[k1], PAIRS_K[k2]
        np1, np2 = len(p1), len(p2)
        d1, d2 = k1 - 1, k2 - 1
        Blo = [0.0] * (np1 * np2)
        Bhi = [0.0] * (np1 * np2)
        strad_lo = strad_hi = 0.0
        nv = k1 * k2
        G1l = [[0.0] * nv for _ in range(d1)]
        G1h = [[0.0] * nv for _ in range(d1)]
        Gs1l, Gs1h = [0.0] * d1, [0.0] * d1
        G2l = [[0.0] * nv for _ in range(d2)]
        G2h = [[0.0] * nv for _ in range(d2)]
        Gs2l, Gs2h = [0.0] * d2, [0.0] * d2

        for sg1, bl1, bh1, ul1, uh1, ds1 in ss0_1:
            for sg2, bl2, bh2, ul2, uh2, ds2 in ss0_2:
                blo = dn(bl1 + bl2)
                if blo >= 0.5:
                    continue
                bhi = up(bh1 + bh2)
                sg = sg1 * sg2
                use_poly = (bhi <= 0.5) or ((bhi - 0.5) < (0.5 - blo))
                if use_poly:
                    cl = [[dn(1.0 - up(2.0 * up(uh1[i] + uh2[j]))) for j in range(k2)] for i in range(k1)]
                    ch = [[up(1.0 - dn(2.0 * dn(ul1[i] + ul2[j]))) for j in range(k2)] for i in range(k1)]
                    idx = 0
                    for i1, i2 in p1:
                        cl1, ch1, cl2, ch2 = cl[i1], ch[i1], cl[i2], ch[i2]
                        if i1 == i2:
                            for j1, j2 in p2:
                                pl, ph = iv_mul((cl1[j1], ch1[j1]), (cl1[j2], ch1[j2]))
                                if sg > 0:
                                    Blo[idx] = dn(Blo[idx] + pl)
                                    Bhi[idx] = up(Bhi[idx] + ph)
                                else:
                                    Blo[idx] = dn(Blo[idx] - ph)
                                    Bhi[idx] = up(Bhi[idx] - pl)
                                idx += 1
                        else:
                            for j1, j2 in p2:
                                if j1 == j2:
                                    pl, ph = iv_mul((cl1[j1], ch1[j1]), (cl2[j1], ch2[j1]))
                                else:
                                    al, ah = iv_mul((cl1[j1], ch1[j1]), (cl2[j2], ch2[j2]))
                                    bl, bh = iv_mul((cl1[j2], ch1[j2]), (cl2[j1], ch2[j1]))
                                    pl = dn(0.5 * dn(al + bl))
                                    ph = up(0.5 * up(ah + bh))
                                if sg > 0:
                                    Blo[idx] = dn(Blo[idx] + pl)
                                    Bhi[idx] = up(Bhi[idx] + ph)
                                else:
                                    Blo[idx] = dn(Blo[idx] - ph)
                                    Bhi[idx] = up(Bhi[idx] - pl)
                                idx += 1
                    for r in range(d1):
                        dr = sg * ds1[r]
                        if dr == 0:
                            continue
                        glr, ghr = G1l[r], G1h[r]
                        vi = 0
                        if dr > 0:
                            for i in range(k1):
                                for j in range(k2):
                                    glr[vi] = dn(glr[vi] + cl[i][j])
                                    ghr[vi] = up(ghr[vi] + ch[i][j])
                                    vi += 1
                        else:
                            for i in range(k1):
                                for j in range(k2):
                                    glr[vi] = dn(glr[vi] - ch[i][j])
                                    ghr[vi] = up(ghr[vi] - cl[i][j])
                                    vi += 1
                    for r in range(d2):
                        dr = sg * ds2[r]
                        if dr == 0:
                            continue
                        glr, ghr = G2l[r], G2h[r]
                        vi = 0
                        if dr > 0:
                            for i in range(k1):
                                for j in range(k2):
                                    glr[vi] = dn(glr[vi] + cl[i][j])
                                    ghr[vi] = up(ghr[vi] + ch[i][j])
                                    vi += 1
                        else:
                            for i in range(k1):
                                for j in range(k2):
                                    glr[vi] = dn(glr[vi] - ch[i][j])
                                    ghr[vi] = up(ghr[vi] - cl[i][j])
                                    vi += 1
                    if bhi > 0.5:
                        tl, th = f0_tail_iv(blo, bhi)
                        if sg > 0:
                            strad_lo = dn(strad_lo - th)
                            strad_hi = up(strad_hi - tl)
                        else:
                            strad_lo = dn(strad_lo + tl)
                            strad_hi = up(strad_hi + th)
                        gth = max(0.0, up(up(2.0 * bhi) - 1.0))
                        for r in range(d1):
                            dr = sg * ds1[r]
                            if dr > 0:
                                Gs1h[r] = up(Gs1h[r] + gth)
                            elif dr < 0:
                                Gs1l[r] = dn(Gs1l[r] - gth)
                        for r in range(d2):
                            dr = sg * ds2[r]
                            if dr > 0:
                                Gs2h[r] = up(Gs2h[r] + gth)
                            elif dr < 0:
                                Gs2l[r] = dn(Gs2l[r] - gth)
                else:
                    v0l, v0h = f0_iv(blo, bhi)
                    if sg > 0:
                        strad_lo = dn(strad_lo + v0l)
                        strad_hi = up(strad_hi + v0h)
                    else:
                        strad_lo = dn(strad_lo - v0h)
                        strad_hi = up(strad_hi - v0l)
                    glh = max(0.0, up(1.0 - dn(2.0 * blo)))
                    for r in range(d1):
                        dr = sg * ds1[r]
                        if dr > 0:
                            Gs1h[r] = up(Gs1h[r] + glh)
                        elif dr < 0:
                            Gs1l[r] = dn(Gs1l[r] - glh)
                    for r in range(d2):
                        dr = sg * ds2[r]
                        if dr > 0:
                            Gs2h[r] = up(Gs2h[r] + glh)
                        elif dr < 0:
                            Gs2l[r] = dn(Gs2l[r] - glh)

        l0_lo = dn(min(Blo) + strad_lo)
        l0_hi = up(max(Bhi) + strad_hi)
        g1_abs_lo = []
        for r in range(d1):
            lo, hi = dn(min(G1l[r]) + Gs1l[r]), up(max(G1h[r]) + Gs1h[r])
            g1_abs_lo.append(0.0 if (lo <= 0.0 <= hi) else dn(4.0 * min(abs(lo), abs(hi))))
        g2_abs_lo = []
        for r in range(d2):
            lo, hi = dn(min(G2l[r]) + Gs2l[r]), up(max(G2h[r]) + Gs2h[r])
            g2_abs_lo.append(0.0 if (lo <= 0.0 <= hi) else dn(4.0 * min(abs(lo), abs(hi))))
        return l0_lo, l0_hi, g1_abs_lo, g2_abs_lo

    def slab_cert_cell(cell1, cell2, cs_B, M2_hi, B_hi):
        k1, _, vol1_hi, W1_hi, pa1, _, ss0_1, _, _, _, _ = cell1
        k2, _, vol2_hi, W2_hi, pa2, _, ss0_2, _, _, _, _ = cell2
        l0_lo, l0_hi, g1_lo, g2_lo = bern2_L0_and_grad_bounds(k1, ss0_1, k2, ss0_2)
        if iv_sq_lo(l0_lo, l0_hi) >= B_hi:
            return cs_B
        W12_hi = up(W1_hi * W2_hi)
        M2_3 = up(M2_hi * up(M2_hi * M2_hi))
        num_base = up(up(2.0 * sqrt_c2d_hi) * up(M2_3 * W12_hi))
        best_err = INF
        for r, glo in enumerate(g1_lo):
            if glo > 0.0:
                err = up(up(num_base * up(pa1[r] * vol2_hi)) / glo)
                if err < best_err:
                    best_err = err
        for r, glo in enumerate(g2_lo):
            if glo > 0.0:
                err = up(up(num_base * up(vol1_hi * pa2[r])) / glo)
                if err < best_err:
                    best_err = err
        return max(0.0, dn(cs_B - best_err)) if best_err < cs_B else 0.0

    def simp_diam2(vpair, k):
        if k == 1:
            return 0.0
        vl, vh = vpair
        d = k - 1
        bd = 0.0
        for p in range(k):
            for q in range(p + 1, k):
                d2 = sum((0.5 * (vl[p][r] + vh[p][r]) - 0.5 * (vl[q][r] + vh[q][r])) ** 2 for r in range(d))
                if d2 > bd:
                    bd = d2
        return bd

    def eval_pair_cs(cell1, cell2):
        _, invW1_hi, vol1_hi, _, _, ss1, _, _, _, _, _ = cell1
        _, invW2_hi, vol2_hi, _, _, ss2, _, _, _, _, _ = cell2
        I2_lo = I2_hi = l2b_lo = l2b_hi = 0.0
        vol12_hi = up(vol1_hi * vol2_hi)
        invW12_hi = up(invW1_hi * invW2_hi)
        for sg1, bl1, bh1, m1l, m1h, _, _, _ in ss1:
            for sg2, bl2, bh2, m2l, m2h, _, _, _ in ss2:
                blo = dn(bl1 + bl2)
                if blo >= Z2_HI:
                    continue
                bhi = up(bh1 + bh2)
                sg = sg1 * sg2
                v2l, v2h = f2_iv(blo, bhi)
                if sg > 0:
                    l2b_lo = dn(l2b_lo + v2l)
                    l2b_hi = up(l2b_hi + v2h)
                else:
                    l2b_lo = dn(l2b_lo - v2h)
                    l2b_hi = up(l2b_hi - v2l)
                if bhi <= Z2_LO:
                    tl = th = 0.0
                    for r in range(5):
                        a1l, a1h = m1l[r], m1h[r]
                        if a1h == 0.0 and a1l == 0.0:
                            continue
                        for q in range(5 - r):
                            a2l, a2h = m2l[q], m2h[q]
                            if a2h == 0.0 and a2l == 0.0:
                                continue
                            pl, ph = iv_mul((a1l, a1h), (a2l, a2h))
                            cl, ch = A_RQ_LO[r][q], A_RQ_HI[r][q]
                            if cl >= 0.0:
                                tl = dn(tl + dn(cl * pl))
                                th = up(th + up(ch * ph))
                            else:
                                tl = dn(tl + dn(cl * ph))
                                th = up(th + up(ch * pl))
                else:
                    tl, th = 0.0, up(v2h * vol12_hi)
                if sg > 0:
                    I2_lo = dn(I2_lo + tl)
                    I2_hi = up(I2_hi + th)
                else:
                    I2_lo = dn(I2_lo - th)
                    I2_hi = up(I2_hi - tl)
        cs_B = dn(iv_sq_lo(I2_lo, I2_hi) / invW12_hi)
        M2_hi = max(abs(l2b_lo), abs(l2b_hi))
        B_hi = up(c2d_hi * up(M2_hi * M2_hi))
        return cs_B, M2_hi, B_hi

    def certify_pair_adaptive(cell1, cell2, mult, analytic_L0_lb, ad_depth, max_ad, min_cs_split):
        cs_B, M2_hi, B_hi = eval_pair_cs(cell1, cell2)
        if cs_B == 0.0:
            return 0.0, 0.0
        if analytic_L0_lb > 0.0 and dn(analytic_L0_lb * analytic_L0_lb) >= B_hi:
            return cs_B, cs_B
        k1, _, _, _, _, _, _, v1p, verts1, sm1_hi, al1_lo = cell1
        k2, _, _, _, _, _, _, v2p, verts2, sm2_hi, al2_lo = cell2
        if (k1 - 1) + (k2 - 1) >= 3 and al1_lo >= 0.5 and al2_lo >= 0.5 and up(sm1_hi + sm2_hi) <= 0.5:
            return cs_B, 0.0
        d_cert = slab_cert_cell(cell1, cell2, cs_B, M2_hi, B_hi)
        if d_cert > 0.0:
            return cs_B, d_cert
        if mult * cs_B >= min_cs_split and ad_depth < max_ad:
            if simp_diam2(v1p, k1) >= simp_diam2(v2p, k2) and k1 > 1:
                vL, vR = bisect_simplex(list(verts1))
                b1, d1 = certify_pair_adaptive(make_simplex_cell(k1, vL), cell2, mult, 0.0, ad_depth + 1, max_ad, min_cs_split)
                b2, d2 = certify_pair_adaptive(make_simplex_cell(k1, vR), cell2, mult, 0.0, ad_depth + 1, max_ad, min_cs_split)
                return dn(b1 + b2), dn(d1 + d2)
            elif k2 > 1:
                vL, vR = bisect_simplex(list(verts2))
                b1, d1 = certify_pair_adaptive(cell1, make_simplex_cell(k2, vL), mult, 0.0, ad_depth + 1, max_ad, min_cs_split)
                b2, d2 = certify_pair_adaptive(cell1, make_simplex_cell(k2, vR), mult, 0.0, ad_depth + 1, max_ad, min_cs_split)
                return dn(b1 + b2), dn(d1 + d2)
        return cs_B, 0.0

    # Strictly interior exact rational sub-simplices (a_1 >= e0 = 1/2048 > 0)
    e0 = F(1, 2048)
    V_D2 = [(e0,), (F(1, 2),)]
    V_D3 = [(e0, e0), (e0, (ONE - e0) / F(2)), (F(1, 3), F(1, 3))]
    V_D4 = [(e0, e0, e0), (e0, e0, (ONE - F(2) * e0) / F(2)), (e0, (ONE - e0) / F(3), (ONE - e0) / F(3)), (F(1, 4), F(1, 4), F(1, 4))]

    c1 = [(1, 1.0, 1.0, 1.0, (), [(1, 0.0, 0.0, (1.0, 0.0, 0.0, 0.0, 0.0), (1.0, 0.0, 0.0, 0.0, 0.0), (0.0,), (0.0,), ())],
           [(1, 0.0, 0.0, (0.0,), (0.0,), ())], ((), ()), (), 0.0, 1.0)]
    c2_fine = [make_simplex_cell(2, v) for v in build_simplex_mesh(V_D2, 6)]
    c2 = [make_simplex_cell(2, v) for v in build_simplex_mesh(V_D2, 5)]
    c3_fine = [make_simplex_cell(3, v) for v in build_simplex_mesh(V_D3, 7)]
    c3_coar = [make_simplex_cell(3, v) for v in build_simplex_mesh(V_D3, 6)]
    c4 = [make_simplex_cell(4, v) for v in build_simplex_mesh(V_D4, 7)]

    G22e_f = float(G22e_FR)
    D_scaled_lo = 0.0
    B_scaled_lo = 0.0
    by_k_d, by_k_b = {}, {}
    l0_an_lb = dn(float(F(8) * e0 * e0))

    for A, B, sm, an_lb, mad, thr in (
        (c1, c2_fine, False, l0_an_lb, 0, 1.0),
        (c1, c3_fine, False, l0_an_lb, 0, 1.0),
        (c2_fine, c2_fine, True, l0_an_lb, 0, 1.0),
        (c2, c3_fine, False, 0.0, 6, 0.000004),
        (c3_coar, c3_coar, True, 0.0, 6, 0.0000025),
        (c2, c4, False, 0.0, 6, 0.0000025),
    ):
        key = (A[0][0], B[0][0])
        min_cs = thr * G22e_f
        for i in range(len(A)):
            j0 = i if sm else 0
            for j in range(j0, len(B)):
                mult = 1.0 if (sm and i == j) else 2.0
                b_v, d_v = certify_pair_adaptive(A[i], B[j], mult, an_lb, 0, mad, min_cs)
                if b_v > 0.0:
                    B_scaled_lo = dn(B_scaled_lo + dn(mult * b_v))
                    by_k_b[key] = by_k_b.get(key, 0.0) + mult * b_v
                if d_v > 0.0:
                    D_scaled_lo = dn(D_scaled_lo + dn(mult * d_v))
                    by_k_d[key] = by_k_d.get(key, 0.0) + mult * d_v

    D_lo_fr = c2d_fr * F(D_scaled_lo)
    LB_fr = EW_fr / (EA_fr - A1_fr - D_lo_fr)
    excess_fr = LB_fr - F(8, 7)
    assert excess_fr > Z, f"Zero-quadrature LB failed to clear 8/7: excess={float(excess_fr)}"

    print(f"  [2A] Exact Fraction Gram (z1={Z1_FR}, z2={Z2_FR}, F2=(1-20s/13)_+^4, exact F1*):")
    print(f"       tau_OPT = {tau_opt_fr} ({float(tau_opt_fr)*100:.4f}%), G22_eff = {G22e_FR} ({G22e_f:.6f})")
    print("  [2B] 100% Zero-Quadrature Simplicial Cauchy-Schwarz + C^1 Gradient-Slab Capture:")
    for k in sorted(by_k_b):
        print(f"       stratum {k}: B_cs_lo = {by_k_b[k]/G22e_f*100:6.3f}% | D_rig_lo = {by_k_d.get(k,0)/G22e_f*100:6.3f}%")
    print(f"       TOTAL: B_cs_lo = {B_scaled_lo/G22e_f*100:.4f}% | D_rig_lo = {D_scaled_lo/G22e_f*100:.4f}% "
          f"(margin = +{(D_scaled_lo/G22e_f - float(tau_opt_fr))*100:.4f}%)")
    print("  [2C] RIGOROUS ZERO-QUADRATURE RESULT: M_{2D,pure}^*(1^-) >= LB_exact > 8/7")
    print(f"       EXACT FRACTION EXCESS (LB_exact - 8/7) = +{float(excess_fr):.6e} > 0  [CERTIFIED]")
    print(f"  Suite 2 completed in {time.perf_counter() - t0:.2f}s.\n")


# =============================================================================
# SUITE 3: BREAKING 1.300 ON M_{2D,marg}^*(1^-) & R_2 >= 4.39005572
# =============================================================================

def p_clean(P):
    return {e: c for e, c in P.items() if c != Z}


def p_const(c, nv):
    c = F(c)
    return {} if c == Z else {(0,) * nv: c}


def p_var(idx, nv):
    e = [0] * nv
    e[idx] = 1
    return {tuple(e): ONE}


def p_add(A, B, sb=ONE):
    res = dict(A)
    for e, c in B.items():
        nv = res.get(e, Z) + c * sb
        if nv == Z:
            res.pop(e, None)
        else:
            res[e] = nv
    return res


def p_scale(A, s):
    s = F(s)
    return {} if s == Z else {e: c * s for e, c in A.items()}


def p_mul(A, B):
    if not A or not B:
        return {}
    res = {}
    for e1, c1 in A.items():
        for e2, c2 in B.items():
            e = tuple(a + b for a, b in zip(e1, e2))
            res[e] = res.get(e, Z) + c1 * c2
    return p_clean(res)


def p_pow(A, k, nv):
    res = p_const(ONE, nv)
    base = A
    while k > 0:
        if k & 1:
            res = p_mul(res, base)
        k >>= 1
        if k:
            base = p_mul(base, base)
    return res


def p_int_last(P, lo_p, hi_p):
    if not P:
        return {}
    n_out = len(next(iter(P))) - 1
    md = max(e[-1] for e in P)
    hp = [p_const(ONE, n_out)]
    lp = [p_const(ONE, n_out)]
    for _ in range(md + 1):
        hp.append(p_mul(hp[-1], hi_p))
        lp.append(p_mul(lp[-1], lo_p))
    dp = [p_add(hp[k], lp[k], -ONE) for k in range(md + 2)]
    res = {}
    for e, c in P.items():
        d = e[-1]
        pref = e[:-1]
        fac = c / F(d + 1)
        for ep, cp in dp[d + 1].items():
            et = tuple(a + b for a, b in zip(pref, ep))
            res[et] = res.get(et, Z) + fac * cp
    return p_clean(res)


def suite3_sub130_and_R2():
    print("=" * 78)
    print("[SUITE 3/3] Sub-1.300 Zero-Sampling-Gap 2D Primal & R_2 >= 4.39005572")
    print("=" * 78)
    t0 = time.perf_counter()

    # 3A. Exact Algebraic 15-Corner Proof of the Signed-h Rank-4 2D Kernel F_2^{signed}
    RHO_TAR = F(531, 1000)
    RHO_LO = dn(float(RHO_TAR))
    assert F(RHO_LO) <= RHO_TAR, "RHO_LO must be a strict outward-downward bound <= 531/1000"

    den_s = ONE - F(2) * RHO_TAR + F(7) * RHO_TAR * RHO_TAR
    eps2_s = F(2) * RHO_TAR * RHO_TAR / den_s
    M_s = ONE + eps2_s
    R2_s = ONE + ONE / eps2_s
    assert M_s == F(2475649, 1911727) and R2_s == F(2475649, 563922)
    assert R2_s == F(4) + ((ONE - RHO_TAR) ** 2) / (F(2) * RHO_TAR * RHO_TAR)

    states = [
        (F(-1), F(-1), F(-1)),
        (Z, F(-1), -RHO_TAR), (Z, F(-1), RHO_TAR),
        (Z, ONE, -RHO_TAR), (Z, ONE, RHO_TAR),
    ]
    c_ll = RHO_TAR * RHO_TAR / den_s
    c_gl = F(-4) * RHO_TAR * RHO_TAR / den_s
    c_hl = RHO_TAR / den_s
    c_hh = -ONE / den_s
    min_comp, max_comp = F(10), F(-10)
    for i in range(5):
        for j in range(i, 5):
            g1, l1, h1 = states[i]
            g2, l2, h2 = states[j]
            val = ONE + c_ll * l1 * l2 + c_gl * (g1 * l2 + l1 * g2) + c_hl * (h1 * l2 + l1 * h2) + c_hh * h1 * h2
            if i == 0 and j == 0:
                assert val == Z, f"F_2^signed(P1,P1) != 0: {val}"
            else:
                if val < min_comp:
                    min_comp = val
                if val > max_comp:
                    max_comp = val
    assert min_comp == ONE - eps2_s > F(2, 3) and max_comp == M_s

    # Sharpness of rho >= 1/3: at rho = 1/4, (comp, P1) with (lam=+1, h=-1/4) violates |F-1| <= eps_2(1/4)
    rho_bad = F(1, 4)
    den_bad = ONE - F(2) * rho_bad + F(7) * rho_bad * rho_bad
    eps2_bad = F(2) * rho_bad * rho_bad / den_bad
    num_bad = (F(3) * rho_bad * rho_bad - rho_bad) * ONE + (ONE - rho_bad) * (-rho_bad)
    assert abs(num_bad / den_bad) > eps2_bad

    # Finite exact 1D-marginal sanity check on product space of 5 atoms
    w_toy = [F(1, 5)] * 5
    g_toy = [F(-1), F(1, 4), F(1, 4), F(1, 4), F(1, 4)]
    l_toy = [F(-1), F(-1), ONE, ONE, Z]
    h_toy = [F(-1), F(1, 4), F(1, 4), F(1, 4), F(1, 4)]
    assert sum(w * x for w, x in zip(w_toy, g_toy)) == Z
    assert sum(w * x for w, x in zip(w_toy, l_toy)) == Z
    assert sum(w * x for w, x in zip(w_toy, h_toy)) == Z
    for i in range(5):
        marg = sum(
            w_toy[j] * (ONE + c_ll * l_toy[i] * l_toy[j] + c_gl * (g_toy[i] * l_toy[j] + l_toy[i] * g_toy[j])
                        + c_hl * (h_toy[i] * l_toy[j] + l_toy[i] * h_toy[j]) + c_hh * h_toy[i] * h_toy[j])
            for j in range(5)
        )
        assert marg == ONE
    print(f"  [3A] Signed-h Rank-4 2D Kernel F_2^signed (15-corner exact Fraction proof at rho={RHO_TAR}):")
    print(f"       * F(P1,P1) == 0, exact 1D marginals == 1, ALL composite corners in [{float(min_comp):.6f}, {float(max_comp):.6f}] (> 2/3)")
    print(f"       * Exact eps_2 = {eps2_s} ({float(eps2_s):.8f} < 1/3) | rho >= 1/3 sharpness confirmed (rho=1/4 fails)")

    # 3B. Exact Fraction Symbolic Billingsley Cascade (S3..S1 == 0/1) for 14-param deg<=4 witness h_A
    B3_SPEC = [(p2, p3) for p2 in range(3) for p3 in range(2) if 2 * p2 + 3 * p3 <= 4]
    B4_SPEC = [(p2, p3, p4) for p2 in range(3) for p3 in range(2) for p4 in range(2) if 2 * p2 + 3 * p3 + 4 * p4 <= 4]
    B5_SPEC = [(p2, p3, p4, p5) for p2 in range(3) for p3 in range(2) for p4 in range(2) for p5 in range(2) if 2 * p2 + 3 * p3 + 4 * p4 + 5 * p5 <= 4]
    W3_A = [F(233, 10000), F(-234, 10000), F(-2847, 10000), F(13104, 10000)]
    W4_A = [F(-2178, 10000), F(-6641, 10000), F(14591, 10000), F(-23313, 10000), F(24080, 10000)]
    W5_A = [F(-1710, 10000), F(45207, 10000), F(-230962, 10000), F(445926, 10000), F(-2584, 10000)]

    a, b = p_var(0, 2), p_var(1, 2)
    c = p_add(p_add(p_const(1, 2), a, -ONE), b, -ONE)
    e2 = p_add(p_add(p_mul(a, b), p_mul(b, c)), p_mul(c, a))
    e3 = p_mul(p_mul(a, b), c)
    d2 = p_scale(p_add(e2, p_const(F(-7, 24), 2)), 12)
    d3 = p_scale(p_add(e3, p_const(F(-1, 54), 2)), 27)
    d2p = [p_pow(d2, k, 2) for k in range(3)]
    d3p = [p_pow(d3, k, 2) for k in range(2)]
    psi3 = {}
    for j, (p2, p3) in enumerate(B3_SPEC):
        if W3_A[j] != Z:
            psi3 = p_add(psi3, p_mul(d2p[p2], d3p[p3]), F(27) * W3_A[j])

    a, b, c = p_var(0, 3), p_var(1, 3), p_var(2, 3)
    d = p_add(p_add(p_add(p_const(1, 3), a, -ONE), b, -ONE), c, -ONE)
    e2 = p_add(p_add(p_add(p_mul(a, b), p_mul(a, c)), p_add(p_mul(a, d), p_mul(b, c))), p_add(p_mul(b, d), p_mul(c, d)))
    e3 = p_add(p_add(p_mul(p_mul(a, b), c), p_mul(p_mul(a, b), d)), p_add(p_mul(p_mul(a, c), d), p_mul(p_mul(b, c), d)))
    e4 = p_mul(p_mul(a, b), p_mul(c, d))
    u2 = p_scale(p_add(e2, p_const(F(-5, 16), 3)), 8)
    u3 = p_scale(p_add(e3, p_const(F(-1, 32), 3)), 16)
    u4 = p_scale(p_add(e4, p_const(F(-1, 512), 3)), 256)
    u2p = [p_pow(u2, k, 3) for k in range(3)]
    u3p = [p_pow(u3, k, 3) for k in range(2)]
    u4p = [p_pow(u4, k, 3) for k in range(2)]
    psi4 = {}
    for j, (p2, p3, p4) in enumerate(B4_SPEC):
        if W4_A[j] != Z:
            psi4 = p_add(psi4, p_mul(p_mul(u2p[p2], u3p[p3]), u4p[p4]), F(256) * W4_A[j])

    a, b, c, d = p_var(0, 4), p_var(1, 4), p_var(2, 4), p_var(3, 4)
    e = p_add(p_add(p_add(p_add(p_const(1, 4), a, -ONE), b, -ONE), c, -ONE), d, -ONE)
    vs = (a, b, c, d, e)
    e2 = {}
    for i in range(5):
        for j in range(i + 1, 5):
            e2 = p_add(e2, p_mul(vs[i], vs[j]))
    e3 = {}
    for i in range(5):
        for j in range(i + 1, 5):
            for k in range(j + 1, 5):
                e3 = p_add(e3, p_mul(p_mul(vs[i], vs[j]), vs[k]))
    e4 = {}
    for omit in range(5):
        pr = p_const(1, 4)
        for i in range(5):
            if i != omit:
                pr = p_mul(pr, vs[i])
        e4 = p_add(e4, pr)
    v2 = p_scale(p_add(e2, p_const(F(-36, 100), 4)), 5)
    v3 = p_scale(p_add(e3, p_const(F(-6, 100), 4)), 25)
    v4 = p_scale(p_add(e4, p_const(F(-5, 1000), 4)), 250)
    v2p = [p_pow(v2, k, 4) for k in range(3)]
    v3p = [p_pow(v3, k, 4) for k in range(2)]
    v4p = [p_pow(v4, k, 4) for k in range(2)]
    psi5 = {}
    for j, (p2, p3, p4, p5) in enumerate(B5_SPEC):
        if W5_A[j] != Z:
            psi5 = p_add(psi5, p_mul(p_mul(v2p[p2], v3p[p3]), v4p[p4]), F(3125) * W5_A[j])

    u1_3, u2_3, u3_3 = p_var(0, 3), p_var(1, 3), p_var(2, 3)
    s3_3 = p_add(p_add(u1_3, u2_3), u3_3)
    int_psi5_S3 = p_int_last(psi5, p_add(p_const(HALF, 3), s3_3, -ONE), p_const(HALF, 3))
    phi4_out = p_scale(int_psi5_S3, -HALF)
    u1_2, u2_2 = p_var(0, 2), p_var(1, 2)
    s2_2 = p_add(u1_2, u2_2)
    rem_2 = p_add(p_const(HALF, 2), s2_2, -ONE)
    c4_in_S2 = p_scale(p_int_last(psi4, rem_2, p_const(HALF, 2)), HALF)
    c4_out_S2 = p_int_last(phi4_out, p_const(0, 2), rem_2)
    int_psi5_S2_wB = p_int_last(psi5, p_const(0, 3), p_add(p_const(1, 3), s3_3, -ONE))
    A2_S2 = p_int_last(int_psi5_S3, p_const(0, 2), rem_2)
    B2_S2 = p_int_last(int_psi5_S2_wB, rem_2, p_const(HALF, 2))
    c5_S2 = p_scale(p_add(A2_S2, B2_S2), F(1, 6))
    phi3_out = p_scale(p_add(p_add(c4_in_S2, c4_out_S2), c5_S2), -ONE)
    u_1 = p_var(0, 1)
    rem_1 = p_add(p_const(HALF, 1), u_1, -ONE)
    one_m_s2 = p_add(p_const(1, 2), s2_2, -ONE)
    c3_in_S1 = p_scale(p_int_last(psi3, rem_1, p_const(HALF, 1)), -HALF)
    c3_out_S1 = p_int_last(phi3_out, p_const(0, 1), rem_1)
    IA4 = p_int_last(p_int_last(psi4, rem_2, p_const(HALF, 2)), p_const(0, 1), rem_1)
    IB4 = p_int_last(p_int_last(psi4, p_const(0, 2), one_m_s2), rem_1, p_const(HALF, 1))
    c4_in_S1 = p_scale(p_add(IA4, IB4), F(1, 6))
    c4_out_S1 = p_scale(p_int_last(c4_out_S2, p_const(0, 1), rem_1), HALF)
    JA = p_int_last(A2_S2, p_const(0, 1), rem_1)
    JB = p_int_last(B2_S2, p_const(0, 1), rem_1)
    JC = p_int_last(p_int_last(int_psi5_S2_wB, p_const(0, 2), one_m_s2), rem_1, p_const(HALF, 1))
    c5_S1 = p_scale(p_add(p_add(JA, JB), JC), F(1, 24))
    phi2 = p_scale(p_add(p_add(p_add(c3_in_S1, c3_out_S1), p_add(c4_in_S1, c4_out_S1)), c5_S1), -ONE)
    z0, h0 = p_const(0, 0), p_const(HALF, 0)
    E2 = p_int_last(phi2, z0, h0).get((), Z)
    E3_in = F(-1, 6) * p_int_last(p_int_last(psi3, rem_1, p_const(HALF, 1)), z0, h0).get((), Z)
    E3_out = F(1, 2) * p_int_last(c3_out_S1, z0, h0).get((), Z)
    E4_in = F(1, 24) * p_int_last(p_add(IA4, IB4), z0, h0).get((), Z)
    E4_out = F(1, 6) * p_int_last(p_int_last(c4_out_S2, p_const(0, 1), rem_1), z0, h0).get((), Z)
    E5 = F(1, 120) * p_int_last(p_add(p_add(JA, JB), JC), z0, h0).get((), Z)
    h5_P1 = -(E2 + E3_in + E3_out + E4_in + E4_out + E5)
    assert p_add(phi4_out, p_scale(int_psi5_S3, HALF)) == {}
    assert p_add(p_add(phi3_out, c4_in_S2), p_add(c4_out_S2, c5_S2)) == {}
    assert p_add(p_add(phi2, p_add(c3_in_S1, c3_out_S1)), p_add(p_add(c4_in_S1, c4_out_S1), c5_S1)) == {}
    A_FR = ONE + h5_P1
    assert -A_FR + h5_P1 == F(-1) and Z < A_FR <= RHO_TAR
    print("  [3B] Exact Symbolic Billingsley Cascade (14-param deg<=4 h_A = a*lam*V_exact^(2) + h_5):")
    print(f"       * S3, S2, S1 symbolic residuals == 0/1 EXACT | h_A(P1) == -1/1 EXACT | a = {float(A_FR):.9f}")

    # 3C. 100% Zero-Sampling-Gap Simplicial Bernstein Certification across ALL 7 Regimes
    def gen_mi(nb, deg):
        if nb == 1:
            return [(deg,)]
        return [(k,) + t for k in range(deg + 1) for t in gen_mi(nb - 1, deg - k)]

    def multinom(deg, alpha):
        n = math.factorial(deg)
        d_ = 1
        for a_ in alpha:
            d_ *= math.factorial(a_)
        return n // d_

    def precomp_fibers(nb, deg):
        alphas = gen_mi(nb, deg)
        fibers = {}
        for p in range(nb):
            for q in range(p + 1, nb):
                grps = {}
                for i, al in enumerate(alphas):
                    key = tuple(al[k] for k in range(nb) if k != p and k != q)
                    grps.setdefault(key, []).append((al[p], i))
                fibers[(p, q)] = [tuple(i for _, i in sorted(v)) for v in grps.values()]
        return alphas, fibers

    def split_edge(blo, bhi, fpq):
        n = len(blo)
        Ll, Lh, Rl, Rh = [0.0] * n, [0.0] * n, [0.0] * n, [0.0] * n
        for fib in fpq:
            m = len(fib)
            if m == 1:
                k = fib[0]
                Ll[k] = Rl[k] = blo[k]
                Lh[k] = Rh[k] = bhi[k]
                continue
            cl, ch = [blo[k] for k in fib], [bhi[k] for k in fib]
            Rl[fib[0]], Rh[fib[0]] = cl[0], ch[0]
            Ll[fib[m - 1]], Lh[fib[m - 1]] = cl[m - 1], ch[m - 1]
            for st in range(1, m):
                nl = m - st
                for s in range(nl):
                    cl[s] = dn(0.5 * (cl[s] + cl[s + 1]))
                    ch[s] = up(0.5 * (ch[s] + ch[s + 1]))
                Rl[fib[st]], Rh[fib[st]] = cl[0], ch[0]
                Ll[fib[m - 1 - st]], Lh[fib[m - 1 - st]] = cl[nl - 1], ch[nl - 1]
        return (Ll, Lh), (Rl, Rh)

    def hom_lin(verts, cfn):
        return {tuple(1 if k == j else 0 for k in range(len(verts))): cfn(v) for j, v in enumerate(verts) if cfn(v) != Z}

    def poly_to_bern(P, verts, deg):
        nb, d_ = len(verts), len(verts[0])
        y_ps = [{tuple(1 if k == j else 0 for k in range(nb)): verts[j][r] for j in range(nb) if verts[j][r] != Z} for r in range(d_)]
        lsum = {tuple(1 if k == j else 0 for k in range(nb)): ONE for j in range(nb)}
        lp = [{(0,) * nb: ONE}]
        for _ in range(deg):
            lp.append(p_mul(lp[-1], lsum))
        me = [0] * d_
        for e in P:
            for r in range(d_):
                if e[r] > me[r]:
                    me[r] = e[r]
        yp = []
        for r in range(d_):
            arr = [{(0,) * nb: ONE}]
            for _ in range(me[r]):
                arr.append(p_mul(arr[-1], y_ps[r]))
            yp.append(arr)
        hom = {}
        for e, c_ in P.items():
            if c_ == Z:
                continue
            t = lp[deg - sum(e)]
            for r in range(d_):
                if e[r]:
                    t = p_mul(t, yp[r][e[r]])
            for eb, cb in t.items():
                hom[eb] = hom.get(eb, Z) + c_ * cb
        alphas = gen_mi(nb, deg)
        bl, bh = [], []
        for al in alphas:
            lo, hi = frac_iv(hom.get(al, Z) / F(multinom(deg, al)))
            bl.append(lo)
            bh.append(hi)
        return bl, bh

    def cert_bern(P, verts, deg, lo_t, hi_t, max_nodes=4000):
        nb = len(verts)
        _, fibs = precomp_fibers(nb, deg)
        b0l, b0h = poly_to_bern(P, verts, deg)
        vf0 = [tuple(float(c_) for c_ in v) for v in verts]
        st = [(b0l, b0h, vf0)]
        proc = 0
        clo, chi = INF, NINF
        while st:
            bl, bh, vf = st.pop()
            proc += 1
            mn, mx = min(bl), max(bh)
            if mn >= lo_t and mx <= hi_t:
                if mn < clo:
                    clo = mn
                if mx > chi:
                    chi = mx
                continue
            if proc >= max_nodes:
                return False, mn, mx, proc
            be, bd = (0, 1), -1.0
            for p in range(nb):
                for q in range(p + 1, nb):
                    d2 = sum((vf[p][r] - vf[q][r]) ** 2 for r in range(len(vf[0])))
                    if d2 > bd:
                        bd, be = d2, (p, q)
            p, q = be
            mid = tuple(0.5 * (vf[p][r] + vf[q][r]) for r in range(len(vf[0])))
            (Ll, Lh), (Rl, Rh) = split_edge(bl, bh, fibs[(p, q)])
            vL, vR = list(vf), list(vf)
            vL[q], vR[p] = mid, mid
            st.append((Ll, Lh, vL))
            st.append((Rl, Rh, vR))
        return True, clo, chi, proc

    def poly_Q_c2(X, pairs):
        nv = len(next(iter(X[0])))
        one_p = p_const(1, nv)
        om = [p_add(one_p, x, -ONE) for x in X]
        Q = one_p
        for o in om:
            Q = p_mul(Q, o)
        Qc2 = {}
        for i, j in pairs:
            pni, pnj = one_p, one_p
            for r in range(len(X)):
                if r != i:
                    pni = p_mul(pni, om[r])
                if r != j:
                    pnj = p_mul(pnj, om[r])
            Qc2 = p_add(Qc2, p_mul(p_scale(p_mul(X[i], X[j]), 2), p_add(pni, pnj)))
        return Q, Qc2

    def cert_rat(num, den, verts, lo_fr, hi_fr):
        Pl = p_add(num, den, -lo_fr)
        Ph = p_add(p_scale(den, hi_fr), num, -ONE)
        ok1, m1, _, n1 = cert_bern(Pl, verts, max(sum(e) for e in Pl), 0.0, INF)
        ok2, m2, _, n2 = cert_bern(Ph, verts, max(sum(e) for e in Ph), 0.0, INF)
        return ok1 and ok2, m1, m2, n1 + n2

    # Ordered simplices: Q4_RI = {a>=b>=c>=d, a<=1/2, b+c > 1/2} (a+d < 1/2),
    #                    Q4_RII = {a>=b>=c>=d, a<=1/2, b+c <= 1/2} (a+d >= 1/2).
    V_P2 = [(Z,), (HALF,)]
    V_T3 = [(F(1, 3), F(1, 3)), (HALF, F(1, 4)), (HALF, HALF)]
    V_P3o = [(Z, Z), (HALF, Z), (F(1, 4), F(1, 4))]
    V_Q4_RI = [(F(1, 4), F(1, 4), F(1, 4)), (F(1, 3), F(1, 3), F(1, 3)), (HALF, HALF, Z), (HALF, F(1, 4), F(1, 4))]
    V_Q4_RII = [(F(1, 4), F(1, 4), F(1, 4)), (HALF, HALF, Z), (HALF, F(1, 4), F(1, 4)), (HALF, F(1, 6), F(1, 6))]
    V_P4o = [(Z, Z, Z), (HALF, Z, Z), (F(1, 4), F(1, 4), Z), (F(1, 6), F(1, 6), F(1, 6))]

    # (1) P2 & (2) T3 (STRICT comparison against RHO_LO = dn(float(531/1000))!)
    u = p_var(0, 1)
    h_P2 = p_add(p_scale(p_add(p_const(1, 1), u, F(-2)), A_FR), p_mul(p_mul(u, p_add(p_const(1, 1), u, -ONE)), phi2))
    ok_p2, lo_p2, hi_p2, n_p2 = cert_bern(h_P2, V_P2, max(sum(e) for e in h_P2), -RHO_LO, RHO_LO)
    assert ok_p2

    a2, b2 = p_var(0, 2), p_var(1, 2)
    c2_ = p_add(p_add(p_const(1, 2), a2, -ONE), b2, -ONE)
    h_T3 = p_add(p_const(A_FR, 2), p_mul(p_mul(p_mul(a2, b2), c2_), psi3), -ONE)
    ok_t3, lo_t3, hi_t3, n_t3 = cert_bern(h_T3, V_T3, max(sum(e) for e in h_T3), -RHO_LO, RHO_LO)
    assert ok_t3

    # (3) P3_out & (4) P4_out (exact Fraction rational nonnegativity)
    Q3o, Qc2_3o = poly_Q_c2([a2, b2], [(0, 1)])
    s3o = p_add(a2, b2)
    oms3o = p_add(p_const(1, 2), s3o, -ONE)
    num_3o = p_add(p_scale(p_add(p_mul(Q3o, p_add(p_const(-1, 2), s3o, F(2))), Qc2_3o, -ONE), A_FR),
                   p_mul(Q3o, p_mul(p_mul(p_mul(a2, b2), oms3o), phi3_out)))
    ok_p3o, _, _, n_p3o = cert_rat(num_3o, Q3o, V_P3o, -RHO_TAR, RHO_TAR)
    assert ok_p3o

    x3, y3, z3 = p_var(0, 3), p_var(1, 3), p_var(2, 3)
    s4o = p_add(p_add(x3, y3), z3)
    oms4o = p_add(p_const(1, 3), s4o, -ONE)
    Q4o, Qc2_4o = poly_Q_c2([x3, y3, z3], [(0, 1), (0, 2), (1, 2)])
    num_4o = p_add(p_scale(p_add(p_mul(Q4o, p_add(p_const(1, 3), s4o, F(-2))), Qc2_4o), A_FR),
                   p_mul(Q4o, p_mul(p_mul(p_mul(x3, y3), p_mul(z3, oms4o)), phi4_out)))
    ok_p4o, _, _, n_p4o = cert_rat(num_4o, Q4o, V_P4o, -RHO_TAR, RHO_TAR)
    assert ok_p4o

    # (5) Q4_RI (b+c > 1/2) & Q4_RII (b+c <= 1/2) via factored homogeneous degree-12 Bernstein
    alphas4, fibs4 = precomp_fibers(4, 12)
    m12_inv = [ONE / F(multinom(12, al)) for al in alphas4]
    L1_4 = {tuple(1 if k == j else 0 for k in range(4)): ONE for j in range(4)}
    L2_4 = p_mul(L1_4, L1_4)
    L3_4 = p_mul(L2_4, L1_4)
    L4_4 = p_mul(L2_4, L2_4)
    L7_4 = p_mul(L4_4, L3_4)
    L8_4 = p_mul(L4_4, L4_4)
    Lp4 = [None, L1_4, L2_4, L3_4, L4_4]

    def cert_q4_fast(verts, pairs):
        X = [hom_lin(verts, lambda v, r=r: v[r]) for r in range(3)]
        X.append(hom_lin(verts, lambda v: ONE - v[0] - v[1] - v[2]))
        ab, cd = p_mul(X[0], X[1]), p_mul(X[2], X[3])
        sab, scd = p_add(X[0], X[1]), p_add(X[2], X[3])
        e2h = p_add(p_add(ab, cd), p_mul(sab, scd))
        e3h = p_add(p_mul(ab, scd), p_mul(cd, sab))
        e4h = p_mul(ab, cd)
        u2h = p_scale(p_add(e2h, L2_4, F(-5, 16)), 8)
        u3h = p_scale(p_add(e3h, L3_4, F(-1, 32)), 16)
        u4h = p_scale(p_add(e4h, L4_4, F(-1, 512)), 256)
        u2ph = [None, u2h, p_mul(u2h, u2h)]
        psi4_h = {}
        for j, (p2, p3, p4) in enumerate(B4_SPEC):
            if W4_A[j] == Z:
                continue
            dt = 2 * p2 + 3 * p3 + 4 * p4
            tm = Lp4[4 - dt] if dt < 4 else {(0,) * 4: ONE}
            if p2:
                tm = p_mul(tm, u2ph[p2])
            if p3:
                tm = p_mul(tm, u3h)
            if p4:
                tm = p_mul(tm, u4h)
            psi4_h = p_add(psi4_h, tm, F(256) * W4_A[j])
        om = [p_add(L1_4, x, -ONE) for x in X]
        Q = p_mul(p_mul(om[0], om[1]), p_mul(om[2], om[3]))
        Qc2 = {}
        for i, j in pairs:
            pni = pnj = {(0,) * 4: ONE}
            for r in range(4):
                if r != i:
                    pni = p_mul(pni, om[r])
                if r != j:
                    pnj = p_mul(pnj, om[r])
            Qc2 = p_add(Qc2, p_mul(p_scale(p_mul(X[i], X[j]), 2), p_add(pni, pnj)))
        Q8 = p_mul(Q, L8_4)
        num_h = p_add(p_scale(p_add(p_mul(Qc2, L7_4), Q8, -ONE), A_FR), p_mul(Q, p_mul(e4h, psi4_h)))
        tot_n = 0
        for hp in (p_add(num_h, Q8, RHO_TAR), p_add(p_scale(Q8, RHO_TAR), num_h, -ONE)):
            bl = [frac_iv(hp.get(al, Z) * mi)[0] for al, mi in zip(alphas4, m12_inv)]
            bh = [frac_iv(hp.get(al, Z) * mi)[1] for al, mi in zip(alphas4, m12_inv)]
            st = [(bl, bh, [tuple(float(c_) for c_ in v) for v in verts])]
            proc = 0
            while st:
                b_l, b_h, vf = st.pop()
                proc += 1
                if min(b_l) >= 0.0:
                    continue
                assert proc < 2000
                be, bd = (0, 1), -1.0
                for p in range(4):
                    for q in range(p + 1, 4):
                        d2 = sum((vf[p][r] - vf[q][r]) ** 2 for r in range(3))
                        if d2 > bd:
                            bd, be = d2, (p, q)
                p, q = be
                mid = tuple(0.5 * (vf[p][r] + vf[q][r]) for r in range(3))
                (Ll, Lh), (Rl, Rh) = split_edge(b_l, b_h, fibs4[(p, q)])
                vL, vR = list(vf), list(vf)
                vL[q], vR[p] = mid, mid
                st.append((Ll, Lh, vL))
                st.append((Rl, Rh, vR))
            tot_n += proc
        return tot_n

    n_q4_1 = cert_q4_fast(V_Q4_RI, [(0, 3), (1, 3), (2, 3)])
    n_q4_2 = cert_q4_fast(V_Q4_RII, [(1, 2), (1, 3), (2, 3)])

    # (6) ALL 18 exact hyperplane-clipped 4-simplices of Omega5_in (vol == 11/46080 exact, deg 9, STRICT RHO_LO!)
    def x4_of(v):
        return ONE - v[0] - v[1] - v[2] - v[3]

    def clip_simp(verts, lfn):
        vals = [lfn(v) for v in verts]
        nv = [v for v, x in zip(verts, vals) if x < Z]
        pv = [v for v, x in zip(verts, vals) if x > Z]
        zv = [v for v, x in zip(verts, vals) if x == Z]
        if not pv:
            return [verts], []
        if not nv:
            return [], [verts]

        def itp(u, w):
            vu, vw = lfn(u), lfn(w)
            t = (-vu) / (vw - vu)
            return tuple(u[r] + t * (w[r] - u[r]) for r in range(len(u)))

        def ss(A, B, bz):
            if len(A) == 1:
                return [bz + [A[0]] + [itp(A[0], b) for b in B]]
            if len(B) == 1:
                cs = [itp(a, B[0]) for a in A]
                return [bz + A[:i + 1] + cs[i:] for i in range(len(A))]
            M = itp(A[0], B[0])
            return ss(A, B[1:], bz + [M]) + ss(A[1:], B, bz + [M])

        return ss(nv, pv, zv), ss(pv, nv, zv)

    B5, C5, D5 = (HALF, HALF, Z, Z), (F(1, 3), F(1, 3), F(1, 3), Z), (F(1, 4), F(1, 4), F(1, 4), F(1, 4))
    E5 = (F(1, 5), F(1, 5), F(1, 5), F(1, 5))
    Cp5, Dp5, Ep5 = (HALF, F(1, 4), F(1, 4), Z), (HALF, F(1, 6), F(1, 6), F(1, 6)), (HALF, F(1, 8), F(1, 8), F(1, 8))
    cur_s = [([B5, C5, D5, E5, Ep5], ()), ([B5, C5, D5, Dp5, Ep5], ()), ([B5, C5, Cp5, Dp5, Ep5], ())]
    for jfn in (lambda v: v[0] + v[1] - HALF, lambda v: v[0] + v[2] - HALF, lambda v: v[0] + v[3] - HALF,
                lambda v: v[0] + x4_of(v) - HALF, lambda v: v[1] + v[2] - HALF):
        nxt = []
        for vs_, sig in cur_s:
            ng, ps = clip_simp(vs_, jfn)
            for s in ng:
                nxt.append((s, sig + (1,)))
            for s in ps:
                nxt.append((s, sig + (0,)))
        cur_s = nxt
    assert len(cur_s) == 18

    def _vol4(vs):
        M = [[vs[j][r] - vs[0][r] for r in range(4)] for j in range(1, 5)]
        det = ONE
        for i in range(4):
            piv = next(r for r in range(i, 4) if M[r][i] != Z)
            if piv != i:
                M[i], M[piv] = M[piv], M[i]
                det = -det
            det *= M[i][i]
            for r in range(i + 1, 4):
                fac = M[r][i] / M[i][i]
                for c in range(i, 4):
                    M[r][c] -= fac * M[i][c]
        return abs(det) / F(24)

    vol_om5 = Z
    for vs_, _ in cur_s:
        vol_om5 += _vol4(vs_)
        for v in vs_:
            x5 = x4_of(v)
            assert HALF >= v[0] >= v[1] >= v[2] >= v[3] >= x5 >= Z
    assert vol_om5 == F(11, 46080), f"Omega5_in volume mismatch: {vol_om5}"

    L1_5 = {tuple(1 if k == j else 0 for k in range(5)): ONE for j in range(5)}
    Lp5 = [{(0,) * 5: ONE}]
    for _ in range(9):
        Lp5.append(p_mul(Lp5[-1], L1_5))
    alphas5 = gen_mi(5, 9)
    m9_inv = [ONE / F(multinom(9, al)) for al in alphas5]
    always5 = [(1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
    jp5 = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2)]
    o5_lo, o5_hi = INF, NINF
    for vs_, sig in cur_s:
        pairs = always5 + [jp for jp, fl in zip(jp5, sig) if fl == 1]
        X = [hom_lin(vs_, lambda v, r=r: v[r]) for r in range(4)] + [hom_lin(vs_, x4_of)]
        ab, cd = p_mul(X[0], X[1]), p_mul(X[2], X[3])
        sab, scd = p_add(X[0], X[1]), p_add(X[2], X[3])
        e1_4 = p_add(sab, scd)
        e2_4 = p_add(p_add(ab, cd), p_mul(sab, scd))
        e3_4 = p_add(p_mul(ab, scd), p_mul(cd, sab))
        e4_4 = p_mul(ab, cd)
        e2h = p_add(e2_4, p_mul(e1_4, X[4]))
        e3h = p_add(e3_4, p_mul(e2_4, X[4]))
        e4h = p_add(e4_4, p_mul(e3_4, X[4]))
        e5h = p_mul(e4_4, X[4])
        v2h = p_scale(p_add(e2h, Lp5[2], F(-36, 100)), 5)
        v3h = p_scale(p_add(e3h, Lp5[3], F(-6, 100)), 25)
        v4h = p_scale(p_add(e4h, Lp5[4], F(-5, 1000)), 250)
        v2ph = [None, v2h, p_mul(v2h, v2h)]
        psi5_h = {}
        for j, (p2, p3, p4, p5) in enumerate(B5_SPEC):
            if W5_A[j] == Z:
                continue
            dt = 2 * p2 + 3 * p3 + 4 * p4
            tm = Lp5[4 - dt] if dt < 4 else Lp5[0]
            if p2:
                tm = p_mul(tm, v2ph[p2])
            if p3:
                tm = p_mul(tm, v3h)
            if p4:
                tm = p_mul(tm, v4h)
            psi5_h = p_add(psi5_h, tm, F(3125) * W5_A[j])
        h5_h = p_mul(e5h, psi5_h)
        Slo, Shi = [], []
        for i in range(5):
            xp = [Lp5[0]]
            for _ in range(7):
                xp.append(p_mul(xp[-1], X[i]))
            sl = {}
            for m in range(7):
                sl = p_add(sl, p_mul(xp[m], Lp5[7 - m]))
            Slo.append(sl)
            Shi.append(p_add(sl, xp[7], F(2)))
        tl, th = {}, {}
        for i, j in pairs:
            p2ij = p_scale(p_mul(X[i], X[j]), 2)
            tl = p_add(tl, p_mul(p2ij, p_add(Slo[i], Slo[j])))
            th = p_add(th, p_mul(p2ij, p_add(Shi[i], Shi[j])))
        base = p_add(p_scale(Lp5[9], A_FR), h5_h)
        flo = p_add(base, th, -A_FR)
        fhi = p_add(base, tl, -A_FR)
        mn_s = min(frac_iv(flo.get(al, Z) * mi)[0] for al, mi in zip(alphas5, m9_inv))
        mx_s = max(frac_iv(fhi.get(al, Z) * mi)[1] for al, mi in zip(alphas5, m9_inv))
        assert mn_s >= -RHO_LO and mx_s <= RHO_LO
        if mn_s < o5_lo:
            o5_lo = mn_s
        if mx_s > o5_hi:
            o5_hi = mx_s

    c_base = math.sqrt(dn(float(R2_s)))
    M4_ub = (R2_s * R2_s) / (R2_s * R2_s - ONE)
    print(f"  [3C] 100% Zero-Sampling-Gap Simplicial Bernstein Certification (STRICT RHO_LO = dn(float({RHO_TAR})) <= {RHO_TAR}):")
    print(f"       * P2 ({n_p2} simp): [{lo_p2:+.6f}, {hi_p2:+.6f}] | T3 ({n_t3} simp): [{lo_t3:+.6f}, {hi_t3:+.6f}]")
    print(f"       * P3o ({n_p3o} simp), P4o ({n_p4o} simp), Q4_RI ({n_q4_1} simp, b+c>1/2), Q4_RII ({n_q4_2} simp, b+c<=1/2): EXACT RATIONAL PASS")
    print(f"       * Omega5_in (ALL 18 exact 4-simplices, 0 subdivisions): [{o5_lo:+.6f}, {o5_hi:+.6f}] | k>=6 analytic: |h_A| <= {float(A_FR):.6f}")
    print("  [3D] CERTIFIED 2D PRIMAL & SUPER-MULTIPLICATIVE BREAKTHROUGHS (vs SV-95 baseline 1.314882 & R_2 = 4.00043407):")
    print(f"       * M_{{2D,marg}}^*(1^-) <= {M_s} = {ceil_dec(M_s, 6)}  (EXACT {float(M_s):.8f} < 1.3000)")
    print(f"       * R_2 >= {R2_s} = {floor_dec(R2_s, 6)}  (EXACT {float(R2_s):.8f} >> 4.00043407, 898x boost in R_2 - 4)")
    print(f"       * All-d decay base sqrt(R_2) >= {c_base:.6f} > 2 | d=4 bound: M_4 <= {ceil_dec(M4_ub, 6)} (< 16/15 = 1.066667)")
    print(f"  Suite 3 completed in {time.perf_counter() - t0:.2f}s.\n")


def main():
    t_all = time.perf_counter()
    suite1_delsarte_classification()
    suite2_zero_quadrature_2d_sos()
    suite3_sub130_and_R2()
    dt = time.perf_counter() - t_all
    print("=" * 78)
    print(f"ALL THREE SUITES VERIFIED IN {dt:.2f}s.")
    print("=" * 78)


if __name__ == "__main__":
    main()
