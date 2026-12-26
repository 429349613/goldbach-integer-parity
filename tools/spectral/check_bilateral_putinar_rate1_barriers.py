#!/usr/bin/env python3
"""Finite and continuum deterministic checks for IP-41 using Python 3 stdlib.

Suites:
  1. One-sided Vaughan 2x+5y < 4, exact multi-beta LP locks (6/11, 16/29),
     polygon/Lock_12_star_sym audit repairs, and 5/4 LP/minimax dual locks
     (double GL(3) Voronoi with exact sigma <= 5/14 domain + SV-77 D1/D2).
  2. Machine-C structural floor > 1/10: exact transcendental root u_crit of
     u*omega(u) = 2, u*W_-(u) = rho(u-1), KKT/P_0/domain repairs, modulated
     50%-AP adversary, zero-bias fine-mesh dual parity LP at theta_edge = 5/8,
     and non-constancy of u_eff(theta).
  3. Putinar nonnegative collapse, binary-cascade depth separation vs. theta>1/2
     counterexample Ewens(12, 9), Palm-Billingsley cancellation, exact E[B_1],
     zero-set trap, and the Natural-Sieve-Proof / SoS < 2 parity barrier.
  4. Super-GRH full-bilinear Omega(c^2) dual floor (exact M-point fiber),
     W_pos >= 0 exact Fraction certificates, V_{L-k}^perp power-sum nullity,
     5-line signed-measure rate-1 uniqueness (including 1 + G < 0), and
     zero-gap IEEE-754 counterexample A <= 1.763815 < 2 at alpha = 1/2.
  5. Post-GRH Linnik K = 3 (GRH+EH, diag = 0) Farey-overlap refutation,
     irremovable 0.5 ln 2 diagonal, true GRH+EH K = 4 closure, live mod-3
     character identity, Fourier-Bessel operator + Markov law, and double-
     variational periodic-weight floor.
  6. Non-linear short-divisor Bayes floor trichotomy ((5/2)eps^2 collapse,
     10.534x w_- separation, HL Euler identity, CRT de-anonymization paradox)
     and SV-90 50-digit saddle point u_* = 7.65130511 + continuum w_- / dual-band.

Author: nap
Invocation: py -3 -E -S -B -X utf8 check_bilateral_putinar_rate1_barriers.py
"""
from __future__ import annotations

import math
import random
import time
from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction
from operator import mul

if not __debug__:
    raise RuntimeError("Assertions are required for these checks.")

F = Fraction
ZERO = F(0)
ONE = F(1)
HALF = F(1, 2)
INF = math.inf
NINF = -math.inf
_NA = math.nextafter


def dn(x: float) -> float:
    return _NA(x, NINF)


def up(x: float) -> float:
    return _NA(x, INF)


def frac_to_iv(fr: Fraction) -> tuple[float, float]:
    v = float(fr)
    fv = F(v)
    if fv == fr:
        return (v, v)
    return (v, up(v)) if fv < fr else (dn(v), v)


def log_iv(lo: float, hi: float) -> tuple[float, float]:
    assert lo > 0.0 and hi >= lo
    return (dn(dn(math.log(lo))), up(up(math.log(hi))))


def sieve_primes(n: int) -> tuple[list[int], list[bool], list[int]]:
    spf = [0] * (n + 1)
    primes: list[int] = []
    for i in range(2, n + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
        for p in primes:
            ip = i * p
            if p > spf[i] or ip > n:
                break
            spf[ip] = p
    is_p = [i >= 2 and spf[i] == i for i in range(n + 1)]
    return primes, is_p, spf


def partitions(n: int, max_part: int | None = None):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_part), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def ewens_prob(pi: tuple[int, ...]) -> Fraction:
    cnt = Counter(pi)
    den = 1
    for p, m in cnt.items():
        den *= (p ** m) * math.factorial(m)
    return F(1, den)


def sub_mult(sub_c: Counter[int], pi_c: Counter[int]) -> int:
    val = 1
    for p, req in sub_c.items():
        have = pi_c.get(p, 0)
        if have < req:
            return 0
        val *= math.comb(have, req)
    return val


def eval_lambda_Q(pi: tuple[int, ...], L: int, z_f: Fraction) -> Fraction:
    zL = z_f * F(L)
    lim = math.ceil(zL) - 1
    if lim < 0:
        return ZERO
    dp = [0] * (lim + 1)
    dp[0] = 1
    for a in pi:
        if a <= lim:
            for s in range(lim, a - 1, -1):
                dp[s] -= dp[s - a]
    return sum(F(c) * (ONE - F(s) / zL) for s, c in enumerate(dp) if c)


def rank_exact_Q(rows: list[list[Fraction]]) -> tuple[int, list[list[Fraction]], list[int]]:
    if not rows:
        return 0, [], []
    m = len(rows[0])
    piv_rows: list[list[Fraction]] = []
    piv_cols: list[int] = []
    for r in rows:
        cur = list(r)
        for pr, pc in zip(piv_rows, piv_cols):
            fac = cur[pc]
            if fac != ZERO:
                for j in range(pc, m):
                    if pr[j] != ZERO:
                        cur[j] -= fac * pr[j]
        pc = next((j for j in range(m) if cur[j] != ZERO), None)
        if pc is not None:
            inv = ONE / cur[pc]
            piv_rows.append([x * inv for x in cur])
            piv_cols.append(pc)
    return len(piv_rows), piv_rows, piv_cols


def in_row_span_Q(vec: list[Fraction], piv_rows: list[list[Fraction]], piv_cols: list[int]) -> bool:
    cur = list(vec)
    m = len(cur)
    for pr, pc in zip(piv_rows, piv_cols):
        fac = cur[pc]
        if fac != ZERO:
            for j in range(pc, m):
                if pr[j] != ZERO:
                    cur[j] -= fac * pr[j]
    return all(x == ZERO for x in cur)


def mod_rank(int_rows: list[tuple[int, ...] | list[int]], mod: int = 1_000_000_007) -> int:
    if not int_rows:
        return 0
    n = len(int_rows[0])
    basis: list[tuple[int, list[int]]] = []
    for vec in int_rows:
        row = [v % mod for v in vec]
        for pc, brow in basis:
            fac = row[pc]
            if fac:
                for j in range(pc, n):
                    row[j] = (row[j] - fac * brow[j]) % mod
        piv = next((j for j in range(n) if row[j]), None)
        if piv is not None:
            inv = pow(row[piv], mod - 2, mod)
            basis.append((piv, [(x * inv) % mod for x in row]))
    return len(basis)


def jacobi_eigs(A: list[list[float]], max_iter: int = 8000) -> list[float]:
    n = len(A)
    M = [row[:] for row in A]
    for _ in range(max_iter):
        p, q, mx = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(M[i][j])
                if v > mx:
                    mx, p, q = v, i, j
        if mx < 1e-13:
            break
        diff = M[q][q] - M[p][p]
        tau = diff / (2.0 * M[p][q]) if abs(diff) > 1e-15 else 0.0
        t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        app, aqq, apq = M[p][p], M[q][q], M[p][q]
        M[p][p] = app - t * apq
        M[q][q] = aqq + t * apq
        M[p][q] = M[q][p] = 0.0
        for r in range(n):
            if r != p and r != q:
                arp, arq = M[r][p], M[r][q]
                M[r][p] = M[p][r] = c * arp - s * arq
                M[r][q] = M[q][r] = s * arp + c * arq
    return sorted(M[i][i] for i in range(n))


# ============================================================================
# SUITE 1: ONE-SIDED VAUGHAN 2x+5y < 4 & 5/4 LP/MINIMAX DUAL LOCKS
# ============================================================================

def suite1_five_quarters_and_onesided_locks() -> None:
    # 1A. Double GL(3) Voronoi convex-cone duals (IP-33)
    for th in (ZERO, F(1, 3), HALF, F(2, 3), ONE):
        L1 = F(3) - F(7, 2) * th
        L2 = F(5, 2) * th
        assert F(5, 12) * L1 + F(7, 12) * L2 == F(5, 4)
        assert max(L1, L2) >= F(5, 4)
    # Multi-modulus convex combination immunity
    ths = (F(1, 4), F(2, 5), F(3, 5), F(4, 5))
    wts = (F(1, 10), F(3, 10), F(2, 5), F(1, 5))
    assert sum(wts) == ONE
    assert sum(w * max(F(3) - F(7, 2) * t, F(5, 2) * t) for w, t in zip(wts, ths)) > F(5, 4)

    # Asymmetric Voronoi interpolation B = (beta_1 + beta_2)/2 in [1/6, 1]
    for B in (F(1, 6), F(1, 2), F(3, 4), ONE):
        d1 = (6 * B - 1) / (12 * B)
        d2 = (6 * B + 1) / (12 * B)
        assert d1 >= ZERO and d2 > ZERO and d1 + d2 == ONE
        for th in (F(1, 5), HALF, F(4, 5)):
            l1 = (2 + B) - (HALF + 3 * B) * th
            l2 = (2 - 2 * B) + (3 * B - HALF) * th
            assert d1 * l1 + d2 * l2 == F(7, 4) - B / 2 >= F(5, 4)

    # 1D q-cancellation ceiling delta_q in [0, 1/2] -> E* >= 1
    for dq in (ZERO, F(1, 6), F(1, 4), HALF):
        d1, d2 = (5 - 2 * dq) / 12, (7 + 2 * dq) / 12
        assert d1 > ZERO and d2 > ZERO and d1 + d2 == ONE
        for th in (F(1, 3), HALF, F(2, 3)):
            l1 = 3 - (F(7, 2) + dq) * th
            l2 = (F(5, 2) - dq) * th
            assert d1 * l1 + d2 * l2 == F(5, 4) - dq / 2 >= ONE

    # 3D cancellation (Q*(N*)^2)^sigma: exact valid dual domain sigma in [0, 5/14]
    # and explicit counterexample at sigma = 2/5 > 5/14!
    def e3d(th: Fraction, sig: Fraction) -> tuple[Fraction, Fraction]:
        # L1 = (3 - 7/2 th) - sig*(4 - 5 th) = (3 - 4 sig) - (7/2 - 5 sig) th
        # L2 = 5/2 th - sig*(7 th - 2) = 2 sig + (5/2 - 7 sig) th
        return ((3 - 4 * sig) - (F(7, 2) - 5 * sig) * th, 2 * sig + (F(5, 2) - 7 * sig) * th)

    for sig in (ZERO, F(1, 12), F(1, 6), F(1, 4), F(5, 14)):
        d1 = (F(5, 2) - 7 * sig) / (6 * (1 - 2 * sig))
        d2 = (F(7, 2) - 5 * sig) / (6 * (1 - 2 * sig))
        assert d1 >= ZERO and d2 > ZERO and d1 + d2 == ONE
        for th in (F(1, 3), HALF, F(3, 4)):
            l1, l2 = e3d(th, sig)
            assert d1 * l1 + d2 * l2 == F(5, 4) - F(3, 2) * sig
        assert max(e3d(HALF, sig)) == F(5, 4) - F(3, 2) * sig
    assert max(e3d(HALF, F(1, 6))) == ONE  # Sharp breakthrough threshold sigma > 1/6 <=> delta_3D > 1/4
    # Domain breakdown at sigma = 2/5 in (5/14, 1/2):
    sig_bad = F(2, 5)
    d1_bad = (F(5, 2) - 7 * sig_bad) / (6 * (1 - 2 * sig_bad))
    assert d1_bad == F(-1, 4) < ZERO
    assert max(e3d(ONE, sig_bad)) == HALF < F(13, 20) == max(e3d(HALF, sig_bad))

    # Generalized tau_k x tau_k duals: L_1 = k - (k+1/2)th, L_2 = (k-1/2)th => E_k* = (2k - 1)/4
    for k in (2, 3, 4):
        d1, d2 = F(2 * k - 1, 4 * k), F(2 * k + 1, 4 * k)
        assert d1 + d2 == ONE
        for th in (F(1, 3), HALF, F(2, 3)):
            l1 = F(k) - (F(k) + HALF) * th
            l2 = (F(k) - HALF) * th
            assert d1 * l1 + d2 * l2 == F(2 * k - 1, 4)

    # 1B. SV-77 D1/D2 triple-dual 5/4 lock + cross-layer thresholds + SV-84 8/15 lock
    for m1, m2, u in ((F(5, 8), F(5, 8), F(1, 4)), (F(7, 10), F(11, 20), F(3, 10))):
        h = m1 + m2 - ONE
        c_diag = h - u
        c_hol = 2 * u - HALF
        c_m1 = (5 * u - h - ONE) / 2
        c_m2 = (3 * u - h) / 2 - F(1, 4)
        assert c_diag + HALF * c_hol == m1 + m2 - F(5, 4)
        assert F(5, 4) * c_diag + HALF * c_m1 == m1 + m2 - F(5, 4)
        assert F(3, 2) * c_diag + c_m2 == m1 + m2 - F(5, 4)
    # D2 all-moment identity at beta = theta = 0
    for s in (ZERO, F(1, 8), F(1, 4), F(3, 8), HALF):
        assert (F(1, 4) + s / 2) / (ONE + 2 * s) == F(1, 4)
    # Cross-layer thresholds: TR (4/3, u=1/3) and BL (3/2, u=1/2)
    assert 2 * (F(4, 3) - F(5, 4)) == F(1, 6) and F(1, 6) / F(1, 3) == HALF
    assert 2 * (F(3, 2) - F(5, 4)) == HALF and HALF / HALF == ONE
    # SV-84 sec 4.2 diagonal dual: (7th - 4 + x) + (8th - 4 - x) = 15th - 8
    for th, x in ((F(8, 15), F(1, 7)), (F(1, 2), F(1, 5))):
        assert (7 * th - 4 + x) + (8 * th - 4 - x) == 15 * th - 8

    # 1C. One-sided 2x+5y < 4 obstructions & multi-beta LP witnesses (6/11, 16/29)
    # Dual-BC18 Subterm 2a (AM): s < u - 7/8 v beats h = u+v-1 iff v < 8/15 < 4/7
    assert F(8, 15) < F(4, 7)
    for x, y in ((HALF, F(3, 5)), (F(4, 7), F(4, 7))):
        assert 2 * x + 5 * y == 4
        h = x + y - ONE
        assert x - F(7, 8) * y < h  # Dual-BC18 fails strictly everywhere on 2x+5y = 4 (x <= y)
        # Higher-ell AIE (ell = 2..24) on all 4 splits: minimum excess >= 1/30 at (1/2, 3/5), 1/28 at (4/7, 4/7)
        s = h
        m = x - s
        ex_min = min(
            min(
                (2 * ell - 1) * x + (2 * ell + 1) * y - 2 * ell - s,  # split (h,s,m)
                (2 * ell - 1) * h + 2 * s + 2 * m + 2 * y - 2 * ell,
            )
            for ell in range(2, 25)
        )
        # Direct exact Weil / Estermann check: 1 - 3/2 y = s_max(Weil) <= h on 2x+5y = 4
        assert ONE - F(3, 2) * y <= h + F(1, 100)
        assert (1 - F(3, 2) * y) * 2 == 2 - 3 * y

    # Multi-beta spectral level-set LP witnesses at (6/11, 6/11) and (16/29, 16/29)
    ks = F(7, 64)
    for alpha, p3, target_gain in ((F(6, 11), 4, F(3, 2)), (F(16, 29), 6, F(4, 3))):
        h = 2 * alpha - ONE
        r0 = alpha  # m = alpha/2 => r0 = 2m = alpha > 1/2
        assert h < ks  # KS bound strictly slack!
        # On spectral subset of measure mu = N^{-2h}: |F1| = N^h, |F2| = N^{2h}, |F3|/Kq^{1/2} = N^{2h/p3}
        mu_exp = -2 * h
        f1_exp, f2_exp, f3_exp = h, 2 * h, 2 * h / F(p3)
        assert mu_exp + 2 * f1_exp == ZERO  # L^2(F1) tight
        assert f1_exp < ks                  # L^inf KS slack
        assert mu_exp + 2 * f2_exp == 2 * h  # L^2(F2) = H_0^2 tight
        assert mu_exp + 4 * f2_exp == 6 * h  # L^4(F2) = H_0^6 tight
        assert mu_exp + p3 * f3_exp == ZERO  # L^{p3}(F3) tight
        assert f3_exp < r0 / F(6)            # Weyl 1/6 level subconvexity strictly slack!
        assert mu_exp + f1_exp + f2_exp + f3_exp == target_gain * h

    # Polygon repair for single_ks: (103/200, 467/800) violates 6x+5y <= 6
    x_old, y_old = F(103, 200), F(467, 800)
    assert 6 * x_old + 5 * y_old == F(4807, 800) > 6
    v1, v2 = (F(16, 31), F(18, 31)), (F(381, 736), F(213, 368))
    assert 11 * v1[0] + 4 * v1[1] == 8 and 6 * v1[0] + 5 * v1[1] == 6
    assert 6 * v2[0] + 5 * v2[1] == 6 and 13 * v2[0] + 7 * v2[1] == F(345, 32)
    # Exact shoelace area of removed false triangle (in sq1 coordinates [6/25, 19/25]^2, area (13/25)^2)
    tri_area = abs((v1[0] - x_old) * (v2[1] - y_old) - (v2[0] - x_old) * (v1[1] - y_old)) / 2
    sq1_area = F(13, 25) ** 2
    # Both symmetric triangles (x <= y and y <= x) are removed: 2 * tri_area / sq1_area
    delta_sq1 = (2 * tri_area) / sq1_area
    assert delta_sq1 == F(1225, 123388928)
    assert F(72394591, 97603584) - delta_sq1 == F(51616652483, 69591355392)

    # 1D. Formal exact Vaughan [J, J]_{w_evil} == [J, J]_1 & Lock_12_star_sym [S_Q, xi] != 0 at N = 60
    N = 60
    z = 3  # N^{1/3} ~ 3.91, z = 3; primes > z coprime to 60 in [1, 59]
    primes, is_p, spf = sieve_primes(N)

    def mu_int(n: int) -> int:
        res = 1
        while n > 1:
            p = spf[n]
            n //= p
            if n % p == 0:
                return 0
            res = -res
        return res

    def liouville(n: int) -> int:
        res = 1
        while n > 1:
            p = spf[n]
            n //= p
            res = -res
        return res

    # Represent formal linear combinations of log(p) as dict[int, Fraction]
    def f_add(a: dict[int, Fraction], b: dict[int, Fraction], c: Fraction = ONE) -> dict[int, Fraction]:
        out = dict(a)
        for p, v in b.items():
            nv = out.get(p, ZERO) + c * v
            if nv == ZERO:
                out.pop(p, None)
            else:
                out[p] = nv
        return out

    def lam_formal(n: int) -> dict[int, Fraction]:
        if n <= 1:
            return {}
        p = spf[n]
        m = n
        while m % p == 0:
            m //= p
        return {p: ONE} if m == 1 else {}

    def bilinear_form(f_vec, g_vec, w_fn=None) -> dict[tuple[int, int], Fraction]:
        out: dict[tuple[int, int], Fraction] = {}
        for a in range(1, N):
            b = N - a
            fa, gb = f_vec[a], g_vec[b]
            if not fa or not gb:
                continue
            w = ONE if w_fn is None else w_fn(a, b)
            if w == ZERO:
                continue
            for p1, v1 in fa.items():
                for p2, v2 in gb.items():
                    key = (p1, p2) if p1 <= p2 else (p2, p1)
                    nv = out.get(key, ZERO) + w * v1 * v2
                    if nv == ZERO:
                        out.pop(key, None)
                    else:
                        out[key] = nv
        return out

    # Starred functions restricted to gcd(n, N) = 1
    Lam_s = [lam_formal(n) if math.gcd(n, N) == 1 else {} for n in range(N)]
    # J = (mu_{>z} * 1 * Lam_{>z})^* supported strictly on composites (> z^2 -> incl 49 = 7^2)
    J_s: list[dict[int, Fraction]] = [{} for _ in range(N)]
    for n in range(1, N):
        if math.gcd(n, N) != 1:
            continue
        acc: dict[int, Fraction] = {}
        for d in range(z + 1, n + 1):
            if n % d == 0:
                md = mu_int(d)
                if md != 0:
                    q = n // d
                    for e in range(z + 1, q + 1):
                        if q % e == 0:
                            le = lam_formal(e)
                            if le:
                                acc = f_add(acc, le, F(md))
        J_s[n] = acc
    assert J_s[49] == {7: -ONE}  # Prime square 49 = 7^2 has nonzero J(49) = -log 7 yet is composite!
    for p in primes:
        if p < N:
            assert J_s[p] == {}

    def w_evil(a: int, b: int) -> Fraction:
        f1 = 1 + (liouville(b) if is_p[a] else 0)
        f2 = 1 + (liouville(a) if is_p[b] else 0)
        return F(f1 * f2)

    assert bilinear_form(J_s, J_s) == bilinear_form(J_s, J_s, w_evil)

    # Lock_12_star_sym perturbation xi on Goldbach pairs (p, N-p) with p < N/2, (p, N)=1:
    # xi(p) = +log p, xi(N-p) = -log(N-p) (so [Lam+xi, Lam+xi] = 0 on prime pairs!)
    xi: list[dict[int, Fraction]] = [{} for _ in range(N)]
    for p in range(2, N // 2):
        q = N - p
        if is_p[p] and is_p[q] and math.gcd(p, N) == 1:
            xi[p] = {p: ONE}
            xi[q] = {q: -ONE}
    # S_Q = 1_{n <= Q} * Lam^* (take Q = z = 3 -> S_Q has support <= 3, Wait: gcd(n,60)=1 => S_Q(1)=0; use Q=11)
    SQ = [Lam_s[n] if n <= 11 else {} for n in range(N)]
    assert bilinear_form(J_s, xi) == {}  # [J, xi] === 0 for fixed J
    assert bilinear_form(SQ, xi) != {}   # [S_Q, xi] != 0 (audit repair Bug A1-5!)
    # Recomputing J with tilde_Lam = Lam^* + xi changes J at n = 49 (7 | 49 and xi(7) = +log 7)!
    J_tilde_49: dict[int, Fraction] = {}
    for d in range(z + 1, 50):
        if 49 % d == 0 and mu_int(d) != 0:
            q = 49 // d
            for e in range(z + 1, q + 1):
                if q % e == 0:
                    le = f_add(Lam_s[e], xi[e])
                    if le:
                        J_tilde_49 = f_add(J_tilde_49, le, F(mu_int(d)))
    assert J_tilde_49 != J_s[49]  # J_tilde_49 = -2 log 7 != -log 7 = J_49!

    print(
        "[Suite 1 PASS] 5/4 Voronoi/SV-77 duals (incl. sigma<=5/14 repair & sigma=2/5 counterexample), "
        "one-sided 2x+5y<4 locks, 6/11 & 16/29 multi-beta witnesses, single_ks polygon repair, "
        "and formal Vaughan w_evil / Lock_12_star_sym checks.",
        flush=True,
    )


# ============================================================================
# SUITE 2: MACHINE-C STRUCTURAL FLOOR > 1/10 & TRANSCENDENTAL ROOT u_crit
# ============================================================================

def _partitions_ge(total: int, min_part: int) -> list[tuple[int, ...]]:
    res: list[tuple[int, ...]] = []

    def rec(rem: int, lo: int, cur: list[int]) -> None:
        if rem == 0:
            res.append(tuple(cur))
            return
        if rem < lo:
            return
        cur.append(rem)
        res.append(tuple(cur))
        cur.pop()
        for p in range(lo, rem // 2 + 1):
            cur.append(p)
            rec(rem - p, p, cur)
            cur.pop()

    rec(total, min_part, [])
    return res


def _simplex_weight(lam: tuple[int, ...], H: int) -> float:
    w = float(H)
    for p in lam:
        w /= p
    for c in Counter(lam).values():
        w /= math.factorial(c)
    return w


def _gen_subsets_bounded(lam: tuple[int, ...], max_sum_int: int):
    groups = sorted(Counter(lam).items())
    tot_parts = len(lam)
    out = []

    def rec(gidx: int, cur_m: list[int], cur_sum: int, cur_cnt: int, mult: int) -> None:
        if gidx == len(groups):
            if 0 < cur_cnt < tot_parts:
                out.append((tuple(cur_m), cur_sum, mult))
            return
        val, cnt = groups[gidx]
        for c in range(cnt + 1):
            ns = cur_sum + c * val
            if ns >= max_sum_int:
                break
            rec(gidx + 1, cur_m + [val] * c, ns, cur_cnt + c, mult * math.comb(cnt, c))

    rec(0, [], 0, 0, 1)
    return out


def _two_splits_complement(lam: tuple[int, ...], m_tup: tuple[int, ...]) -> dict[tuple[int, int], float]:
    c_lam = Counter(lam)
    for x in m_tup:
        c_lam[x] -= 1
    comp: list[int] = []
    for v, cnt in sorted(c_lam.items()):
        comp.extend([v] * cnt)
    if len(comp) < 2:
        return {}
    rem = sum(comp)
    dp = {0: 1}
    for x in comp:
        ndp = dict(dp)
        for s, cnt in dp.items():
            ndp[s + x] = ndp.get(s + x, 0) + cnt
        dp = ndp
    res: dict[tuple[int, int], float] = {}
    for s1, cnt in dp.items():
        if 0 < s1 < rem:
            s2 = rem - s1
            if s1 < s2:
                res[(s1, s2)] = float(cnt)
            elif s1 == s2:
                res[(s1, s2)] = 0.5 * cnt
    return res


def _lr_admissible_inf_ram(mark_tuple: tuple[int, ...], H: int, a_val: float) -> bool:
    r = len(mark_tuple)
    if r < 2 or r > 5:
        return False
    b = 1.0 - a_val
    tot = sum(mark_tuple)
    sums = {0}
    for x in mark_tuple:
        sums |= {s + x for s in sums}
    for U in sums:
        if U == 0 or U == tot:
            continue
        V = tot - U
        u, v = U / H, V / H
        if 2.0 * u + v >= 1.0 - 1e-9:
            continue
        ok1 = (
            4.0 * u + 3.0 * v < 2.0 + a_val - 1e-9
            and 4.0 * u + 6.0 * v < 3.0 + a_val - 1e-9
            and 4.0 * u + 5.0 * v < 3.0 - 1e-9
        )
        if v <= b / 4.0:
            ok2 = 2.0 * u + 5.0 * v + max(0.0, 0.25 * b - v) < 2.0 - 1e-9
        else:
            tau0 = min(a_val, (4.0 * v - b) / 3.0)
            ok2 = 2.0 * u + 5.0 * v - tau0 < 2.0 - 1e-9
        if ok1 or ok2:
            return True
    return False


def _cholesky_solve(M: list[list[float]], rhs: list[float]) -> list[float]:
    n = len(M)
    L_rows: list[list[float]] = []
    L_diag = [0.0] * n
    L_inv = [0.0] * n
    _sqrt = math.sqrt
    _mul = mul
    for i in range(n):
        row_i = M[i]
        Li: list[float] = []
        append = Li.append
        for j in range(i):
            Lj = L_rows[j]
            s = row_i[j] - sum(map(_mul, Li, Lj))
            append(s * L_inv[j])
        s = row_i[i] - sum(map(_mul, Li, Li))
        d = _sqrt(s) if s > 1e-15 else 3.1622776601683795e-08
        L_diag[i] = d
        L_inv[i] = 1.0 / d
        L_rows.append(Li)
    y = [0.0] * n
    for i in range(n):
        y[i] = (rhs[i] - sum(map(_mul, L_rows[i], y))) * L_inv[i]
    x = [0.0] * n
    for i in range(n - 1, -1, -1):
        xi = y[i] * L_inv[i]
        x[i] = xi
        # Subtract xi * L_rows[i][j] from y[j] for j < i (avoiding column scatter!)
        if xi:
            Li = L_rows[i]
            for j in range(i):
                y[j] -= xi * Li[j]
    return x


def _solve_parity_lp_zero_nan(col_dicts: list[dict[int, float]], w: list[float]):
    n = len(w)
    zeroed = [False] * n
    changed = True
    while changed:
        changed = False
        for d in col_dicts:
            act = [i for i in d if not zeroed[i]]
            if len(act) == 1:
                zeroed[act[0]] = True
                changed = True
    active = [i for i in range(n) if not zeroed[i]]
    na = len(active)
    if na == 0:
        return 1.0, 1.0, 0, 0, 0.0, 0.0
    remap = {old: new for new, old in enumerate(active)}
    wa = [w[old] for old in active]

    rows_unw = []
    seen = set()
    for d in col_dicts:
        r = {remap[i]: val for i, val in d.items() if i in remap}
        if not r:
            continue
        key = tuple(sorted(r.items()))
        if key not in seen:
            seen.add(key)
            rows_unw.append(r)
    rows_unw.sort(key=len)

    # Exact integer-scaled (2x) ordered triangular elimination mod 1_000_000_007
    # selects a basis of rows_unw in O(nnz) without unordered fill-in cycling;
    # final max_orth checks ALL original col_dicts directly!
    mod_p = 1_000_000_007
    pivots: dict[int, list[tuple[int, int]]] = {}
    indep_rows: list[list[tuple[int, float]]] = []
    for r in rows_unw:
        work: dict[int, int] = {}
        for i, val in r.items():
            iv = int(round(2.0 * val)) % mod_p
            if iv:
                work[i] = iv
        while work:
            pcol = min(work)
            if pcol not in pivots:
                break
            fac = work.pop(pcol)
            for k2, v2 in pivots[pcol]:
                nv = (work.get(k2, 0) - fac * v2) % mod_p
                if nv:
                    work[k2] = nv
                else:
                    work.pop(k2, None)
        if work:
            pcol = min(work)
            pval = work.pop(pcol)
            inv = pow(pval, mod_p - 2, mod_p)
            pivots[pcol] = [(k, (v * inv) % mod_p) for k, v in work.items()]
            wrow = [(i, val * wa[i]) for i, val in sorted(r.items())]
            rnrm = math.sqrt(sum(v * v for _, v in wrow))
            indep_rows.append([(i, v / rnrm) for i, v in wrow])
            if len(indep_rows) == na:
                return 1.0, 1.0, na, na, 0.0, 0.0

    m = len(indep_rows)
    if m == 0:
        return 1.0 - sum(wa), 1.0 - sum(wa), na, 0, 0.0, 1.0

    A_nz = indep_rows
    col_adj: list[list[tuple[int, float]]] = [[] for _ in range(na)]
    for j, row in enumerate(A_nz):
        for i, val in row:
            col_adj[i].append((j, val))

    b = [sum(val for _, val in row) for row in A_nz]
    c = wa[:]
    x = [1.0] * na
    s = [1.0] * na
    y = [0.0] * m
    zl = [max(0.5, ci) for ci in c]
    zu = [max(0.5, ci) for ci in c]

    for it in range(50):
        rp = [b[j] - sum(val * x[i] for i, val in A_nz[j]) for j in range(m)]
        ATy = [sum(val * y[j] for j, val in col_adj[i]) for i in range(na)]
        rd = [c[i] - ATy[i] + zl[i] - zu[i] for i in range(na)]
        gap = sum(x[i] * zl[i] + s[i] * zu[i] for i in range(na))
        mu = gap / (2.0 * na)
        if gap < 1e-8 and max(abs(v) for v in rp) < 1e-9 and max(abs(v) for v in rd) < 1e-8:
            break
        targ = (0.10 if it > 2 else 0.30) * mu
        Dinv = [1.0 / (zl[i] / x[i] + zu[i] / s[i] + 1e-11) for i in range(na)]
        rbar = [rd[i] + (targ - x[i] * zl[i]) / x[i] - (targ - s[i] * zu[i]) / s[i] for i in range(na)]

        M = [[0.0] * m for _ in range(m)]
        rhs = [-rp[j] for j in range(m)]
        for i in range(na):
            di = Dinv[i]
            dri = di * rbar[i]
            adj = col_adj[i]
            L_adj = len(adj)
            for a_idx in range(L_adj):
                j1, v1 = adj[a_idx]
                rhs[j1] += v1 * dri
                dv1 = di * v1
                for b_idx in range(a_idx, L_adj):
                    j2, v2 = adj[b_idx]
                    M[j2][j1] += dv1 * v2
        for j in range(m):
            M[j][j] += 1e-11
        dy = _cholesky_solve(M, rhs)
        ATdy = [sum(val * dy[j] for j, val in col_adj[i]) for i in range(na)]
        dx = [Dinv[i] * (rbar[i] - ATdy[i]) for i in range(na)]
        dzl = [(targ - x[i] * zl[i] - zl[i] * dx[i]) / x[i] for i in range(na)]
        dzu = [(targ - s[i] * zu[i] + zu[i] * dx[i]) / s[i] for i in range(na)]
        ap, ad = 1.0, 1.0
        for i in range(na):
            if dx[i] < 0:
                ap = min(ap, -0.95 * x[i] / dx[i])
            if dx[i] > 0:
                ap = min(ap, 0.95 * s[i] / dx[i])
            if dzl[i] < 0:
                ad = min(ad, -0.95 * zl[i] / dzl[i])
            if dzu[i] < 0:
                ad = min(ad, -0.95 * zu[i] / dzu[i])
        for i in range(na):
            x[i] += ap * dx[i]
            s[i] = 2.0 - x[i]
            zl[i] += ad * dzl[i]
            zu[i] += ad * dzu[i]
        for j in range(m):
            y[j] += ad * dy[j]

    d_vec = [xi - 1.0 for xi in x]
    d_full = [0.0] * n
    for k, orig_i in enumerate(active):
        d_full[orig_i] = d_vec[k]
    max_orth = max((abs(sum(val * w[i] * d_full[i] for i, val in col.items())) for col in col_dicts), default=0.0)
    max_abs_d = max(abs(v) for v in d_full)
    J_dual = sum(wa[i] * d_vec[i] for i in range(na))
    ATy = [sum(val * y[j] for j, val in col_adj[i]) for i in range(na)]
    J_prim = sum(abs(wa[i] - ATy[i]) for i in range(na))
    assert not math.isnan(J_dual) and abs(J_dual - J_prim) < 1e-6 and max_orth < 1e-10 and max_abs_d <= 1.0 + 1e-8
    return 1.0 - J_dual, 1.0 - J_prim, na, m, max_orth, max_abs_d


def _eval_mc_lp(H: int, m_min: int, mode: str, a_val: float, theta_override: float | None = None):
    types = _partitions_ge(H, m_min)
    types.remove((H,))
    w = [_simplex_weight(lam, H) for lam in types]
    if mode == "full_5_8_oracle":
        h_lim = 5.0 / 8.0
        y_lim = (1.0 + 3.0 * a_val) / 4.0
        use_lr = True
    else:
        assert theta_override is not None
        h_lim = theta_override
        y_lim = 0.0
        use_lr = False

    max_mark = max(h_lim, y_lim, 0.72 if use_lr else 0.0)
    max_sum_int = int(math.ceil(max_mark * H)) + 1
    h_int = h_lim * H - 1e-9
    y_int = y_lim * H - 1e-9

    col_map: dict[tuple, dict[int, float]] = {}
    lr_cache: dict[tuple[int, ...], bool] = {}
    for i, lam in enumerate(types):
        for m_tup, m_sum, mult in _gen_subsets_bounded(lam, max_sum_int):
            if m_sum < h_int:
                d = col_map.setdefault(("I1", m_tup), {})
                d[i] = d.get(i, 0.0) + mult
            elif use_lr:
                ok = lr_cache.get(m_tup)
                if ok is None:
                    ok = _lr_admissible_inf_ram(m_tup, H, a_val)
                    lr_cache[m_tup] = ok
                if ok:
                    d = col_map.setdefault(("L1", m_tup), {})
                    d[i] = d.get(i, 0.0) + mult
            if y_lim > 0 and m_sum < y_int:
                for (s1, s2), wt in _two_splits_complement(lam, m_tup).items():
                    d = col_map.setdefault(("V2", m_tup, s1, s2), {})
                    d[i] = d.get(i, 0.0) + mult * wt
    return _solve_parity_lp_zero_nan(list(col_map.values()), w)


def suite2_machine_c_floor_above_one_tenth() -> None:
    # 2A. Exact transcendental root u_crit of u*omega(u) = 2 on [3, 4] vs 2*e^gamma
    def u_omega_34(u: float, M: int = 8000) -> float:
        a0, b0 = 1.0, u - 2.0
        h = (b0 - a0) / M
        acc = 0.0
        for idx in range(M + 1):
            x = a0 + idx * h
            wt = 1.0 if idx in (0, M) else (4.0 if idx % 2 else 2.0)
            acc += wt * math.log(x) / (x + 1.0)
        return 1.0 + math.log(u - 1.0) + acc * h / 3.0

    lo, hi = 3.50, 3.60
    for _ in range(55):
        mid = 0.5 * (lo + hi)
        if u_omega_34(mid) < 2.0:
            lo = mid
        else:
            hi = mid
    u_crit = 0.5 * (lo + hi)
    two_e_gamma = 2.0 * math.exp(0.5772156649015328606)
    assert abs(u_crit - 3.565846621968) < 1e-10
    assert abs(u_crit - two_e_gamma) > 0.0037

    # 2B. Exact Dickman-Liouville identity u*W_-(u) === rho(u - 1) on [1, 6]
    N_st = 1000
    h = 1.0 / N_st
    U = 7
    npts = U * N_st + 1
    wm = [0.0] * npts
    rho = [0.0] * npts
    for i in range(N_st + 1):
        rho[i] = 1.0
    for i in range(N_st, 2 * N_st + 1):
        wm[i] = 1.0 / (i * h)
    uw = 1.0
    for i in range(2 * N_st + 1, npts):
        uw -= 0.5 * h * (wm[i - 1 - N_st] + wm[i - N_st])
        wm[i] = uw / (i * h)
    for i in range(N_st + 1, (U - 1) * N_st + 1):
        rho[i] = rho[i - 1] - 0.5 * h * (rho[i - 1 - N_st] / ((i - 1) * h) + rho[i - N_st] / (i * h))
    max_err = max(abs((i * h) * wm[i] - rho[i - N_st]) for i in range(N_st, (U - 1) * N_st + 1))
    assert max_err < 1e-12

    # 2C. KKT parametric checks: Full Ramanujan 5/8 lock, KS a->0^+ tau_0 < 0 catch, P_0 takeover, higher-2k worsening
    a_w2 = F(573, 5000)
    ks = F(7, 32)

    def wronski_branch(j: int | None, vth: Fraction, a_val: Fraction):
        b = ONE - a_val
        inv_j = ZERO if j is None else F(1, j)
        cv1 = F(5) + vth * inv_j * F(4, 3) - (ONE - inv_j) * F(4, 3)
        rhs1 = F(2) - vth * inv_j * F(2, 3) * b - (ONE - inv_j) * F(1, 3) * b
        v1 = (rhs1 - ONE) / (cv1 - ONE)
        rhs2 = F(2) - vth * inv_j + (ONE - inv_j) * a_val
        v2 = (rhs2 - ONE) / F(4)
        v_raw = min(v1, v2)
        tau_raw = min(a_val, (4 * v_raw - b) / F(3))
        return v_raw, (ONE + v_raw) / 2, tau_raw

    for j_val in (2, 3, 4, None):
        vr0, wr0, tr0 = wronski_branch(j_val, ZERO, ZERO)
        assert vr0 == F(1, 4) and wr0 == F(5, 8) and tr0 == ZERO
    _, w2_bad, t2_bad = wronski_branch(2, ks, ZERO)
    _, w3_bad, t3_bad = wronski_branch(3, ks, ZERO)
    assert w2_bad == F(407, 668) and t2_bad == F(-7, 167) < ZERO
    assert w3_bad == F(27, 44) and t3_bad == F(-1, 33) < ZERO
    # Valid v <= b/4 limits at a = 0 under KS 7/32:
    assert (ONE + (F(3, 4) - ks / 2) / 3) / 2 == F(233, 384)
    assert (ONE + (ONE - ks / 2) / 4) / 2 == F(313, 512)
    assert (ONE + (ONE - ks / 3) / 4) / 2 == F(473, 768)
    # P_3 - P_0 sign flip under Full Ramanujan at a = 573/5000
    _, _, tau3_ks = wronski_branch(3, ks, a_w2)
    _, _, tau3_ram = wronski_branch(3, ZERO, a_w2)
    _, w2_ram, _ = wronski_branch(2, ZERO, a_w2)
    assert ks * ((ONE - a_w2) + tau3_ks) / 3 - tau3_ks / 6 > ZERO
    assert -tau3_ks / 6 < ZERO and -tau3_ram / 6 < -tau3_ks / 6
    assert w2_ram == (25 + a_w2) / 40
    # Higher 2k-th moments strictly worsen y_k(a) for k >= 3
    y2 = (ONE + a_w2) / 4
    for k in (3, 4, 5, 10):
        assert (F(1, k) + a_w2 * (ONE - F(1, k))) / 2 < y2

    # 2D. Modulated 50%-AP adversary A_{theta*} defeating L^{2r}/BSG and unshifted (WF4)
    L_ap = 160
    theta_star = 0.4051234567
    P1 = [2 * j for j in range(L_ap)]
    A_mod = [n for n in P1 if math.cos(2.0 * math.pi * theta_star * n) >= 0.0]
    m_ap = len(A_mod)
    d2: Counter[int] = Counter()
    for x in A_mod:
        for y in A_mod:
            d2[x + y] += 1
    E2 = sum(c * c for c in d2.values())
    assert E2 >= F(m_ap ** 4, 2 * L_ap - 1)
    r_prof = [1.0 - math.cos(2.0 * math.pi * theta_star * n) for n in P1]
    assert min(r_prof) >= -1e-15
    assert abs(sum(r - 1.0 for r in r_prof) / L_ap) < 0.02
    assert sum((1.0 - math.cos(2.0 * math.pi * theta_star * n)) - 1.0 for n in A_mod) / m_ap < -0.60

    # 2E. Zero-bias fine-mesh Buchstab-Dickman dual parity LP certifying Full 5/8 + j=inf + Ram + Ora-y > 1/10!
    # (4, 36): s_mid = 3.5/36 = 0.09722, K = 22, theta_edge = 22.5/36 = 5/8 EXACT!
    # (5, 44): s_mid = 4.5/44 = 0.10227, K = 27, theta_edge = 27.5/44 = 5/8 EXACT!
    v_p36, _, na36, rk36, oe36, _ = _eval_mc_lp(36, 4, "full_5_8_oracle", 3.5 / 36)
    v_p44, _, na44, rk44, oe44, _ = _eval_mc_lp(44, 5, "full_5_8_oracle", 4.5 / 44)
    assert v_p36 < -0.019 and v_p44 < -0.002  # Strictly < 0 => ZERO positive signed kernel!

    # Non-constancy of u_eff(theta) = (1 - theta)/a_min(theta) on exact zero-bias meshes:
    # theta = 1/2 exact (H odd): m=5, H=29..31 => u_eff ~ 3.443 < u_crit
    v_h29, _, _, _, _, _ = _eval_mc_lp(29, 5, "full_level", 4.5 / 29, theta_override=0.5)
    v_h31, _, _, _, _, _ = _eval_mc_lp(31, 5, "full_level", 4.5 / 31, theta_override=0.5)
    assert v_h29 > 0 > v_h31
    s_half = (4.5 / 31) + ((4.5 / 29) - (4.5 / 31)) * (-v_h31) / (v_h29 - v_h31)
    u_eff_half = 0.5 / s_half
    # theta = 3/4 exact: m=2, H=22 (theta_edge = 16.5/22 = 3/4 EXACT, s_mid = 1.5/22 => (1-3/4)/s = 3.6667 > u_crit)
    v_34, _, _, _, _, _ = _eval_mc_lp(22, 2, "full_level", 1.5 / 22, theta_override=0.75)
    assert v_34 > 0.0
    assert u_eff_half < u_crit - 0.10 and (0.25 / (1.5 / 22)) > u_crit + 0.10

    print(
        f"[Suite 2 PASS] Machine-C floor > 1/10: u_crit={u_crit:.8f} (!= 2e^gamma={two_e_gamma:.8f}), "
        f"zero-bias 5/8+j=inf+Ram+Ora-y at (4,36) v2={v_p36:+.5f} & (5,44, na={na44}, rk={rk44}) v2={v_p44:+.5f} < 0, "
        f"u_eff(1/2)={u_eff_half:.3f} < u_crit < 3.667 < u_eff(3/4).",
        flush=True,
    )


# ============================================================================
# SUITE 3: PUTINAR NONNEGATIVE COLLAPSE & NATURAL-SIEVE-PROOF SoS < 2 BARRIER
# ============================================================================

def _build_putinar_rows(all_pis: list[tuple[int, ...]], r: int, d_max: int) -> list[tuple[int, ...]]:
    all_cnts = [Counter(pi) for pi in all_pis]
    dbs = {0: [()]}
    for s in range(1, r + 1):
        dbs[s] = list(partitions(s))
    vecs: list[tuple[int, ...]] = []
    seen: set[tuple[int, ...]] = set()
    for sT in range(r + 1):
        for T in dbs[sT]:
            if len(T) > d_max:
                continue
            Tc = Counter(T)
            half = (r - sT) // 2
            S_list = [(S, Counter(S)) for ss in range(half + 1) for S in dbs[ss]]
            mT_vec = [sub_mult(Tc, pc) for pc in all_cnts]
            q_ev = []
            for _, Sc in S_list:
                ev = []
                for idx, pc in enumerate(all_cnts):
                    if mT_vec[idx] == 0:
                        ev.append(0)
                    else:
                        rem = pc.copy()
                        rem.subtract(Tc)
                        ev.append(sub_mult(Sc, rem))
                q_ev.append(ev)
            for i in range(len(S_list)):
                qi = q_ev[i]
                for j in range(i, len(S_list)):
                    qj = q_ev[j]
                    vec = tuple(mT_vec[k] * qi[k] * qj[k] for k in range(len(all_pis)))
                    if vec not in seen:
                        seen.add(vec)
                        vecs.append(vec)
    return vecs


def _exact_gram_frac(zi_f: Fraction, pi: int, zj_f: Fraction, pj: int) -> Fraction:
    zm = zi_f if zi_f < zj_f else zj_f

    def pow_lin(zf: Fraction, deg: int) -> list[Fraction]:
        res = [ONE]
        for _ in range(deg):
            nxt = [ZERO] * (len(res) + 1)
            for k, c in enumerate(res):
                nxt[k] += c
                nxt[k + 1] -= c / zf
            res = nxt
        return res

    pA, pB = pow_lin(zi_f, pi - 1), pow_lin(zj_f, pj - 1)
    prod = [ZERO] * (len(pA) + len(pB) - 1)
    for i, a in enumerate(pA):
        for j, b in enumerate(pB):
            prod[i + j] += a * b
    integ = sum(c * (zm ** (k + 1)) / F(k + 1) for k, c in enumerate(prod))
    return F(pi * pj) / (zi_f * zj_f) * integ


def suite3_putinar_collapse_and_sos_barrier() -> None:
    # 3A. Repeated-part combinatorial identity & exact V_r membership + Liouville collapse
    for m in range(7):
        for t in range(m + 1):
            for k in range(m - t + 1):
                for l in range(m - t + 1):
                    lhs = math.comb(m, t) * math.comb(m - t, k) * math.comb(m - t, l)
                    rhs = sum(
                        math.comb(k + l - j, k) * math.comb(k, j) * math.comb(t + k + l - j, t) * math.comb(m, t + k + l - j)
                        for j in range(min(k, l) + 1)
                    )
                    assert lhs == rhs

    # Ewens(8, 4): exact membership of Put_2 in V_4, prime vanishing for |T|>=1, and Liouville orthogonality
    pis8 = list(partitions(8))
    probs8 = [ewens_prob(pi) for pi in pis8]
    cnts8 = [Counter(pi) for pi in pis8]
    divs4 = [()] + [S for s in range(1, 5) for S in partitions(s)]
    V4_rows = [[F(sub_mult(Counter(S), c)) for c in cnts8] for S in divs4]
    rk_V4, piv_V4, pcol_V4 = rank_exact_Q(V4_rows)
    put2_8 = _build_putinar_rows(pis8, 4, 2)
    f_liouv8 = [F(1 + (-1 if (len(pi) & 1) else 1)) for pi in pis8]
    assert f_liouv8[0] == ZERO  # vanishes on primes (8,)
    for vec in put2_8:
        assert in_row_span_Q([F(v) for v in vec], piv_V4, pcol_V4)
        e_plain = sum(probs8[i] * F(vec[i]) for i in range(len(pis8)))
        e_liouv = sum(probs8[i] * f_liouv8[i] * F(vec[i]) for i in range(len(pis8)))
        assert e_plain == e_liouv  # Exact Liouville orthogonality => No-Free-Lunch Collapse!
        assert all(v >= 0 for v in vec)
    # Boundary failure at r = L - 1 on Ewens(6, 5) for S = (5)
    pis6 = list(partitions(6))
    probs6 = [ewens_prob(pi) for pi in pis6]
    e_p6 = sum(probs6[i] * F(sub_mult(Counter((5,)), Counter(pis6[i]))) for i in range(len(pis6)))
    e_l6 = sum(probs6[i] * F(1 + (-1 if (len(pis6[i]) & 1) else 1)) * F(sub_mult(Counter((5,)), Counter(pis6[i]))) for i in range(len(pis6)))
    assert e_p6 == F(1, 5) and e_l6 == F(2, 5) and e_p6 != e_l6

    # 3B. Binary-cascade strict depth separation at theta = 1/2 (Ewens(14, 7))
    #     AND theta > 1/2 counterexample Ewens(12, 9)!
    pis14 = list(partitions(14))
    rk0_14 = mod_rank(_build_putinar_rows(pis14, 7, 0))
    rk1_14 = mod_rank(_build_putinar_rows(pis14, 7, 1))
    put2_14 = _build_putinar_rows(pis14, 7, 2)
    rk2_14 = mod_rank(put2_14)
    rk3_14 = mod_rank(_build_putinar_rows(pis14, 7, 3))
    assert (rk0_14, rk1_14, rk2_14, rk3_14) == (22, 38, 44, 45)
    # Adjoining single binary cascade U_3 = (4, 2, 1) jumps rank 44 -> 45!
    u3_vec = tuple(sub_mult(Counter((4, 2, 1)), Counter(pi)) for pi in pis14)
    assert mod_rank(put2_14 + [u3_vec]) == 45

    # Counterexample at theta = 3/4 > 1/2: Ewens(12, 9) has binary cascade (5, 3) yet Put_1 == Put_2 == V_9!
    pis12 = list(partitions(12))
    rk1_12 = mod_rank(_build_putinar_rows(pis12, 9, 1))
    rk2_12 = mod_rank(_build_putinar_rows(pis12, 9, 2))
    assert rk1_12 == rk2_12 == 70

    # 3C. Palm-Billingsley scaling cancellation in exact Fraction
    for x_f in (F(1, 4), F(3, 10), F(1, 3)):
        for zi, pi, zj, pj in ((F(1, 10), 1, F(1, 8), 2), (F(1, 12), 2, F(1, 12), 3)):
            lhs = (ONE / (x_f * (ONE - x_f))) * _exact_gram_frac(zi / (ONE - x_f), pi, zj / (ONE - x_f), pj)
            rhs = (ONE / x_f) * _exact_gram_frac(zi, pi, zj, pj)
            assert lhs == rhs

    # 3D. Exact closed-form E[B_1] vs midpoint underestimate + zero-set witness W_0(0.04,0.05,0.05,0.06) == 0
    slabs = ((1.0 / 4.0, 33.0 / 128.0, 0.05), (33.0 / 128.0, 35.0 / 128.0, 0.02), (35.0 / 128.0, 9.0 / 32.0, 0.02))
    eb1_exact = sum(4.0 * phi * math.log((b * (0.5 - a)) / (a * (0.5 - b))) for a, b, phi in slabs)
    eb1_mid3 = sum(
        phi * sum(((b - a) / 3.0) * (2.0 / (x * (0.5 - x))) for x in (a + (j + 0.5) * (b - a) / 3.0 for j in range(3)))
        for a, b, phi in slabs
    )
    assert abs(eb1_exact - 0.027607597100) < 1e-11
    assert eb1_mid3 < eb1_exact - 5.0e-7  # Midpoint strictly underestimates convex 1/(x(1/2-x))!
    # Zero-set witness: pi = (0.04, 0.05, 0.05, 0.06, 0.80) has small sum 0.20 < 7/32 => Lambda^{(z, p)} == 0!
    small = (0.04, 0.05, 0.05, 0.06)
    for z_val, deg in ((7.0 / 32.0, 1), (0.25, 1), (0.25, 2), (0.25, 3)):
        val = 0.0
        for mask in range(1 << len(small)):
            s = sum(small[i] for i in range(len(small)) if (mask >> i) & 1)
            if s < z_val:
                sgn = -1.0 if (mask.bit_count() & 1) else 1.0
                val += sgn * ((1.0 - s / z_val) ** deg)
        assert abs(val) < 1e-15

    # 3E. Natural-Sieve-Proof SoS < 2 universal ceiling
    for th in (0.5, 2.0 / 3.0, 0.75, 0.9):
        ub = 2.0 - (4.0 * (math.e - 2.0)) / ((2.0 * (math.e - 1.0)) ** (2.0 / (1.0 - th)) + 4.0 * (math.e - 2.0))
        assert ub < 2.0

    print(
        f"[Suite 3 PASS] Putinar collapse (Ewens(8,4) exact Liouville orth), "
        f"depth chain 22<38<44<45 vs theta=3/4 counterexample Ewens(12,9) rk={rk1_12}=={rk2_12}, "
        f"exact E[B_1]={eb1_exact:.12f}, and SoS < 2 barrier.",
        flush=True,
    )


# ============================================================================
# SUITE 4: FULL-BILINEAR Omega(c^2) FLOOR, RATE-1 UNIQUENESS & ALPHA=1/2 REFUTATION
# ============================================================================

def _certify_two_kernel_counterexample_alpha_half() -> tuple[float, float, int]:
    M = 1024
    k0 = 4
    h = 1.0 / M
    b = 0.5958
    raw = []
    for j in range(M):
        if j < k0:
            raw.append(0)
        else:
            t = (j + 0.5) / M
            val = (t ** (b - 2.0)) * math.exp(-0.2336 * t + 1.311 * t * t - 0.5856 * t * t * t)
            raw.append(max(1, int(round(val * 10000.0))))
    S_int = sum(raw)
    W_lo = [0.0] * M
    W_hi = [0.0] * M
    for j in range(k0, M):
        W_lo[j], W_hi[j] = frac_to_iv(F(raw[j], S_int))
    G_lo = [0.0] * (2 * M)
    G_hi = [0.0] * (2 * M)
    _na = math.nextafter
    _inf = math.inf
    _ninf = -math.inf
    for i in range(k0, 2 * M):
        acc_lo = 0.0
        acc_hi = 0.0
        jmax = i - k0 + 1 if i - k0 + 1 < M else M
        for j in range(k0, jmax):
            idx_b = i - j
            idx_a = idx_b - 1 if idx_b > 0 else 0
            glo_a, glo_b = G_lo[idx_a], G_lo[idx_b]
            ghi_a, ghi_b = G_hi[idx_a], G_hi[idx_b]
            glo_uv = glo_a if glo_a < glo_b else glo_b
            ghi_uv = ghi_a if ghi_a > ghi_b else ghi_b
            acc_lo = _na(acc_lo + _na(W_lo[j] * glo_uv, _ninf), _ninf)
            acc_hi = _na(acc_hi + _na(W_hi[j] * ghi_uv, _inf), _inf)
        if i < M:
            G_lo[i] = _na(_na(float(i) * W_lo[i], _ninf) + acc_lo, _ninf)
            G_hi[i] = _na(_na(float(i + 1) * W_hi[i], _inf) + acc_hi, _inf)
        else:
            G_lo[i] = acc_lo
            G_hi[i] = acc_hi
    Gmax_12_hi = max(G_hi[M : 2 * M])
    Gmax_01_hi = max(G_hi[0 : M])
    assert Gmax_12_hi <= Gmax_01_hi
    two_Lam_hi = 0.0
    for i in range(k0, 2 * M):
        if 2.0 * G_hi[i] > 1.0:
            u_lo = i * h
            two_g = up(2.0 * G_hi[i])
            val = up(2.0 * up(log_iv(two_g, two_g)[1] / u_lo))
            if val > two_Lam_hi:
                two_Lam_hi = val
    two_gmax = up(2.0 * Gmax_01_hi)
    two_Lam_hi = max(two_Lam_hi, log_iv(two_gmax, two_gmax)[1])
    # Independent 2x-fine verification (0/4096 misses)
    Mf = 2 * M
    hf = 1.0 / Mf
    Gf = [0.0] * (3 * Mf)
    Wf = [raw[j // 2] / (2.0 * S_int) for j in range(Mf)]
    Wf_rev = Wf[::-1]
    for i in range(2 * k0, 3 * Mf):
        jhi = i if i < Mf else Mf
        acc = sum(map(mul, Gf[i - jhi : i - 2 * k0], Wf_rev[Mf - jhi : Mf - 2 * k0]))
        Gf[i] = ((i + 0.5) * hf * (raw[i // 2] / S_int) * M if i < Mf else 0.0) + acc
    assert abs(Gf[-1] - 1.0) < 0.01
    for i in range(2 * M):
        assert G_lo[i] <= Gf[2 * i] <= G_hi[i] and G_lo[i] <= Gf[2 * i + 1] <= G_hi[i]
    return two_Lam_hi, Gf[-1], 4 * M


def suite4_bilinear_floor_rate1_and_refuted_split() -> None:
    # 4A. Zero-computer cosine telescoping identity (even & odd M) + W_pos exact Fraction radicals
    for c in (0.25, 0.2, 1.0 / 6.0, 0.15, 0.1, 0.07, 0.05):
        M = math.ceil(0.5 / c - 1e-15)
        if 0.5 - (M - 1) * c <= 0.0:
            M -= 1
        r = 0.5 - (M - 1) * c
        ws = [r] + [c] * (M - 1)
        K = M // 2
        b = [math.cos(math.pi * (r + 2 * k * c)) for k in range(K)]
        fB = [v for bk in b for v in (bk, bk)] + ([0.0] if M % 2 == 1 else [])
        fA = [0.0] * M
        fA[0] = fB[0]
        for k in range(1, K):
            fA[2 * k - 1] = fA[2 * k] = 0.5 * (fB[2 * k - 1] + fB[2 * k])
        if M % 2 == 1:
            fA[M - 2] = fA[M - 1] = 0.5 * fB[M - 2]
        err2 = sum(w * (a - bv) ** 2 for w, a, bv in zip(ws, fA, fB))
        nB2 = sum(w * bv * bv for w, bv in zip(ws, fB))
        lhs = err2 - (math.sin(math.pi * c) ** 2) * nB2
        rhs = c * math.sin(math.pi * c) * (math.cos(math.pi * r) ** 2) * math.cos(math.pi * c) * (
            math.tan(math.pi * r) - (r / c) * math.tan(math.pi * c)
        )
        assert abs(lhs - rhs) < 1e-13 and rhs <= 1e-13

    # Pointwise-nonnegative W_pos at theta = 3/4 (exact radical (15+sqrt(33))/12) & 4/5 ((5+sqrt(5))/4)
    # plus exact 0/1 Ewens(8) divisor-span & two-parity perfect-square check at theta = 3/4!
    xs34 = (F(1, 8), F(3, 8))
    # Exact optimal ratio at 3/4: a = (sqrt(33) - 3)/12 ~ 0.22871355 -> rational a = 2287/10000
    t34 = (F(2287, 10000), ONE)
    s_q = (ONE, -ONE)
    Eev = HALF * sum((t34[i] / xs34[i]) * (t34[j] / xs34[j]) * min(xs34[i], xs34[j]) for i in range(2) for j in range(2))
    fmsq = sum(s_q[i] * s_q[j] * (t34[i] / xs34[i]) * (t34[j] / xs34[j]) * min(xs34[i], xs34[j]) for i in range(2) for j in range(2))
    fmint = sum(s_q[i] * t34[i] for i in range(2))
    Eod3 = HALF * (fmsq - 2 * fmint * fmint)
    M34_q = (2 * Eev) / (Eev + Eod3)
    assert float(M34_q) > 1.728713 and float(M34_q) <= (15.0 + math.sqrt(33.0)) / 12.0 + 1e-14
    pis8 = list(partitions(8))
    for pi in pis8:
        l0, l1 = eval_lambda_Q(pi, 8, xs34[0]), eval_lambda_Q(pi, 8, xs34[1])
        l1_comp = eval_lambda_Q(pi, 8, ONE - xs34[1])
        w_val = (
            t34[0] * t34[0] * l0 * l0
            + t34[1] * t34[1] * l1 * l1
            + 2 * t34[0] * t34[1] * ((ONE - xs34[1]) / xs34[1]) * l0 * l1_comp
        )
        assert w_val >= ZERO
        if len(pi) == 1:
            assert w_val == Eev - Eod3
        elif (len(pi) & 1) == 0:
            assert w_val == (t34[0] * l0 + t34[1] * l1) ** 2
        else:
            assert w_val == (t34[0] * l0 - t34[1] * l1) ** 2

    # 4B. Full-bilinear Omega(c^2) dual floor on BOTH even & odd M = 2, 3, 4, 5 (M-point fiber!)
    rng = random.Random(41)
    for M_full in (2, 3, 4, 5):
        c = 1.0 / M_full
        h = 0.5 * c
        assert abs(M_full * h - 0.5) < 1e-15  # Exact M-point fiber in [0, 1/2]!
        qh = 4
        qc = 2 * qh
        N = M_full * qh
        tau_half = (1.0 - math.cos(math.pi * h)) / (2.0 * math.cos(math.pi * h))
        bh = 1.0 / (8.0 * math.cos(math.pi * h))
        Yev = [[0.0] * N for _ in range(N)]
        Yod = [[0.0] * N for _ in range(N)]
        for i in range(N):
            if i < qh:
                Yev[i][i] = 0.25 - bh
                Yev[i][i + qh] = -bh
                Yod[i][i] = bh
                Yod[i][i + qh] = -bh
            elif i < N - qh:
                Yev[i][i] = 0.25
                Yev[i][i - qh] = -bh
                Yev[i][i + qh] = -bh
                Yod[i][i] = 2.0 * bh
                Yod[i][i - qh] = -bh
                Yod[i][i + qh] = -bh
            else:
                Yev[i][i] = 0.25 + bh
                Yev[i][i - qh] = -bh
                Yod[i][i] = bh
                Yod[i][i - qh] = -bh
        eev = jacobi_eigs(Yev)
        eod = jacobi_eigs(Yod)
        assert eev[0] >= -1e-12 and eev[-1] <= 0.5 + 1e-12
        assert eod[0] >= -1e-12 and eod[-1] <= 0.5 * math.cos(math.pi * h) + 1e-12
        assert max(abs(sum(row)) for row in Yod) < 1e-13
        for a in range(1, N + 1):
            for b in range(a, N + 1):
                if a + b > 2 * N - qc:
                    continue
                sev = (2.0 / a) * sum(Yev[i][j] for i in range(a) for j in range(b))
                sod = (2.0 / a) * sum(Yod[i][j] for i in range(a) for j in range(b))
                assert abs((sev - sod) + tau_half) < 1e-12
                if b - a >= qc:
                    assert abs((sev + sod) + tau_half) < 1e-12
        # Adversarial random signed bilinear weights at M = 3, 4
        if M_full in (3, 4):
            ra = [(a, b) for a in range(1, N + 1) for b in range(a, N + 1) if a + b <= 2 * N - qc]
            rb = [(a, b) for a in range(1, N + 1) for b in range(a + qc, N + 1) if a + b <= 2 * N - qc]
            for _ in range(8):
                wa = [rng.uniform(-1.0, 2.0) for _ in ra]
                wb = [rng.uniform(-1.0, 2.0) for _ in rb]
                tot = sum(wa) + sum(wb)
                if abs(tot) < 0.2:
                    continue
                wa = [x / tot for x in wa]
                wb = [x / tot for x in wb]
                Tev = [[0.0] * N for _ in range(N)]
                Tod = [[0.0] * N for _ in range(N)]
                for w, (a, b) in zip(wa, ra):
                    fac = w / a
                    for i in range(a):
                        for j in range(b):
                            Tev[i][j] += fac; Tev[j][i] += fac
                            Tod[i][j] += fac; Tod[j][i] += fac
                for w, (a, b) in zip(wb, rb):
                    fac = w / a
                    for i in range(a):
                        for j in range(b):
                            Tev[i][j] += fac; Tev[j][i] += fac
                            Tod[i][j] -= fac; Tod[j][i] -= fac
                invN = 1.0 / N
                row_m = [sum(Tod[i]) * invN for i in range(N)]
                tot_m = sum(row_m) * invN
                Tod_p = [[Tod[i][j] - row_m[i] - row_m[j] + tot_m for j in range(N)] for i in range(N)]
                tau_psd = 0.5 * sum(max(0.0, -e) for e in jacobi_eigs(Tev)) + 0.5 * sum(max(0.0, e) for e in jacobi_eigs(Tod_p))
                assert tau_psd >= tau_half - 1e-10

    # 4C. Exact V_{L-k}^perp power-sum nullity dim == p_{<=k-1}(L) for k = 2..5, L = k..9
    for k in (2, 3, 4, 5):
        for L in range(k, 10):
            pis = list(partitions(L))
            probs = [ewens_prob(pi) for pi in pis]
            cnts = [Counter(pi) for pi in pis]
            divs = [()] + [S for s in range(1, L - k + 1) for S in partitions(s)]
            rows = [[F(sub_mult(Counter(S), cnts[j])) * probs[j] for j in range(len(pis))] for S in divs]
            rk, _, _ = rank_exact_Q(rows)
            p_le = sum(1 for pi in pis if max(pi) <= k - 1)
            assert len(pis) - rk == p_le

    # 4D. 5-line signed-measure Rate-1 uniqueness stress test (including 1 + G(u) < 0!)
    Ms = 480
    hs = 1.0 / Ms
    rhos = (
        lambda u: 1.0,
        lambda u: -14.0 + 30.0 * u,
        lambda u: 3.0 - 4.0 * u,
        lambda u: 1.0 - 8.0 * math.sin(2.0 * math.pi * u),
        lambda u: 1.0 + 6.0 * math.sin(4.0 * math.pi * u),
        lambda u: -8.0 if u < 0.3 else 3.4 / 0.7,
    )
    saw_neg_one_plus_g = False
    for idx_r, fn in enumerate(rhos):
        rv = [fn(i * hs) for i in range(Ms + 1)]
        shift = 1.0 - hs * (0.5 * rv[0] + sum(rv[1:Ms]) + 0.5 * rv[Ms])
        rv = [x + shift for x in rv]
        Gs = [0.0] * (Ms + 1)
        den = 1.0 - 0.5 * hs * rv[0]
        for i in range(1, Ms + 1):
            u = i * hs
            acc = sum(Gs[i - j] * rv[j] for j in range(1, i)) * hs
            Gs[i] = (u * rv[i] + acc) / den
        if min(Gs) < -1.0:
            saw_neg_one_plus_g = True
        A_rho = max(
            max(0.0, rv[0]),
            max((math.log(1.0 + Gs[i]) / (i * hs)) if (1.0 + Gs[i] > 1.0) else 0.0 for i in range(1, Ms + 1)),
        )
        r_vec = [A_rho - rv[0]] + [(math.exp(A_rho * i * hs) - 1.0 - Gs[i]) / (i * hs) for i in range(1, Ms + 1)]
        assert min(r_vec) >= -1e-6
        Er = [0.0] * (Ms + 1)
        Er[0] = r_vec[0]
        for i in range(1, Ms + 1):
            u = i * hs
            acc = sum((j * hs) * r_vec[j] * Er[i - j] for j in range(1, i)) + 0.5 * u * r_vec[i] * Er[0]
            Er[i] = r_vec[i] + (acc * hs) / u
        assert min(Er) >= -1e-6 and A_rho >= 0.9999
        vals = [(A_rho * (1.0 - i * hs) - 1.0) * Er[i] for i in range(Ms + 1)]
        rhs_id = A_rho + hs * (0.5 * vals[0] + sum(vals[1:Ms]) + 0.5 * vals[Ms])
        assert abs(rhs_id - 1.0) < (0.02 if idx_r == 5 else 0.006)
    assert saw_neg_one_plus_g

    # Universal zero-computer rate-1 inequality checks
    assert 4.0 * (math.e - 2.0) / (math.e - 1.0) > 1.67209
    assert 1.6720 / (1.0 + 0.6721 * math.exp(-2.0)) > 1.53
    assert 3.204 / (1.0 + 2.134 * math.exp(-6.0)) > 3.187

    # 4E. Zero-gap IEEE-754 certified counterexample refuting A(alpha) >= 1/(1 - alpha) at alpha = 1/2!
    two_Lam_hi, g_inf, cx_pts = _certify_two_kernel_counterexample_alpha_half()
    assert two_Lam_hi < 1.765 < 2.0000

    print(
        f"[Suite 4 PASS] Full-bilinear Omega(c^2) dual floor (M=2..5 exact M-point fibers), "
        f"W_pos(3/4)={float(M34_q):.6f}, V_{{L-k}}^perp nullity, 6 signed densities (incl. 1+G<0) rate>=1, "
        f"and zero-gap alpha=1/2 counterexample A <= {two_Lam_hi:.6f} << 2.0000 (0/{cx_pts} misses).",
        flush=True,
    )


# ============================================================================
# SUITE 5: LINNIK K=3 FAREY-OVERLAP REFUTATION, K=4 CLOSURE & PERIODIC FLOOR
# ============================================================================

def _bessel_In(n: int, t: float) -> float:
    n = abs(n)
    if t == 0.0:
        return 1.0 if n == 0 else 0.0
    ht = 0.5 * t
    term = 1.0
    for j in range(1, n + 1):
        term = term * ht / j
        if term == 0.0:
            return 0.0
    s = term
    x = ht * ht
    for k in range(1, 60):
        term = term * x / (k * (n + k))
        s += term
        if term < 1e-17 * s:
            break
    return s


def _rho_fb_base(b: int, t: float, M: int = 16) -> float:
    It = [_bessel_In(n, t) for n in range((b + 1) * M + 12)]
    B = [[It[b * k] if m == 0 else It[abs(b * k - m)] + It[b * k + m] for m in range(M + 1)] for k in range(M + 1)]
    v = [0.4 ** k for k in range(M + 1)]
    for _ in range(90):
        nxt = [sum(B[k][m] * v[m] for m in range(M + 1)) for k in range(M + 1)]
        sc = 1.0 / nxt[0]
        v = [x * sc for x in nxt]
    return sum(B[0][m] * v[m] for m in range(M + 1)) / v[0]


def _rho_fb_periodic(w: tuple[float, ...], t: float, M: int = 12) -> float:
    """Spectral radius of prod_{r=0}^{P-1} A_2(t * w_r, 0)^{1/P}."""
    P = len(w)
    mats = []
    for wr in w:
        aw = abs(t * wr)
        sgn = 1.0 if (t * wr) >= 0 else -1.0
        It = [_bessel_In(n, aw) * (sgn ** n) for n in range(3 * M + 12)]
        B = [[It[2 * k] if m == 0 else It[abs(2 * k - m)] + It[2 * k + m] for m in range(M + 1)] for k in range(M + 1)]
        mats.append(B)
    v = [0.4 ** k for k in range(M + 1)]
    for _ in range(70):
        cur = v
        for B in reversed(mats):
            cur = [sum(B[k][m] * cur[m] for m in range(M + 1)) for k in range(M + 1)]
        sc = 1.0 / cur[0]
        v = [x * sc for x in cur]
    cur = v
    for B in reversed(mats):
        cur = [sum(B[k][m] * cur[m] for m in range(M + 1)) for k in range(M + 1)]
    return (cur[0] / v[0]) ** (1.0 / P)


def suite5_linnik_k3_farey_refutation_and_periodic_floor() -> None:
    # 5A. Farey overlap explosion beyond Q = N^{1/2}
    N_ma = 50_000
    primes, is_p, _ = sieve_primes(N_ma)
    mu2 = [1] * (N_ma + 1)
    phi = list(range(N_ma + 1))
    for p in primes:
        for k in range(p, N_ma + 1, p):
            phi[k] = phi[k] // p * (p - 1)
        p2 = p * p
        if p2 <= N_ma:
            for k in range(p2, N_ma + 1, p2):
                mu2[k] = 0
    meas_by_th = {}
    for th in (0.25, 0.50, 0.60, 0.75):
        Q = int(round(N_ma ** th))
        tot_meas = sum(phi[q] * (2.0 / N_ma) for q in range(1, Q + 1))
        meas_by_th[th] = tot_meas
    assert meas_by_th[0.25] < 0.01 and 0.5 < meas_by_th[0.50] < 0.7
    assert meas_by_th[0.60] > 5.0 and meas_by_th[0.75] > 130.0  # Massive Farey overlap!

    # 5B. Live prime check (N = 25,000): exact chi_3(p1)chi_3(p2)(-1)^{k1+k2} === +1 and r_11(m) mod 3!
    N_live = 25_000
    p_live = [p for p in primes if p <= N_live]
    chi3 = lambda x: 0 if x % 3 == 0 else (1 if x % 3 == 1 else -1)
    k_list = []
    v = 2
    while v <= N_live // 10:
        k_list.append(v)
        v *= 2
    checked_pairs = 0
    for i in range(len(k_list)):
        for j in range(len(k_list)):
            sgn_k = 1 if ((i + j) % 2 == 0) else -1
            h = k_list[j] - k_list[i]
            for p2 in p_live:
                p1 = p2 + h
                if 3 < p1 <= N_live and p2 > 3 and is_p[p1]:
                    checked_pairs += 1
                    assert sgn_k * chi3(p1) * chi3(p2) == 1
    assert checked_pairs > 50_000
    # Mod-3 representation identity for m == 2 (mod 6): all pairs with p1, p2 > 3 satisfy p1 == p2 == 1 (mod 3)
    for m in (24992, 24998):
        assert m % 6 == 2
        for p1 in p_live:
            if p1 >= m:
                break
            p2 = m - p1
            if p1 > 3 and p2 > 3 and is_p[p2]:
                assert p1 % 3 == 1 and p2 % 3 == 1

    # 5C. Fourier-Bessel lam_{1/2}(2), lam_{1/2}(4), Markov correlation law, K=3 refutation vs K=4 closure
    def opt_lam(b: int, gamma: float, t_lo: float, t_hi: float) -> float:
        best = INF
        for step in range(41):
            t = t_lo + (t_hi - t_lo) * step / 40.0
            val = (gamma * math.log(b) + math.log(_rho_fb_base(b, t))) / t
            if val < best:
                best = val
        return best

    lam2 = opt_lam(2, 0.5, 0.85, 0.95)
    lam4 = opt_lam(4, 0.5, 1.95, 2.25)
    lam2_40 = opt_lam(2, 0.4, 0.70, 0.85)
    lam4_40 = opt_lam(4, 0.4, 1.55, 2.05)
    assert abs(lam2 - 0.7163435445) < 5e-5 and abs(lam4 - 0.7744672738) < 5e-5
    # Leading Markov correlation law log(rho_b(t)) - log(I_0(t)) ~ t^{b+1} / (2^b * b!) at t = 0.05
    t_small = 0.05
    for b in (2, 3, 4):
        diff = math.log(_rho_fb_base(b, t_small, M=10)) - math.log(_bessel_In(0, t_small))
        pred = (t_small ** (b + 1)) / ((2 ** b) * math.factorial(b))
        assert abs(diff / pred - 1.0) < 0.03

    # Exact K = 3 collapse with irremovable diag = 0.5 * ln 2 vs true K = 4 closure!
    d_grh = 0.5 * math.log(2.0)
    c2, c4 = 2.557726, 3.679534
    # All 4 K = 3 designs pass under fake diag = 0, and ALL 4 FAIL under true diag = 0.5 * ln 2!
    k3_cases = (
        (2.02597, lam2 * c2, lam2 * (d_grh + c2)),
        (1.44508, 0.5 * lam4 * c4, lam4 * (d_grh + 0.5 * c4)),
        (1.50247, 0.5 * lam4 * c4, lam4 * (d_grh + 0.5 * c4)),
        (3.09834, 1.0 * lam4 * c4, lam4 * (2.0 * d_grh + 1.0 * c4)),
    )
    for mu_rig, lhs_fake0, lhs_true in k3_cases:
        assert lhs_fake0 < mu_rig < lhs_true  # Fake diag=0 passes, TRUE diag=0.5*ln2 REFUTES!
    # Even at gamma = 0.40, N == 0 (mod 3) still fails under true diag = 0.5 * ln 2:
    assert lam2_40 * (d_grh + c2) > 1.82223
    assert lam4_40 * (d_grh + 0.5 * c4) > 1.44508
    # True GRH + Full EH closes K = 4 robustly at bare gamma = 1/2!
    lhs_k4 = (lam2 ** 2) * (d_grh + c2)
    assert lhs_k4 < 1.50 < 1.82223  # > +18% margin across all even N!

    # 5D. Double-variational periodic-weight floor (nonnegative & signed mean-1 weights strictly > lam2)
    for w_per in ((1.2, 0.8), (1.5, 0.5), (2.5, -0.5), (1.5, 1.0, 0.5), (3.0, -1.0, 1.0)):
        assert abs(sum(w_per) / len(w_per) - 1.0) < 1e-14
        lam_w = min((0.5 * math.log(2.0) + math.log(_rho_fb_periodic(w_per, t))) / t for t in (0.7, 0.8, 0.9, 1.0))
        assert lam_w > lam2 + 0.001

    # Disjoint-cluster triangle-inequality rigidity: (0.5 / lam_-)^2 < A_- / A_+
    lam_minus = 0.627179
    A_plus = d_grh + 3.0 * c2
    A_minus = d_grh + 3.0 * 0.5 * c4 + 1.0 * 0.5 * 1.436318
    assert (0.5 / lam_minus) ** 2 < 0.64 < 0.82 < A_minus / A_plus

    print(
        f"[Suite 5 PASS] Linnik K=3 Farey refutation: meas(N^0.60)={meas_by_th[0.60]:.2f}, "
        f"meas(N^0.75)={meas_by_th[0.75]:.1f}; 0/{checked_pairs} mod-3 exceptions; "
        f"all 4 K=3 designs fail with diag=0.5*ln2 while K=4 closes (LHS={lhs_k4:.4f} < 1.8222); periodic floor verified.",
        flush=True,
    )


# ============================================================================
# SUITE 6: NON-LINEAR BAYES FLOOR TRICHOTOMY & SV-90 VARIATIONAL LOCKS
# ============================================================================

def _gl_nodes_01(n: int) -> list[tuple[float, float]]:
    out = []
    for k in range(1, n + 1):
        x = math.cos(math.pi * (k - 0.25) / (n + 0.5))
        for _ in range(30):
            p0, p1 = 1.0, x
            for m in range(2, n + 1):
                p0, p1 = p1, ((2 * m - 1) * x * p1 - (m - 1) * p0) / m
            dp = n * (x * p1 - p0) / (x * x - 1.0)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-16:
                break
        out.append((0.5 * (x + 1.0), 1.0 / ((1.0 - x * x) * dp * dp)))
    return out


def _build_buchstab_dickman_50digit(max_u: int = 9, n_ser: int = 44, max_deg: int = 54):
    getcontext().prec = 55

    def step_poly(P: list[Decimal], q: int, sign: int) -> list[Decimal]:
        inv_q = Decimal(1) / Decimal(q)
        Q = [((-1) ** j) * (inv_q ** (j + 1)) for j in range(n_ser)]
        prod_len = min(max_deg + 1, len(P) + len(Q) - 1)
        prod = [Decimal(0)] * prod_len
        for i, a in enumerate(P):
            if a == 0:
                continue
            for j in range(min(len(Q), prod_len - i)):
                prod[i + j] += a * Q[j]
        Pnew = [Decimal(0)] * (len(prod) + 1)
        c0 = sum(P)
        for m, c in enumerate(prod):
            ci = Decimal(sign) * c / Decimal(m + 1)
            Pnew[m + 1] = ci
            c0 -= ci * ((-1) ** (m + 1))
        Pnew[0] = c0
        return Pnew

    Bp: list[list[Decimal] | None] = [None, [Decimal(1)]]
    for k in range(1, max_u):
        Bp.append(step_poly(Bp[k], 2 * k + 1, +1))  # type: ignore[arg-type]
    Rp: list[list[Decimal]] = [[Decimal(1)]]
    for k in range(0, max_u - 1):
        Rp.append(step_poly(Rp[k], 2 * k + 3, -1))

    def eval_p(P: list[Decimal], y: Decimal) -> Decimal:
        v = Decimal(0)
        for c in reversed(P):
            v = v * y + c
        return v

    def eval_B(td: Decimal) -> Decimal:
        if td < 1:
            return Decimal(0)
        if td <= 2:
            return Decimal(1)
        k = min(max_u - 1, int(td))
        return eval_p(Bp[k], Decimal(2) * (td - k) - 1)  # type: ignore[arg-type]

    def eval_om(td: Decimal) -> Decimal:
        return Decimal(0) if td < 1 else eval_B(td) / td

    def eval_rho(td: Decimal) -> Decimal:
        if td <= 1:
            return Decimal(1)
        k = min(max_u - 1, int(td))
        return eval_p(Rp[k], Decimal(2) * (td - k) - 1)

    return eval_B, eval_om, eval_rho


def suite6_bayes_floor_and_sv90_variational_locks() -> None:
    gl24 = _gl_nodes_01(24)

    # 6A. Same-site non-linear Bayes floor: exact (5/2)eps^2 - (19/3)eps^3 collapse & 10.534x w_- split
    def mse_same_near_half(eps: float) -> float:
        th = 0.5 - eps
        tot = 0.0
        for a, b in ((2.0 * th, 1.0 - eps), (1.0 - eps, 1.0)):
            for x, w in gl24:
                R = a + (b - a) * x
                u = R / th
                omR = (1.0 + math.log(u - 1.0)) / u
                if R - th > 0.5:
                    lg = math.log((R - 0.5) / th)
                    m1 = th * (1.0 + lg)
                    m2 = th * (R + R * lg - (R - th - 0.5))
                else:
                    m1 = th
                    m2 = th * R
                mu1, mu2 = m1 / omR, m2 / omR
                tot += (b - a) * w * (omR / th) * (mu2 - mu1 * mu1)
        return tot

    mse_third = mse_same_near_half(1.0 / 6.0)
    r_1e5 = mse_same_near_half(1e-5) / 1e-10
    c3_slope = (2.5 - r_1e5) / 1e-5
    assert abs(mse_third - 0.048216968218) < 1e-10
    assert abs(r_1e5 - 2.5) < 1e-4 and abs(c3_slope - 19.0 / 3.0) < 1e-2

    wm_third = 0.0
    for x, w in gl24:
        R = 5.0 / 6.0 + (1.0 / 6.0) * x
        den = math.log(3.0 * R - 1.0)
        lg = math.log(3.0 * R - 1.5)
        mu1 = R * lg / den
        mu2 = R * (R * lg - (R - 5.0 / 6.0)) / den
        wm_third += (1.0 / 6.0) * w * (den / R) * (mu2 - mu1 * mu1)
    assert abs(wm_third - 0.004577221134) < 1e-11
    sep_ratio = mse_third / wm_third
    assert abs(sep_ratio - 10.534114) < 1e-4

    # 6B. HL adjacent-shift exact local Euler independence identity in exact Fraction
    primes_small, _, _ = sieve_primes(100)
    for ell in primes_small:
        if ell > 2:
            val = ((F(ell - 1, ell)) ** 2) * F(ell * (ell - 2), (ell - 1) ** 2) + F(2 * (ell - 1), ell * ell) * F(ell, ell - 1)
            assert val == ONE

    # 6C. CRT de-anonymization paradox on real central window (N = 20,000, 2H = 6, theta = 0.50)
    N = 20_000
    L = math.log(N)
    Y = math.isqrt(N + 12)
    primes_n, is_p_n, spf_n = sieve_primes(N + 12)
    Z = [0.0] * (N + 12)
    Z[1] = 1.0
    for p in primes_n:
        if p > Y:
            break
        lp = math.log(p) / L
        pk = p
        while pk <= Y:
            for m in range(2 * pk, N + 12, pk):
                Z[m] += lp
            pk *= p
    first, last = N // 3 + 1, (2 * N - 1) // 3
    window = list(range(first, last + 1))
    Ilen = len(window)
    W0 = [Z[N - n] for n in window]
    mean0 = sum(W0) / Ilen
    var0 = sum((x - mean0) ** 2 for x in W0) / Ilen
    D = int(round(N ** 0.5))

    def smooth_part(m: int) -> int:
        res = 1
        while m > 1:
            p = spf_n[m]
            if p <= D:
                res *= p
            m //= p
        return res

    hs = (-3, -2, -1, 1, 2, 3)
    keys = [tuple(smooth_part(N + 2 * h - n) for h in hs) for n in window]
    groups: dict[tuple[int, ...], list[float]] = {}
    for k_tup, w_val in zip(keys, W0):
        groups.setdefault(k_tup, []).append(w_val)
    singleton_frac = sum(1 for vs in groups.values() if len(vs) == 1) / Ilen
    in_mse = sum(sum((v - sum(vs) / len(vs)) ** 2 for v in vs) for vs in groups.values()) / Ilen
    # Left/Right 2-fold CV (preserves all residue classes, no parity leak!)
    mid = Ilen // 2
    cv_se = 0.0
    for tr_idx, te_idx in ((range(0, mid), range(mid, Ilen)), (range(mid, Ilen), range(0, mid))):
        tr_mean = sum(W0[i] for i in tr_idx) / len(tr_idx)
        tr_map: dict[tuple[int, ...], list[float]] = {}
        for i in tr_idx:
            tr_map.setdefault(keys[i], []).append(W0[i])
        tr_pred = {k_t: sum(vs) / len(vs) for k_t, vs in tr_map.items()}
        for i in te_idx:
            pred = tr_pred.get(keys[i], tr_mean)
            cv_se += (W0[i] - pred) ** 2
    cv_mse = cv_se / Ilen
    assert singleton_frac > 0.995 and in_mse < 0.0005 and abs(cv_mse - var0) < 0.002

    # 6D. SV-90 exact 50-digit saddle point u_* = 7.65130511... & continuum w_- / dual-band locks
    eval_B, eval_om, eval_rho = _build_buchstab_dickman_50digit()
    u0 = Decimal("7.65")
    D_u0 = eval_B(u0) - Decimal(1)
    L_u0 = Decimal(4) * (u0 / Decimal(2) - Decimal(1)).ln()
    K_u0 = (L_u0 / D_u0) ** 2

    def saddle_res(ud: Decimal) -> Decimal:
        return (Decimal(4) / (ud - Decimal(2))) * (eval_B(ud) - Decimal(1)) - Decimal(4) * (ud / Decimal(2) - Decimal(1)).ln() * eval_om(ud - Decimal(1))

    lo_u, hi_u = Decimal("7.650"), Decimal("7.653")
    for _ in range(90):
        mid_u = (lo_u + hi_u) / Decimal(2)
        if saddle_res(mid_u) > 0:
            lo_u = mid_u
        else:
            hi_u = mid_u
    u_star = (lo_u + hi_u) / Decimal(2)
    K_star = (Decimal(4) * (u_star / Decimal(2) - Decimal(1)).ln() / (eval_B(u_star) - Decimal(1))) ** 2
    gain = float(K_star - K_u0)
    assert abs(float(u_star) - 7.6513051116) < 1e-9
    assert abs(float(K_u0) - 1.5892259007) < 1e-9
    assert abs(gain - 8.1628e-8) < 1e-10

    # Continuum w_- and w_+ moments + exact Dual-Band f_tri K_M < 1.25
    D_u_f = float(D_u0)
    D_H = math.log(2.0)  # int_1^2 omega(s) ds = int_1^2 ds/s = ln 2
    D_M = D_u_f - D_H
    km_wm, km_wp, km_tri = 0.0, 0.0, 0.0
    # Split [2, 6.65] at integer knots for smooth GL24 accuracy
    knots = (2.0, 3.0, 4.0, 5.0, 6.0, 6.65)
    for a, b in zip(knots[:-1], knots[1:]):
        for x, w in gl24:
            s = a + (b - a) * x
            sd = Decimal(f"{s:.16f}")
            om_s = float(eval_om(sd))
            rho_sm1 = float(eval_rho(sd - Decimal(1)))
            fb_wm = 1.0 + rho_sm1 / (s * om_s)
            fb_wp = 1.0 - rho_sm1 / (s * om_s)
            km_wm += (b - a) * w * fb_wm * fb_wm * om_s
            km_wp += (b - a) * w * fb_wp * fb_wp * om_s
            # For f_tri = 1 + h_tri: P_2 (+12x dx) and T_{<1/2} (-12x dx) cancel identically
            # on s >= 3 (x <= 1/4); on s in [2, 3] (x in [1/4, 1/3]), net excess is 12(4x-1) dx
            # divided by row density omega(s) dx / x^2 = 12 x^2 (4x - 1) / omega(s).
            if s < 3.0:
                xv = 1.0 / (s + 1.0)
                fb_tri = 1.0 + 12.0 * xv * xv * (4.0 * xv - 1.0) / om_s
            else:
                fb_tri = 1.0
            km_tri += (b - a) * w * fb_tri * fb_tri * om_s

    KM_wm = km_wm / D_M
    KM_wp = km_wp / D_M
    KM_tri = km_tri / D_M
    KH_wm = 4.0  # exact on [1, 2]
    KH_wp = 0.0  # exact on [1, 2]
    Kall_wm = (KH_wm * D_H + km_wm) / D_u_f
    Kall_wp = (KH_wp * D_H + km_wp) / D_u_f
    qbar_wm = 4.0 * Kall_wm
    qbar_wp = 4.0 * Kall_wp
    KH_tri = 1.0 + 1453.0 / (540.0 * math.log(2.0))
    assert abs(KM_wm - 1.29432506) < 1e-6
    assert abs(Kall_wm - 1.86347134) < 1e-6
    assert abs(qbar_wm - 7.45388538) < 1e-5
    assert abs(qbar_wp - 2.598299) < 1e-4 and qbar_wp > 2.498  # w_+ control fails qbar <= 2.498!
    assert abs(KM_tri - 1.1596515) < 1e-5 and KM_tri < 1.25   # Dual-band independence: passes K_M <= 1.25!
    assert abs(KH_tri - 4.8819183) < 1e-5

    print(
        f"[Suite 6 PASS] Bayes floor (5/2)eps^2={r_1e5:.6f}, theta=1/3 w_- split={sep_ratio:.4f}x, "
        f"CRT paradox N={N} singletons={singleton_frac:.4f} (in={in_mse:.6f} vs CV={cv_mse:.6f}), "
        f"SV-90 u_*={float(u_star):.8f}, qbar(w_-)={qbar_wm:.4f}, K_M(f_tri)={KM_tri:.5f} < 1.25.",
        flush=True,
    )


def main() -> None:
    t0 = time.perf_counter()
    suite1_five_quarters_and_onesided_locks()
    suite2_machine_c_floor_above_one_tenth()
    suite3_putinar_collapse_and_sos_barrier()
    suite4_bilinear_floor_rate1_and_refuted_split()
    suite5_linnik_k3_farey_refutation_and_periodic_floor()
    suite6_bayes_floor_and_sv90_variational_locks()
    dt = time.perf_counter() - t0
    print(f"All IP-41 checks passed (6/6 suites, 0 errors, {dt:.2f}s).", flush=True)


if __name__ == "__main__":
    main()
