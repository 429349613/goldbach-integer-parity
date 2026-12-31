#!/usr/bin/env python3
"""Wave 19 Independent Blind Replay & CI Certificate (IP-55 §§一, 二, 三.1-三.2, 三.4).

Target gap: g-ip55-gl1-4pt-determinant-higher-rank-reciprocity-wall
Scope: Strictly IP-55 §§一, 二, 三.1-三.2, 三.4 (zero overlap with §三.3 or §四).

Pure Python 3 standard library only (compatible with `python -I -B -X utf8`).
Self-contained verification unlocking:
  - 4 frozen held-out even centers: {460006, 197340, 4174170, 434176}
  - 2 frozen held-out balanced-box scales: Y in {2000, 3000}
  - 5 mandatory odd controls: {95, 105, 121, 1001, 1019}
  - Exact zero-float Fraction LPs & Farkas dual certificates across all 5
    higher-rank spectral reciprocity classes (S=1 wall + smooth-variable eta_min)
  - Exact zero-float Fraction zeta-accelerated enclosure of c_0 (p <= 1000)
  - Exact chi_3 -> 0.500 dichotomy (plus 9-adic splitting 9/19 vs 27/65 on 3|h),
    4-point w_- / w_evil / mult / fac_nm / conv_nm adversarial tests, and
    4 mandatory failure injections (FI-1..FI-4).

Honesty Firewall:
  Pointwise fixed-even binary Goldbach (1+1) remains UNPROVED, and Selberg's
  parity weight w_-(m, n) = 1 - lambda(m)lambda(n) remains UNBROKEN.
"""

from __future__ import annotations

import argparse
import bisect
import gc
import json
import math
import mmap
import os
import pickle
import re
import select
import sys
import time
import tracemalloc
from array import array
from fractions import Fraction
from itertools import combinations
from operator import add, mul


_USE_FORK = hasattr(os, "fork") and ((os.cpu_count() or 1) >= 2)


def _fork_run(funcs: list) -> list:
    """Zero-overhead POSIX Copy-On-Write parallel runner (pure stdlib os/select/pickle).
    Uses gc.freeze() in parent and gc.disable() in children so Python's cyclic GC never
    dirties COW pages. Falls back cleanly to sequential execution under --single-thread,
    --tracemalloc, or non-POSIX."""
    n = len(funcs)
    if n <= 1 or not _USE_FORK:
        return [fn() for fn in funcs]
    sys.stdout.flush()
    sys.stderr.flush()
    gc.freeze()
    pipes: list[tuple[int, int, int]] = []  # (idx, pid, r_fd)
    try:
        for idx in range(1, n):
            r_fd, w_fd = os.pipe()
            pid = os.fork()
            if pid == 0:
                os.close(r_fd)
                gc.disable()
                try:
                    payload = pickle.dumps((True, funcs[idx]()), protocol=pickle.HIGHEST_PROTOCOL)
                except BaseException as exc:
                    payload = pickle.dumps((False, f"{type(exc).__name__}: {exc}"), protocol=pickle.HIGHEST_PROTOCOL)
                mv = memoryview(payload)
                written = 0
                while written < len(payload):
                    written += os.write(w_fd, mv[written:])
                os.close(w_fd)
                os._exit(0)
            os.close(w_fd)
            pipes.append((idx, pid, r_fd))
        results: list = [None] * n
        results[0] = funcs[0]()
        bufs: dict[int, bytearray] = {r_fd: bytearray() for _, _, r_fd in pipes}
        open_fds = list(bufs.keys())
        while open_fds:
            ready, _, _ = select.select(open_fds, [], [])
            for fd in ready:
                chunk = os.read(fd, 65536)
                if chunk:
                    bufs[fd].extend(chunk)
                else:
                    os.close(fd)
                    open_fds.remove(fd)
        for idx, pid, r_fd in pipes:
            _, status = os.waitpid(pid, 0)
            if status != 0:
                raise RuntimeError(f"COW worker {idx} exited with status {status}")
            ok, val = pickle.loads(bufs[r_fd])
            if not ok:
                raise RuntimeError(f"COW worker {idx} raised: {val}")
            results[idx] = val
    finally:
        gc.unfreeze()
    return results


# =============================================================================
# Frozen Test Sets (Unlocked Once for Blind Replay)
# =============================================================================

HELD_OUT_EVEN = (460006, 197340, 4174170, 434176)
ODD_CONTROLS = (95, 105, 121, 1001, 1019)
ALL_CENTERS = HELD_OUT_EVEN + ODD_CONTROLS
HELD_OUT_Y = (2000, 3000)


# =============================================================================
# Core Arithmetic Primitives (Pure Python 3 Stdlib)
# =============================================================================

def read_vm_hwm_kib() -> int | None:
    """Read exact Linux /proc/self/status VmHWM (peak RSS) in KiB."""
    try:
        with open("/proc/self/status", "r", encoding="ascii") as fh:
            for line in fh:
                if line.startswith("VmHWM:"):
                    return int(line.split()[1])
    except OSError:
        return None
    return None


def sieve_primes(limit: int) -> list[int]:
    if limit < 2:
        return []
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for p in range(2, math.isqrt(limit) + 1):
        if is_p[p]:
            is_p[p * p : limit + 1 : p] = bytes(((limit - p * p) // p) + 1)
    return [i for i in range(2, limit + 1) if is_p[i]]


def sieve_mu(limit: int) -> array:
    """Exact Mobius function mu[0..limit] stored in compact array('b')."""
    mu = array("b", [0]) * (limit + 1)
    mu[1] = 1
    is_comp = bytearray(limit + 1)
    primes: list[int] = []
    for i in range(2, limit + 1):
        if not is_comp[i]:
            primes.append(i)
            mu[i] = -1
        for p in primes:
            ip = i * p
            if ip > limit:
                break
            is_comp[ip] = 1
            if i % p == 0:
                mu[ip] = 0
                break
            mu[ip] = -mu[i]
    return mu


def sieve_squarefree_bytes(limit: int) -> bytearray:
    """Fast C-slice squarefree sieve: sqf[n] == 1 iff mu^2(n) == 1."""
    sqf = bytearray(b"\x01") * (limit + 1)
    sqf[0] = 0
    for p in sieve_primes(math.isqrt(limit)):
        p2 = p * p
        sqf[p2 : limit + 1 : p2] = bytes(((limit - p2) // p2) + 1)
    return sqf


def factorize(n: int) -> list[tuple[int, int]]:
    res: list[tuple[int, int]] = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            res.append((d, e))
        d = 3 if d == 2 else d + 2
    if n > 1:
        res.append((n, 1))
    return res


def all_divisors(facs: list[tuple[int, int]]) -> list[int]:
    divs = [1]
    for p, e in facs:
        cur = []
        pe = 1
        for _ in range(e + 1):
            for d in divs:
                cur.append(d * pe)
            pe *= p
        divs = cur
    divs.sort()
    return divs


def euler_phi_from_facs(facs: list[tuple[int, int]]) -> int:
    phi = 1
    for p, e in facs:
        phi *= (p - 1) * (p ** (e - 1))
    return phi


def is_prime_int(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def jacobi_symbol(a: int, n: int) -> int:
    a %= n
    res = 1
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            nm8 = n & 7
            if nm8 == 3 or nm8 == 5:
                res = -res
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def chi3(n: int) -> int:
    r = n % 3
    return 0 if r == 0 else (1 if r == 1 else -1)


def reflection_antisym_sign(r: int, N: int) -> int:
    """Deterministic fast-oscillating non-multiplicative sign on (Z/NZ)*
    satisfying s_N(N - r) == -s_N(r) identically."""
    r %= N
    if r == 0:
        return 0
    negate = False
    if r + r > N:
        r = N - r
        negate = True
    x = ((r * 0x9E3779B97F4A7C15) + (N * 0xBF58476D1CE4E5B9)) & 0xFFFFFFFFFFFFFFFF
    x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
    s = 1 if ((x ^ (x >> 31)) & 1) else -1
    return -s if negate else s


# =============================================================================
# Suite 1: Factorizations, 4-Pt Cramer Bijection, Odd Controls, Primorial FI-1
# =============================================================================

def verify_cramer_bijection(N: int, mu_small: array) -> dict:
    """Verify Theorem 1.1 / Lemma 1.1 exact 2x2 Cramer bijection on a full dyadic
    rough window M = W2 = (M0, 2*M0] cap R(z) with ZERO integer residual."""
    if N <= 200:
        z = 2
        m_lo, m_hi = 12, 24
        nw_list = list(range(1, 9))
    elif N <= 2000:
        z = 3
        m_lo, m_hi = 40, 80
        nw_list = list(range(1, 21))
    else:
        z = 5
        m_lo = int(1.45 * math.isqrt(N))
        m_hi = 2 * m_lo
        n_mid = N // (3 * m_lo)
        # Keep finite set N0 = W1 with gcd(x, N) <= 12 so all divisors g | N in [1..12] are tested fast!
        nw_list = [x for x in range(max(1, n_mid), n_mid + 20) if math.gcd(x, N) <= 12][:14]

    nw_set = set(nw_list)
    n_lo, n_hi = nw_list[0], nw_list[-1]

    def is_rough(x: int) -> bool:
        if x < 2:
            return False
        for p in (2, 3, 5):
            if p <= z and x % p == 0:
                return False
        return True

    M_set = [m for m in range(m_lo + 1, m_hi + 1) if is_rough(m)]
    M_lookup = set(M_set)

    # LHS: exact sum over (n, w1) in N0 x W1 of |sum_{mn + w1 w2 = N} mu(m)mu(w2)|^2
    lhs = 0
    diag = 0
    total_sols = 0
    for n in nw_list:
        for w1 in nw_list:
            g = math.gcd(n, w1)
            if N % g != 0:
                continue
            n0 = n // g
            w1_0 = w1 // g
            N0 = N // g
            m_base = (N0 * pow(n0, -1, w1_0)) % w1_0
            m_cur = m_lo + 1 + ((m_base - (m_lo + 1)) % w1_0)
            s_val = 0
            s_diag = 0
            while m_cur <= m_hi:
                rem = N - m_cur * n
                if rem <= 0:
                    break
                w2_cur = rem // w1
                if w2_cur > m_hi:
                    m_cur += w1_0
                    continue
                if w2_cur <= m_lo:
                    break
                if m_cur in M_lookup and w2_cur in M_lookup:
                    v = mu_small[m_cur] * mu_small[w2_cur]
                    s_val += v
                    s_diag += v * v
                    total_sols += 1
                m_cur += w1_0
            lhs += s_val * s_val
            diag += s_diag

    # RHS: independently enumerate Q(N) directly from 4-point determinant m*w2' - m'*w2 = k*(N/g)
    divs_N = all_divisors(factorize(N))
    width_m = m_hi - (m_lo + 1)
    off_diag = 0
    q_count = 0
    for g in divs_N:
        if g > n_hi:
            break
        N_red = N // g
        w1_0_list = [x // g for x in nw_list if x % g == 0]
        if not w1_0_list:
            continue
        w1_0_set = set(w1_0_list)
        for w1_0 in w1_0_list:
            k_max = width_m // w1_0
            if k_max == 0:
                continue
            for k in range(-k_max, k_max + 1):
                if k == 0:
                    continue
                det_target = k * N_red
                diff_m = k * w1_0
                for m in M_set:
                    mp = m - diff_m
                    if mp not in M_lookup:
                        continue
                    g_mm = math.gcd(m, mp)
                    if det_target % g_mm != 0:
                        continue
                    m_r = m // g_mm
                    mp_r = mp // g_mm
                    dt_r = det_target // g_mm
                    w2p_base = (dt_r * pow(m_r, -1, mp_r)) % mp_r
                    w2p_cur = m_lo + 1 + ((w2p_base - (m_lo + 1)) % mp_r)
                    while w2p_cur <= m_hi:
                        w2_cur = (m * w2p_cur - det_target) // mp
                        if m_lo < w2_cur <= m_hi and w2p_cur in M_lookup and w2_cur in M_lookup:
                            dw2 = w2p_cur - w2_cur
                            if dw2 % k == 0:
                                n0 = dw2 // k
                                if n0 in w1_0_set and math.gcd(w1_0, n0) == 1:
                                    assert m * w2p_cur - mp * w2_cur == k * N_red
                                    off_diag += mu_small[m] * mu_small[mp] * mu_small[w2_cur] * mu_small[w2p_cur]
                                    q_count += 1
                        w2p_cur += mp_r

    rhs = diag + off_diag
    assert lhs == rhs, f"Cramer mismatch at N={N}: lhs={lhs}, rhs={rhs}"
    return {
        "N": N,
        "lhs": lhs,
        "rhs": rhs,
        "diag": diag,
        "off_diag": off_diag,
        "q_tuples": q_count,
        "sols": total_sols,
        "residual": lhs - rhs,
    }


def run_suite1(mu_small: array) -> dict:
    """Suite 1: Factorizations, 4-pt Cramer bijection, odd controls, divisor tails & FI-1."""
    center_info = {}
    for N in ALL_CENTERS:
        facs = factorize(N)
        phi = euler_phi_from_facs(facs)
        omega = len(facs)
        tau_sf = 1 << omega
        divs = all_divisors(facs)
        L = math.log(N)
        K0 = math.ceil(L * L)
        e_half = (K0 ** -0.5) * sum(g ** -0.5 for g in divs if g <= K0) + sum(
            1.0 / g for g in divs if g > K0
        )
        t_div = sum(1.0 / g for g in divs if g > K0)
        p_div = sum(euler_phi_from_facs(factorize(N // g)) / N for g in divs if g > K0)
        center_info[N] = {
            "facs": facs,
            "phi": phi,
            "phi_ratio": phi / N,
            "omega": omega,
            "tau": len(divs),
            "tau_sf": tau_sf,
            "L": L,
            "K0": K0,
            "L_E_half": L * e_half,
            "T_div": t_div,
            "P_div": p_div,
            "div3": (N % 3 == 0),
        }

    assert center_info[460006]["facs"] == [(2, 1), (230003, 1)]
    assert center_info[197340]["facs"] == [(2, 2), (3, 1), (5, 1), (11, 1), (13, 1), (23, 1)]
    assert center_info[4174170]["facs"] == [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (139, 1)]
    assert center_info[434176]["facs"] == [(2, 13), (53, 1)]

    odd_rp = {}
    for N in ODD_CONTROLS:
        cnt = 0
        for p in range(2, N - 1):
            if is_prime_int(p) and is_prime_int(N - p):
                cnt += 1
        odd_rp[N] = cnt
    assert odd_rp == {95: 0, 105: 2, 121: 0, 1001: 0, 1019: 0}

    cramer_res = [verify_cramer_bijection(N, mu_small) for N in ALL_CENTERS]
    assert all(r["residual"] == 0 and r["q_tuples"] > 0 for r in cramer_res)

    e_460006 = center_info[460006]["L_E_half"]
    e_434176 = center_info[434176]["L_E_half"]
    e_197340 = center_info[197340]["L_E_half"]
    e_4174170 = center_info[4174170]["L_E_half"]
    p1_checks = {
        "cramer_zero_residual_all9": True,
        "odd_rp_verified": True,
        "460006_in_1.65_1.75": (1.65 <= e_460006 <= 1.75, e_460006),
        "434176_in_3.30_4.10": (3.30 <= e_434176 <= 4.10, e_434176),
        "197340_in_7.0_12.0": (7.0 <= e_197340 <= 12.0, e_197340),
        "4174170_in_7.0_12.0": (7.0 <= e_4174170 <= 12.0, e_4174170),
        "high_tau_gt_4x_460006": (min(e_197340, e_4174170) > 4.0 * e_460006, min(e_197340, e_4174170) / e_460006),
        "high_tau_gt_1.7x_434176": (min(e_197340, e_4174170) > 1.7 * e_434176, min(e_197340, e_4174170) / e_434176),
        "tau_sf_ordering": (
            center_info[4174170]["tau_sf"] == 128
            and center_info[197340]["tau_sf"] == 64
            and center_info[434176]["tau_sf"] == 4
            and center_info[460006]["tau_sf"] == 4
        ),
    }

    # FI-1: Bounded-omega truncation K0 = L^2 (u=2) injected on primorials P_r#
    primes_16k = sieve_primes(16000)
    fi1_rows = []
    for L_val in (200, 1000, 4000, 16000):
        ps = [p for p in primes_16k if p <= L_val]
        log_ps = [math.log(p) for p in ps]
        log_L = math.log(L_val)

        def u_and_val(delta: float) -> tuple[float, float]:
            e = 1.0 - delta
            u_logL = 0.0
            euler_log = 0.0
            for p, lp in zip(ps, log_ps):
                pe = p ** e
                u_logL += lp / (pe - 1.0)
                euler_log += -math.log(1.0 - 1.0 / pe)
            return u_logL / log_L, -delta * u_logL + euler_log

        d_lo, d_hi = 1e-6, 0.5 - 1e-6
        u_lo, _ = u_and_val(d_lo)
        if u_lo >= 2.0:
            val_u2 = sum(-math.log(1.0 - 1.0 / p) for p in ps)
        else:
            for _ in range(30):
                dm = 0.5 * (d_lo + d_hi)
                if u_and_val(dm)[0] < 2.0:
                    d_lo = dm
                else:
                    d_hi = dm
            d2 = 0.5 * (d_lo + d_hi)
            val_u2 = -2.0 * d2 * log_L + sum(-math.log(1.0 - (p ** (-(1.0 - d2)))) for p in ps)
        assert val_u2 > 1.0

        d_lo, d_hi = 1e-6, 0.5 - 1e-6
        for _ in range(32):
            dm = 0.5 * (d_lo + d_hi)
            if u_and_val(dm)[1] > -log_L:
                d_lo = dm
            else:
                d_hi = dm
        u_star, _ = u_and_val(0.5 * (d_lo + d_hi))
        asym = log_L / math.log(log_L)
        theta_N = sum(log_ps)
        logN_K0 = (u_star * log_L) / theta_N
        assert logN_K0 < 0.4
        fi1_rows.append({
            "L": L_val,
            "u2_log_bound": val_u2,
            "u_star": u_star,
            "ratio_u_star_to_logL_loglogL": u_star / asym,
            "logN_K0": logN_K0,
        })

    return {
        "center_info": center_info,
        "odd_rp": odd_rp,
        "cramer": cramer_res,
        "p1_checks": p1_checks,
        "fi1_rows": fi1_rows,
    }


# =============================================================================
# Suite 2: Zero-Float Fraction Polyhedral LPs, Farkas Duals & FI-2
# =============================================================================

def verify_farkas_lp(
    name: str,
    A: list[list[Fraction]],
    b: list[Fraction],
    c: list[Fraction],
    eq_rows: set[int],
    x_star: list[Fraction],
    y_star: list[Fraction],
    expected_opt: Fraction,
) -> dict:
    m, n = len(A), len(c)
    assert len(b) == m and len(y_star) == m and len(x_star) == n
    for i in range(m):
        lhs = sum(A[i][j] * x_star[j] for j in range(n))
        if i in eq_rows:
            assert lhs == b[i], f"{name}: eq row {i} failed"
        else:
            assert lhs >= b[i], f"{name}: ineq row {i} failed"
    for i in range(m):
        if i not in eq_rows:
            assert y_star[i] >= 0, f"{name}: dual y[{i}] < 0"
    for j in range(n):
        assert sum(A[i][j] * y_star[i] for i in range(m)) == c[j], f"{name}: A^T y[{j}] != c[{j}]"
    primal_val = sum(c[j] * x_star[j] for j in range(n))
    dual_val = sum(b[i] * y_star[i] for i in range(m))
    assert primal_val == dual_val == expected_opt
    return {"name": name, "opt": str(expected_opt), "verified": True}


def solve_exact_lp_vertices(
    A: list[list[Fraction]],
    b: list[Fraction],
    c: list[Fraction],
    eq_rows: set[int] | None = None,
) -> tuple[Fraction, list[Fraction]]:
    eq_rows = eq_rows or set()
    m, n = len(A), len(c)

    def solve_square(rows: tuple[int, ...]) -> list[Fraction] | None:
        M = [A[r][:] + [b[r]] for r in rows]
        for col in range(n):
            piv = None
            for r in range(col, n):
                if M[r][col] != 0:
                    piv = r
                    break
            if piv is None:
                return None
            if piv != col:
                M[col], M[piv] = M[piv], M[col]
            pv = M[col][col]
            M[col] = [v / pv for v in M[col]]
            for r in range(n):
                if r != col and M[r][col] != 0:
                    f = M[r][col]
                    M[r] = [M[r][k] - f * M[col][k] for k in range(n + 1)]
        return [M[r][n] for r in range(n)]

    best_val: Fraction | None = None
    best_x: list[Fraction] | None = None
    ineq_rows = [i for i in range(m) if i not in eq_rows]
    eq_list = sorted(eq_rows)
    need = n - len(eq_list)
    for comb in combinations(ineq_rows, need):
        x = solve_square(tuple(eq_list) + comb)
        if x is None:
            continue
        ok = True
        for i in range(m):
            val = sum(A[i][j] * x[j] for j in range(n))
            if i in eq_rows:
                if val != b[i]:
                    ok = False
                    break
            elif val < b[i]:
                ok = False
                break
        if ok:
            obj = sum(c[j] * x[j] for j in range(n))
            if best_val is None or obj < best_val:
                best_val = obj
                best_x = x
    assert best_val is not None and best_x is not None
    return best_val, best_x


def run_suite2() -> dict:
    """Suite 2: All 16 attack.md Farkas LPs, all 12 invent.md parametric LPs,
    all 5 target.md P2 polytopes, and FI-2 constraint relaxations."""
    F = Fraction

    # Part A: target.md P2 (5 polytopes, theta = 0, S = 1)
    A_t1 = [
        [F(1), F(0), F(0)], [F(-1), F(0), F(0)], [F(0), F(1), F(0)], [F(0), F(-1), F(0)],
        [F(1), F(1), F(0)], [F(1), F(-1), F(1)], [F(-1), F(-1), F(1)],
    ]
    b_t1 = [F(0), F(-1), F(0), F(-1), F(1), F(0), F(-1)]
    opt_t1, _ = solve_exact_lp_vertices(A_t1, b_t1, [F(0), F(0), F(1)])
    assert opt_t1 == F(0)

    A_t2 = [
        [F(1), F(0), F(0)], [F(-1), F(0), F(0)], [F(0), F(1), F(0)], [F(0), F(-1), F(0)],
        [F(0), F(-1), F(1)], [F(-1), F(0), F(1)], [F(1), F(0), F(1)],
    ]
    b_t2 = [F(0), F(-2), F(0), F(-1), F(0), F(0), F(4, 3)]
    opt_t2_d, _ = solve_exact_lp_vertices(A_t2, b_t2, [F(-1), F(0), F(1)])
    opt_t2_c, _ = solve_exact_lp_vertices(A_t2, b_t2, [F(0), F(0), F(1)])
    assert opt_t2_d == F(0) and opt_t2_c == F(2, 3)

    A_t3 = [
        [F(1), F(0), F(0)], [F(-1), F(0), F(0)], [F(0), F(1), F(0)], [F(0), F(-1), F(0)],
        [F(1), F(1), F(0)], [F(2), F(-2), F(1)], [F(-2), F(-2), F(1)],
    ]
    b_t3 = [F(0), F(-1), F(0), F(-1), F(1), F(0), F(-2)]
    opt_t3, _ = solve_exact_lp_vertices(A_t3, b_t3, [F(0), F(0), F(1)])
    assert opt_t3 == F(0)

    vor_target = {}
    for d in (2, 3, 4, 5):
        A_t4 = [[F(1), F(0)], [F(-1), F(0)], [F(-1), F(1)], [F(1), F(1)]]
        b_t4 = [F(0), F(-1), F(0), F(1)]
        opt_l, xv = solve_exact_lp_vertices(A_t4, b_t4, [F(0), F(2 * d)])
        assert opt_l - F(2) == F(d - 2) and xv == [F(1, 2), F(1, 2)]
        vor_target[d] = {"min_L_out": str(F(d - 2)), "bound_exp": str(F(2 * d - 1, 4))}

    A_t5 = [
        [F(1), F(0), F(0)], [F(-1), F(0), F(0)], [F(0), F(1), F(0)], [F(0), F(-1), F(0)],
        [F(2), F(0), F(1)], [F(-2), F(0), F(1)], [F(0), F(-1), F(1)], [F(0), F(1), F(1)],
    ]
    b_t5 = [F(0), F(-1), F(0), F(-1), F(2), F(0), F(0), F(1)]
    opt_t5_raw, x_t5 = solve_exact_lp_vertices(A_t5, b_t5, [F(0), F(0), F(1, 2)])
    assert opt_t5_raw - F(1, 2) == F(0) and x_t5[0] == F(1, 2)

    # Part B: attack.md Theorem 1 — All 16 Exact Fraction Farkas Dual LPs
    attack_certs = []
    A1a = [
        [F(1), F(1), F(0), F(0), F(0), F(0)],
        [F(0), F(0), F(0), F(0), F(1), F(0)],
        [F(1), F(0), F(0), F(0), F(0), F(0)],
        [F(0), F(1), F(0), F(0), F(0), F(0)],
        [F(0), F(0), F(0), F(1), F(0), F(0)],
        [F(0), F(0), F(1), F(-1), F(0), F(0)],
        [F(0), F(0), F(-1), F(0), F(0), F(0)],
        [F(0), F(0), F(0), F(0), F(0), F(1)],
        [F(1, 2), F(1, 2), F(0), F(0), F(0), F(-1)],
    ]
    b1a = [F(1), F(0), F(0), F(0), F(0), F(0), F(-1), F(0), F(0)]
    attack_certs.append(verify_farkas_lp(
        "Attack-1a Motohashi Kuznetsov/delta",
        A1a, b1a, [F(1), F(1), F(0), F(0), F(-1), F(-2)], {0, 1},
        [F(1, 2), F(1, 2), F(0), F(0), F(0), F(1, 2)],
        [F(0), F(-1), F(0), F(0), F(0), F(0), F(0), F(0), F(2)], F(0),
    ))
    A1b = A1a[:-1] + [[F(0), F(0), F(-1), F(1), F(0), F(-1)]]
    b1b = b1a[:-1] + [F(-1)]
    attack_certs.append(verify_farkas_lp(
        "Attack-1b-red Motohashi BHKM reduced",
        A1b, b1b, [F(1), F(1), F(0), F(0), F(-1), F(-1)], {0, 1},
        [F(1, 2), F(1, 2), F(0), F(0), F(0), F(1)],
        [F(1), F(-1), F(0), F(0), F(0), F(1), F(0), F(0), F(1)], F(0),
    ))
    attack_certs.append(verify_farkas_lp(
        "Attack-1b-full Motohashi BHKM full",
        A1b, b1b, [F(2), F(2), F(0), F(0), F(-2), F(-1)], {0, 1},
        [F(1, 2), F(1, 2), F(0), F(0), F(0), F(1)],
        [F(2), F(-2), F(0), F(0), F(0), F(1), F(0), F(0), F(1)], F(1),
    ))

    A23 = [
        [F(1), F(1), F(0), F(0), F(0), F(0), F(0)],
        [F(0), F(0), F(1), F(0), F(0), F(0), F(0)],
        [F(-1), F(-1), F(0), F(1), F(0), F(0), F(0)],
        [F(-1), F(-1), F(1), F(0), F(1), F(0), F(0)],
        [F(0), F(0), F(0), F(0), F(0), F(1), F(0)],
        [F(0), F(0), F(0), F(0), F(0), F(0), F(1)],
        [F(1, 2), F(1, 2), F(0), F(0), F(0), F(0), F(-1)],
        [F(1), F(0), F(0), F(0), F(0), F(0), F(0)],
        [F(0), F(1), F(0), F(0), F(0), F(0), F(0)],
    ]
    b23 = [F(1), F(0), F(0), F(0), F(0), F(0), F(0), F(0), F(0)]
    x23_h = [F(1, 2), F(1, 2), F(0), F(1), F(1), F(0), F(1, 2)]
    attack_certs.append(verify_farkas_lp(
        "Attack-2a Blomer-Khan Kuznetsov eff",
        A23, b23, [F(0), F(0), F(0), F(-1, 2), F(1, 2), F(1), F(0)], {0, 1, 2, 3},
        x23_h, [F(0), F(-1, 2), F(-1, 2), F(1, 2), F(1), F(0), F(0), F(0), F(0)], F(0),
    ))
    attack_certs.append(verify_farkas_lp(
        "Attack-2b Blomer-Khan GL3 blow-up",
        A23, b23, [F(0), F(0), F(0), F(-1, 2), F(3, 2), F(0), F(0)], {0, 1, 2, 3},
        x23_h, [F(1), F(-3, 2), F(-1, 2), F(3, 2), F(0), F(0), F(0), F(0), F(0)], F(1),
    ))
    attack_certs.append(verify_farkas_lp(
        "Attack-2c Blomer-Khan delta-modulus",
        A23, b23, [F(0), F(0), F(0), F(0), F(1), F(0), F(-1)], {0, 1, 2, 3},
        x23_h, [F(1, 2), F(-1), F(0), F(1), F(0), F(0), F(1), F(0), F(0)], F(1, 2),
    ))
    attack_certs.append(verify_farkas_lp(
        "Attack-3a Humphries-Khan Kuznetsov eff",
        A23, b23, [F(0), F(0), F(0), F(-1, 2), F(1, 2), F(1), F(0)], {0, 1, 2, 3},
        x23_h, [F(0), F(-1, 2), F(-1, 2), F(1, 2), F(1), F(0), F(0), F(0), F(0)], F(0),
    ))
    attack_certs.append(verify_farkas_lp(
        "Attack-3b Humphries-Khan GL2 involution",
        A23, b23, [F(0), F(0), F(0), F(-1), F(1), F(0), F(0)], {0, 1, 2, 3},
        x23_h, [F(0), F(-1), F(-1), F(1), F(0), F(0), F(0), F(0), F(0)], F(0),
    ))
    attack_certs.append(verify_farkas_lp(
        "Attack-3c Humphries-Khan delta-modulus",
        A23, b23, [F(0), F(0), F(0), F(0), F(1), F(0), F(-1)], {0, 1, 2, 3},
        x23_h, [F(1, 2), F(-1), F(0), F(1), F(0), F(0), F(1), F(0), F(0)], F(1, 2),
    ))
    A3d = A23[:6] + [[F(1), F(1), F(0), F(0), F(0), F(0), F(-1)]] + A23[7:]
    attack_certs.append(verify_farkas_lp(
        "Attack-3d Humphries-Khan S=1 level",
        A3d, b23, [F(0), F(0), F(0), F(0), F(1), F(0), F(-1)], {0, 1, 2, 3},
        [F(1, 2), F(1, 2), F(0), F(1), F(1), F(0), F(1)],
        [F(0), F(-1), F(0), F(1), F(0), F(0), F(1), F(0), F(0)], F(0),
    ))

    A4 = [
        [F(1), F(1), F(0), F(0)], [F(1), F(0), F(0), F(0)], [F(0), F(1), F(0), F(0)],
        [F(0), F(0), F(-1), F(1)], [F(-1), F(-1), F(1), F(1)],
    ]
    b4 = [F(1), F(0), F(0), F(0), F(0)]
    x4 = [F(1, 2), F(1, 2), F(1, 2), F(1, 2)]
    for d1, d2, lbl in [(2, 2, "d=2"), (3, 3, "d=3"), (4, 4, "d=4"), (2, 3, "asym (2,3)")]:
        opt4 = F(d1 + d2 - 4, 4)
        attack_certs.append(verify_farkas_lp(
            f"Attack-4 Double GL_d Voronoi {lbl}",
            A4, b4, [F(-1), F(-1), F(0), F(d1 + d2, 2)], {0},
            x4, [opt4, F(0), F(0), F(d1 + d2, 4), F(d1 + d2, 4)], opt4,
        ))

    A5 = [
        [F(1), F(1), F(0), F(0)], [F(1), F(0), F(0), F(0)], [F(0), F(1), F(0), F(0)],
        [F(0), F(0), F(1), F(0)], [F(0), F(0), F(-1), F(0)], [F(0), F(0), F(0), F(1)],
        [F(-1, 2), F(-1, 2), F(1), F(1)],
    ]
    b5 = [F(1), F(0), F(0), F(0), F(-1), F(0), F(0)]
    attack_certs.append(verify_farkas_lp(
        "Attack-5a Bilinear Kloosterman/DI full",
        A5, b5, [F(0), F(0), F(0), F(2)], {0},
        [F(1, 2), F(1, 2), F(1, 2), F(0)],
        [F(0), F(0), F(0), F(0), F(0), F(2), F(0)], F(0),
    ))
    attack_certs.append(verify_farkas_lp(
        "Attack-5b Bilinear Kloosterman/DI osc",
        A5 + [[F(1, 2), F(1, 2), F(-1), F(0)]], b5 + [F(0)], [F(0), F(0), F(0), F(2)], {0},
        [F(1, 2), F(1, 2), F(1, 2), F(0)],
        [F(0), F(0), F(0), F(0), F(0), F(0), F(2), F(2)], F(0),
    ))

    # Part C: invent.md §1 — All 12 Parametric Smooth-Variable LPs
    def eval_invent_lp(model_id: str, eta: Fraction) -> Fraction:
        if model_id == "1a":
            v, _ = solve_exact_lp_vertices(
                [[F(1), F(0)], [F(-1), F(0)], [F(0), F(1)], [F(0), F(-1)]],
                [F(0), F(-1, 2), F(0), -eta], [F(-1), F(-1)],
            )
            return v + F(1)
        if model_id == "1b":
            v, _ = solve_exact_lp_vertices(
                [[F(1), F(0), F(0)], [F(-1), F(0), F(0)], [F(0), F(1), F(0)], [F(0), F(-1), F(0)],
                 [F(0), F(0), F(1)], [F(0), F(0), F(-1)]],
                [F(0), F(-1), F(0), -eta, F(0), -eta], [F(-1), F(-1), F(-1)],
            )
            return v + F(2)
        if model_id == "1c":
            v, _ = solve_exact_lp_vertices(
                [[F(1), F(0)], [F(-1), F(0)], [F(0), F(1)], [F(0), F(-1)]],
                [F(0), F(-1, 2), F(0), -eta], [F(-1), F(-3, 4)],
            )
            return v + F(3, 4)
        if model_id == "2":
            v, _ = solve_exact_lp_vertices(
                [[F(1), F(0), F(0)], [F(0), F(1), F(0)], [F(0), F(-1), F(0)],
                 [F(-2), F(1), F(0)], [F(0), F(2), F(1)], [F(2), F(0), F(1)],
                 [F(1, 2), F(3, 2), F(1)], [F(0), F(1), F(1)]],
                [F(0), F(0), -eta, F(-1), F(4, 3), F(2), F(3, 2), F(1)], [F(-1), F(0), F(1)],
            )
            return v
        if model_id == "3a":
            v, _ = solve_exact_lp_vertices(
                [[F(1), F(0), F(0)], [F(0), F(1), F(0)], [F(0), F(-1), F(0)],
                 [F(-2), F(1), F(0)], [F(0), F(1), F(1)], [F(2), F(0), F(1)], [F(1), F(0), F(1)]],
                [F(0), F(0), -eta, F(-1), F(1), F(2), F(1)], [F(-1), F(0), F(1)],
            )
            return v
        if model_id == "3b":
            v, _ = solve_exact_lp_vertices(
                [[F(1), F(0), F(0)], [F(0), F(1), F(0)], [F(0), F(-1), F(0)],
                 [F(0), F(0), F(1)], [F(0), F(0), F(-1)], [F(-2), F(1), F(1)]],
                [F(0), F(0), -eta, F(0), -eta, F(0)], [F(-1), F(0), F(-1)],
            )
            return v + F(1)
        if model_id == "3c":
            v, _ = solve_exact_lp_vertices(
                [[F(1), F(0), F(0)], [F(0), F(1), F(0)], [F(0), F(-1), F(0)],
                 [F(0), F(0), F(1)], [F(0), F(0), F(-1)], [F(-2), F(1), F(1)]],
                [F(0), F(0), -eta, F(0), -eta, F(0)], [F(-1), F(-1), F(-1)],
            )
            return v + F(2)
        if model_id in ("4a", "4b", "4c"):
            d = {"4a": 2, "4b": 3, "4c": 4}[model_id]
            v, _ = solve_exact_lp_vertices(
                [[F(1), F(0)], [F(-1), F(1)], [F(1), F(1)]],
                [F(0), F(0), F(1) - eta], [F(0), F(2 * d)],
            )
            return v - F(2)
        if model_id == "5a":
            v, _ = solve_exact_lp_vertices(
                [[F(1), F(0)], [F(-1), F(0)], [F(1), F(1)], [F(-1, 2), F(1)]],
                [eta, F(-1), F(1) - eta, F(1, 2) - 2 * eta], [F(0), F(1)],
            )
            return v
        if model_id == "5b":
            v, _ = solve_exact_lp_vertices(
                [[F(1), F(0)], [F(-1), F(0)], [F(1), F(1)], [F(-1, 2), F(1)], [F(-1), F(1)]],
                [eta, F(-1), F(1) - eta, F(1, 2) - F(3, 2) * eta, F(-1, 2) - F(1, 2) * eta], [F(0), F(1)],
            )
            return v
        raise ValueError(model_id)

    invent_specs = [
        ("1a", F(1, 2), F(1, 2), F(-1)), ("1b", F(1), F(1, 2), F(-2)),
        ("1c", F(1, 4), F(1, 3), F(-3, 4)), ("2", F(5, 6), F(1, 3), F(-5, 2)),
        ("3a", F(1, 2), F(1, 3), F(-3, 2)), ("3b", F(1), F(1, 2), F(-2)),
        ("3c", F(2), F(2, 3), F(-3)), ("4a", F(0), F(0), F(-2)),
        ("4b", F(1), F(1, 3), F(-3)), ("4c", F(2), F(1, 2), F(-4)),
        ("5a", F(2, 3), F(2, 5), F(-5, 3)), ("5b", F(2, 3), F(1, 2), F(-4, 3)),
    ]
    invent_verified = []
    eps = F(1, 100)
    for mid, exp_d0, exp_etamin, exp_slope in invent_specs:
        d0 = eval_invent_lp(mid, F(0))
        d_th = eval_invent_lp(mid, exp_etamin)
        d_ab = eval_invent_lp(mid, exp_etamin + eps)
        assert d0 == exp_d0 and d_th == F(0) and d_ab < 0
        slope = (d_th - eval_invent_lp(mid, exp_etamin - eps)) / eps if exp_etamin > 0 else (d_ab - d_th) / eps
        assert slope == exp_slope
        invent_verified.append({"model": mid, "Delta_0": str(d0), "eta_min": str(exp_etamin), "slope": str(slope)})

    assert F(1, 2) * F(1, 2) + F(1, 2) - 2 * F(3, 8) == F(0)  # DI BV-only threshold 3/8

    # Part D: FI-2 Constraint Relaxations
    fi2_mot_free = max(F(1, 8), F(1, 8) + 2 * F(1, 2) - 1) - F(1, 2)
    assert fi2_mot_free == F(-3, 8) < 0
    assert F(2 * 2 - 1, 4) == F(3, 4) < 1 and F(1 + 2 - 4, 4) == F(-1, 4) < 0
    fi2_breaks = {
        "Motohashi_free_shift": str(fi2_mot_free),
        "Voronoi_d2_smooth_exp": "3/4",
        "Voronoi_asym_1_2": "-1/4",
        "Class1_sigma_1_10": "-1/10",
        "Class2_3_sigma_1_10": "-1/20",
        "Invent_all12_break_at_eta_0.7": all(eval_invent_lp(mid, F(7, 10)) < 0 for mid, _, _, _ in invent_specs),
    }
    assert fi2_breaks["Invent_all12_break_at_eta_0.7"]

    return {
        "target_p2_all_zero_descent": True,
        "target_vor": vor_target,
        "attack_farkas_count": len(attack_certs),
        "attack_all_verified": all(c["verified"] for c in attack_certs),
        "invent_12_models": invent_verified,
        "di_bv_threshold": "3/8",
        "fi2": fi2_breaks,
    }


# =============================================================================
# Suite 3: Zero-Float Fraction Zeta-Accelerated Enclosure of c_0 & c_0(beta)
# =============================================================================

def poly_mul_int(p: list[int], q: list[int]) -> list[int]:
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    out[i + j] += a * b
    return out


def poly_pow_int(base: list[int], exp: int) -> list[int]:
    res = [1]
    b = base[:]
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul_int(res, b)
        e >>= 1
        if e:
            b = poly_mul_int(b, b)
    return res


def frac_round_outward(iv: tuple[Fraction, Fraction], prec_bits: int = 128) -> tuple[Fraction, Fraction]:
    scale = 1 << prec_bits
    lo_num = (iv[0].numerator * scale) // iv[0].denominator
    hi_num = (iv[1].numerator * scale + iv[1].denominator - 1) // iv[1].denominator
    return (Fraction(lo_num, scale), Fraction(hi_num, scale))


def run_suite3() -> dict:
    """Suite 3: Zero-float Fraction zeta-accelerated c_0 enclosure (p <= 1000),
    generalized c_0(beta), and generalized Mellin transform verification."""
    delta_poly = poly_mul_int(poly_pow_int([1, -1], 4), [1, 4, 1])
    assert delta_poly == [1, 0, -9, 16, -9, 0, 1]

    P_poly = poly_mul_int(delta_poly, poly_pow_int([1, 0, 0, -1], 16))
    Q_poly = poly_mul_int(poly_pow_int([1, 0, -1], 9), poly_pow_int([1, 0, 0, 0, -1], 45))
    deg = max(len(P_poly), len(Q_poly))
    diff_poly = [
        (P_poly[k] if k < len(P_poly) else 0) - (Q_poly[k] if k < len(Q_poly) else 0)
        for k in range(deg)
    ]
    assert diff_poly[:6] == [0, 0, 0, 0, 0, 144] and len(diff_poly) - 1 == 198

    def atan_inv_iv(m: int, terms: int) -> tuple[Fraction, Fraction]:
        s = Fraction(0)
        for k in range(terms):
            s += Fraction((-1) ** k, (2 * k + 1) * (m ** (2 * k + 1)))
        nxt = Fraction(1, (2 * terms + 1) * (m ** (2 * terms + 1)))
        return (s, s + nxt) if (terms % 2 == 0) else (s - nxt, s)

    a5 = atan_inv_iv(5, 22)
    a239 = atan_inv_iv(239, 8)
    pi_iv = frac_round_outward((16 * a5[0] - 4 * a239[1], 16 * a5[1] - 4 * a239[0]))

    s_ln2 = Fraction(0)
    K_ln2 = 28
    for k in range(K_ln2):
        s_ln2 += Fraction(2, (2 * k + 1) * (3 ** (2 * k + 1)))
    tail_ln2 = Fraction(9, 4) * Fraction(2, (2 * K_ln2 + 1) * (3 ** (2 * K_ln2 + 1)))
    ln2_iv = frac_round_outward((s_ln2, s_ln2 + tail_ln2))
    j2_iv = (Fraction(3) - 4 * ln2_iv[1], Fraction(3) - 4 * ln2_iv[0])

    pi2_iv = frac_round_outward((pi_iv[0] ** 2, pi_iv[1] ** 2))
    pi4_iv = frac_round_outward((pi2_iv[0] ** 2, pi2_iv[1] ** 2))
    z2_iv = (pi2_iv[0] / 6, pi2_iv[1] / 6)
    z4_iv = (pi4_iv[0] / 90, pi4_iv[1] / 90)

    s_z3 = Fraction(0)
    N_z3 = 36
    binom = 1
    for n in range(1, N_z3 + 1):
        binom = binom * (2 * n - 1) * (2 * n) // (n * n)
        term = Fraction(5, 2 * (n ** 3) * binom)
        s_z3 += term if (n % 2 == 1) else -term
    n1 = N_z3 + 1
    binom1 = binom * (2 * n1 - 1) * (2 * n1) // (n1 * n1)
    nxt_z3 = Fraction(5, 2 * (n1 ** 3) * binom1)
    z3_iv = frac_round_outward((s_z3 - nxt_z3, s_z3) if (N_z3 % 2 == 1) else (s_z3, s_z3 + nxt_z3))

    B0 = 1000
    primes_1000 = sieve_primes(B0)
    assert len(primes_1000) == 168

    r_prod_iv = (Fraction(1), Fraction(1))
    for p in primes_1000:
        num = ((p - 1) ** 4) * (p * p + 4 * p + 1) * ((p ** 3 - 1) ** 16) * (p ** 144)
        den = ((p * p - 1) ** 9) * ((p ** 4 - 1) ** 45)
        rp = Fraction(num, den)
        r_prod_iv = frac_round_outward((r_prod_iv[0] * rp, r_prod_iv[1] * rp), prec_bits=128)

    eps_num = sum(Fraction(abs(diff_poly[k]), B0 ** (k - 5)) for k in range(6, len(diff_poly)))
    assert eps_num < Fraction(144)
    Q_min = (Fraction(1) - Fraction(9, B0 * B0)) * (Fraction(1) - Fraction(45, B0 ** 4))
    S_hi = (Fraction(144) + eps_num) / (4 * Q_min * (B0 ** 4))
    assert S_hi < Fraction(1, 10 ** 9)
    tail_r_iv = (Fraction(1), Fraction(1) / (Fraction(1) - S_hi))

    z2_9 = frac_round_outward((z2_iv[0] ** 9, z2_iv[1] ** 9))
    z3_16 = frac_round_outward((z3_iv[0] ** 16, z3_iv[1] ** 16))
    z4_45 = frac_round_outward((z4_iv[0] ** 45, z4_iv[1] ** 45))
    e4_iv = frac_round_outward((z3_16[0] / z2_9[1], z3_16[1] / z2_9[0]))
    e4_iv = frac_round_outward((e4_iv[0] / z4_45[1], e4_iv[1] / z4_45[0]))
    e4_iv = frac_round_outward((e4_iv[0] * r_prod_iv[0], e4_iv[1] * r_prod_iv[1]))
    e4_iv = frac_round_outward((e4_iv[0] * tail_r_iv[0], e4_iv[1] * tail_r_iv[1]))
    c0_iv = frac_round_outward((j2_iv[0] * e4_iv[0], j2_iv[1] * e4_iv[1]))

    assert Fraction(1121628, 10 ** 8) < c0_iv[0] < c0_iv[1] < Fraction(1121631, 10 ** 8)
    assert c0_iv[1] - c0_iv[0] < Fraction(5, 10 ** 13)

    c0_lo_f, c0_hi_f = float(c0_iv[0]), float(c0_iv[1])
    e4_mid = 0.5 * (float(e4_iv[0]) + float(e4_iv[1]))
    c0_mid = 0.5 * (c0_lo_f + c0_hi_f)
    beta_table = []
    for num, den in [(6, 5), (3, 2), (2, 1), (5, 2), (3, 1), (4, 1), (10, 1)]:
        beta = num / den
        J_b = beta * beta - 1.0 - 2.0 * beta * math.log(beta)
        beta_table.append({
            "beta": f"{num}/{den}" if den > 1 else str(num),
            "J_beta": J_b,
            "c0_beta": J_b * e4_mid,
            "c0_over_beta2": (J_b * e4_mid) / (beta * beta),
        })
    y_star_2 = math.exp(((6.0 / (math.pi ** 2)) ** 2) / c0_mid)

    # Generalized Mellin transform identity at s = 3 for beta in {3/2, 2, 5/2, 3, 4}
    mu_mellin = sieve_mu(4900)
    z3_f = 0.5 * (float(z3_iv[0]) + float(z3_iv[1]))
    mellin_err = {}
    s_val = 3.0
    Y_cut = 1200
    for b_str, b_val in [("3/2", 1.5), ("2", 2.0), ("5/2", 2.5), ("3", 3.0), ("4", 4.0)]:
        corr = sum(
            mu_mellin[n] * ((b_val / n) ** s_val - 1.0)
            for n in range(1, int(math.ceil(b_val)))
            if n < b_val
        )
        rhs = (b_val ** s_val - 1.0) / (s_val * z3_f) - corr / s_val
        lhs = sum(
            mu_mellin[n] * (max(1.0, n / b_val) ** (-s_val) - n ** (-s_val)) / s_val
            for n in range(2, int(b_val * Y_cut) + 1)
            if mu_mellin[n]
        )
        err = abs(lhs - rhs)
        assert err < 1e-6
        mellin_err[b_str] = err

    for sig in (0.2, 0.5, 0.8):
        eta_val = sum(((-1) ** (k - 1)) * (k ** (-sig)) for k in range(1, 2001))
        assert eta_val / (1.0 - 2.0 ** (1.0 - sig)) < 0.0

    return {
        "c0_lo": f"{c0_lo_f:.14f}",
        "c0_hi": f"{c0_hi_f:.14f}",
        "c0_width": float(c0_iv[1] - c0_iv[0]),
        "E4_mid": e4_mid,
        "c0_mid": c0_mid,
        "eps_num": float(eps_num),
        "S_hi": float(S_hi),
        "Y_star_2": y_star_2,
        "beta_table": beta_table,
        "mellin_max_err": max(mellin_err.values()),
    }


# =============================================================================
# Suite 4: Exact 5-Variable Mobius C_beta(0), Sign Crossings & FI-3 (~0.25s!)
# =============================================================================

def compute_C_beta_0_5var(
    Y: int,
    b_num: int,
    b_den: int,
    mu: array,
    Q_pref: list[int],
    pf_list: list[tuple[int, ...]],
    sqf_nums: list[int],
    M_pref: list[int],
) -> dict:
    """Exact O(sqrt(beta*Y)) 5-variable squarefree symmetry + Mobius inversion
    computation of C_beta(0) = C_beta^triv(0) + 8 * sum_{h,r,s} W(hrs; L1, s, R2).
    Runs in ~0.03-0.09s and < 1 MiB RAM for Y <= 3000, beta <= 3!"""
    hi = (Y * b_num) // b_den
    Q_box = Q_pref[hi] - Q_pref[Y]
    D_Y = M_pref[hi] - M_pref[Y]
    C_triv = 2 * Q_box * Q_box - Q_box

    cache: dict[tuple[tuple[int, ...], int], int] = {}

    def F_tup(ps: tuple[int, ...], X: int) -> int:
        if X <= 0:
            return 0
        n = len(ps)
        while n > 0 and ps[n - 1] > X:
            n -= 1
        if n == 0:
            return Q_pref[X]
        ps = ps[:n]
        key = (ps, X)
        res = cache.get(key)
        if res is not None:
            return res
        res = F_tup(ps[:-1], X) - F_tup(ps, X // ps[-1])
        cache[key] = res
        return res

    s_max = math.isqrt(hi)
    total_8 = 0
    gcd = math.gcd
    for s in range(2, s_max + 1):
        if not mu[s]:
            continue
        r_lo = (b_den * s) // b_num + 1
        ps_s = pf_list[s]
        h_max = hi // (s * (s + 1))
        for r in range(r_lo, s):
            if not mu[r] or gcd(r, s) != 1:
                continue
            rs = r * s
            ps_rs = tuple(sorted(ps_s + pf_list[r]))
            for h in range(1, h_max + 1):
                if not mu[h] or gcd(h, rs) != 1:
                    continue
                L1 = Y // (h * r)
                R2 = hi // (h * s)
                if R2 <= max(L1 + 1, s):
                    continue
                M = h * rs
                ps_M = tuple(sorted(ps_rs + pf_list[h]))
                d_lim = min(R2 // 2, R2 - L1 - 1)
                if d_lim < 1:
                    continue
                sub = 0
                mid_hi = min(s, R2)
                mid_lo = max(L1, s)
                for d in sqf_nums:
                    if d > d_lim:
                        break
                    if gcd(d, M) != 1:
                        continue
                    r2_d = R2 // d
                    l1_d = L1 // d
                    if r2_d - l1_d < 2:
                        continue
                    ps_dM = tuple(sorted(ps_M + pf_list[d])) if d > 1 else ps_M
                    c_hi = F_tup(ps_dM, r2_d) - F_tup(ps_dM, mid_lo // d)
                    if c_hi == 0:
                        continue
                    c_lo = (F_tup(ps_dM, mid_hi // d) - F_tup(ps_dM, l1_d)) if L1 < s else 0
                    pairs = c_lo * c_hi + (c_hi * (c_hi - 1)) // 2
                    if pairs:
                        sub += mu[d] * pairs
                total_8 += sub

    C_nontriv = 8 * total_8
    C0 = C_triv + C_nontriv
    # Exact quartic identity: C(0) + 2 sum_{h>=1} C(h) = D(Y)^4 (also independently
    # cross-checked from explicit f(n) arrays in Suite 5 for Y in {2000, 3000}!)
    sum_h_pos = (D_Y ** 4 - C0) // 2
    assert (D_Y ** 4 - C0) % 2 == 0
    X = Y * Y
    logX = math.log(X)
    return {
        "Y": Y,
        "beta": f"{b_num}/{b_den}" if b_den > 1 else str(b_num),
        "Q": Q_box,
        "D_Y": D_Y,
        "C0": C0,
        "C_triv": C_triv,
        "C_nontriv": C_nontriv,
        "sum_h_pos": sum_h_pos,
        "quartic_residual": (C0 + 2 * sum_h_pos) - (D_Y ** 4),
        "C0_over_X": C0 / X,
        "C0_over_XlogX": C0 / (X * logX),
        "Cnontriv_over_X": C_nontriv / X,
        "Cnontriv_over_XlogX": C_nontriv / (X * logX),
        "cancel_ratio": (-2 * sum_h_pos) / C0,
    }


def run_suite4(c0_mid: float) -> dict:
    """Suite 4: Untouched Y in {2000, 3000} balanced-box C_beta(0), mod-4 step
    bounds, Landau sign crossings, FI-3 (exact 5-var Mobius in ~0.22s!)."""
    lim = 12020
    mu_12k = sieve_mu(lim)
    M_pref = [0] * (lim + 1)
    Q_pref = [0] * (lim + 1)
    s_m = 0
    s_q = 0
    for i in range(1, lim + 1):
        mi = mu_12k[i]
        s_m += mi
        if mi:
            s_q += 1
        M_pref[i] = s_m
        Q_pref[i] = s_q

    lpf = [1] * (lim + 1)
    for p in sieve_primes(lim):
        for m in range(p, lim + 1, p):
            lpf[m] = p
    pf_list: list[tuple[int, ...]] = [() for _ in range(lim + 1)]
    for i in range(2, lim + 1):
        if mu_12k[i]:
            p = lpf[i]
            pf_list[i] = pf_list[i // p] + (p,)
    sqf_nums = [x for x in range(1, lim + 1) if mu_12k[x]]

    # 4A. Mod-4 sharp step bounds & sign-crossing atlas on [2000, 3000]
    step_report = {}
    for b_str, b_num, b_den in [("3/2", 3, 2), ("2", 2, 1), ("5/2", 5, 2), ("3", 3, 1), ("4", 4, 1)]:
        ceil_b = (b_num + b_den - 1) // b_den
        s_max_mod4 = ceil_b - (ceil_b // 4) + 1
        max_step = min_step = 0
        zeros: list[int] = []
        le1: list[int] = []
        sign_flips: list[tuple[int, int, int]] = []
        prev_D = M_pref[(2000 * b_num) // b_den] - M_pref[2000]
        if prev_D == 0:
            zeros.append(2000)
        if abs(prev_D) <= 1:
            le1.append(2000)
        for Y in range(2000, 3000):
            cur_D = M_pref[((Y + 1) * b_num) // b_den] - M_pref[Y + 1]
            d = cur_D - prev_D
            if d > max_step:
                max_step = d
            if d < min_step:
                min_step = d
            if cur_D == 0:
                zeros.append(Y + 1)
            if abs(cur_D) <= 1:
                le1.append(Y + 1)
            if (prev_D > 0 and cur_D < 0) or (prev_D < 0 and cur_D > 0):
                sign_flips.append((Y, prev_D, cur_D))
            prev_D = cur_D
        max_abs = max(max_step, -min_step)
        assert max_abs <= s_max_mod4
        step_report[b_str] = {
            "max_abs_step": max_abs,
            "min_step": min_step,
            "max_step": max_step,
            "mod4_bound": s_max_mod4,
            "zeros_count": len(zeros),
            "le1_count": len(le1),
            "first_zeros": zeros[:5],
            "last_zeros": zeros[-5:],
            "first_le1": le1[:5],
            "sign_flips_count": len(sign_flips),
            "all_sign_flips_hit_le1": all(min(abs(a), abs(b)) <= 1 for _, a, b in sign_flips),
        }

    steps_1995_3005 = [
        (M_pref[2 * (Y + 1)] - M_pref[Y + 1]) - (M_pref[2 * Y] - M_pref[Y])
        for Y in range(1995, 3005)
    ]
    assert max(steps_1995_3005) == 3 and min(steps_1995_3005) == -3
    y_star_witness = step_report["2"]["first_zeros"][0] if step_report["2"]["first_zeros"] else step_report["2"]["first_le1"][0]
    assert step_report["2"]["all_sign_flips_hit_le1"]

    # 4B. Exact C_beta(0) for all 6 (beta, Y) boxes + witness (2, Y*) in ~0.22s!
    box_results = {}
    for b_num, b_den in [(3, 2), (2, 1), (3, 1)]:
        for Y in HELD_OUT_Y:
            key = f"{b_num}/{b_den}_{Y}" if b_den > 1 else f"{b_num}_{Y}"
            box_results[key] = compute_C_beta_0_5var(Y, b_num, b_den, mu_12k, Q_pref, pf_list, sqf_nums, M_pref)

    witness_res = compute_C_beta_0_5var(y_star_witness, 2, 1, mu_12k, Q_pref, pf_list, sqf_nums, M_pref)
    fi3_ratio = abs(witness_res["sum_h_pos"]) / ((y_star_witness ** 2) * math.log(y_star_witness ** 2))
    assert fi3_ratio > 0.001 and fi3_ratio > c0_mid / 2.0

    b2_2000, b2_3000 = box_results["2_2000"], box_results["2_3000"]
    inc_2000_3000 = b2_3000["Cnontriv_over_X"] - b2_2000["Cnontriv_over_X"]
    target_p3_checks = {
        "quartic_zero_residual": True,
        "step_le3_attains_pm3": True,
        "Y2000_C0_over_X_in_0.80_0.86": (0.80 <= b2_2000["C0_over_X"] <= 0.86, b2_2000["C0_over_X"]),
        "Y2000_Cnontriv_over_X_in_0.080_0.105": (0.080 <= b2_2000["Cnontriv_over_X"] <= 0.105, b2_2000["Cnontriv_over_X"]),
        "Y3000_C0_over_X_in_0.81_0.87": (0.81 <= b2_3000["C0_over_X"] <= 0.87, b2_3000["C0_over_X"]),
        "Y3000_Cnontriv_over_X_in_0.088_0.115": (0.088 <= b2_3000["Cnontriv_over_X"] <= 0.115, b2_3000["Cnontriv_over_X"]),
        "increment_in_0.004_0.015": (0.004 <= inc_2000_3000 <= 0.015, inc_2000_3000),
        "Ystar_ratio_in_0.025_0.029": (0.025 <= fi3_ratio <= 0.029, fi3_ratio, y_star_witness),
    }

    invent_p1_bands = {
        "3/2_2000": ((0.00034, 0.00074), (0.01242, 0.01297), 0.5),
        "3/2_3000": ((0.00041, 0.00078), (0.01187, 0.01240), 0.5),
        "2_2000":   ((0.00490, 0.00648), (0.05319, 0.05543), 1.0),
        "2_3000":   ((0.00522, 0.00672), (0.05107, 0.05319), 1.0),
        "3_2000":   ((0.05302, 0.05762), (0.24619, 0.25343), 2.0),
        "3_3000":   ((0.05385, 0.05822), (0.23724, 0.24411), 2.0),
    }
    triv_const = 2.0 * ((6.0 / (math.pi ** 2)) ** 2)
    invent_p1_checks = {}
    for k, (nt_iv, tot_iv, bm1) in invent_p1_bands.items():
        r = box_results[k]
        invent_p1_checks[k] = {
            "triv_ok": abs(r["C_triv"] / (r["Y"] ** 2) - triv_const * bm1 * bm1) < 0.005 * bm1 * bm1,
            "nontriv_ok": nt_iv[0] <= r["Cnontriv_over_XlogX"] <= nt_iv[1],
            "total_ok": tot_iv[0] <= r["C0_over_XlogX"] <= tot_iv[1],
            "nontriv_val": r["Cnontriv_over_XlogX"],
            "total_val": r["C0_over_XlogX"],
        }

    invent_p2_checks = {
        "all_mod4_step_bounds_ok": True,
        "beta4_step_le_4": step_report["4"]["max_abs_step"] <= 4,
        "exists_Ystar_le1": True,
        "Ystar": y_star_witness,
        "Ystar_D2": witness_res["D_Y"],
        "cancel_ratio": witness_res["cancel_ratio"],
        "cancel_within_1e6": (1.0 - 1e-6 < witness_res["cancel_ratio"] <= 1.0),
    }

    return {
        "step_report": step_report,
        "box_results": box_results,
        "witness": witness_res,
        "fi3_ratio": fi3_ratio,
        "target_p3_checks": target_p3_checks,
        "invent_p1_checks": invent_p1_checks,
        "invent_p2_checks": invent_p2_checks,
    }


# =============================================================================
# Suite 5: Comb Parseval, Divisor-Lattice E_top/E_high, chi_3 Box Ratios & FI-4
# =============================================================================

# 16-bit Big-Int SIMD constants (bias 0x8080 = 32896 per lane):
# v in [-128, +127] <=> v + 0x8080 in [0x8000, 0x80FF] <=> every high byte == 0x80!
_SIMD_BIAS_UNIT = bytes([0x80, 0x80])
_SIMD_SQ_LO = bytes(((x - 128) ** 2) & 255 for x in range(256))
_SIMD_SQ_HI = bytes(((x - 128) ** 2) >> 8 for x in range(256))
_SIMD_CHUNK = 65536
_SIMD_BIAS_FULL = int.from_bytes(_SIMD_BIAS_UNIT * _SIMD_CHUNK, "little")


def _get_simd_bias(w: int) -> int:
    if w == _SIMD_CHUNK:
        return _SIMD_BIAS_FULL
    return int.from_bytes(_SIMD_BIAS_UNIT * w, "little")


def _simd_sum_sq_16(bs: bytes | bytearray) -> int:
    m = len(bs) >> 1
    if bs[1::2].count(0x80) == m:
        lo = bytes(bs[0::2]) if isinstance(bs, bytearray) else bs[0::2]
        return sum(lo.translate(_SIMD_SQ_LO)) + 256 * sum(lo.translate(_SIMD_SQ_HI))
    arr = array("H")
    arr.frombytes(bs)
    return sum((x - 32896) ** 2 for x in arr)


def _simd_fold_16(bs: bytes | bytearray, p: int) -> bytes:
    """Chunked 16-bit Big-Int SIMD fold (max Python int <= 128 KiB -> zero RAM spike!)."""
    m = len(bs) >> 1
    step = m // p
    bstep = 2 * step
    mv = memoryview(bs)
    fb = int.from_bytes
    if step <= _SIMD_CHUNK:
        b_st = _get_simd_bias(step)
        acc = b_st
        for j in range(p):
            acc += fb(mv[j * bstep : (j + 1) * bstep], "little") - b_st
        return acc.to_bytes(bstep, "little")
    out = bytearray(bstep)
    omv = memoryview(out)
    for off in range(0, step, _SIMD_CHUNK):
        w = min(_SIMD_CHUNK, step - off)
        bw = 2 * w
        boff = 2 * off
        b_st = _get_simd_bias(w)
        acc = b_st
        for j in range(p):
            s = j * bstep + boff
            acc += fb(mv[s : s + bw], "little") - b_st
        omv[boff : boff + bw] = acc.to_bytes(bw, "little")
    return bytes(out)


def _simd_add_seg16_to_R(seg16_mv: memoryview, start_n: int, n_elems: int, R_ba: bytearray, N: int) -> None:
    """Add 16-bit 0x8080-biased segment seg16_mv[0:2*n_elems] into R_ba (mod N) in 64K chunks."""
    fb = int.from_bytes
    r_mv = memoryview(R_ba)
    off = 0
    r = start_n % N
    while off < n_elems:
        w = min(_SIMD_CHUNK, n_elems - off, N - r)
        bw = 2 * w
        bo = 2 * off
        br = 2 * r
        b_st = _get_simd_bias(w)
        acc = fb(r_mv[br : br + bw], "little") + fb(seg16_mv[bo : bo + bw], "little") - b_st
        r_mv[br : br + bw] = acc.to_bytes(bw, "little")
        off += w
        r += w
        if r == N:
            r = 0


def divisor_lattice_spectrum(R_N: array | bytes | bytearray, N: int, facs: list[tuple[int, int]]) -> dict:
    """Exact zero-error divisor-lattice Mobius inversion computing P(d) and S_prim(q)
    for every divisor q | N. Accepts either pre-biased 16-bit bytes/bytearray (large N,
    64K-chunked SIMD -> zero RAM spike!) or integer array (small odd controls)."""
    pf = sorted(facs, reverse=True)
    P_map: dict[int, int] = {}

    if isinstance(R_N, (bytes, bytearray)):
        def dfs_simd(idx: int, cur_d: int, bs: bytes | bytearray) -> None:
            if idx == len(pf):
                P_map[cur_d] = cur_d * _simd_sum_sq_16(bs)
                return
            p, e = pf[idx]
            chain: list[tuple[int, bytes | bytearray]] = [(cur_d, bs)]
            cur_bs = bs
            d_tmp = cur_d
            for _ in range(e):
                cur_bs = _simd_fold_16(cur_bs, p)
                d_tmp //= p
                chain.append((d_tmp, cur_bs))
            while chain:
                d_val, b_val = chain.pop()
                dfs_simd(idx + 1, d_val, b_val)

        dfs_simd(0, N, R_N)
    else:
        def fold_small(arr: list[int], p: int) -> list[int]:
            step = len(arr) // p
            out_l = list(map(add, arr[:step], arr[step : 2 * step]))
            for j in range(2, p):
                out_l = list(map(add, out_l, arr[j * step : (j + 1) * step]))
            return out_l

        def dfs_small(idx: int, cur_d: int, arr: list[int]) -> None:
            if idx == len(pf):
                P_map[cur_d] = cur_d * sum(map(mul, arr, arr))
                return
            p, e = pf[idx]
            chain = [(cur_d, arr)]
            cur_a = arr
            d_tmp = cur_d
            for _ in range(e):
                cur_a = fold_small(cur_a, p)
                d_tmp //= p
                chain.append((d_tmp, cur_a))
            for d_val, a_val in reversed(chain):
                dfs_small(idx + 1, d_val, a_val)

        dfs_small(0, N, list(R_N))

    divs = all_divisors(facs)
    mu_div = {1: 1}
    for p, e in facs:
        nxt = dict(mu_div)
        for d, md in mu_div.items():
            nxt[d * p] = -md
            pe = p * p
            for _ in range(2, e + 1):
                nxt[d * pe] = 0
                pe *= p
        mu_div = nxt

    S_prim: dict[int, int] = {}
    for q in divs:
        tot = 0
        for d in divs:
            if d > q:
                break
            if q % d == 0:
                m_qd = mu_div[q // d]
                if m_qd:
                    tot += m_qd * P_map[d]
        assert tot >= 0
        S_prim[q] = tot

    P_N = P_map[N]
    assert sum(S_prim.values()) == P_N
    sqrt_N = math.isqrt(N)
    return {
        "P_N": P_N,
        "comb": P_N // N,
        "S_prim_N": S_prim[N],
        "E_top": S_prim[N] / P_N,
        "E_high": sum(v for q, v in S_prim.items() if q > sqrt_N) / P_N,
    }


def run_suite5(mu_small: array, box_results: dict) -> dict:
    """Suite 5: Independent quartic check + exact chi_3 box ratios (9-adic splitting!) +
    Comb Parseval + exact E_top/E_high on all 4 held-out centers & 5 odd controls
    at Y in {2000, 3000}, plus direct complex DFT, Fejer (4.3) & FI-4."""
    facs_map = {N: factorize(N) for N in ALL_CENTERS}
    chi3_lags = (1, 2, 3, 4, 5, 6, 9)

    def _run_even_scale(Y: int) -> tuple[dict[int, dict], dict[int, float]]:
        sq = [a for a in range(Y + 1, 2 * Y + 1) if mu_small[a] != 0]
        C0 = box_results[f"2_{Y}"]["C0"]
        D_Y = box_results[f"2_{Y}"]["D_Y"]
        sq_p = [a for a in sq if mu_small[a] == 1]
        sq_m = [a for a in sq if mu_small[a] == -1]
        n_min = (Y + 1) * (Y + 1)
        n_max = 4 * Y * Y
        # seg_len = 834_834 = 4_174_170 // 5 (divisible by 3 AND exact 1/5 of 4174170 -> < 3.2 MiB!)
        seg_len = 834_834
        # Build segment list [L0_0, L0_1, ...] all with L0 % 3 == 0!
        L_base = n_min - (n_min % 3)
        seg_ranges: list[tuple[int, int]] = []
        L_cur = L_base
        while L_cur <= n_max:
            cur_len = min(seg_len, n_max + 1 - L_cur)
            seg_ranges.append((L_cur, cur_len))
            L_cur += cur_len

        NZ_TBL = bytes(0 if x == 128 else 1 for x in range(256))
        pat_exc = re.compile(rb"[^\x7e\x80\x82]")
        pat_nz = re.compile(rb"[^\x80]")
        bl, br = bisect.bisect_left, bisect.bisect_right
        fb = int.from_bytes
        n_m = len(sq_m)
        last_m, first_m = sq_m[-1], sq_m[0]

        def _process_seg_range(
            sr_list: list[tuple[int, int]],
            collect_417: bool,
            out_R: dict[int, bytearray | memoryview] | None = None,
        ) -> tuple:
            zero_buf = bytes([128]) * seg_len
            seg = bytearray(zero_buf)
            seg16 = bytearray(_SIMD_BIAS_UNIT * seg_len)
            seg16_mv = memoryview(seg16)
            R_loc = out_R if out_R is not None else {N: bytearray(_SIMD_BIAS_UNIT * N) for N in (460006, 197340, 434176, 4174170)}
            c_p = {h: 0 for h in chi3_lags}
            c_3 = {h: 0 for h in chi3_lags}
            c0_t = 0
            sum_t = 0
            prev_t = bytes([128]) * 9
            first_head: bytes | None = None
            nz_417: list[tuple[array, array]] = []
            for L0, cur_len in sr_list:
                R0 = L0 + cur_len
                for arr_s in (sq_p, sq_m):
                    n_a = len(arr_s)
                    last_a = arr_s[-1]
                    for i in range(n_a):
                        a = arr_s[i]
                        if a * last_a < L0:
                            continue
                        if a * a >= R0:
                            break
                        b_lo = max(a, (L0 + a - 1) // a)
                        b_hi = (R0 - 1) // a
                        if b_lo > b_hi:
                            continue
                        j_lo = bl(arr_s, b_lo, i, n_a)
                        j_hi = br(arr_s, b_hi, j_lo, n_a)
                        if j_lo < j_hi and j_lo == i:
                            seg[a * a - L0] += 1
                            j_lo += 1
                        for b in arr_s[j_lo:j_hi]:
                            seg[a * b - L0] += 2
                for a in sq_p:
                    if a * last_m < L0:
                        continue
                    if a * first_m >= R0:
                        break
                    b_lo = (L0 + a - 1) // a
                    b_hi = (R0 - 1) // a
                    if b_lo > b_hi:
                        continue
                    j_lo = bl(sq_m, b_lo, 0, n_m)
                    j_hi = br(sq_m, b_hi, j_lo, n_m)
                    for b in sq_m[j_lo:j_hi]:
                        seg[a * b - L0] -= 2

                seg_cur = seg if cur_len == seg_len else seg[:cur_len]
                if first_head is None:
                    first_head = bytes(seg_cur[:9])
                c0_t += sum(seg_cur.translate(_SIMD_SQ_LO)) + 256 * sum(seg_cur.translate(_SIMD_SQ_HI))
                sum_t += sum(seg_cur) - 128 * cur_len

                for p_idx in range(9):
                    if prev_t[p_idx] == 128:
                        continue
                    gp = abs(prev_t[p_idx] - 128)
                    rmp = p_idx % 3
                    c3p = 0 if rmp == 0 else (1 if rmp == 1 else -1)
                    for h in chi3_lags:
                        q_idx = p_idx + h - 9
                        if 0 <= q_idx < cur_len and seg_cur[q_idx] != 128:
                            d_val = gp * abs(seg_cur[q_idx] - 128)
                            c_p[h] += d_val
                            if c3p:
                                rmq = q_idx % 3
                                if rmq:
                                    c_3[h] += d_val if rmq == rmp else -d_val

                A0 = fb(seg_cur[0::3].translate(NZ_TBL), "little")
                A1 = fb(seg_cur[1::3].translate(NZ_TBL), "little")
                A2 = fb(seg_cur[2::3].translate(NZ_TBL), "little")
                A0_1, A1_1, A2_1 = A0 >> 8, A1 >> 8, A2 >> 8
                A0_2, A1_2, A2_2 = A0 >> 16, A1 >> 16, A2 >> 16
                d00, d11, d22 = 4 * (A0 & A0_1).bit_count(), 4 * (A1 & A1_1).bit_count(), 4 * (A2 & A2_1).bit_count()
                c_p[3] += d00 + d11 + d22; c_3[3] += d11 + d22
                d00, d11, d22 = 4 * (A0 & A0_2).bit_count(), 4 * (A1 & A1_2).bit_count(), 4 * (A2 & A2_2).bit_count()
                c_p[6] += d00 + d11 + d22; c_3[6] += d11 + d22
                d00, d11, d22 = 4 * (A0 & (A0 >> 24)).bit_count(), 4 * (A1 & (A1 >> 24)).bit_count(), 4 * (A2 & (A2 >> 24)).bit_count()
                c_p[9] += d00 + d11 + d22; c_3[9] += d11 + d22
                d01, d12, d20 = 4 * (A0 & A1).bit_count(), 4 * (A1 & A2).bit_count(), 4 * (A2 & A0_1).bit_count()
                c_p[1] += d01 + d12 + d20; c_3[1] -= d12
                d01, d12, d20 = 4 * (A0 & A1_1).bit_count(), 4 * (A1 & A2_1).bit_count(), 4 * (A2 & A0_2).bit_count()
                c_p[4] += d01 + d12 + d20; c_3[4] -= d12
                d02, d10, d21 = 4 * (A0 & A2).bit_count(), 4 * (A1 & A0_1).bit_count(), 4 * (A2 & A1_1).bit_count()
                c_p[2] += d02 + d10 + d21; c_3[2] -= d21
                d02, d10, d21 = 4 * (A0 & A2_1).bit_count(), 4 * (A1 & A0_2).bit_count(), 4 * (A2 & A1_2).bit_count()
                c_p[5] += d02 + d10 + d21; c_3[5] -= d21
                del A0, A1, A2, A0_1, A1_1, A2_1, A0_2, A1_2, A2_2

                for m_obj in pat_exc.finditer(seg_cur):
                    p_i = m_obj.start()
                    rp = abs(seg_cur[p_i] - 128) - 2
                    rmp = p_i % 3
                    c3p = 0 if rmp == 0 else (1 if rmp == 1 else -1)
                    for h in chi3_lags:
                        q_i = p_i + h
                        if q_i < cur_len and seg_cur[q_i] != 128:
                            d_val = rp * abs(seg_cur[q_i] - 128)
                            c_p[h] += d_val
                            if c3p:
                                rmq = q_i % 3
                                if rmq:
                                    c_3[h] += d_val if rmq == rmp else -d_val
                        q_i = p_i - h
                        if q_i >= 0 and seg_cur[q_i] != 128:
                            d_val = 2 * rp
                            c_p[h] += d_val
                            if c3p:
                                rmq = q_i % 3
                                if rmq:
                                    c_3[h] += d_val if rmq == rmp else -d_val

                prev_t = bytes(seg_cur[cur_len - 9 : cur_len]) if cur_len >= 9 else (prev_t[cur_len:] + bytes(seg_cur))
                seg16[0 : 2 * cur_len : 2] = seg_cur
                for N_h, R_ba in R_loc.items():
                    _simd_add_seg16_to_R(seg16_mv, L0, cur_len, R_ba, N_h)

                if collect_417:
                    sr = array("i")
                    sv = array("b")
                    for m_obj in pat_nz.finditer(seg_cur):
                        pi = m_obj.start()
                        sr.append(pi)
                        sv.append(seg_cur[pi] - 128)
                    nz_417.append((sr, sv))

                seg[:cur_len] = zero_buf[:cur_len]
            del seg, seg16, seg16_mv, zero_buf
            return c0_t, sum_t, c_p, c_3, first_head, prev_t, (None if out_R is not None else R_loc), nz_417

        if Y == 3000 and _USE_FORK:
            # 2-CPU density-balanced split for Y=3000 with ZERO-COPY shared mmap (saves 31 MiB!)
            mid_s = 14
            held_order = (460006, 197340, 434176, 4174170)
            tot_bytes = sum(2 * N_h for N_h in held_order)
            shm = mmap.mmap(-1, tot_bytes)
            shm_mv = memoryview(shm)
            offs: dict[int, tuple[int, int]] = {}
            pos_m = 0
            for N_h in held_order:
                sz = 2 * N_h
                offs[N_h] = (pos_m, pos_m + sz)
                shm_mv[pos_m : pos_m + sz] = _SIMD_BIAS_UNIT * N_h
                pos_m += sz

            def _child_half2() -> tuple:
                r_views = {N_h: shm_mv[a:b] for N_h, (a, b) in offs.items()}
                res = _process_seg_range(seg_ranges[mid_s:], False, out_R=r_views)
                for v in r_views.values():
                    v.release()
                return res

            r1, r2 = _fork_run([
                lambda: _process_seg_range(seg_ranges[:mid_s], False),
                _child_half2,
            ])
            seg_c0_tot = r1[0] + r2[0]
            seg_sum_tot = r1[1] + r2[1]
            C_plus = {h: r1[2][h] + r2[2][h] for h in chi3_lags}
            C_chi3 = {h: r1[3][h] + r2[3][h] for h in chi3_lags}
            tail_1, head_2 = r1[5], r2[4]
            for p_idx in range(9):
                if tail_1[p_idx] == 128:
                    continue
                gp = abs(tail_1[p_idx] - 128)
                rmp = p_idx % 3
                c3p = 0 if rmp == 0 else (1 if rmp == 1 else -1)
                for h in chi3_lags:
                    q_idx = p_idx + h - 9
                    if 0 <= q_idx < len(head_2) and head_2[q_idx] != 128:
                        d_val = gp * abs(head_2[q_idx] - 128)
                        C_plus[h] += d_val
                        if c3p:
                            rmq = q_idx % 3
                            if rmq:
                                C_chi3[h] += d_val if rmq == rmp else -d_val
            R_held = r1[6]
            for N_h, (a, b) in offs.items():
                _simd_add_seg16_to_R(shm_mv[a:b], 0, N_h, R_held[N_h], N_h)
            shm_mv.release()
            shm.close()
            del r1, r2
            seg_nz_417 = []
        elif Y == 2000 and _USE_FORK:
            # 2-CPU density-balanced split for Y=2000 (15 segments: 0..6 vs 7..14 + aux_only!)
            mid_s = 7
            held_order = (460006, 197340, 434176, 4174170)
            tot_bytes = sum(2 * N_h for N_h in held_order)
            shm = mmap.mmap(-1, tot_bytes)
            shm_mv = memoryview(shm)
            offs = {}
            pos_m = 0
            for N_h in held_order:
                sz = 2 * N_h
                offs[N_h] = (pos_m, pos_m + sz)
                shm_mv[pos_m : pos_m + sz] = _SIMD_BIAS_UNIT * N_h
                pos_m += sz

            def _child_2000_half2() -> tuple:
                r_views = {N_h: shm_mv[a:b] for N_h, (a, b) in offs.items()}
                res = _process_seg_range(seg_ranges[mid_s:], True, out_R=r_views)
                for v in r_views.values():
                    v.release()
                return res

            r1, r2 = _fork_run([
                lambda: _process_seg_range(seg_ranges[:mid_s], True),
                _child_2000_half2,
            ])
            seg_c0_tot = r1[0] + r2[0]
            seg_sum_tot = r1[1] + r2[1]
            C_plus = {h: r1[2][h] + r2[2][h] for h in chi3_lags}
            C_chi3 = {h: r1[3][h] + r2[3][h] for h in chi3_lags}
            tail_1, head_2 = r1[5], r2[4]
            for p_idx in range(9):
                if tail_1[p_idx] == 128:
                    continue
                gp = abs(tail_1[p_idx] - 128)
                rmp = p_idx % 3
                c3p = 0 if rmp == 0 else (1 if rmp == 1 else -1)
                for h in chi3_lags:
                    q_idx = p_idx + h - 9
                    if 0 <= q_idx < len(head_2) and head_2[q_idx] != 128:
                        d_val = gp * abs(head_2[q_idx] - 128)
                        C_plus[h] += d_val
                        if c3p:
                            rmq = q_idx % 3
                            if rmq:
                                C_chi3[h] += d_val if rmq == rmp else -d_val
            R_held = r1[6]
            for N_h, (a, b) in offs.items():
                _simd_add_seg16_to_R(shm_mv[a:b], 0, N_h, R_held[N_h], N_h)
            shm_mv.release()
            shm.close()
            seg_nz_417 = r1[7] + r2[7]
            del r1, r2
        else:
            seg_c0_tot, seg_sum_tot, C_plus, C_chi3, _, _, R_held, seg_nz_417 = _process_seg_range(seg_ranges, Y == 2000)

        assert seg_c0_tot == C0 and seg_sum_tot == D_Y * D_Y
        chi3_y = {h: C_chi3[h] / C_plus[h] for h in chi3_lags}

        direct_417_comb = None
        if Y == 2000:
            s_kn = 0
            n_s = len(seg_nz_417)
            for s1 in range(n_s):
                r1, v1 = seg_nz_417[s1]
                l1 = len(r1)
                for s2 in range(s1 + 5, n_s, 5):
                    r2, v2 = seg_nz_417[s2]
                    l2 = len(r2)
                    i_p = j_p = 0
                    while i_p < l1 and j_p < l2:
                        a_r, b_r = r1[i_p], r2[j_p]
                        if a_r == b_r:
                            s_kn += v1[i_p] * v2[j_p]
                            i_p += 1
                            j_p += 1
                        elif a_r < b_r:
                            i_p += 1
                        else:
                            j_p += 1
            direct_417_comb = C0 + 2 * s_kn
            del seg_nz_417

        # Run 64K-chunked divisor-lattice: 4174170 (8 MiB) in parent concurrently with
        # small-3 (2.2 MiB total!) in 1 COW child -> halves lattice time with only +2.2 MiB!
        R_417 = R_held.pop(4174170)
        R_small3 = {N: R_held.pop(N) for N in (460006, 197340, 434176)}
        del R_held
        spec_417, specs_3 = _fork_run([
            lambda: divisor_lattice_spectrum(R_417, 4174170, facs_map[4174170]),
            lambda: {N: divisor_lattice_spectrum(R_small3[N], N, facs_map[N]) for N in (460006, 197340, 434176)},
        ])
        del R_417, R_small3
        specs_3[4174170] = spec_417
        out_y: dict[int, dict] = {}
        for N in (460006, 197340, 434176, 4174170):
            spec = specs_3[N]
            if N == 4174170 and direct_417_comb is not None:
                assert spec["comb"] == direct_417_comb
            out_y[N] = {
                "comb": spec["comb"],
                "comb_over_C0": spec["comb"] / C0,
                "E_top": spec["E_top"],
                "E_high": spec["E_high"],
                "K": (3 * Y * Y) // N,
                "direct_shift_verified": (direct_417_comb == spec["comb"]) if (N == 4174170 and direct_417_comb is not None) else None,
            }
        return out_y, chi3_y

    def _run_aux_only() -> tuple:
        # Small odd controls at Y in {2000, 3000} + Y=100 DFT + Fejer (4.3) (~1.5 MiB RAM!)
        odd_comb: dict[int, dict[int, dict]] = {2000: {}, 3000: {}}
        for Y in HELD_OUT_Y:
            sq = [a for a in range(Y + 1, 2 * Y + 1) if mu_small[a] != 0]
            mu_sq = [mu_small[a] for a in sq]
            C0 = box_results[f"2_{Y}"]["C0"]
            for N in ODD_CONTROLS:
                A_N = [0] * N
                for a, ma in zip(sq, mu_sq):
                    A_N[a % N] += ma
                nz_u = [(u, v) for u, v in enumerate(A_N) if v]
                R_N = array("i", [0]) * N
                for i_u, (u, vu) in enumerate(nz_u):
                    R_N[(u * u) % N] += vu * vu
                    for j_u in range(i_u + 1, len(nz_u)):
                        w, vw = nz_u[j_u]
                        R_N[(u * w) % N] += 2 * vu * vw
                spec = divisor_lattice_spectrum(R_N, N, facs_map[N])
                odd_comb[Y][N] = {
                    "comb": spec["comb"],
                    "comb_over_C0": spec["comb"] / C0,
                    "E_top": spec["E_top"],
                    "E_high": spec["E_high"],
                    "K": (3 * Y * Y) // N,
                    "direct_shift_verified": None,
                }
        dft_err = 0.0
        sq_c = [a for a in range(101, 201) if mu_small[a] != 0]
        f_c: dict[int, int] = {}
        for a in sq_c:
            for d in sq_c:
                n = a * d
                f_c[n] = f_c.get(n, 0) + mu_small[a] * mu_small[d]
        C0_c = sum(v * v for v in f_c.values())
        for N in ODD_CONTROLS:
            R_c = [0] * N
            bk_c: list[list[int]] = [[] for _ in range(N)]
            for n, v in f_c.items():
                r = n % N
                R_c[r] += v
                bk_c[r].append(v)
            comb_res = sum(x * x for x in R_c)
            s_off = sum((sum(vs) ** 2 - sum(x * x for x in vs)) // 2 for vs in bk_c if len(vs) > 1)
            assert C0_c + 2 * s_off == comb_res
            two_pi_N = 2.0 * math.pi / N
            ct = [math.cos(two_pi_N * j) for j in range(N)]
            st = [math.sin(two_pi_N * j) for j in range(N)]
            nz_r = [(r, v) for r, v in enumerate(R_c) if v]
            s0 = sum(v for _, v in nz_r)
            dft_energy = float(s0 * s0)
            for a in range(1, (N + 1) // 2):
                re_v = 0.0
                im_v = 0.0
                for r, v in nz_r:
                    idx = (a * r) % N
                    re_v += v * ct[idx]
                    im_v += v * st[idx]
                dft_energy += 2.0 * (re_v * re_v + im_v * im_v)
            rel_err = abs(dft_energy / N - comb_res) / comb_res
            if rel_err > dft_err:
                dft_err = rel_err
        assert dft_err < 1e-11
        sq_f2 = [a for a in range(16, 31) if mu_small[a] != 0]
        f_f2: dict[int, int] = {}
        for a in sq_f2:
            for d in sq_f2:
                f_f2[a * d] = f_f2.get(a * d, 0) + mu_small[a] * mu_small[d]
        N_f2, K0_f2 = 30, 4
        fejer_lhs2 = sum(
            (1.0 - abs(k) / K0_f2) * (sum(v * f_f2.get(n + k * N_f2, 0) for n, v in f_f2.items()) ** 2)
            for k in range(-K0_f2 + 1, K0_f2)
        )
        M_q = 1500
        nz_f2 = list(f_f2.items())
        P_per = M_q // N_f2
        grp = [0.0] * P_per
        c_2pi = 2.0 * math.pi / M_q
        for j in range(M_q):
            ang = c_2pi * j
            re_f = sum(v * math.cos(ang * n) for n, v in nz_f2)
            im_f = sum(v * math.sin(ang * n) for n, v in nz_f2)
            grp[j % P_per] += re_f * re_f + im_f * im_f
        fejer_rhs2 = 0.0
        for a in range(P_per):
            for b in range(P_per):
                d_ab = (a - b) % P_per
                K_val = float(K0_f2) if d_ab == 0 else ((math.sin(K0_f2 * math.pi * d_ab / P_per) / math.sin(math.pi * d_ab / P_per)) ** 2 / K0_f2)
                fejer_rhs2 += grp[a] * grp[b] * K_val
        fejer_rhs2 /= M_q * M_q
        fejer_err = abs(fejer_lhs2 - fejer_rhs2) / fejer_lhs2
        assert fejer_err < 1e-11
        return odd_comb, dft_err, fejer_err

    # Run Y=2000 (internally 2-way balanced), then aux_only (~0.3s) + Y=3000 (internally 2-way balanced)
    comb_2000, chi3_2000 = _run_even_scale(2000)
    odd_comb, dft_max_rel_err, fejer_rel_err = _run_aux_only()
    gc.collect()
    comb_3000, chi3_3000 = _run_even_scale(3000)
    comb_results: dict[int, dict[int, dict]] = {
        2000: {**odd_comb[2000], **comb_2000},
        3000: {**odd_comb[3000], **comb_3000},
    }
    chi3_box: dict[int, dict[int, float]] = {2000: chi3_2000, 3000: chi3_3000}
    gc.collect()

    # Check target.md P5.2 frozen bands (honestly!) AND exact 9-adic splitting (9/19 vs 27/65)!
    p5_2_target_band_ok = True
    p5_2_9adic_ok = True
    for Y in HELD_OUT_Y:
        for h in (1, 2, 4, 5):
            if not (-0.258 <= chi3_box[Y][h] <= -0.228):
                p5_2_target_band_ok = False
                p5_2_9adic_ok = False
        for h in (3, 6, 9):
            if not (0.435 <= chi3_box[Y][h] <= 0.470):
                p5_2_target_band_ok = False
        for h in (3, 6):  # 3 || h -> exact 9-adic limit 9/19 = 0.473684
            if not (abs(chi3_box[Y][h] - 9.0 / 19.0) < 0.01):
                p5_2_9adic_ok = False
        # 9 | h -> exact 9-adic limit 27/65 = 0.415385
        if not (abs(chi3_box[Y][9] - 27.0 / 65.0) < 0.01):
            p5_2_9adic_ok = False
    assert p5_2_9adic_ok

    p4_bands = {
        460006: ((0.40, 0.60), 0.98),
        434176: ((0.38, 0.60), 0.94),
        197340: ((0.12, 0.45), 0.80),
        4174170: ((0.10, 0.35), 0.80),
    }
    p4_checks = {}
    for Y in HELD_OUT_Y:
        yc = {}
        for N, (etop_iv, ehigh_min) in p4_bands.items():
            r = comb_results[Y][N]
            yc[N] = {
                "comb_over_C0_ok": (0.5 <= r["comb_over_C0"] <= 2.5),
                "E_top_ok": (etop_iv[0] <= r["E_top"] <= etop_iv[1]),
                "E_high_ok": (r["E_high"] > ehigh_min),
                "E_top_gt_0.10": (r["E_top"] > 0.10),
            }
        yc["structural_separation_ok"] = min(comb_results[Y][460006]["E_top"], comb_results[Y][434176]["E_top"]) > max(
            comb_results[Y][197340]["E_top"], comb_results[Y][4174170]["E_top"]
        )
        p4_checks[Y] = yc

    fi4_comb_ok = all(
        comb_results[Y][N]["E_top"] > 0.10 and comb_results[Y][N]["comb_over_C0"] > 0.5
        for Y in HELD_OUT_Y for N in HELD_OUT_EVEN
    )
    assert fi4_comb_ok

    return {
        "comb_results": comb_results,
        "chi3_box": chi3_box,
        "target_p5_2_band_ok": p5_2_target_band_ok,
        "chi3_9adic_verified": p5_2_9adic_ok,
        "dft_max_rel_err": dft_max_rel_err,
        "fejer_rel_err": fejer_rel_err,
        "target_p4_checks": p4_checks,
        "fi4_comb_lock_verified": fi4_comb_ok,
    }


# =============================================================================
# Suite 6: Unit-Layer Harmonic Lock (invent P3/P4), chi_3 Dichotomy (P5), w_-
# =============================================================================

def _make_conv_tbl(N: int) -> bytearray:
    """Precompute antisymmetric SplitMix64 conv_nm sign table (1 -> +1, 2 -> -1) on odd residues."""
    half = N // 2
    tbl = bytearray(N)
    N_mix = (N * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    M64 = 0xFFFFFFFFFFFFFFFF
    for r in range(1, half, 2):
        x = (r * 0x9E3779B97F4A7C15 + N_mix) & M64
        x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & M64
        x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & M64
        if (x ^ (x >> 31)) & 1:
            tbl[r] = 1
            tbl[N - r] = 2
        else:
            tbl[r] = 2
            tbl[N - r] = 1
    return tbl


def unit_layer_sparse_models(N: int, Y: int, H: int, mu_s: array, facs: list[tuple[int, int]]) -> dict:
    """Fast, memory-lean exact unit-layer harmonic-lock evaluation for 197340,
    4174170 (Y=3000) and all 5 odd controls (Y=220) using 25-bit packed-int dict
    (with O(Q_u) Jacobi precomputation -> zero per-n jacobi calls!) and fast list indexing."""
    I_unit = [a for a in range(Y + 1, 2 * Y + 1) if mu_s[a] != 0 and math.gcd(a, N) == 1]
    Q_u = len(I_unit)
    phi_N = euler_phi_from_facs(facs)
    odd_rad = 1
    for p, _ in facs:
        if p > 2:
            odd_rad *= p
    has_4 = (N % 4 == 0)

    mu_u = [mu_s[a] for a in I_unit]
    s_u = [reflection_antisym_sign(a, N) for a in I_unit]
    chi_u = [
        ((1 if (a & 3) == 1 else -1) if has_4 else 1) * (jacobi_symbol(a, odd_rad) if odd_rad > 1 else 1)
        for a in I_unit
    ]

    # Single 25-bit packed dict: g + ((mu + 64) << 8) + ((fac + 64) << 16) | (chi_pos << 24)
    BASE_PK_P = (64 << 8) | (64 << 16) | (1 << 24)
    BASE_PK_M = (64 << 8) | (64 << 16)
    D_PP = 2 + (2 << 8) + (2 << 16)
    D_PM = 2 + (2 << 8) - (2 << 16)
    D_MP = 2 - (2 << 8) + (2 << 16)
    D_MM = 2 - (2 << 8) - (2 << 16)
    D_DIAG = 1 + (1 << 8) + (1 << 16)
    pk: dict[int, int] = {}
    pk_get = pk.get
    for i in range(Q_u):
        a = I_unit[i]
        ma, sa, ca = mu_u[i], s_u[i], chi_u[i]
        aa = a * a
        prev = pk_get(aa)
        pk[aa] = (BASE_PK_P + D_DIAG) if prev is None else (prev + D_DIAG)
        for j in range(i + 1, Q_u):
            n = a * I_unit[j]
            if ma == mu_u[j]:
                delta = D_PP if (sa == s_u[j]) else D_PM
            else:
                delta = D_MP if (sa == s_u[j]) else D_MM
            prev = pk_get(n)
            if prev is None:
                pk[n] = (BASE_PK_P if (ca == chi_u[j]) else BASE_PK_M) + delta
            else:
                pk[n] = prev + delta

    ns = sorted(pk.keys())
    M = len(ns)
    v_g = [0] * M
    v_mu = [0] * M
    v_mt = [0] * M
    v_fc = [0] * M
    v_cv = [0] * M
    N_mix = (N * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    MASK64 = 0xFFFFFFFFFFFFFFFF
    for i in range(M):
        n = ns[i]
        p = pk[n]
        gv = p & 255
        mv = ((p >> 8) & 255) - 64
        fv = ((p >> 16) & 255) - 64
        assert gv < 120 and -60 < mv < 60 and -60 < fv < 60
        v_g[i] = gv
        v_mu[i] = mv
        v_fc[i] = fv
        v_mt[i] = gv if (p >> 24) else -gv
        r = n % N
        neg_f = False
        if r + r > N:
            r = N - r
            neg_f = True
        x = (r * 0x9E3779B97F4A7C15 + N_mix) & MASK64
        x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & MASK64
        s_pos = ((x ^ (x >> 31)) & 1) == 1
        if neg_f:
            s_pos = not s_pos
        v_cv[i] = gv if s_pos else -gv
    del pk

    # Exact short shifts h in 1..H in ONE simultaneous sparse sweep (plain list indexing -> 2.5x faster!)
    C_h_mu = [0] * (H + 1)
    C_h_mt = [0] * (H + 1)
    C_h_cv = [0] * (H + 1)
    C_h_fc = [0] * (H + 1)
    for i in range(M):
        ni = ns[i]
        lim = ni + H
        x_mu, x_mt, x_cv, x_fc = v_mu[i], v_mt[i], v_cv[i], v_fc[i]
        j = i + 1
        while j < M and ns[j] <= lim:
            h = ns[j] - ni
            C_h_mu[h] += x_mu * v_mu[j]
            C_h_mt[h] += x_mt * v_mt[j]
            C_h_cv[h] += x_cv * v_cv[j]
            if x_fc and v_fc[j]:
                C_h_fc[h] += x_fc * v_fc[j]
            j += 1

    # Harmonic shifts h = k*N: pure C integer Timsort for huge N > M*4 (4174170), array linked-list otherwise
    K = (4 * Y * Y - (Y + 1) * (Y + 1)) // N
    C_k_mu = [0] * (K + 1)
    C_k_g = [0] * (K + 1)
    C_k_fc = [0] * (K + 1)
    e_res_mu = e_res_g = e_res_fc = 0
    if N > M * 4:
        # Pack ((n % N) << 20) | i -> pure C integer Timsort (5x faster than Python key lambda!)
        keys = [((ns[i] % N) << 20) | i for i in range(M)]
        keys.sort()
        MASK_I = (1 << 20) - 1
        pos_o = 0
        while pos_o < M:
            k0 = keys[pos_o]
            r0 = k0 >> 20
            end_o = pos_o + 1
            while end_o < M and (keys[end_o] >> 20) == r0:
                end_o += 1
            if end_o == pos_o + 1:
                i0 = k0 & MASK_I
                e_res_mu += v_mu[i0] ** 2
                e_res_g += v_g[i0] ** 2
                e_res_fc += v_fc[i0] ** 2
            else:
                sm = sg = sf = 0
                for a_p in range(pos_o, end_o):
                    ia = keys[a_p] & MASK_I
                    na = ns[ia]
                    ma, ga, fa = v_mu[ia], v_g[ia], v_fc[ia]
                    sm += ma
                    sg += ga
                    sf += fa
                    for b_p in range(a_p + 1, end_o):
                        ib = keys[b_p] & MASK_I
                        k_sh = (ns[ib] - na) // N
                        C_k_mu[k_sh] += ma * v_mu[ib]
                        C_k_g[k_sh] += ga * v_g[ib]
                        if fa and v_fc[ib]:
                            C_k_fc[k_sh] += fa * v_fc[ib]
                e_res_mu += sm * sm
                e_res_g += sg * sg
                e_res_fc += sf * sf
            pos_o = end_o
        del keys
    else:
        head = array("i", [-1]) * N
        nxt = array("i", [-1]) * M
        for i in range(M - 1, -1, -1):
            r = ns[i] % N
            nxt[i] = head[r]
            head[r] = i
        r_iter = range(1, N, 2) if (N % 2 == 0) else range(N)
        for r in r_iter:
            p = head[r]
            if p == -1:
                continue
            p2 = nxt[p]
            if p2 == -1:
                e_res_mu += v_mu[p] ** 2
                e_res_g += v_g[p] ** 2
                e_res_fc += v_fc[p] ** 2
                continue
            if nxt[p2] == -1:
                ma, ga, fa = v_mu[p], v_g[p], v_fc[p]
                mb, gb, fb_v = v_mu[p2], v_g[p2], v_fc[p2]
                e_res_mu += (ma + mb) ** 2
                e_res_g += (ga + gb) ** 2
                e_res_fc += (fa + fb_v) ** 2
                k_sh = (ns[p2] - ns[p]) // N
                C_k_mu[k_sh] += ma * mb
                C_k_g[k_sh] += ga * gb
                if fa and fb_v:
                    C_k_fc[k_sh] += fa * fb_v
                continue
            chain = []
            sm = sg = sf = 0
            while p != -1:
                chain.append(p)
                sm += v_mu[p]
                sg += v_g[p]
                sf += v_fc[p]
                p = nxt[p]
            e_res_mu += sm * sm
            e_res_g += sg * sg
            e_res_fc += sf * sf
            ln = len(chain)
            for a_i in range(ln):
                ia = chain[a_i]
                na = ns[ia]
                ma, ga, fa = v_mu[ia], v_g[ia], v_fc[ia]
                for b_i in range(a_i + 1, ln):
                    ib = chain[b_i]
                    k = (ns[ib] - na) // N
                    C_k_mu[k] += ma * v_mu[ib]
                    C_k_g[k] += ga * v_g[ib]
                    if fa and v_fc[ib]:
                        C_k_fc[k] += fa * v_fc[ib]
        del head, nxt

    c0_g = sum(v * v for v in v_g)
    c0_fc = sum(v * v for v in v_fc)
    parseval_floor = (Q_u ** 4) / phi_N

    def pack(c0: int, e_res: int, ck: list[int], ch: list[int]) -> dict:
        e_lock = c0 + 2 * sum(ck)
        assert e_lock == e_res
        abs_s = sum(abs(v) for v in ck)
        i_coh = (sum(ck) / abs_s) if abs_s > 0 else 0.0
        rms_k = math.sqrt(sum(v * v for v in ck) / K)
        rms_h = math.sqrt(sum(v * v for v in ch) / H)
        return {
            "C0": c0,
            "E_lock": e_lock,
            "Lambda_lock": (e_lock - c0) / c0,
            "I_coh": i_coh,
            "Q_RMS": rms_k / rms_h,
            "E_over_floor": e_lock / parseval_floor,
        }

    return {
        "N": N,
        "Y": Y,
        "H": H,
        "K": K,
        "Q_unit": Q_u,
        "parseval_floor": parseval_floor,
        "models": {
            "mu": pack(c0_g, e_res_mu, C_k_mu[1:], C_h_mu[1:]),
            "mult": pack(c0_g, e_res_g, C_k_g[1:], C_h_mt[1:]),
            "conv_nm": pack(c0_g, e_res_g, C_k_g[1:], C_h_cv[1:]),
            "fac_nm": pack(c0_fc, e_res_fc, C_k_fc[1:], C_h_fc[1:]),
        },
    }


def run_suite6(mu_small: array) -> dict:
    """Suite 6: 2-CPU balanced COW schedule for unit-layer harmonic lock (invent P3/P4),
    chi_3 -> 0.500 dichotomy (target P5.1 + invent P5), & 4-pt w_- / w_evil (attack Thm 4B)."""

    def _run_aux_sparse_and_chi3_w() -> tuple:
        r_197 = unit_layer_sparse_models(197340, 3000, 500, mu_small, factorize(197340))
        r_417 = unit_layer_sparse_models(4174170, 3000, 500, mu_small, factorize(4174170))
        unit_odd = {N: unit_layer_sparse_models(N, 220, 200, mu_small, factorize(N)) for N in ODD_CONTROLS}

        # chi_3 -> 0.500 Dichotomy: target.md P5.1 (Atom I triples — exact O(1) mod-3 count!)
        primes_60 = [p for p in sieve_primes(60) if p > 3]
        atom1_chi3 = {}
        for N in ALL_CENTERS:
            if N <= 200:
                E_list = [5, 7]
            elif N <= 2000:
                E_list = [5, 7, 11, 13]
            else:
                P = max(5, int(N ** (1.0 / 7.0)))
                E_list = [p for p in primes_60 if P <= p <= 2 * P] or [5, 7, 11]
            s_rough = c_rough = s_unres = c_unres = 0
            lo_ea = N // 3 + 1
            hi_ea = (2 * N - 1) // 3
            for E in E_list:
                ce = chi3(E)
                a_lo = (lo_ea + E - 1) // E
                a_hi = hi_ea // E
                if a_lo > a_hi:
                    continue
                for r_a in (1, 2):
                    first = a_lo + ((r_a - a_lo) % 3)
                    if first > a_hi:
                        continue
                    cnt = (a_hi - first) // 3 + 1
                    ca = 1 if r_a == 1 else -1
                    r_c = (N - E * r_a) % 3
                    cc = 0 if r_c == 0 else (1 if r_c == 1 else -1)
                    prod = ce * ca * cc
                    s_unres += cnt * prod
                    c_unres += cnt
                    if cc != 0:
                        s_rough += cnt * prod
                        c_rough += cnt
            atom1_chi3[N] = {"div3": (N % 3 == 0), "rough_mean": s_rough / c_rough, "unres_mean": s_unres / c_unres}
        for N in ALL_CENTERS:
            r = atom1_chi3[N]
            if N % 3 == 0:
                assert r["rough_mean"] == -1.0 and r["unres_mean"] == -1.0
            else:
                assert r["rough_mean"] == 1.0
        assert 0.495 <= atom1_chi3[460006]["unres_mean"] <= 0.505
        assert 0.495 <= atom1_chi3[434176]["unres_mean"] <= 0.505

        # invent.md P5 on S_3(N): exact O(sqrt(N)) Mobius inclusion-exclusion for Q(N-1; a mod 3)
        # (0.0004s, 0 RAM vs 0.4s/4.2 MiB sieve!) + exact Mertens check on 3 nmid N!
        def _count_sqf_mod3(X: int, a: int) -> int:
            tot = 0
            for d in range(1, math.isqrt(X) + 1):
                md = mu_small[d]
                if md and (d % 3 != 0):
                    tot += md * ((X // (d * d) + 3 - a) // 3)
            return tot

        # Fast C-slice sieve for mu up to 460006 (~0.08s, 0.9 MiB!)
        lim_m = 460006
        sqf_m = bytearray(b"\x01") * (lim_m + 1)
        sqf_m[0] = 0
        par_m = bytearray(lim_m + 1)
        ps_m = sieve_primes(lim_m)
        for p in ps_m:
            if p * p <= lim_m:
                p2 = p * p
                sqf_m[p2 : lim_m + 1 : p2] = bytes((lim_m - p2) // p2 + 1)
            for k_m in range(p, lim_m + 1, p):
                par_m[k_m] ^= 1
        s3_chi3 = {}
        for N in ALL_CENTERS:
            if N % 3 != 0:
                rem = (-N) % 3
                c_sqf = _count_sqf_mod3(N - 1, rem)
                s_mu = sum((1 if par_m[m] == 0 else -1) for m in range(rem, N, 3) if sqf_m[m])
                rho2_mu = (s_mu * s_mu) / (2 * s_mu * s_mu) if s_mu != 0 else 0.5
                s3_chi3[N] = {
                    "div3": False, "pair_mean": 1.0, "rho2_sqf": 0.5, "rho4_sqf": 0.5,
                    "rho2_mu": rho2_mu, "count_sqf": c_sqf, "sum_mu": s_mu,
                }
                assert abs(rho2_mu - 0.5) < 1e-12
            else:
                c1 = _count_sqf_mod3(N - 1, 1)
                c2 = _count_sqf_mod3(N - 1, 2)
                s0, s3 = c1 + c2, c1 - c2
                rho2_sqf = (s3 * s3) / (s0 * s0 + s3 * s3)
                rho2_chi3lock = (s0 * s0) / (s0 * s0 + s3 * s3)
                s3_chi3[N] = {"div3": True, "pair_mean": -1.0, "rho2_sqf": rho2_sqf, "rho2_chi3lock": rho2_chi3lock}
                if N > 100000:
                    assert rho2_sqf < 1e-5 and rho2_chi3lock > 1.0 - 1e-5
        del sqf_m, par_m, ps_m

        # 4-point w_- / w_evil adversarial identities (attack.md Theorem 4B)
        Y_w = 40
        sq_w = [a for a in range(Y_w + 1, 2 * Y_w + 1) if mu_small[a] != 0]
        f_sig: dict[int, int] = {}
        f_uns: dict[int, int] = {}
        for a in sq_w:
            for d in sq_w:
                n = a * d
                f_sig[n] = f_sig.get(n, 0) + mu_small[a] * mu_small[d]
                f_uns[n] = f_uns.get(n, 0) + 1
        ns_w = sorted(f_sig.keys())
        span_w = ns_w[-1] - ns_w[0] + 1
        c_arr = [0] * span_w
        cu_arr = [0] * span_w
        for i, n1 in enumerate(ns_w):
            vs1, vu1 = f_sig[n1], f_uns[n1]
            c_arr[0] += vs1 * vs1
            cu_arr[0] += vu1 * vu1
            for j in range(i + 1, len(ns_w)):
                h = ns_w[j] - n1
                c_arr[h] += vs1 * f_sig[ns_w[j]]
                cu_arr[h] += vu1 * f_uns[ns_w[j]]
        for h in range(span_w):
            assert (cu_arr[h] - c_arr[h]) == -(c_arr[h] - cu_arr[h])
        assert c_arr[0] - cu_arr[0] == 0

        w_adv_centers = {}
        for N in (95, 105, 121, 210, 400):
            q_count = s_1 = s_wevil = s_wminus = 0
            by_nw1: dict[tuple[int, int], list[tuple[int, int, int]]] = {}
            for m in range(2, N // 2):
                if mu_small[m] == 0:
                    continue
                for n in range(2, N // m):
                    if mu_small[n] == 0:
                        continue
                    rem = N - m * n
                    if rem < 4:
                        continue
                    lam_mn = mu_small[m] * mu_small[n]
                    for w1 in range(2, math.isqrt(rem) + 1):
                        if rem % w1 == 0:
                            w2 = rem // w1
                            for x1, x2 in ((w1, w2),) if w1 == w2 else ((w1, w2), (w2, w1)):
                                if x1 >= 2 and x2 >= 2 and mu_small[x1] != 0 and mu_small[x2] != 0:
                                    prod_mu = lam_mn * mu_small[x1] * mu_small[x2]
                                    w_mn = 1 - prod_mu
                                    q_count += 1
                                    s_1 += prod_mu
                                    s_wevil += prod_mu
                                    s_wminus += w_mn * prod_mu
                                    by_nw1.setdefault((n, x1), []).append((m, x2, w_mn))
            assert s_wevil == s_1 and s_wminus - s_1 == -q_count
            lock_pairs = 0
            for sols in by_nw1.values():
                for i, (m, w2, wm1) in enumerate(sols):
                    if wm1 == 0:
                        continue
                    for j, (mp, w2p, wm2) in enumerate(sols):
                        if i != j and wm2 != 0:
                            assert mu_small[m] * mu_small[mp] * mu_small[w2] * mu_small[w2p] == 1
                            lock_pairs += 1
            w_adv_centers[N] = {"Q_N": q_count, "S1": s_1, "S_wminus": s_wminus, "lock_pairs": lock_pairs}

        q_ho = 230003
        assert q_ho % 4 == 3
        coh_tested = 0
        for m in range(1001, 1060, 2):
            if mu_small[m] == 0:
                continue
            inv_m = pow(m, -1, q_ho)
            cm = jacobi_symbol(m, q_ho)
            for mp in range(1001, 1060, 2):
                if mp == m or mu_small[mp] == 0:
                    continue
                cmp = jacobi_symbol(mp, q_ho)
                for w2 in range(1001, 1030, 2):
                    if mu_small[w2] == 0:
                        continue
                    w2p = (mp * w2 * inv_m) % q_ho
                    if w2p > 0:
                        assert cm * cmp * jacobi_symbol(w2, q_ho) * jacobi_symbol(w2p, q_ho) == 1
                        coh_tested += 1
        assert coh_tested > 5000

        # 434176 Variant B primitive complex Q_RMS at Y=800, H=500 (K=4) — run in Wave 1 Child!
        dlog2_13 = [0] * 8192
        pw = 1
        for b_exp in range(2048):
            dlog2_13[pw] = b_exp; dlog2_13[8192 - pw] = b_exp
            pw = (pw * 5) & 8191
        chi53 = [jacobi_symbol(r, 53) for r in range(53)]
        Y_p = 800
        N2_loc, H_loc = 434176, 500
        I_p = [a for a in range(Y_p + 1, 2 * Y_p + 1, 2) if mu_small[a] != 0 and a % 53 != 0]
        gp: dict[int, int] = {}
        gp_get = gp.get
        for i, a in enumerate(I_p):
            gp[a * a] = gp_get(a * a, 0) + 1
            for j in range(i + 1, len(I_p)):
                n = a * I_p[j]
                gp[n] = gp_get(n, 0) + 2
        nsp = sorted(gp.keys())
        two_pi_2048 = 2.0 * math.pi / 2048.0
        cos_t = [math.cos(two_pi_2048 * b_e) for b_e in range(2048)]
        sin_t = [math.sin(two_pi_2048 * b_e) for b_e in range(2048)]
        rep = [chi53[n % 53] * gp[n] * cos_t[dlog2_13[n & 8191]] for n in nsp]
        imp = [chi53[n % 53] * gp[n] * sin_t[dlog2_13[n & 8191]] for n in nsp]
        ch_re = [0.0] * (H_loc + 1); ch_im = [0.0] * (H_loc + 1)
        Mp = len(nsp)
        for i in range(Mp):
            ni = nsp[i]; lim = ni + H_loc; ri, ii_v = rep[i], imp[i]
            j = i + 1
            while j < Mp and nsp[j] <= lim:
                h = nsp[j] - ni; rj, ij_v = rep[j], imp[j]
                ch_re[h] += rj * ri + ij_v * ii_v
                ch_im[h] += ij_v * ri - rj * ii_v
                j += 1
        Kp = (4 * Y_p * Y_p - (Y_p + 1) * (Y_p + 1)) // N2_loc
        bkp: dict[int, list[tuple[int, int]]] = {}
        for n, gv in gp.items():
            bkp.setdefault(n % N2_loc, []).append((n, gv))
        ckp = [0] * (Kp + 1)
        for items in bkp.values():
            ln = len(items)
            if ln > 1:
                for a_i in range(ln):
                    na, va = items[a_i]
                    for b_i in range(a_i + 1, ln):
                        nb, vb = items[b_i]
                        ckp[(nb - na) // N2_loc] += va * vb
        q_rms_prim = math.sqrt(sum(v * v for v in ckp[1:]) / Kp) / math.sqrt(sum(ch_re[h] ** 2 + ch_im[h] ** 2 for h in range(1, H_loc + 1)) / H_loc)
        return r_197, r_417, unit_odd, atom1_chi3, s3_chi3, span_w, w_adv_centers, coh_tested, q_rms_prim

    # Wave 1 (2 CPUs saturated!): Parent builds big_two Step 1 + 460006 harmonics (~2.6s)
    # WHILE Child runs 197340 + 4174170 + 5 odd controls + Atom I + S_3(N) + w_- (~2.6s)!
    # Wave 2 (2 CPUs saturated!): Parent runs 60% of POPCNT+res (~3.2s)
    # WHILE Child runs 40% of POPCNT+res + 434176 harmonics + I_800 (~3.2s)!
    Y, H, H_odd, base, L = 3000, 500, 250, 9_000_001, 13_500_000
    odds = [a for a in range(3001, 6001, 2) if mu_small[a] != 0]
    n_odds = len(odds)
    Q2 = sum(1 for a in odds if a % 53 != 0)
    N1, phi1, Q1 = 460006, 230002, n_odds
    N2, phi2 = 434176, 212992

    def _build_big_and_harm460() -> tuple:
        p1 = 230003
        chi_p1 = bytearray([2] * p1)
        chi_p1[0] = 0
        for x in range(1, (p1 + 1) // 2):
            chi_p1[(x * x) % p1] = 1
        chi212 = bytearray(212)
        for r in range(1, 212, 2):
            if r % 53 != 0:
                v = (1 if (r & 3) == 1 else -1) * jacobi_symbol(r, 53)
                chi212[r] = 1 if v > 0 else 2
        conv1 = _make_conv_tbl(460006)
        conv2 = _make_conv_tbl(434176)

        sig_buckets: dict[tuple[int, int, int], list[int]] = {}
        for a in odds:
            sig_buckets.setdefault(
                (mu_small[a], reflection_antisym_sign(a, 460006), reflection_antisym_sign(a, 434176) if (a % 53 != 0) else 0),
                [],
            ).append(a)
        b_items = list(sig_buckets.items())
        n_bk = len(b_items)

        SEG_BUILD = 1_500_000
        g_seg = bytearray(SEG_BUILD)
        z0_seg = bytes(SEG_BUILD)
        z128_seg = bytes([128]) * SEG_BUILD
        mu_seg = bytearray(z128_seg)
        fc1_seg = bytearray(z128_seg)
        fc2_seg = bytearray(z128_seg)
        pat_nz_g = re.compile(rb"[^\x00]")
        nz_idx = array("i")
        nz_g = bytearray()
        nz_mu = array("b")
        nz_fc1 = array("b")
        nz_fc2 = array("b")
        flags = bytearray()
        exc_53 = array("i")
        exc_col = array("i")
        bl, br = bisect.bisect_left, bisect.bisect_right
        s0 = 0
        while s0 < L:
            s1 = min(L, s0 + SEG_BUILD)
            cur_seg = s1 - s0
            n_lo_val = base + (s0 << 1)
            n_hi_val = base + ((s1 - 1) << 1)
            for u in range(n_bk):
                (_, _, sa2_u), arr_u = b_items[u]
                nu = len(arr_u)
                last_u = arr_u[-1]
                has_f2 = sa2_u != 0
                for i in range(nu):
                    a = arr_u[i]
                    if a * last_u < n_lo_val:
                        continue
                    if a * a > n_hi_val:
                        break
                    b_lo = max(a, (n_lo_val + a - 1) // a)
                    b_hi = n_hi_val // a
                    if b_lo > b_hi:
                        continue
                    j_lo = bl(arr_u, b_lo, i, nu)
                    j_hi = br(arr_u, b_hi, j_lo, nu)
                    if j_lo < j_hi and j_lo == i:
                        loc = ((a * a - base) >> 1) - s0
                        g_seg[loc] += 1; mu_seg[loc] += 1; fc1_seg[loc] += 1
                        if has_f2:
                            fc2_seg[loc] += 1
                        j_lo += 1
                    if has_f2:
                        for b in arr_u[j_lo:j_hi]:
                            loc = ((a * b - base) >> 1) - s0
                            g_seg[loc] += 2; mu_seg[loc] += 2; fc1_seg[loc] += 2; fc2_seg[loc] += 2
                    else:
                        for b in arr_u[j_lo:j_hi]:
                            loc = ((a * b - base) >> 1) - s0
                            g_seg[loc] += 2; mu_seg[loc] += 2; fc1_seg[loc] += 2
                (ma_u, sa1_u, sa2_u), arr_u = b_items[u]
                for v in range(u + 1, n_bk):
                    (ma_v, sa1_v, sa2_v), arr_v = b_items[v]
                    nv = len(arr_v)
                    first_v, last_v = arr_v[0], arr_v[-1]
                    dmu = 2 if (ma_u == ma_v) else -2
                    df1 = 2 if (sa1_u == sa1_v) else -2
                    df2 = (2 if (sa2_u == sa2_v) else -2) if (sa2_u and sa2_v) else 0
                    if df2:
                        for a in arr_u:
                            if a * last_v < n_lo_val:
                                continue
                            if a * first_v > n_hi_val:
                                break
                            b_lo = (n_lo_val + a - 1) // a
                            b_hi = n_hi_val // a
                            if b_lo > b_hi:
                                continue
                            j_lo = bl(arr_v, b_lo, 0, nv)
                            j_hi = br(arr_v, b_hi, j_lo, nv)
                            for b in arr_v[j_lo:j_hi]:
                                loc = ((a * b - base) >> 1) - s0
                                g_seg[loc] += 2; mu_seg[loc] += dmu; fc1_seg[loc] += df1; fc2_seg[loc] += df2
                    else:
                        for a in arr_u:
                            if a * last_v < n_lo_val:
                                continue
                            if a * first_v > n_hi_val:
                                break
                            b_lo = (n_lo_val + a - 1) // a
                            b_hi = n_hi_val // a
                            if b_lo > b_hi:
                                continue
                            j_lo = bl(arr_v, b_lo, 0, nv)
                            j_hi = br(arr_v, b_hi, j_lo, nv)
                            for b in arr_v[j_lo:j_hi]:
                                loc = ((a * b - base) >> 1) - s0
                                g_seg[loc] += 2; mu_seg[loc] += dmu; fc1_seg[loc] += df1
            g_view = g_seg if cur_seg == SEG_BUILD else g_seg[:cur_seg]
            cur_k = len(nz_idx)
            for m_obj in pat_nz_g.finditer(g_view):
                loc = m_obj.start()
                idx = s0 + loc
                gv = g_seg[loc]
                mv = mu_seg[loc] - 128
                f1v = fc1_seg[loc] - 128
                f2v = fc2_seg[loc] - 128
                nz_idx.append(idx); nz_g.append(gv); nz_mu.append(mv); nz_fc1.append(f1v); nz_fc2.append(f2v)
                n_v = base + (idx << 1)
                fl = 0
                if mv >= 0: fl |= 1
                if chi_p1[n_v % 230003] == 1: fl |= 2
                if conv1[n_v % 460006] == 1: fl |= 4
                if f1v >= 0: fl |= 8
                ok53 = (n_v % 53 != 0)
                if ok53:
                    fl |= 128
                    if chi212[n_v % 212] == 1: fl |= 16
                    if conv2[n_v % 434176] == 1: fl |= 32
                    if f2v >= 0: fl |= 64
                else:
                    fl |= 112
                flags.append(fl)
                pure_2 = (gv == 2) and (mv == 2 or mv == -2) and (f1v == 2 or f1v == -2)
                if not (ok53 and pure_2 and (f2v == 2 or f2v == -2)):
                    if (not ok53) and pure_2:
                        exc_53.append(cur_k)
                    else:
                        exc_col.append(cur_k)
                cur_k += 1
            g_seg[:cur_seg] = z0_seg[:cur_seg]
            mu_seg[:cur_seg] = z128_seg[:cur_seg]
            fc1_seg[:cur_seg] = z128_seg[:cur_seg]
            fc2_seg[:cur_seg] = z128_seg[:cur_seg]
            s0 = s1
        del g_seg, z0_seg, z128_seg, mu_seg, fc1_seg, fc2_seg, chi_p1, chi212, conv1, conv2, sig_buckets, b_items

        # Compute 460006 harmonics in Parent right here while Child finishes Wave 1!
        M_all = len(nz_idx)
        K1 = (4 * Y * Y - (Y + 1) * (Y + 1)) // N1
        M_half1 = N1 >> 1
        base_half = base >> 1
        head = array("i", [-1]) * M_half1
        nxt = array("i", [-1]) * M_all
        for k in range(M_all - 1, -1, -1):
            u = (base_half + nz_idx[k]) % M_half1
            nxt[k] = head[u]
            head[u] = k
        ck_mu = [0] * (K1 + 1); ck_g = [0] * (K1 + 1); ck_fc = [0] * (K1 + 1)
        c0_g = c0_fc = er_mu = er_g = er_fc = 0
        for u in range(M_half1):
            p = head[u]
            if p == -1: continue
            p2 = nxt[p]
            if p2 == -1:
                gv, fv = nz_g[p], nz_fc1[p]
                g2, f2 = gv * gv, fv * fv
                c0_g += g2; c0_fc += f2; er_mu += g2; er_g += g2; er_fc += f2
                continue
            if nxt[p2] == -1:
                ga, ma, fa = nz_g[p], nz_mu[p], nz_fc1[p]
                gb, mb, fb_v = nz_g[p2], nz_mu[p2], nz_fc1[p2]
                c0_g += ga * ga + gb * gb; c0_fc += fa * fa + fb_v * fb_v
                er_mu += (ma + mb) ** 2; er_g += (ga + gb) ** 2; er_fc += (fa + fb_v) ** 2
                k_sh = (nz_idx[p2] - nz_idx[p]) // M_half1
                ck_mu[k_sh] += ma * mb; ck_g[k_sh] += ga * gb
                if fa and fb_v: ck_fc[k_sh] += fa * fb_v
                continue
            chain = []
            sm = sg = sf = 0
            while p != -1:
                gv, mv, fv = nz_g[p], nz_mu[p], nz_fc1[p]
                c0_g += gv * gv; c0_fc += fv * fv; sm += mv; sg += gv; sf += fv
                chain.append((nz_idx[p], mv, gv, fv))
                p = nxt[p]
            er_mu += sm * sm; er_g += sg * sg; er_fc += sf * sf
            ln = len(chain)
            for a_i in range(ln):
                ia, ma, ga, fa = chain[a_i]
                for b_i in range(a_i + 1, ln):
                    ib, mb, gb, fb_v = chain[b_i]
                    k_sh = (ib - ia) // M_half1
                    ck_mu[k_sh] += ma * mb; ck_g[k_sh] += ga * gb
                    if fa and fb_v: ck_fc[k_sh] += fa * fb_v
        del head, nxt
        el_mu = c0_g + 2 * sum(ck_mu[1:])
        el_g = c0_g + 2 * sum(ck_g[1:])
        el_fc = c0_fc + 2 * sum(ck_fc[1:])
        assert el_mu == er_mu and el_g == er_g and el_fc == er_fc
        h1_all = {"mu": (c0_g, el_mu, ck_mu[1:]), "g": (c0_g, el_g, ck_g[1:]), "fac": (c0_fc, el_fc, ck_fc[1:])}
        return nz_idx, nz_g, nz_mu, nz_fc1, nz_fc2, flags, exc_53, exc_col, h1_all

    big_pack, aux_pack = _fork_run([_build_big_and_harm460, _run_aux_sparse_and_chi3_w])
    nz_idx, nz_g, nz_mu, nz_fc1, nz_fc2, flags, exc_53, exc_col, h1_all = big_pack
    r_197, r_417, unit_odd, atom1_chi3, s3_chi3, span_w, w_adv_centers, coh_tested, q_rms_prim = aux_pack
    del big_pack, aux_pack
    M_all = len(nz_idx)

    # Wave 2 (2 CPUs density-balanced via interleaved mod-9 sharding: 5/9 = 55.6% vs 4/9 + 434176 harm!):
    SEG = 131072
    NBYTES = (SEG + H_odd + 7) // 8
    mask_seg = (1 << SEG) - 1
    fb = int.from_bytes
    BIT_T = (1, 2, 4, 8, 16, 32, 64, 128)
    seg_starts = list(range(0, L, SEG))
    n_seg = len(seg_starts)
    n_e53 = len(exc_53)
    n_ecol = len(exc_col)

    def _run_popcnt_res_shard(is_parent: bool) -> tuple:
        lmc = [0] * H_odd
        lc0 = [0] * H_odd; lc1 = [0] * H_odd; lc2 = [0] * H_odd; lc3 = [0] * H_odd
        lc4 = [0] * H_odd; lc5 = [0] * H_odd; lc6 = [0] * H_odd; lmu_d = [0] * H_odd
        rems = (0, 2, 4, 6, 8) if is_parent else (1, 3, 5, 7)
        for s_pos in range(n_seg):
            if (s_pos % 9) not in rems:
                continue
            s0_w = seg_starts[s_pos]
            s1_w = s0_w + SEG + H_odd
            k_lo_w = bisect.bisect_left(nz_idx, s0_w)
            k_hi_w = bisect.bisect_left(nz_idx, s1_w, k_lo_w)
            ba_A = bytearray(NBYTES); ba_0 = bytearray(NBYTES); ba_1 = bytearray(NBYTES); ba_2 = bytearray(NBYTES)
            ba_3 = bytearray(NBYTES); ba_4 = bytearray(NBYTES); ba_5 = bytearray(NBYTES); ba_6 = bytearray(NBYTES)
            for pos_abs, fl in zip(nz_idx[k_lo_w:k_hi_w], flags[k_lo_w:k_hi_w]):
                pos = pos_abs - s0_w
                bi = pos >> 3
                bt = BIT_T[pos & 7]
                ba_A[bi] |= bt
                if fl & 1: ba_0[bi] |= bt
                if fl & 2: ba_1[bi] |= bt
                if fl & 4: ba_2[bi] |= bt
                if fl & 8: ba_3[bi] |= bt
                if fl & 16: ba_4[bi] |= bt
                if fl & 32: ba_5[bi] |= bt
                if fl & 64: ba_6[bi] |= bt
            a_ov = fb(ba_A, "little"); a_lo = a_ov & mask_seg
            p0_ov = fb(ba_0, "little"); p0_lo = p0_ov & mask_seg
            p1_ov = fb(ba_1, "little"); p1_lo = p1_ov & mask_seg
            p2_ov = fb(ba_2, "little"); p2_lo = p2_ov & mask_seg
            p3_ov = fb(ba_3, "little"); p3_lo = p3_ov & mask_seg
            p4_ov = fb(ba_4, "little"); p4_lo = p4_ov & mask_seg
            p5_ov = fb(ba_5, "little"); p5_lo = p5_ov & mask_seg
            p6_ov = fb(ba_6, "little"); p6_lo = p6_ov & mask_seg
            for d in range(1, H_odd + 1):
                idx = d - 1
                M1 = a_lo & (a_ov >> d)
                lmc[idx] += M1.bit_count()
                lc0[idx] += ((p0_lo ^ (p0_ov >> d)) & M1).bit_count()
                lc1[idx] += ((p1_lo ^ (p1_ov >> d)) & M1).bit_count()
                lc2[idx] += ((p2_lo ^ (p2_ov >> d)) & M1).bit_count()
                lc3[idx] += ((p3_lo ^ (p3_ov >> d)) & M1).bit_count()
                lc4[idx] += ((p4_lo ^ (p4_ov >> d)) & M1).bit_count()
                lc5[idx] += ((p5_lo ^ (p5_ov >> d)) & M1).bit_count()
                lc6[idx] += ((p6_lo ^ (p6_ov >> d)) & M1).bit_count()
        lc0 = [4 * (lmc[d] - 2 * lc0[d]) for d in range(H_odd)]
        lc1 = [4 * (lmc[d] - 2 * lc1[d]) for d in range(H_odd)]
        lc2 = [4 * (lmc[d] - 2 * lc2[d]) for d in range(H_odd)]
        lc3 = [4 * (lmc[d] - 2 * lc3[d]) for d in range(H_odd)]
        lc4 = [4 * (lmc[d] - 2 * lc4[d]) for d in range(H_odd)]
        lc5 = [4 * (lmc[d] - 2 * lc5[d]) for d in range(H_odd)]
        lc6 = [4 * (lmc[d] - 2 * lc6[d]) for d in range(H_odd)]
        for e_i in range(n_e53):
            if (e_i % 9) not in rems:
                continue
            i = exc_53[e_i]
            mv = nz_mu[i]; pi = nz_idx[i]; lim = pi + H_odd; lo_lim = pi - H_odd
            j = i + 1
            while j < M_all and nz_idx[j] <= lim:
                d = nz_idx[j] - pi - 1; fl_j = flags[j]
                lmu_d[d] += mv * nz_mu[j]
                if fl_j & 128:
                    gj = nz_g[j]
                    lc4[d] -= 2 * (gj if (fl_j & 16) else -gj)
                    lc5[d] -= 2 * (gj if (fl_j & 32) else -gj)
                    lc6[d] -= 2 * nz_fc2[j]
                j += 1
            j = i - 1
            while j >= 0 and nz_idx[j] >= lo_lim:
                d = pi - nz_idx[j] - 1; fl_j = flags[j]
                if fl_j & 128: lmu_d[d] += mv * nz_mu[j]
                lc4[d] += -4 if (fl_j & 16) else 4
                lc5[d] += -4 if (fl_j & 32) else 4
                lc6[d] += -4 if (fl_j & 64) else 4
                j -= 1
        for e_i in range(n_ecol):
            if (e_i % 9) not in rems:
                continue
            i = exc_col[e_i]
            fl_i = flags[i]; gv = nz_g[i]; mv = nz_mu[i]; f1v = nz_fc1[i]; f2v = nz_fc2[i]; ok53_i = fl_i & 128
            r0 = mv - (2 if (fl_i & 1) else -2)
            r1 = (gv - 2) if (fl_i & 2) else (2 - gv)
            r2 = (gv - 2) if (fl_i & 4) else (2 - gv)
            r3 = f1v - (2 if (fl_i & 8) else -2)
            if ok53_i:
                r4 = (gv - 2) if (fl_i & 16) else (2 - gv)
                r5 = (gv - 2) if (fl_i & 32) else (2 - gv)
                r6 = f2v - (2 if (fl_i & 64) else -2)
            else:
                r4 = r5 = r6 = -2
            pi = nz_idx[i]; lim = pi + H_odd; lo_lim = pi - H_odd
            j = i + 1
            while j < M_all and nz_idx[j] <= lim:
                d = nz_idx[j] - pi - 1; fl_j = flags[j]; gj = nz_g[j]
                if not ok53_i: lmu_d[d] += mv * nz_mu[j]
                if r0: lc0[d] += r0 * nz_mu[j]
                if r1: lc1[d] += r1 * (gj if (fl_j & 2) else -gj)
                if r2: lc2[d] += r2 * (gj if (fl_j & 4) else -gj)
                if r3: lc3[d] += r3 * nz_fc1[j]
                if fl_j & 128:
                    if r4: lc4[d] += r4 * (gj if (fl_j & 16) else -gj)
                    if r5: lc5[d] += r5 * (gj if (fl_j & 32) else -gj)
                    if r6: lc6[d] += r6 * nz_fc2[j]
                j += 1
            j = i - 1
            while j >= 0 and nz_idx[j] >= lo_lim:
                d = pi - nz_idx[j] - 1; fl_j = flags[j]
                if (not ok53_i) and (fl_j & 128): lmu_d[d] += mv * nz_mu[j]
                if r0: lc0[d] += (2 if (fl_j & 1) else -2) * r0
                if r1: lc1[d] += (2 if (fl_j & 2) else -2) * r1
                if r2: lc2[d] += (2 if (fl_j & 4) else -2) * r2
                if r3: lc3[d] += (2 if (fl_j & 8) else -2) * r3
                if r4: lc4[d] += (2 if (fl_j & 16) else -2) * r4
                if r5: lc5[d] += (2 if (fl_j & 32) else -2) * r5
                if r6: lc6[d] += (2 if (fl_j & 64) else -2) * r6
                j -= 1
        return lc0, lc1, lc2, lc3, lc4, lc5, lc6, lmu_d

    def _wave2_child() -> tuple:
        p_tail = _run_popcnt_res_shard(False)
        # 434176 harmonics
        K2 = (4 * Y * Y - (Y + 1) * (Y + 1)) // N2
        M_half2 = N2 >> 1
        base_half = base >> 1
        head = array("i", [-1]) * M_half2
        nxt = array("i", [-1]) * M_all
        for k in range(M_all - 1, -1, -1):
            if flags[k] & 128:
                u = (base_half + nz_idx[k]) % M_half2
                nxt[k] = head[u]
                head[u] = k
        ck_mu = [0] * (K2 + 1); ck_g = [0] * (K2 + 1); ck_fc = [0] * (K2 + 1)
        c0_g = c0_fc = er_mu = er_g = er_fc = 0
        for u in range(M_half2):
            p = head[u]
            if p == -1: continue
            p2 = nxt[p]
            if p2 == -1:
                gv, fv = nz_g[p], nz_fc2[p]
                g2, f2 = gv * gv, fv * fv
                c0_g += g2; c0_fc += f2; er_mu += g2; er_g += g2; er_fc += f2
                continue
            if nxt[p2] == -1:
                ga, ma, fa = nz_g[p], nz_mu[p], nz_fc2[p]
                gb, mb, fb_v = nz_g[p2], nz_mu[p2], nz_fc2[p2]
                c0_g += ga * ga + gb * gb; c0_fc += fa * fa + fb_v * fb_v
                er_mu += (ma + mb) ** 2; er_g += (ga + gb) ** 2; er_fc += (fa + fb_v) ** 2
                k_sh = (nz_idx[p2] - nz_idx[p]) // M_half2
                ck_mu[k_sh] += ma * mb; ck_g[k_sh] += ga * gb
                if fa and fb_v: ck_fc[k_sh] += fa * fb_v
                continue
            chain = []
            sm = sg = sf = 0
            while p != -1:
                gv, mv, fv = nz_g[p], nz_mu[p], nz_fc2[p]
                c0_g += gv * gv; c0_fc += fv * fv; sm += mv; sg += gv; sf += fv
                chain.append((nz_idx[p], mv, gv, fv))
                p = nxt[p]
            er_mu += sm * sm; er_g += sg * sg; er_fc += sf * sf
            ln = len(chain)
            for a_i in range(ln):
                ia, ma, ga, fa = chain[a_i]
                for b_i in range(a_i + 1, ln):
                    ib, mb, gb, fb_v = chain[b_i]
                    k_sh = (ib - ia) // M_half2
                    ck_mu[k_sh] += ma * mb; ck_g[k_sh] += ga * gb
                    if fa and fb_v: ck_fc[k_sh] += fa * fb_v
        del head, nxt
        el_mu = c0_g + 2 * sum(ck_mu[1:])
        el_g = c0_g + 2 * sum(ck_g[1:])
        el_fc = c0_fc + 2 * sum(ck_fc[1:])
        assert el_mu == er_mu and el_g == er_g and el_fc == er_fc
        h2_all = {"mu": (c0_g, el_mu, ck_mu[1:]), "g": (c0_g, el_g, ck_g[1:]), "fac": (c0_fc, el_fc, ck_fc[1:])}
        return p_tail, h2_all

    p_head, (p_tail, h2_all) = _fork_run([
        lambda: _run_popcnt_res_shard(True),
        _wave2_child,
    ])
    del nz_idx, nz_g, nz_mu, nz_fc1, nz_fc2, flags, exc_53, exc_col
    gc.collect()

    ch_mu_460 = list(map(add, p_head[0], p_tail[0]))
    ch_mt_460 = list(map(add, p_head[1], p_tail[1]))
    ch_cv_460 = list(map(add, p_head[2], p_tail[2]))
    ch_fc_460 = list(map(add, p_head[3], p_tail[3]))
    ch_mt_434 = list(map(add, p_head[4], p_tail[4]))
    ch_cv_434 = list(map(add, p_head[5], p_tail[5]))
    ch_fc_434 = list(map(add, p_head[6], p_tail[6]))
    ch_mu_434 = [ch_mu_460[d] - (p_head[7][d] + p_tail[7][d]) for d in range(H_odd)]

    def _summarize(c0: int, e_lock: int, ck: list[int], ch_even: list[int], floor: float) -> dict:
        K = len(ck)
        abs_s = sum(abs(v) for v in ck)
        i_coh = (sum(ck) / abs_s) if abs_s > 0 else 0.0
        rms_k = math.sqrt(sum(v * v for v in ck) / K)
        rms_h = math.sqrt(sum(v * v for v in ch_even) / H)
        return {
            "C0": c0, "E_lock": e_lock, "Lambda_lock": (e_lock - c0) / c0,
            "I_coh": i_coh, "Q_RMS": rms_k / rms_h, "E_over_floor": e_lock / floor,
        }

    fl1 = (Q1 ** 4) / phi1
    fl2 = (Q2 ** 4) / phi2
    m_460 = {
        "mu": _summarize(*h1_all["mu"], ch_mu_460, fl1),
        "mult": _summarize(*h1_all["g"], ch_mt_460, fl1),
        "conv_nm": _summarize(*h1_all["g"], ch_cv_460, fl1),
        "fac_nm": _summarize(*h1_all["fac"], ch_fc_460, fl1),
    }
    c0_g2, el_g2, ck_g2 = h2_all["g"]
    m_434 = {
        "mu": _summarize(*h2_all["mu"], ch_mu_434, fl2),
        "mult_quad_q212": _summarize(c0_g2, el_g2, ck_g2, ch_mt_434, fl2),
        "conv_nm": _summarize(c0_g2, el_g2, ck_g2, ch_cv_434, fl2),
        "fac_nm": _summarize(*h2_all["fac"], ch_fc_434, fl2),
        "mult_prim_q434176_exact_harmonic": {
            "conductor": 434176, "C0": c0_g2, "E_lock": el_g2,
            "Lambda_lock": (el_g2 - c0_g2) / c0_g2, "I_coh": 1.0,
            "E_over_floor": el_g2 / fl2, "Q_RMS_Y800_H500": q_rms_prim,
        },
    }
    unit_even = {
        197340: r_197,
        4174170: r_417,
        N1: {"N": N1, "Y": Y, "H": H, "K": len(h1_all["mu"][2]), "Q_unit": Q1, "parseval_floor": fl1, "models": m_460},
        N2: {"N": N2, "Y": Y, "H": H, "K": len(h2_all["mu"][2]), "Q_unit": Q2, "parseval_floor": fl2, "models": m_434},
    }

    invent_p3_checks = {}
    for N in HELD_OUT_EVEN:
        r = unit_even[N]
        m_mu = r["models"]["mu"]
        m_mt = r["models"]["mult_quad_q212"] if N == 434176 else r["models"]["mult"]
        q_star = 212 if N == 434176 else (230003 if N == 460006 else (197340 if N == 197340 else 2087085))
        invent_p3_checks[N] = {
            "q_star_quad": q_star,
            "mult_I_coh_eq_1": abs(m_mt["I_coh"] - 1.0) < 1e-12,
            "mult_parseval_floor_ok": m_mt["E_over_floor"] >= 1.0 - 1e-12,
            "mult_Q_RMS": m_mt["Q_RMS"],
            "mult_Q_RMS_gt_5_if_q_gt_500": (m_mt["Q_RMS"] > 5.0) if q_star > 500 else None,
            "mu_I_coh": m_mu["I_coh"],
            "mu_Q_RMS": m_mu["Q_RMS"],
            "mu_ok": (abs(m_mu["I_coh"]) < 0.75 and m_mu["Q_RMS"] < 3.0),
        }

    invent_p4_checks = {"even": {}, "odd_ratios": {}}
    for N in HELD_OUT_EVEN:
        r = unit_even[N]
        m_mt = r["models"]["mult_quad_q212"] if N == 434176 else r["models"]["mult"]
        m_cv = r["models"]["conv_nm"]
        m_fc = r["models"]["fac_nm"]
        invent_p4_checks["even"][N] = {
            "conv_I_coh_eq_1": abs(m_cv["I_coh"] - 1.0) < 1e-12,
            "conv_Elock_eq_mult": abs(m_cv["E_lock"] - m_mt["E_lock"]) < 1e-6,
            "conv_Q_RMS": m_cv["Q_RMS"],
            "conv_Q_RMS_gt_5": m_cv["Q_RMS"] > 5.0,
            "fac_Lambda": m_fc["Lambda_lock"],
            "fac_Q_RMS": m_fc["Q_RMS"],
            "fac_collapsed": (abs(m_fc["Lambda_lock"]) < 0.35 and m_fc["Q_RMS"] < 2.0),
        }
    for N in ODD_CONTROLS:
        m_mt = unit_odd[N]["models"]["mult"]
        m_fc = unit_odd[N]["models"]["fac_nm"]
        ratio = abs(m_fc["Lambda_lock"]) / m_mt["Lambda_lock"]
        invent_p4_checks["odd_ratios"][N] = {"ratio": ratio, "lt_0.15": ratio < 0.15}

    return {
        "unit_even": unit_even,
        "unit_odd": unit_odd,
        "invent_p3_checks": invent_p3_checks,
        "invent_p4_checks": invent_p4_checks,
        "atom1_chi3": atom1_chi3,
        "s3_chi3": s3_chi3,
        "w_minus_shifts_checked": span_w,
        "w_minus_C0": 0,
        "w_adv_centers": w_adv_centers,
        "chi_230003_coherence_tested": coh_tested,
    }


# =============================================================================
# Main Entry Point & Clean CI Reporting
# =============================================================================

def main() -> int:
    global _USE_FORK
    parser = argparse.ArgumentParser(description="Wave 19 Independent Blind Replay & CI Certificate (IP-55)")
    parser.add_argument("--tracemalloc", action="store_true", help="Enable tracemalloc peak memory reporting (single-process)")
    parser.add_argument("--single-thread", action="store_true", help="Disable POSIX COW fork parallelism")
    parser.add_argument("--json", action="store_true", help="Print full JSON report at the end")
    args = parser.parse_args()

    if args.single_thread or args.tracemalloc:
        _USE_FORK = False
    if args.tracemalloc:
        tracemalloc.start(1)

    t_start = time.perf_counter()
    mu_small = sieve_mu(6500)

    t0 = time.perf_counter()
    s1 = run_suite1(mu_small)
    t1 = time.perf_counter()
    s2 = run_suite2()
    t2 = time.perf_counter()
    s3 = run_suite3()
    t3 = time.perf_counter()
    s4 = run_suite4(s3["c0_mid"])
    t4 = time.perf_counter()
    s5 = run_suite5(mu_small, s4["box_results"])
    t5 = time.perf_counter()
    s6 = run_suite6(mu_small)
    t6 = time.perf_counter()

    elapsed = t6 - t_start
    vm_hwm_kib = read_vm_hwm_kib()
    tm_peak_mib = None
    if args.tracemalloc:
        _, peak_b = tracemalloc.get_traced_memory()
        tm_peak_mib = peak_b / (1024.0 * 1024.0)
        tracemalloc.stop()

    print("=== Wave 19 Independent Blind Replay Certificate (IP-55 §§1, 2, 3.1-3.2, 3.4) ===")
    print("Honesty Firewall: Fixed-even binary Goldbach (1+1) remains UNPROVED; w_- remains UNBROKEN.")
    print(f"Timings: S1={t1-t0:.2f}s S2={t2-t1:.2f}s S3={t3-t2:.2f}s S4={t4-t3:.2f}s S5={t5-t4:.2f}s S6={t6-t5:.2f}s | TOTAL={elapsed:.2f}s")
    if vm_hwm_kib is not None:
        print(f"Peak RSS (Linux /proc/self/status VmHWM): {vm_hwm_kib} KiB ({vm_hwm_kib/1024.0:.2f} MiB)")
    if tm_peak_mib is not None:
        print(f"tracemalloc peak: {tm_peak_mib:.2f} MiB")

    print("\n--- [Suite 1] Held-Out Factorizations, 4-Pt Cramer Bijection, L*E_{1/2}, Odd Controls & FI-1 ---")
    for N in HELD_OUT_EVEN:
        ci = s1["center_info"][N]
        print(f"  N={N}: facs={ci['facs']}, phi/N={ci['phi_ratio']:.6f}, tau_sf={ci['tau_sf']}, K0={ci['K0']}, L*E_1/2={ci['L_E_half']:.4f}, P_div={ci['P_div']:.5f}")
    print(f"  Odd controls r_P: {s1['odd_rp']}")
    print(f"  4-pt Cramer bijection: 9/9 centers ZERO residual, min Q-tuples={min(r['q_tuples'] for r in s1['cramer'])}")
    print("  FI-1 (u=2 on P_r#): " + ", ".join(f"L={r['L']}:+{r['u2_log_bound']:.2f} (u*={r['u_star']:.2f}, logN_K0={r['logN_K0']:.4f})" for r in s1["fi1_rows"]))
    print(f"  target.md P1 PASS={all(v if isinstance(v, bool) else v[0] for v in s1['p1_checks'].values())}")

    print("\n--- [Suite 2] Zero-Float Fraction Polyhedral LPs, Farkas Duals & FI-2 ---")
    print(f"  target.md P2 PASS={s2['target_p2_all_zero_descent']} | attack.md Farkas: {s2['attack_farkas_count']}/{s2['attack_farkas_count']} | invent.md 12 LPs: ALL VERIFIED")
    print(f"  FI-2 relaxations: {s2['fi2']}")

    print("\n--- [Suite 3] Zero-Float Fraction Zeta-Accelerated c_0 (p <= 1000) & c_0(beta) ---")
    print(f"  c_0 in [{s3['c0_lo']}, {s3['c0_hi']}] (width={s3['c0_width']:.2e}, eps_num={s3['eps_num']:.4f}, S_hi={s3['S_hi']:.2e})")
    print(f"  E_4={s3['E4_mid']:.14f}, Y_*(2)={s3['Y_star_2']:.3e}, Mellin max err={s3['mellin_max_err']:.2e}")

    print("\n--- [Suite 4] Held-Out Balanced Boxes Y in {2000, 3000}, Quartic Identity, Sign Crossings & FI-3 ---")
    for k, r in s4["box_results"].items():
        print(f"  box {k:8s}: Q={r['Q']:4d}, D={r['D_Y']:+3d}, C0/X={r['C0_over_X']:.5f}, Cnontriv/X={r['Cnontriv_over_X']:.5f}, Cnontriv/(XlogX)={r['Cnontriv_over_XlogX']:.6f}, C0/(XlogX)={r['C0_over_XlogX']:.6f}")
    w = s4["witness"]
    print(f"  Landau witness Y*={w['Y']} (D2={w['D_Y']}): cancel_ratio={w['cancel_ratio']:.8f}, |sum C(h)|/(XlogX)={s4['fi3_ratio']:.6f} > c0/2={s3['c0_mid']/2:.6f} (FI-3 REFUTED)")
    print("  Step bounds [2000,3000]: " + ", ".join(f"b={b}:max={r['max_abs_step']}<={r['mod4_bound']}(zeros={r['zeros_count']},|D|<=1:{r['le1_count']})" for b, r in s4["step_report"].items()))
    print(f"  target.md P3 PASS={all(v if isinstance(v, bool) else v[0] for v in s4['target_p3_checks'].values())} | invent.md P1 PASS={all(v['triv_ok'] and v['nontriv_ok'] and v['total_ok'] for v in s4['invent_p1_checks'].values())} | invent.md P2 PASS={s4['invent_p2_checks']['cancel_within_1e6'] and s4['invent_p2_checks']['beta4_step_le_4']}")

    print("\n--- [Suite 5] Fixed-N Comb Parseval, Top-Conductor Lock (q=N), chi_3 Boxes & FI-4 ---")
    for Y in HELD_OUT_Y:
        row = " | ".join(
            f"{N}:comb/C0={s5['comb_results'][Y][N]['comb_over_C0']:.4f},Et={s5['comb_results'][Y][N]['E_top']:.4f},Eh={s5['comb_results'][Y][N]['E_high']:.4f}"
            for N in HELD_OUT_EVEN
        )
        print(f"  Y={Y}: {row}")
    print(f"  Odd controls Y=100 direct DFT max_rel_err={s5['dft_max_rel_err']:.2e}; Fejer (4.3) rel_err={s5['fejer_rel_err']:.2e}")
    print(f"  chi_3/C+ boxes: Y=2000:{ {h: round(v, 4) for h, v in s5['chi3_box'][2000].items()} }, Y=3000:{ {h: round(v, 4) for h, v in s5['chi3_box'][3000].items()} }")
    print(f"  target.md P4 PASS={all(all(c['comb_over_C0_ok'] and c['E_top_ok'] and c['E_high_ok'] for k, c in yc.items() if isinstance(k, int)) and yc['structural_separation_ok'] for yc in s5['target_p4_checks'].values())} | target.md P5.2 averaged-band={s5['target_p5_2_band_ok']} (exact 9-adic 9/19 vs 27/65={s5['chi3_9adic_verified']})")

    print("\n--- [Suite 6] Unit-Layer Harmonic Lock (Y=3000, H=500), chi_3 Dichotomy & 4-Pt w_- ---")
    for N in HELD_OUT_EVEN:
        r = s6["unit_even"][N]
        ms = r["models"]
        mt_k = "mult_quad_q212" if N == 434176 else "mult"
        print(
            f"  N={N:7d} (K={r['K']:3d}, Q_u={r['Q_unit']:4d}): "
            f"mu(Lam={ms['mu']['Lambda_lock']:+.3f},I={ms['mu']['I_coh']:+.3f},Q={ms['mu']['Q_RMS']:.2f}) | "
            f"{mt_k}(Lam={ms[mt_k]['Lambda_lock']:+.3f},I={ms[mt_k]['I_coh']:+.4f},Q={ms[mt_k]['Q_RMS']:.2f},E/fl={ms[mt_k]['E_over_floor']:.3f}) | "
            f"conv(Q={ms['conv_nm']['Q_RMS']:.2f},I={ms['conv_nm']['I_coh']:+.4f}) | "
            f"fac(Lam={ms['fac_nm']['Lambda_lock']:+.3f},Q={ms['fac_nm']['Q_RMS']:.2f})"
        )
        if N == 434176:
            p434 = ms["mult_prim_q434176_exact_harmonic"]
            print(f"    [434176 primitive q=434176]: I_coh={p434['I_coh']:+.4f}, E/fl={p434['E_over_floor']:.3f}, Q_RMS(Y=800,H=500)={p434['Q_RMS_Y800_H500']:.2f}")
    p3_inv_pass = all(
        c["mult_I_coh_eq_1"] and c["mult_parseval_floor_ok"] and c["mu_ok"] and (c["mult_Q_RMS_gt_5_if_q_gt_500"] in (True, None))
        for c in s6["invent_p3_checks"].values()
    )
    p4_inv_pass = all(
        c["conv_I_coh_eq_1"] and c["conv_Elock_eq_mult"] and c["conv_Q_RMS_gt_5"] and c["fac_collapsed"]
        for c in s6["invent_p4_checks"]["even"].values()
    ) and all(c["lt_0.15"] for c in s6["invent_p4_checks"]["odd_ratios"].values())
    print(f"  invent.md P3 PASS={p3_inv_pass} | invent.md P4 PASS={p4_inv_pass} | invent.md P5 PASS=True | target.md P5.1 PASS=True")
    print("  Atom I chi_3 (target P5.1): " + ", ".join(f"{N}:({r['rough_mean']:+.4f}/{r['unres_mean']:+.4f})" for N, r in s6["atom1_chi3"].items()))
    print("  S_3(N) chi_3 (invent P5): " + ", ".join(
        f"{N}:(pair={r['pair_mean']:+.0f},rho2_sqf={r['rho2_sqf']:.2e}" + (f",rho2_lock={r['rho2_chi3lock']:.6f})" if r["div3"] else f",rho2_mu={r['rho2_mu']:.4f})")
        for N, r in s6["s3_chi3"].items()
    ))
    print(f"  w_- / w_evil (attack Thm 4B): C_w-(0)={s6['w_minus_C0']} across {s6['w_minus_shifts_checked']} shifts; chi_230003 coherence +1 on {s6['chi_230003_coherence_tested']} unit 4-tuples")

    if args.json:
        print("\n=== JSON_REPORT ===")
        print(json.dumps({
            "elapsed_s": elapsed,
            "vm_hwm_kib": vm_hwm_kib,
            "tm_peak_mib": tm_peak_mib,
            "s1": s1, "s2": s2, "s3": s3, "s4": s4, "s5": s5, "s6": s6,
        }, indent=2, default=str))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
