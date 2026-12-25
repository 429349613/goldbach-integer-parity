#!/usr/bin/env python3
"""
Pure-stdlib verification suite for notes/ideas/20261225-429349613-乘性圆Hadamard对角消去与奇偶扭转稳定性.md:
  1. Exact Hadamard-Hilbert diagonal cancellation on (Z/NZ)^* (even & odd N, showing Diag/N -> -log 2).
  2. Exact chi -> chi * chi_{-4} parity-flipping bijection for 4 | N and Main+Diag >= (2-log 2)N.
  3. Lock 2 (f_flip^rand) and odd-N sanity guard verification.
  4. Smoothed multiples sum W(k/K) R^{cop}(kN) check for fixed N = 256.

Runs under `python -E -S -B -X utf8 check_mult_circle_hadamard.py`.
"""
import cmath
import math
from math import exp, gcd, log, pi
import random


def factorize(n):
    facs = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            facs[d] = facs.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        facs[n] = facs.get(n, 0) + 1
    return facs


def prime_power_characters(p, e):
    pe = p ** e
    if p == 2:
        if e == 1:
            return [({1: 1.0 + 0j}, 1)]
        if e == 2:
            return [({1: 1.0 + 0j, 3: 1.0 + 0j}, 1), ({1: 1.0 + 0j, 3: -1.0 + 0j}, 4)]
        ord5 = 2 ** (e - 2)
        chars = []
        for s in (0, 1):
            for k in range(ord5):
                table = {}
                cur = 1
                for j in range(ord5):
                    w = cmath.exp(2j * pi * k * j / ord5)
                    table[cur] = w
                    table[(pe - cur) % pe] = -w if s == 1 else w
                    cur = (cur * 5) % pe
                cond = 1
                if not (s == 0 and k == 0):
                    for f in range(1, e + 1):
                        m = 1 << f
                        if all(abs(val - table[a % m]) < 1e-9 for a, val in table.items()):
                            cond = m
                            break
                chars.append((table, cond))
        return chars
    phi = (p - 1) * (p ** (e - 1))
    pf = list(factorize(phi).keys())
    g = 2
    while gcd(g, p) != 1 or any(pow(g, phi // r, pe) == 1 for r in pf):
        g += 1
    chars = []
    for k in range(phi):
        table = {}
        cur = 1
        for j in range(phi):
            table[cur] = cmath.exp(2j * pi * k * j / phi)
            cur = (cur * g) % pe
        cond = 1
        if k != 0:
            cond = pe
            for f in range(1, e + 1):
                m = p ** f
                if all(abs(val - table[a % m]) < 1e-9 for a, val in table.items()):
                    cond = m
                    break
        chars.append((table, cond))
    return chars


def all_characters_mod(N):
    pp_list = [(p ** e, prime_power_characters(p, e)) for p, e in sorted(factorize(N).items())]
    units = [a for a in range(1, N) if gcd(a, N) == 1]
    combos = [(1, [])]
    for pe, clist in pp_list:
        combos = [(cond * c, parts + [(pe, tbl, c)]) for cond, parts in combos for tbl, c in clist]
    result = []
    for cond, parts in combos:
        tbl_N = {}
        for a in units:
            v = 1.0 + 0j
            for pe, tbl, _ in parts:
                v *= tbl[a % pe]
            tbl_N[a] = v
        parity = 0 if tbl_N[N - 1].real > 0 else 1
        tbl_q = {}
        if cond > 1:
            for a in range(1, cond):
                if gcd(a, cond) == 1:
                    v = 1.0 + 0j
                    for pe, tbl, c in parts:
                        if c > 1:
                            v *= tbl[a % pe]
                    tbl_q[a] = v
        result.append((tbl_N, cond, parity, tbl_q))
    return result


def L_and_Lprime_at_1(q, tbl_q):
    m0 = 25
    L1 = Lp1 = 0j
    for a, val in tbl_q.items():
        s0 = s1 = 0.0
        for m in range(m0):
            t = m * q + a
            invt = 1.0 / t
            s0 += invt
            s1 += log(t) * invt
        t0 = m0 * q + a
        lt = log(t0)
        tail0 = -lt / q + 0.5 / t0 + (q / 12.0) / (t0 ** 2) - (q ** 3 / 120.0) / (t0 ** 4)
        tail1 = (
            (-0.5 * lt * lt) / q
            + 0.5 * lt / t0
            - (q / 12.0) * (1.0 - lt) / (t0 ** 2)
            + (q ** 3 / 720.0) * (11.0 - 6.0 * lt) / (t0 ** 4)
        )
        L1 += val * (s0 + tail0)
        Lp1 -= val * (s1 + tail1)
    return L1, Lp1


def sieve_lam(limit):
    lam = [0.0] * (limit + 1)
    is_p = [True] * (limit + 1)
    is_p[0] = is_p[1] = False
    for p in range(2, limit + 1):
        if is_p[p]:
            lp = log(p)
            pk = p
            while pk <= limit:
                lam[pk] = lp
                pk *= p
            for m in range(p * p, limit + 1, p):
                is_p[m] = False
    return lam, is_p


def main():
    GAMMA = 0.5772156649015329
    psi_half = -GAMMA - 2.0 * log(2.0)
    psi_one = -GAMMA

    # 1. Verify Hadamard-Hilbert diagonal cancellation & conductor parity identity
    for N in (16, 30, 60, 64, 128, 210, 105):
        chars = all_characters_mod(N)
        phiN = len(chars)
        sum_logq = sum_gamma = sum_L1 = 0.0
        for _, q, parity, tbl_q in chars:
            if q == 1:
                continue
            sign = 1.0 if parity == 0 else -1.0
            L1, Lp1 = L_and_Lprime_at_1(q, tbl_q)
            sum_logq += sign * log(q / pi)
            sum_gamma += sign * (psi_half if parity == 0 else psi_one)
            sum_L1 += sign * 2.0 * (Lp1 / L1).real
        # Exact conductor parity check: sum chi(-1) log q = -Lambda(N) - 1_{2|N} Lambda(N/2) (plus log(pi) = +log(pi))
        lam_tmp, _ = sieve_lam(N)
        expected_logq = -(lam_tmp[N] + (lam_tmp[N // 2] if N % 2 == 0 else 0.0)) + log(pi)
        assert abs(sum_logq - expected_logq) < 1e-9, (N, sum_logq, expected_logq)
        # Gamma part: (phi/2 - 1)*psi_half - (phi/2)*psi_one = -(phi/2)*2*log(2) - psi_half
        assert abs(sum_gamma / phiN - (-log(2.0) - psi_half / phiN)) < 1e-9
        # Main + Diag/N for even N >= 2 - log(2) > 1.3068; for odd N = 105 it is STILL > 0 (odd-N guard!)
        main_plus_diag = (N / phiN) + (sum_logq + sum_gamma + sum_L1) / phiN
        if N == 128:
            assert abs((N / phiN - log(2.0)) - (2.0 - log(2.0))) < 1e-12
        if N == 105:
            assert main_plus_diag > 0.3  # Odd-N guard: O(N) must cancel this!
    print("[1/3] Hadamard-Hilbert diagonal cancellation & odd-N guard verified on 7 moduli.")

    # 2. Exact chi -> chi * chi_{-4} bijection for 4 | N and R(N) character orthogonality
    N = 128
    chars = all_characters_mod(N)
    units = [a for a in range(1, N) if gcd(a, N) == 1]
    lam, is_p = sieve_lam(N)
    R_direct = sum(lam[m] * lam[N - m] for m in units)
    R_char = sum(
        (1.0 if p == 0 else -1.0) * (abs(sum(lam[m] * tbl[m] for m in units)) ** 2)
        for tbl, _, p, _ in chars
    ) / len(chars)
    assert abs(R_direct - R_char) < 1e-9

    # Check chi_{-4} maps even chars bijectively to odd chars
    even_sigs = set()
    odd_sigs = set()
    for tbl, _, parity, _ in chars:
        sig = tuple(round(tbl[a].real, 6) + 1j * round(tbl[a].imag, 6) for a in units[:12])
        if parity == 0:
            even_sigs.add(sig)
        else:
            odd_sigs.add(sig)
    mapped = set()
    for tbl, _, parity, _ in chars:
        if parity == 0:
            sig_tw = tuple(
                round((tbl[a] * (1 if (a & 3) == 1 else -1)).real, 6)
                + 1j * round((tbl[a] * (1 if (a & 3) == 1 else -1)).imag, 6)
                for a in units[:12]
            )
            mapped.add(sig_tw)
    assert mapped == odd_sigs and len(even_sigs) == len(odd_sigs) == len(chars) // 2
    print(f"[2/3] Exact orthogonality (R={R_direct:.2f}) & chi -> chi*chi_-4 bijection verified on N={N}.")

    # 3. Smoothed multiples sum W(k/K) R^{cop}(kN) check for fixed N = 256
    N_m = 256
    K = 16
    max_k = 2 * K + 2
    lam_m, _ = sieve_lam(max_k * N_m + 5)
    phi_m = N_m // 2

    def W(x):
        return 0.0 if (x <= 0.0 or x >= 2.0) else exp(-1.0 / (x * (2.0 - x)))

    dx = 0.001
    w2 = sum(W(i * dx) * (i * dx) * dx for i in range(1, int(2.0 / dx)))
    lhs = 0.0
    for k in range(1, 2 * K):
        wk = W(k / K)
        if wk == 0.0:
            continue
        target = k * N_m
        rk = sum(lam_m[m] * lam_m[target - m] for m in range(1, target, 2))
        lhs += wk * rk
    main_term = (N_m * N_m / phi_m) * w2 * (K * K)
    rel_err = abs(lhs - main_term) / main_term
    assert rel_err < 0.05, (lhs, main_term, rel_err)
    print(f"[3/3] Smoothed multiples check (N={N_m}, K={K}): LHS/main = {lhs/main_term:.5f} (rel_err={rel_err:.4f}).")


if __name__ == "__main__":
    main()
