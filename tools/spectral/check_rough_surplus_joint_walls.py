#!/usr/bin/env python3
"""IP-49 Offline Deterministic Verification Script.

Pure Python 3.14 standard library, zero external dependencies, deterministic.
Run: py -3.14 -E -S -B -X utf8 check_rough_surplus_joint_walls.py

Verifies all obstructions and all four audited REJECT refutations of IP-49:
  1. OPTIONAL (O6) T(0.4N, 0.4N) w_- blowup -Theta(L^2).
  2. REJECT #1: Primorial divergence of zeta-RH max(a,b) <= L^2 cutoff (to -199.64 at P_200#).
  3. REJECT #2: Odd-q ||H0_even||^2 / ||H0_odd||^2 is Theta(1/L), NOT O(1/L^2) (up to q=250007),
                plus exact digamma integral = log 2.
  4. REJECT #3: Lock_Leg modulus-q=1 failures (mu(p)=-1, mu*1=delta_1) and exact identity
                R_Leg = R_(w_-) - R_real.
  5. REJECT #4 & Walls: Cross-N phase-blind diagonal wall Fej_K(B) >= ||H||_2^4,
                Target A/B flipA kill & primorial leak, and t_mul=1 wrap-around counterexample
                3 *_1 769 = 259 < 1024 (r=9 true #irr=13, gb=0).
"""
from __future__ import annotations

import cmath
import math
import random
import time

T0 = time.perf_counter()

C2 = 0.6601618158468695739278121100145557784326233602847334133194484233354056423044952771437600314138398679


def sieve(limit: int):
    spf = list(range(limit + 1))
    spf[0] = 0
    if limit >= 1:
        spf[1] = 1
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    mu = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    mu[1] = lam[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        lam[n] = -lam[m]
        mu[n] = 0 if (m % p == 0) else -mu[m]
    primes = [i for i in range(2, limit + 1) if spf[i] == i]
    return spf, mu, lam, primes


def factorize(n: int) -> list[tuple[int, int]]:
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            out.append((d, e))
        d += 1 if d == 2 else 2
    if n > 1:
        out.append((n, 1))
    return out


def S_even(N: int) -> float:
    s = 2.0 * C2
    for p, _ in factorize(N):
        if p > 2:
            s *= (p - 1.0) / (p - 2.0)
    return s


def suite_1_optional_o6_cliff(mu, lam, primes):
    print("[SUITE 1] OPTIONAL (O6) T(0.4N, 0.4N) w_- blowup -Theta(L^2)...", flush=True)
    delta = 0.04
    b_c = math.log(2.0 * (0.5 - delta) / (0.5 + delta))
    c_sqf_all = 1.0
    for p in primes:
        if p > 50000:
            break
        c_sqf_all *= 1.0 - 2.0 / (p * p)
    for N in (4096, 30030, 100000):
        L = math.log(N)
        r_lo = int(N ** (1.0 / 3.0))
        r_hi = int(N ** (0.5 - delta))
        c1 = [1.0] * (N + 1)
        for r in primes:
            if r > r_hi:
                break
            if r > r_lo:
                hr = 1.0 / (1.0 - math.log(r) / L)
                for v in range(r, N + 1, r):
                    c1[v] += hr
        S_N = S_even(N)
        M = S_N * N / (L * L)
        i0 = int(0.4 * N)
        t_real = t_wm = 0.0
        for u in range(i0, N - i0 + 1):
            if mu[u] != 0 and mu[N - u] != 0 and math.gcd(u, N) == 1:
                v = mu[u] * mu[N - u] * c1[N - u]
                t_real += v
                t_wm += (1.0 - lam[u] * lam[N - u]) * v
        C_sqf = c_sqf_all
        for p, _ in factorize(N):
            C_sqf *= (1.0 - 1.0 / p) / (1.0 - 2.0 / (p * p))
        pred = -0.2 * C_sqf * (1.0 + b_c) / S_N
        obs = (t_wm - t_real) / (M * L * L)
        assert abs(obs - pred) < 0.015, f"Mismatch at N={N}: {obs} vs {pred}"
        print(f"  N={N:6d}: dT/(M*L^2)={obs:+.5f} vs theory={pred:+.5f}", flush=True)


def suite_2_reject1_primorial_cutoff(primes):
    print("[SUITE 2] REJECT #1: Primorial divergence of zeta-RH max(a,b) <= L^2 cutoff...", flush=True)
    # 2A. Exact direct rough Liouville sum Phi_lam(2; y) -> 1 - log 2 = +0.30685
    for y in (13, 31, 71, 127, 251):
        lim = y * y
        phi_u2 = 1.0 - sum(1.0 / p for p in primes if y < p <= lim)
        assert abs(phi_u2 - (1.0 - math.log(2.0))) < 0.15
    # 2B. Asymptotic Term A blowup on primorials P_r# at Y1 = L^2 (diverges as -Theta(L^2 / (log L)^2))
    c_sqf_all = 1.0
    for p in primes:
        if p > 50000:
            break
        c_sqf_all *= 1.0 - 2.0 / (p * p)
    vals = []
    log_N = 0.0
    for idx, p_max in enumerate(primes[:200], 1):
        log_N += math.log(p_max)
        if idx in (10, 20, 40, 100, 200):
            S_N = 2.0 * C2
            C_sqf = c_sqf_all
            for p in primes[:idx]:
                if p > 2:
                    S_N *= (p - 1.0) / (p - 2.0)
                C_sqf *= (1.0 - 1.0 / p) / (1.0 - 2.0 / (p * p))
            u_eff = 2.0 * math.log(log_N) / math.log(p_max)
            phi_val = 1.0 - math.log(u_eff)
            term_A = -(C_sqf / S_N) * ((0.5 * log_N - 2.0 * math.log(log_N)) ** 2) * (phi_val ** 2)
            vals.append(term_A)
            print(f"  P_{idx:3d}#: L={log_N:7.2f}, u={u_eff:.3f}, TermA(Y1=L^2)={term_A:+.2f} (vs -1.00)", flush=True)
    assert vals[-1] < -190.0 and all(vals[i] > vals[i + 1] for i in range(len(vals) - 1))


def digamma_c(z: complex) -> complex:
    res = 0j
    while z.real < 14.0:
        res -= 1.0 / z
        z += 1.0
    inv = 1.0 / z
    inv2 = inv * inv
    res += cmath.log(z) - 0.5 * inv
    res -= inv2 * (1 / 12 - inv2 * (1 / 120 - inv2 * (1 / 252 - inv2 * (1 / 240 - inv2 * (1 / 132)))))
    return res


def suite_3_reject2_odd_q_and_digamma(mu):
    print("[SUITE 3] REJECT #2: Odd-q ||H0_even||^2/||H0_odd||^2 is Theta(1/L), plus digamma=log 2...", flush=True)
    eps = 0.0005
    rl2 = []
    for q in (293, 509, 2003, 10007, 40009, 100003, 250007):
        Lq = math.log(q)
        Zq = q ** (0.5 + eps)
        z_int = int(Zq)
        H0 = [0.0] * q
        logZ = math.log(Zq)
        invL = 1.0 / Lq
        for d in range(z_int + 1, q):
            md = mu[d]
            if md == 0:
                continue
            val = md * (math.log(d) - logZ) * invL
            for x in range(d, q, d):
                H0[x] += val
        l2_od = sum(H0[x] * H0[x] for x in range(3, q, 2))
        l2_ev = sum(H0[x] * H0[x] for x in range(2, q, 2))
        rat = l2_ev / l2_od
        rl2.append(rat * Lq * Lq)
        print(
            f"  q={q:6d}: ||Hev||^2/(q/L^2)={l2_ev/(q/(Lq*Lq)):.4f}, "
            f"ratio*L={rat*Lq:.4f}, ratio*L^2={rat*Lq*Lq:.4f} (grows)",
            flush=True,
        )
    assert all(rl2[i] < rl2[i + 1] for i in range(len(rl2) - 1))
    assert rl2[-1] > 1.45 * rl2[0]

    # Digamma identity & closed-form integral = log 2
    max_err = max(
        abs((digamma_c(complex(0.75, 0.5 * t)).real - digamma_c(complex(0.25, 0.5 * t)).real) / (2 * math.pi)
            - 0.5 / math.cosh(math.pi * t))
        for t in [k * 0.1 for k in range(51)]
    )
    assert max_err < 1e-13
    n_g = 4000
    a_g, b_g = -20.0, 20.0
    hg = (b_g - a_g) / n_g
    c_dig = 0.5 * sum(
        (0.5 if j in (0, n_g) else 1.0) * hg / ((0.25 + (a_g + j * hg) ** 2) * 2.0 * math.cosh(math.pi * (a_g + j * hg)))
        for j in range(n_g + 1)
    )
    assert abs(c_dig - math.log(2.0)) < 1e-11
    print(f"  Digamma identity max_err={max_err:.2e}, integral={c_dig:.10f} (log 2={math.log(2):.10f})", flush=True)


def suite_4_reject3_lock_leg(spf, mu, lam, primes):
    print("[SUITE 4] REJECT #3: Lock_Leg modulus q=1 failures & exact R_Leg = R_(w_-) - R_real...", flush=True)
    p0 = 14947
    assert p0 % 8 == 3 and spf[p0] == p0
    N = 2 * p0

    def leg(a: int) -> int:
        a %= p0
        if a == 0:
            return 0
        return 1 if pow(a, (p0 - 1) // 2, p0) == 1 else -1

    # Check q=1 failures: mu(p) = -1 violated on ~50% of primes; (1 * f_Leg) sum != 1!
    pos_p = neg_p = 0
    for p in primes:
        if p >= N:
            break
        if p == p0:
            continue
        if leg(p) == 1:
            pos_p += 1
        else:
            neg_p += 1
    assert abs(pos_p - neg_p) < 100 and pos_p > 1500

    conv_sum = 0
    for d in range(1, N):
        if mu[d] != 0:
            fd = leg(d)
            if fd != 0:
                conv_sum += fd * ((N - 1) // d)
    assert abs(conv_sum) > 1000, f"Expected massive failure of mu*1=delta_1, got {conv_sum}"

    # Verify exact identity at H = 12 <= Q_0 (where leg(q) = -1 = mu(q) for all primes q <= 12)
    for q in (2, 3, 5, 7, 11):
        assert leg(q) == -1
    H = 12
    Z = N / H
    z_int = int(Z)
    L = math.log(N)
    logZ = math.log(Z)
    invL = 1.0 / L
    F_mu = [0.0] * N
    F_leg = [0.0] * N
    for u in range(z_int + 1, N):
        if mu[u] == 0 or math.gcd(u, N) != 1:
            continue
        wu = (math.log(u) - logZ) * invL
        vm = mu[u] * wu
        vl = leg(u) * wu
        for x in range(u, N, u):
            if math.gcd(x, N) == 1:
                F_mu[x] += vm
                F_leg[x] += vl
    M = S_even(N) * N / (L * L)
    r_real = sum(F_mu[x] * F_mu[N - x] for x in range(1, N) if math.gcd(x, N) == 1) / M
    r_wm = sum((1.0 - lam[x] * lam[N - x]) * F_mu[x] * F_mu[N - x] for x in range(1, N) if math.gcd(x, N) == 1) / M
    r_leg = sum(F_leg[x] * F_leg[N - x] for x in range(1, N) if math.gcd(x, N) == 1) / M
    err_exact = abs(r_leg - (r_wm - r_real))
    assert err_exact < 1e-13 and abs(r_real) > 1e-3
    print(
        f"  p0={p0}, N={N}: f_Leg(p)=+1 on {pos_p} primes (vs -1 on {neg_p}), "
        f"sum(1*f_Leg)={conv_sum} (vs true 1), |R_Leg-(R_w--R_real)|={err_exact:.2e}",
        flush=True,
    )


def fft(a: list[complex], invert: bool = False) -> list[complex]:
    n = len(a)
    res = list(a)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            res[i], res[j] = res[j], res[i]
    length = 2
    while length <= n:
        ang = 2.0 * math.pi / length * (-1.0 if invert else 1.0)
        wlen = cmath.exp(1j * ang)
        half = length >> 1
        for i in range(0, n, length):
            w = 1.0 + 0j
            for k in range(half):
                u = res[i + k]
                v = res[i + k + half] * w
                res[i + k] = u + v
                res[i + k + half] = u - v
                w *= wlen
        length <<= 1
    if invert:
        inv_n = 1.0 / n
        res = [x * inv_n for x in res]
    return res


def suite_5_reject4_phase_blind_targetA_and_tmul1(spf, mu, lam):
    print("[SUITE 5] Phase-blind Fej_K(B)>=||H||^4, Target A flipA/primorial & t_mul=1 wrap-around...", flush=True)
    # 5A. Exact ZFC Cross-N Phase-Blind Diagonal Wall Fej_K(B) >= ||H||_2^4
    for X in (1024, 4096):
        L_fft = 2 * X
        Z = int(X ** (1.0 / 3.0))
        H = [0.0] * L_fft
        for y in range(2, X):
            p = spf[y]
            tmp = y
            while tmp % p == 0:
                tmp //= p
            if tmp == 1:
                H[y] = math.log(p)
        for d in range(1, Z + 1):
            md = mu[d]
            if md != 0:
                val = md * math.log(Z / d)
                for y in range(d, X, d):
                    H[y] -= val
        l2_4 = (sum(v * v for v in H)) ** 2
        Hhat = fft([complex(v, 0.0) for v in H], invert=False)
        pow2 = [abs(z) ** 2 for z in Hhat]
        K = 64
        fej_B = 0.0
        for k in range(-K + 1, K):
            wt = (1.0 - abs(k) / K) / K
            Bk = sum(pow2[r] * pow2[(r - k) % L_fft] for r in range(L_fft)) / L_fft
            fej_B += wt * Bk
        ratio = fej_B / l2_4
        assert ratio >= 1.0 - 1e-12
        print(f"  Phase-blind wall X={X:4d}: Fej_64(B) / ||H||_2^4 = {ratio:.4f} >= 1.0000", flush=True)

    # 5B. Target A flipA kill & primorial leak at H = 25
    H_cut = 25
    for N in (4096, 30030):
        L = math.log(N)
        M = S_even(N) * N / (L * L)
        ZA = N / H_cut
        ZB = N ** 0.5005
        cop = [math.gcd(x, N) == 1 for x in range(N)]

        def build_FA(Zv):
            F1 = [0.0] * N
            logZ = math.log(Zv)
            invL = 1.0 / L
            for u in range(int(Zv) + 1, N):
                if mu[u] != 0 and cop[u]:
                    v1 = mu[u] * (math.log(u) - logZ) * invL
                    for x in range(u, N, u):
                        if cop[x]:
                            F1[x] += v1
            return F1

        FA = build_FA(ZA)
        FB = build_FA(ZB)
        # Version A f_flip: flip one prime in every Goldbach pair (p, N-p)
        rng = random.Random(42)
        ff = [1 if spf[x] == x else 0 for x in range(N)]
        for p in range(3, N // 2):
            if spf[p] == p and spf[N - p] == N - p:
                if rng.random() < 0.5:
                    ff[p], ff[N - p] = 2, 0
                else:
                    ff[p], ff[N - p] = 0, 2
        if spf[N // 2] == N // 2:
            ff[N // 2] = 0
        # Perturbed FA_flipA = FA - (ff - 1_P) * log(p)/L on primes
        FA_flA = list(FA)
        for p in range(3, N):
            if spf[p] == p and cop[p]:
                FA_flA[p] -= (ff[p] - 1) * (math.log(p) / L)
        full_wm = sum((1.0 - lam[x] * lam[N - x]) * FB[x] * FB[N - x] for x in range(1, N) if cop[x]) / M
        ra_wm = sum((1.0 - lam[x] * lam[N - x]) * FA[x] * FA[N - x] for x in range(1, N) if cop[x]) / M
        ra_flA = sum(FA_flA[x] * FA_flA[N - x] for x in range(1, N) if cop[x]) / M
        rb_wm = full_wm - ra_wm
        assert ra_flA < -0.90, f"Expected flipA kill on Target A, got {ra_flA}"
        assert rb_wm < -0.15, f"Expected substantial Target B w_- leak, got {rb_wm}"
        print(f"  Target A/B N={N:5d} (H=25): A_w-={ra_wm:+.4f}, A_flipA={ra_flA:+.4f}, B_w-={rb_wm:+.4f} (Full={full_wm:+.4f})", flush=True)

    # 5C. t_mul = 1 carry-save wrap-around counterexample at r = 9 (N = 1024)
    def mul_t1(a: int, b: int) -> int:
        S = [0] * (a.bit_length() + b.bit_length() + 3)
        tb = b
        sh = 0
        while tb:
            if tb & 1:
                ta = a
                pos = sh
                while ta:
                    if ta & 1:
                        S[pos] += 1
                    ta >>= 1
                    pos += 1
            tb >>= 1
            sh += 1
        nS = [0] * (len(S) + 1)
        for j, val in enumerate(S):
            nS[j] += val & 1
            nS[j + 1] += val >> 1
        out = 0
        for j, val in enumerate(nS):
            if val & 1:
                out |= 1 << j
        return out

    assert mul_t1(3, 769) == 259 < 1024
    # Full scan of odd composites in [3, 1023] under t_mul = 1
    N_pow = 1024
    comp = [False] * N_pow
    for u in range(3, N_pow, 2):
        for v in range(3, N_pow, 2):
            prod = mul_t1(u, v)
            if prod < N_pow:
                comp[prod] = True
    irrs = [x for x in range(3, N_pow, 2) if not comp[x]]
    irr_set = set(irrs)
    gb = sum(1 for x in irrs if (N_pow - x) in irr_set)
    assert len(irrs) == 13 and gb == 0, f"Unexpected r=9 true scan: #irr={len(irrs)}, gb={gb}"
    print(f"  t_mul=1 wrap-around at r=9 (N=1024): 3 *_1 769 = 259 < 1024; true full scan #irr={len(irrs)}, gb={gb}", flush=True)


def main():
    spf, mu, lam, primes = sieve(260000)
    suite_1_optional_o6_cliff(mu, lam, primes)
    suite_2_reject1_primorial_cutoff(primes)
    suite_3_reject2_odd_q_and_digamma(mu)
    suite_4_reject3_lock_leg(spf, mu, lam, primes)
    suite_5_reject4_phase_blind_targetA_and_tmul1(spf, mu, lam)
    print(f"\nALL 5 IP-49 OBSTRUCTION VERIFICATION SUITES PASSED in {time.perf_counter() - T0:.2f}s.", flush=True)


if __name__ == "__main__":
    main()
