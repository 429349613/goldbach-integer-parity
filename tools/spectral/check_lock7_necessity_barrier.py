#!/usr/bin/env python3
"""
Finite checks for IP-30. The lower bound from divisibility does not give
a uniform upper bound on the peak. Character tests use the stated moduli only.
The last suite computes constant-only residuals on the actual intervals.
"""
import cmath
import math
import random


def sieve_all(limit):
    spf = [0] * (limit + 1)
    mu = [0] * (limit + 1)
    omega = [0] * (limit + 1)
    Omega = [0] * (limit + 1)
    mu[1] = 1
    primes = []
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
            mu[i] = -1
            omega[i] = 1
            Omega[i] = 1
        for p in primes:
            if p > spf[i] or i * p > limit:
                break
            spf[i * p] = p
            Omega[i * p] = Omega[i] + 1
            if p == spf[i]:
                mu[i * p] = 0
                omega[i * p] = omega[i]
            else:
                mu[i * p] = -mu[i]
                omega[i * p] = omega[i] + 1
    return primes, spf, mu, omega, Omega


def build_swap_pk(N, k_target, spf, mu, omega, Omega, rng, coprime_only=True):
    is_p = lambda x: x >= 2 and spf[x] == x
    U_lo = N // 2 + 1
    Q_del = [q for q in range(U_lo, N) if is_p(q) and is_p(N - q)]
    if N % 2 == 0 and is_p(N // 2):
        Q_del.insert(0, N // 2)  # Separate exceptional point, also counted in K.
    K = len(Q_del)
    cands = []
    for c in range(U_lo, N-1):  # N-c must be composite, not 1.
        if mu[c] != 0 and omega[c] == k_target and Omega[c] == k_target and not is_p(N - c):
            if (not coprime_only) or math.gcd(c, N) == 1:
                cands.append(c)
    assert len(cands) >= K
    rng.shuffle(cands)
    C_add = cands[:K]
    f = [1.0 if is_p(n) else 0.0 for n in range(N)]
    for q in Q_del:
        f[q] = 0.0
    for c in C_add:
        f[c] = 1.0
    assert sum(f[m]*f[N-m] for m in range(1, N)) == 0
    return f, Q_del, C_add


def eval_defects(N, f, spf, mu, primes):
    is_p = lambda x: x >= 2 and spf[x] == x
    L_hi = N // 2
    U_lo = L_hi + 1
    r_f = sum(f[m] * f[N - m] for m in range(2, N - 1))
    B_bool = sum(abs(f[n] * f[n] - f[n]) for n in range(2, N))
    M_mu = sum(f[n] * (1 + mu[n]) for n in range(2, N))
    # Quadratic downward divisibility A_1(f) = sum_{a in L} f(a) sum_{b in U, a|b} f(b)
    A1 = 0.0
    for a in range(2, L_hi + 1):
        if f[a] == 0.0:
            continue
        start = ((U_lo + a - 1) // a) * a
        s = 0.0
        for b in range(start, N, a):
            s += f[b]
        A1 += f[a] * s
    # Peak D_p for p^3 <= N and p^2 <= N.
    max13 = max12 = 0.0
    for p in primes:
        if p**2 > N:
            break
        start = ((U_lo + p - 1) // p) * p
        dp = abs(sum(f[b] for b in range(start, N, p)))
        if dp > max12:
            max12 = dp
        if p**3 <= N and dp > max13:
            max13 = dp
    del_even = -sum(f[a] * ((-1) ** (N - a)) for a in range(2, L_hi + 1))
    return r_f, B_bool, M_mu, A1, max13, max12, del_even


def suite1_exact_identities(primes, spf, mu, omega, Omega):
    print("[1/3] Downward divisibility, mirror averages and Ramanujan checks")
    rng = random.Random(20261225)
    for N in (128, 2018, 2310, 10000):
        f_true = [1.0 if (n >= 2 and spf[n] == n) else 0.0 for n in range(N)]
        _, _, _, A1_T, _, _, _ = eval_defects(N, f_true, spf, mu, primes)
        assert A1_T == 0.0

        # Note: for primorial N=2310, smallest coprime P_3 is 13*17*19 = 4199 > 2310, so test coprime_only on N=2018, 10000!
        cop_ok = N in (2018, 10000)
        f_p3, Q_del, C_add = build_swap_pk(N, 3, spf, mu, omega, Omega, rng, coprime_only=cop_ok)
        K = len(Q_del)
        assert K == sum(f_true[p]*f_true[N-p] for p in range(2,N//2+1))
        assert sum(f_p3) == sum(f_true) and f_p3[N//2] == 0
        _, _, _, A1_p3, _, _, _ = eval_defects(N, f_p3, spf, mu, primes)
        assert abs(A1_p3 - 3.0 * K) < 1e-9

        f_p2, Q_del2, C_add2 = build_swap_pk(N, 2, spf, mu, omega, Omega, rng, coprime_only=cop_ok)
        _, _, _, A1_p2, _, _, _ = eval_defects(N, f_p2, spf, mu, primes)
        assert abs(A1_p2 - 2.0 * len(Q_del2)) < 1e-9
        assert sum(f_p2) == sum(f_true) and f_p2[N//2] == 0

        # Theorem 3 exact non-principal mirror-character identity C_l(delta; N) for primes l nmid N
        U_lo = N // 2  # Include the exceptional deletion in this average.
        delta = [f_p3[n] - f_true[n] for n in range(N)]
        q_set = set(Q_del)
        sum_del = sum(delta[U_lo:N])
        tested_l = 0
        for ell in (3, 5, 7, 11, 13, 17, 19) + ((1021,) if N == 2018 else ()):
            if N % ell == 0:
                continue
            g = 2
            while any(pow(g, (ell - 1) // p, ell) == 1 for p in primes if p < ell and (ell - 1) % p == 0):
                g += 1
            dlog = {}
            cur = 1
            for e in range(ell - 1):
                dlog[cur] = e
                cur = (cur * g) % ell
            c_lhs = 0j
            support = [n for n in range(U_lo, N) if delta[n] and n % ell]
            for j in range(1, ell - 1):
                chi_N_bar = cmath.exp(-2j * math.pi * ((j*dlog[N % ell]) % (ell-1)) / (ell - 1))
                s_chi = 0j
                for n in support:
                    phase = (j*dlog[n % ell]) % (ell-1)
                    s_chi += delta[n] * cmath.exp(2j * math.pi * phase / (ell - 1))
                c_lhs += chi_N_bar * s_chi
            c_lhs /= (ell - 1)
            N_l = sum(1 for c in C_add if (N - c) % ell == 0)
            M_l = sum(1 for c in C_add if c % ell == 0)
            ind_q = 1 if (N - ell) in q_set else 0
            c_rhs = N_l - ind_q + (M_l - int(ell in q_set) - sum_del) / (ell - 1)
            assert abs(c_lhs - c_rhs) < 1e-11
            if ell == 1021:
                assert ell in q_set and c_rhs == -1/1020
                print("  N=2018, ell=1021, corrected C_ell=-1/1020")
            tested_l += 1
        assert tested_l >= 3

        # Ramanujan minor-arc identity: (1/p) sum_{a=1}^{p-1} hat_delta_U(a/p) == D_p(f_p3) - sum_del/p
        for p in (3, 5, 7):
            ram_lhs = 0j
            for a in range(1, p):
                ram_lhs += sum(delta[n] * cmath.exp(2j * math.pi * a * n / p) for n in range(U_lo, N) if delta[n] != 0.0)
            ram_lhs /= p
            dp = sum(f_p3[n] for n in range(U_lo, N) if n % p == 0)
            ram_rhs = dp - sum_del / p
            assert abs(ram_lhs - ram_rhs) < 1e-10
        print(f"  N={N} K={K} A1(P3,P2)={int(A1_p3)},{int(A1_p2)}, R=0, mirror primes={tested_l}")


def suite2_partial_controls(primes, spf, mu, omega, Omega):
    print("[2/3] Two partial substitutions, odd controls and a missing inventory")
    # Odd controls: DelEven strictly flips sign!
    for N_odd in (105, 1001):
        f_t = [1.0 if (n >= 2 and spf[n] == n) else 0.0 for n in range(N_odd)]
        _, B, M, A1, m13, m12, del_ev = eval_defects(N_odd, f_t, spf, mu, primes)
        assert B == 0.0 and M == 0.0 and A1 == 0.0 and m13 == 0.0 and m12 == 0.0 and del_ev < 0.0

    # A rough P2 sample and an untilted, uniformly boosted prime sample.
    N = 10000
    is_p = lambda x: x >= 2 and spf[x] == x
    U_lo = N // 2 + 1
    Q_del = [q for q in range(U_lo, N) if is_p(q) and is_p(N - q)]
    K = len(Q_del)
    P_U = [q for q in range(U_lo, N) if is_p(q)]
    P_U_nonG = [q for q in P_U if not is_p(N - q)]
    # The minimum prime factor is above the cube root.
    cands_p2_rough = [
        c for c in range(U_lo, N-1)
        if mu[c] != 0 and omega[c] == Omega[c] == 2 and spf[c]**3 > N and not is_p(N - c)
    ]
    assert len(cands_p2_rough) >= K
    f_tilt_p2 = [1.0 if is_p(n) else 0.0 for n in range(N)]
    for q in Q_del:
        f_tilt_p2[q] = 0.0
    for c in cands_p2_rough[:K]:
        f_tilt_p2[c] = 1.0
    r2, B2, M2, A1_2, m13_2, m12_2, _ = eval_defects(N, f_tilt_p2, spf, mu, primes)
    assert r2 == 0.0 and B2 == 0.0 and m13_2 == 0.0 and M2 == 2.0 * K and A1_2 == 2.0 * K

    # A constant boost does not implement a character tilt.
    boost = K / len(P_U_nonG)
    f_neg = [1.0 if is_p(n) else 0.0 for n in range(N)]
    for q in Q_del:
        f_neg[q] = 0.0
    for q in P_U_nonG:
        f_neg[q] = 1.0 + boost
    rn, Bn, Mn, A1_n, m13_n, m12_n, _ = eval_defects(N, f_neg, spf, mu, primes)
    assert rn == 0.0 and Mn == 0.0 and A1_n == 0.0 and m13_n == 0.0 and m12_n == 0.0
    cs_lb = K + (K * K) / len(P_U_nonG)
    # Note B_bool = sum |f^2 - f| = K*(0) + len(P_U_nonG)*((1+boost)^2 - (1+boost)) = K*(1 + boost) = cs_lb!
    assert abs(Bn - cs_lb) < 1e-9 and Bn > K
    c3 = sum((f_neg[q]-int(is_p(q))) * (int((q-N)%3==0) - int(q%3!=0)/2)
             for q in range(U_lo, N))
    assert c3 > 80
    print(f"  N={N} K={K}, rough P2 M_mu={int(M2)}, uniform boost C3={c3:.6f}, B={Bn:.6f}")
    n = 30030
    need = sum(is_p(m) and is_p(n-m) for m in range(2, n//2+1))
    pool = sum(bool(mu[x]) and Omega[x]==2 and spf[x]**3 > n and not is_p(n-x)
               for x in range(n//2+1, n-1))
    assert pool < need == 905
    print(f"  N={n} rough P2 (composite reflection only) {pool} < {need}")


def suite3_finite_peaks_and_means(primes, spf, mu, omega, Omega):
    print("[3/3] Sample peaks and projection onto constants only")
    rng = random.Random(777)
    ratios = []
    for N in (2018, 10000, 20002):
        is_p = lambda x: x >= 2 and spf[x] == x
        U_lo = N // 2 + 1
        f_p3, Q_del, _ = build_swap_pk(N, 3, spf, mu, omega, Omega, rng, coprime_only=True)
        f_p2, _, _ = build_swap_pk(N, 2, spf, mu, omega, Omega, rng, coprime_only=True)
        K = len(Q_del)
        _, _, _, _, m13_p3, _, _ = eval_defects(N, f_p3, spf, mu, primes)
        _, _, _, _, _, m12_p2, _ = eval_defects(N, f_p2, spf, mu, primes)
        assert m13_p3 * sum(p**3 <= N for p in primes) >= K
        assert m12_p2 * sum(p**2 <= N for p in primes) >= K
        # The two intervals have lengths N//2 and N//2-1.
        pi_L = sum(1 for n in range(2, N // 2 + 1) if is_p(n))
        pi_U = sum(1 for n in range(U_lo, N) if is_p(n))
        # Exact ||f_L - mean||_2 * ||f_U - mean||_2
        mean_L = pi_L / (N / 2.0)
        mean_U = pi_U / (N // 2 - 1)
        res_energy = math.sqrt(pi_L * (1.0 - mean_L)) * math.sqrt(pi_U * (1.0 - mean_U))
        assert res_energy / K > 2.5
        ratios.append((N, m13_p3, m12_p2, res_energy / K))
    for n, p3, p2, ratio in ratios:
        print(f"  N={n} P3_peak={p3:.0f} P2_peak={p2:.0f} constant-residual/K={ratio:.6f}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    primes, spf, mu, omega, Omega = sieve_all(30030)
    suite1_exact_identities(primes, spf, mu, omega, Omega)
    suite2_partial_controls(primes, spf, mu, omega, Omega)
    suite3_finite_peaks_and_means(primes, spf, mu, omega, Omega)
    print("IP-30 finite checks passed.")
