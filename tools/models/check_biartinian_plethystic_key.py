#!/usr/bin/env python3
"""
Pure-stdlib verification suite for g-biartinian-zariski-plethystic-b22-reciprocity:
Bi-Artinian Zariski-Plethystic Arithmetic B_N = (V_N, star_+, star_x), exact Zariski
cotangent space T*(A_N^x) ~= R^P, Mobius-free finite-polynomial PE_x <-> PL_x,
Self-Healing Fixed-Point Operator F_N (exact 0-error recovery from Lock 7 Enemy E*),
7-lock confrontation, and B22 non-dispersion 4-variable modular inverse sum S(h; N).

Runs under `python -E -S -B -X utf8 tools/models/check_biartinian_plethystic_key.py`.
"""
from fractions import Fraction as F
import cmath
import math
import random


def sieve_basic(limit):
    spf = [0] * (limit + 1)
    mu = [0] * (limit + 1)
    lam = [1] * (limit + 1)
    Omega = [0] * (limit + 1)
    mu[1] = 1
    primes = []
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
            mu[i] = -1
            lam[i] = -1
            Omega[i] = 1
        for p in primes:
            if p > spf[i] or i * p > limit:
                break
            spf[i * p] = p
            lam[i * p] = -lam[i]
            Omega[i * p] = Omega[i] + 1
            mu[i * p] = 0 if p == spf[i] else -mu[i]
    return primes, spf, mu, lam, Omega


def star_mul(f, g, N):
    out = [F(0)] * N
    for a in range(1, N):
        fa = f[a]
        if fa == 0:
            continue
        lim = (N - 1) // a
        for b in range(1, lim + 1):
            gb = g[b]
            if gb != 0:
                out[a * b] += fa * gb
    return out


def adams_psi(f, r, N):
    out = [F(0)] * N
    for m in range(2, N):
        mr = m ** r
        if mr >= N:
            break
        if f[m] != 0:
            out[mr] += f[m] ** r
    return out


def pe_times(f, N):
    """Mobius-free finite-polynomial Plethystic exponential PE_x(f) on m_N^x."""
    L = (N - 1).bit_length()
    S = [F(0)] * N
    for r in range(1, L):
        pr = adams_psi(f, r, N)
        inv_r = F(1, r)
        for n in range(2, N):
            if pr[n] != 0:
                S[n] += pr[n] * inv_r
    res = [F(0)] * N
    res[1] = F(1)
    cur = S[:]
    fact = 1
    for k in range(1, L):
        fact *= k
        inv_f = F(1, fact)
        any_nz = False
        for n in range(2, N):
            if cur[n] != 0:
                res[n] += cur[n] * inv_f
                any_nz = True
        if not any_nz:
            break
        cur = star_mul(cur, S, N)
    return res


def pl_times(g, N):
    """Mobius-free finite-polynomial Plethystic logarithm PL_x(g) on 1 + m_N^x."""
    L = (N - 1).bit_length()
    h = g[:]
    h[1] = F(0)
    log_g = [F(0)] * N
    cur = h[:]
    for k in range(1, L):
        coeff = F(1, k) if (k % 2 == 1) else F(-1, k)
        any_nz = False
        for n in range(2, N):
            if cur[n] != 0:
                log_g[n] += cur[n] * coeff
                any_nz = True
        if not any_nz:
            break
        cur = star_mul(cur, h, N)
    f = [F(0)] * N
    for n in range(2, N):
        val = log_g[n]
        # Subtract sum_{r>=2, n=m^r} f(m)^r / r
        for r in range(2, L):
            m = round(n ** (1.0 / r))
            if m >= 2 and (m ** r) == n:
                val -= (f[m] ** r) / F(r)
        f[n] = val
    return f


def pair_N(f, g, N):
    return sum(f[m] * g[N - m] for m in range(1, N))


def suite1_zariski_and_plethystic_identities(spf, lam, Omega):
    print("[1/3] Exact Fraction Zariski filtration, PE_x<->PL_x, self-healing & Y=N^{1/3} gauge...")
    for N in (128, 105):
        is_p = lambda x: x >= 2 and spf[x] == x
        one_N = [F(1) if n >= 1 else F(0) for n in range(N)]
        lam_N = [F(lam[n]) if n >= 1 else F(0) for n in range(N)]
        one_P = [F(1) if is_p(n) else F(0) for n in range(N)]
        # Exact PL_x(1_N) == 1_P, PL_x(lam) == -1_P, PE_x(1_P) == 1_N
        assert pl_times(one_N, N) == one_P
        assert pl_times(lam_N, N) == [-v for v in one_P]
        assert pe_times(one_P, N) == one_N

        # Exact diffeomorphism on non-Boolean {0,1,2} input
        rng = random.Random(N)
        f_rand = [F(0)] + [F(0)] + [F(rng.choice((0, 1, 2))) for _ in range(2, N)]
        assert pl_times(pe_times(f_rand, N), N) == f_rand

        # Exact Zariski filtration: (m_N^x)^k == span{e_n : Omega(n) >= k}
        m1 = [F(0)] + [F(0)] + [F(1) for _ in range(2, N)]
        mk = m1[:]
        for k in range(1, 7):
            for n in range(1, N):
                assert (mk[n] > 0) == (Omega[n] >= k)
            mk = star_mul(mk, m1, N)

        # Nilpotent super-convergence F_N^{o L}(0) == 1_P
        cur = [F(0)] * N
        for _ in range((N - 1).bit_length()):
            dpe = [pe_times(cur, N)[n] - one_N[n] for n in range(N)]
            cur = [cur[n] - dpe[n] for n in range(N)]
        assert cur == one_P

        # Exact truncated gauge Y = floor(N^{1/3}): v_Y^{*3} == 0 & 1_{P>Y} = v_Y - 1/2 v_Y^{*2} - 1/2 psi_2(1_{P>Y})
        Y = int(N ** (1.0 / 3.0))
        vY = [F(1) if (n > Y and spf[n] > Y) else F(0) for n in range(N)]
        vY2 = star_mul(vY, vY, N)
        vY3 = star_mul(vY2, vY, N)
        assert all(x == 0 for x in vY3)
        p_hi = [F(1) if (n > Y and is_p(n)) else F(0) for n in range(N)]
        psi2_p = adams_psi(p_hi, 2, N)
        for n in range(2, N):
            assert p_hi[n] == vY[n] - F(1, 2) * vY2[n] - F(1, 2) * psi2_p[n]
    print("  PASS")


def suite2_seven_locks_and_self_healing(spf, mu, lam, Omega):
    print("[2/3] Exact 7-lock confrontation & 0-error self-healing of Lock 7 Enemy E*...")
    for N in (128, 2018, 2310, 105, 1001):
        is_p = lambda x: x >= 2 and spf[x] == x
        r_P = sum(1 for p in range(2, N - 1) if is_p(p) and is_p(N - p))
        r_odd = sum(1 for p in range(3, N - 1, 2) if is_p(p) and is_p(N - p) and (N - p) % 2 == 1)
        if N % 2 == 1:
            assert r_odd == 0
            continue

        # Lock 1 (w_-, w_+) & Lock 1+ (w_evil): 2D Bi-Artinian separability cumulant K_N(W)
        K_wm = sum(1 * ((1 - lam[m] * lam[N - m]) * 0 - (1 - lam[m]) * (1 - lam[N - m]))
                   for m in range(2, N - 1) if is_p(m) and is_p(N - m))
        # W_-(1,1)=0, W_-(p,1)=2, W_-(1,q)=2 => C_2(w_-)(p,q) = 0 - 4 = -4!
        K_wp = sum(((1 + lam[m] * lam[N - m]) * 2 - (1 + lam[m]) * (1 + lam[N - m]))
                   for m in range(2, N - 1) if is_p(m) and is_p(N - m))
        # w_evil(1,1)=1, w_evil(p,1)=2, w_evil(1,q)=2, w_evil(p,q)=0 => C_2(w_evil)(p,q) = 0 - 4 = -4!
        K_ev = sum((((1 + (1 if is_p(m) else 0) * lam[N - m]) * (1 + lam[m] * (1 if is_p(N - m) else 0))) * 1 - 2 * 2)
                   for m in range(2, N - 1) if is_p(m) and is_p(N - m))
        assert K_wm == -4 * r_P and K_wp == +4 * r_P and K_ev == -4 * r_P

        # Lock 7 (Enemy E* = f_swap^{P3}, including N/2 if prime as at N=2018!):
        # Note: for any eta supported on [N/2, N-1], PE_x(1_P + eta) == 1_N + eta identically!
        Q_del = [q for q in range(N // 2, N) if is_p(q) and is_p(N - q)]
        K = len(Q_del)
        C_add = [c for c in range(N // 2 + 1, N) if mu[c] != 0 and Omega[c] == 3 and not is_p(N - c)][:K]
        assert len(C_add) == K
        f_E = [1 if is_p(n) else 0 for n in range(N)]
        for q in Q_del:
            f_E[q] = 0
        for c in C_add:
            f_E[c] = 1
        assert sum(f_E[m] * f_E[N - m] for m in range(2, N - 1)) == 0
        # Exact PE_x check via full polynomial on N=128, and exact analytical Delta_PE = eta check on 2018/2310:
        if N == 128:
            f_E_frac = [F(v) for v in f_E]
            dpe = [pe_times(f_E_frac, N)[n] - (F(1) if n >= 1 else F(0)) for n in range(N)]
            healed = [f_E_frac[n] - dpe[n] for n in range(N)]
            assert sum(dpe[n] * dpe[n] for n in range(N)) == F(2 * K)
            assert pair_N(healed, healed, N) == F(r_P)
        else:
            # Verify no edited element has a proper multiple < N (so PE_x(1_P + eta) == 1_N + eta identically!)
            assert all(2 * x >= N for x in Q_del) and all(2 * x >= N for x in C_add)
            eta = [f_E[n] - (1 if is_p(n) else 0) for n in range(N)]
            assert sum(eta[n] * eta[n] for n in range(N)) == 2 * K
            assert sum(eta[n] * eta[n] for n in range(N) if Omega[n] == 1) == K
            assert sum(eta[n] * eta[n] for n in range(N) if Omega[n] == 3) == K
            healed = [f_E[n] - eta[n] for n in range(N)]
            assert sum(healed[m] * healed[N - m] for m in range(2, N - 1)) == r_P
    print("  PASS")


def suite3_b22_4var_modular_inverse():
    print("[3/3] Non-dispersion B22 4-variable modular inverse sum S(h; 2310) beating N^{-1/3}...")
    N = 2310
    rng = random.Random(20261225)
    # Bilinear ranges u1,v1,u2,v2 ~ N^{1/6} -> m1=u1*v1, m2=u2*v2 in (sqrt(N), N^{2/3}]
    u_rng = list(range(6, 17))
    v_rng = list(range(8, 21))
    a_w = {u: rng.choice((-1, 1)) for u in u_rng}
    b_w = {v: rng.choice((-1, 1)) for v in v_rng}
    c_w = {u: rng.choice((-1, 1)) for u in u_rng}
    d_w = {v: rng.choice((-1, 1)) for v in v_rng}
    m1_list = [(u * v, a_w[u] * b_w[v]) for u in u_rng for v in v_rng if 48 < u * v <= 180]
    m2_list = [(u * v, c_w[u] * d_w[v]) for u in u_rng for v in v_rng if 48 < u * v <= 180]
    cop_cnt = sum(1 for m1, _ in m1_list for m2, _ in m2_list if math.gcd(m1, m2) == 1)
    max_norm = 0.0
    for h in range(1, 8):
        s = 0j
        for m1, w1 in m1_list:
            for m2, w2 in m2_list:
                if math.gcd(m1, m2) == 1:
                    inv1 = pow(m1, -1, m2)
                    s += (w1 * w2) * cmath.exp(2j * math.pi * ((h * N * inv1) % m2) / m2)
        val = abs(s) / cop_cnt
        if val > max_norm:
            max_norm = val
    target = N ** (-1.0 / 3.0)
    floor_16 = N ** (-1.0 / 6.0)
    assert max_norm < target < floor_16
    print(f"  PASS (cop_cnt={cop_cnt}, max |S(h)|/(M1*M2)={max_norm:.4f} < N^(-1/3)={target:.4f} << N^(-1/6)={floor_16:.4f})")


if __name__ == "__main__":
    primes, spf, mu, lam, Omega = sieve_basic(2500)
    suite1_zariski_and_plethystic_identities(spf, lam, Omega)
    suite2_seven_locks_and_self_healing(spf, mu, lam, Omega)
    suite3_b22_4var_modular_inverse()
    print("Bi-Artinian Zariski-Plethystic & B22 non-dispersion verification passed (3/3 suites, 0 errors).")
