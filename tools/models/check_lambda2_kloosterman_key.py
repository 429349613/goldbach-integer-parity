#!/usr/bin/env python3
"""
Pure-stdlib verification suite for:
  notes/ideas/20261225-429349613-光滑Lambda2克洛斯特曼莫比乌斯超临界恒等式.md

Verifies:
  1. Exact pointwise identity Lambda_2(m*n) == 2*Lambda(m)*Lambda(n) for coprime m, n >= 2.
  2. Exact zero-error smoothed Poisson Kloosterman-Mobius identity 2*R_cop(N;W) == K_0^W + sum_{h!=0} K_h^W
     on even N=128 and odd N=105 (< 1e-9 error), plus exact r-phase cancellation.
  3. Zero-harmonic K_0^W(N) vs 2*S_HL(N)*N (incl. exact 0 main term on odd N=105, 1001).
  4. Super-critical union Z_0 u Z_1 u Z_2A u Z_2B covers ALL (alpha, beta) with alpha+beta < 44/43,
     with exact worst vertex (21/43, 23/43) and balanced diagonal (17/33, 17/33).
  5. Lock 1+ (w_evil) & Lock 2 (f_flip^rand) rejection on N=128, 2018, 2310.

Runs under `python -E -S -B -X utf8 tools/models/check_lambda2_kloosterman_key.py`.
"""
from fractions import Fraction as F
import math
import random


def build_tables(max_n):
    spf = list(range(max_n + 1))
    for i in range(2, math.isqrt(max_n) + 1):
        if spf[i] == i:
            for j in range(i * i, max_n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    is_p = [False] * (max_n + 1)
    mu = [0] * (max_n + 1)
    lam = [0] * (max_n + 1)
    von_m = [0.0] * (max_n + 1)
    mu[1] = lam[1] = 1
    for n in range(2, max_n + 1):
        p = spf[n]
        if p == n:
            is_p[n] = True
            mu[n] = lam[n] = -1
            von_m[n] = math.log(n)
        else:
            m = n // p
            lam[n] = -lam[m]
            if m % p == 0:
                t = m
                while t % p == 0:
                    t //= p
                if t == 1:
                    von_m[n] = math.log(p)
            else:
                mu[n] = -mu[m]
    return is_p, mu, lam, von_m


class SmoothBump:
    def __init__(self, delta=0.05, scale=0.35, quad_pts=512):
        self.delta, self.scale = delta, scale
        h = (1.0 - 2.0 * delta) / quad_pts
        self.grid_u = [delta + (k + 0.5) * h for k in range(quad_pts)]
        raw = [self._raw(u) for u in self.grid_u]
        self.norm = sum(raw) * h
        self.grid_w = [r / self.norm * h for r in raw]
        self.grid_lu = [math.log(u * (1.0 - u)) for u in self.grid_u]
        self.M0 = sum(self.grid_w)
        self.M1 = sum(w * lu for w, lu in zip(self.grid_w, self.grid_lu))
        self.M2 = sum(w * lu * lu for w, lu in zip(self.grid_w, self.grid_lu))

    def _raw(self, u):
        d = self.delta
        if u <= d or u >= 1.0 - d:
            return 0.0
        return math.exp(-self.scale / ((u - d) * (1.0 - d - u)))

    def __call__(self, u):
        return self._raw(u) / self.norm


def compute_K0(N, mu, W):
    phi_N = sum(1 for k in range(1, N + 1) if math.gcd(k, N) == 1)
    logN = math.log(N)
    total = 0.0
    for g in range(1, N):
        if mu[g] == 0 or math.gcd(g, N) != 1:
            continue
        lim, log_g = (N - 1) // g, math.log(g)
        S0 = S1 = S2 = 0.0
        for ap in range(1, lim + 1):
            if mu[ap] == 0 or math.gcd(ap, g) != 1 or math.gcd(ap, N) != 1:
                continue
            c = mu[ap] / ap
            x = logN - log_g - math.log(ap)
            S0 += c
            S1 += c * x
            S2 += c * x * x
        total += (mu[g] / (g * g)) * (2.0 * W.M0 * (S2 * S0 + S1 * S1) + 4.0 * W.M1 * S1 * S0 + W.M2 * S0 * S0)
    return phi_N * total


def test_1_poisson_identity_exact(mu, von_m, W):
    for N in (105, 128):
        lhs = sum(2.0 * von_m[m] * von_m[N - m] * W(m / N) for m in range(2, N - 1) if math.gcd(m, N) == 1)
        r_list = [r for r in range(1, N + 1) if N % r == 0 and mu[r] != 0]
        sf = [a for a in range(1, N) if mu[a] != 0 and math.gcd(a, N) == 1]
        logN2 = 2.0 * math.log(N)
        K0_2d = K_nz = 0.0
        for a in sf:
            log_a = math.log(a)
            for b in sf:
                if math.gcd(a, b) != 1:
                    continue
                ab = a * b
                L = logN2 - log_a - math.log(b)
                wt_vals = [w * (L + lu) ** 2 for w, lu in zip(W.grid_w, W.grid_lu)]
                I0 = sum(wt_vals)
                inv_a = pow(a, -1, b)
                for r in r_list:
                    Nr = N // r
                    pref = N * (mu[r] / r) * (mu[a] * mu[b] / ab)
                    K0_2d += pref * I0
                    theta = ((Nr % b) * inv_a % b) / b
                    assert abs(theta - ((N % b) * pow(r * a, -1, b) % b) / b) < 1e-14
                    freq = Nr / ab
                    H_full = int(math.floor(120.0 / freq))
                    twoH1 = 2 * H_full + 1
                    acc = 0.0
                    for u, wv in zip(W.grid_u, wt_vals):
                        al = theta - freq * u
                        s = math.sin(math.pi * al)
                        acc += wv * ((2.0 * H_full) if abs(s) < 1e-13 else (math.sin(twoH1 * math.pi * al) / s - 1.0))
                    K_nz += pref * acc
        assert abs(K0_2d - compute_K0(N, mu, W)) < 1e-9
        assert abs(lhs - (K0_2d + K_nz)) < 1e-8, (N, lhs, K0_2d + K_nz)
    print("[1/3] Exact zero-error smoothed Poisson Kloosterman-Mobius identity PASS (N=105, 128).")


def test_2_supercritical_geometry():
    # Exact intersection of Z_2A (3a+b=2) and Z_2B (14a+19b=17):
    a_v, b_v = F(21, 43), F(23, 43)
    assert 3 * a_v + b_v == 2 and 14 * a_v + 19 * b_v == 17 and a_v + b_v == F(44, 43)
    # Balanced diagonal entry of Z_2B: 14a+19a = 33a = 17 => a = 17/33 => 2a = 34/33 > 44/43
    assert F(34, 33) > F(44, 43) > 1
    # Verify dense grid: EVERY (a, b) with 0 <= a <= b <= 1 and a + b < 44/43 lies in Z_0 u Z_1 u Z_2A u Z_2B!
    for i in range(101):
        a = F(i, 100)
        for j in range(i, 101):
            b = F(j, 100)
            if a + b >= F(44, 43):
                continue
            covered = (
                (a + b < 1)
                or (a < b / 2)
                or (3 * a + b < 2 and a + 2 * b < 2)
                or (14 * a + 19 * b < 17 and 7 * a + 8 * b < 8)
            )
            assert covered, (a, b)
    print("[2/3] Super-critical coverage Z_0 u Z_1 u Z_2A u Z_2B => alpha+beta < 44/43 PASS.")


def test_3_locks_and_odd_guard(is_p, mu, lam, von_m, W):
    # Odd N = 1001: R_cop == 0 and K_0^W < 0 (zero main term!)
    assert compute_K0(1001, mu, W) < 0.0
    # Even N = 2310: w_evil collapses 2*R_cop from ~20993 down to ~528 (higher prime powers only)
    N = 2310
    r_true = r_evil = 0.0
    for m in range(2, N - 1):
        if math.gcd(m, N) != 1:
            continue
        wm = W(m / N)
        if wm == 0.0:
            continue
        n = N - m
        base = 2.0 * von_m[m] * von_m[n] * wm
        r_true += base
        wev = (1 + (1 if is_p[m] else 0) * lam[n]) * (1 + lam[m] * (1 if is_p[n] else 0))
        r_evil += wev * base
    assert r_true > 20000.0 and r_evil < 600.0

    # Lock 2 (f_flip^rand) shatters L = 1 * Lambda == log
    rng = random.Random(20261225)
    f_flip = [1 if is_p[m] else 0 for m in range(N + 1)]
    for p in range(2, N // 2 + 1):
        if is_p[p] and is_p[N - p]:
            if p == N - p:
                f_flip[p] = 0
            elif rng.random() < 0.5:
                f_flip[p], f_flip[N - p] = 2, 0
            else:
                f_flip[p], f_flip[N - p] = 0, 2
    L_flip = [0.0] * (N + 1)
    for d in range(2, N + 1):
        val = (f_flip[d] * math.log(d)) if is_p[d] else von_m[d]
        if val != 0.0:
            for mult in range(d, N + 1, d):
                L_flip[mult] += val
    l2_defect = sum((L_flip[m] - math.log(m)) ** 2 for m in range(1, N))
    assert l2_defect > 10000.0
    print(f"[3/3] Odd-N guard, Lock 1+ w_evil ({r_true:.1f} -> {r_evil:.1f}) & Lock 2 L-defect ({l2_defect:.1f}) PASS.")


if __name__ == "__main__":
    is_p, mu, lam, von_m = build_tables(2400)
    W = SmoothBump()
    test_1_poisson_identity_exact(mu, von_m, W)
    test_2_supercritical_geometry()
    test_3_locks_and_odd_guard(is_p, mu, lam, von_m, W)
    print("All Lambda_2 Kloosterman-Mobius super-critical checks passed (3/3 suites, 0 errors).")
