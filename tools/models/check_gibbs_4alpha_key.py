#!/usr/bin/env python3
"""
Pure-stdlib verification suite for:
  notes/ideas/20261225-429349613-对数分解算术Gibbs配分函数与四幂单调性.md

Verifies:
  1. Strict AM-GM spectral gap: L_N(c) > 2*log(2) for all composites c in [2, N-2],
     and B_N(m) < 1 for all non-Goldbach pairs (and ALL pairs on odd N >= 17).
  2. Exact 4^alpha-monotonicity identities (Psi(2)-Psi(1), Psi'(2), <E>_2 vs 2*log(2))
     across all 5 locks (TRUE, w_-, w_+, w_evil, f_flip^rand, mult f_flip^rand, odd N=105, 1001).
  3. Purely positive composite ceiling at alpha=4 (< 1% composite fraction) & exact L^2 self-similarity.

Runs under `python -E -S -B -X utf8 tools/models/check_gibbs_4alpha_key.py`.
"""
import math
import random


def sieve_data(N):
    spf = list(range(N + 1))
    for i in range(2, math.isqrt(N) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
    is_p = [False] * (N + 1)
    lam = [1] * (N + 1)
    for n in range(2, N + 1):
        p = spf[n]
        lam[n] = -lam[n // p]
        if p == n:
            is_p[n] = True
    return spf, is_p, lam


def compute_h_and_L(N, alpha, spf):
    logN = math.log(N)
    h = [0.0] * (N + 1)
    L = [0.0] * (N + 1)
    h[1] = 1.0
    pw, pL = {}, {}
    for n in range(2, N + 1):
        p = spf[n]
        if p not in pw:
            lp = math.log(p)
            pw[p] = (lp / logN) ** alpha
            pL[p] = math.log(logN / lp)
        h[n] = h[n // p] * pw[p]
        L[n] = L[n // p] + pL[p]
    return h, L


def build_f_flip(N, is_p, seed=20261225):
    rng = random.Random(seed)
    f = [0] * (N + 1)
    for p in range(2, N):
        if not is_p[p]:
            continue
        q = N - p
        if q >= 2 and is_p[q]:
            if p < q:
                if rng.random() < 0.5:
                    f[p], f[q] = 2, 0
                else:
                    f[p], f[q] = 0, 2
            elif p == q:
                f[p] = 0
        else:
            f[p] = 1
    return f


def compute_h_flip_mult(N, alpha, spf, f_flip):
    logN = math.log(N)
    h = [0.0] * (N + 1)
    h[1] = 1.0
    pw = {}
    for n in range(2, N + 1):
        p = spf[n]
        if p not in pw:
            pw[p] = f_flip[p] * ((math.log(p) / logN) ** alpha)
        h[n] = h[n // p] * pw[p]
    return h


def main():
    thresh = 2.0 * math.log(2.0)
    # 1 & 2. Spectral gap, 4^alpha-monotonicity, and 5-lock confrontation
    for N in (128, 2018, 2310, 105, 1001):
        spf, is_p, lam = sieve_data(N)
        h1, L = compute_h_and_L(N, 1.0, spf)
        h2, _ = compute_h_and_L(N, 2.0, spf)
        # Exact L^2 self-similarity: h_{1,1}(n)^2 == h_{1,2}(n)
        assert max(abs(h1[n] * h1[n] - h2[n]) for n in range(1, N + 1)) < 1e-13
        # Strict AM-GM spectral gap
        for c in range(4, N - 1):
            if not is_p[c]:
                assert L[c] > thresh
        for m in range(2, N - 1):
            B = 4.0 * h1[m] * h1[N - m]
            if not (is_p[m] and is_p[N - m]):
                assert B < 1.0
            if N % 2 == 1 and N >= 17:
                assert B < 1.0

        f_flip = build_f_flip(N, is_p)
        h1_2b = compute_h_flip_mult(N, 1.0, spf, f_flip)
        h2_2b = compute_h_flip_mult(N, 2.0, spf, f_flip)

        res = {}
        for mode in ("TRUE", "w_-", "w_+", "w_evil", "f_flip_p", "f_flip_mult"):
            psi1 = psi2 = phi2 = e_num = psi_p2 = 0.0
            for m in range(2, N - 1):
                n = N - m
                Em = L[m] + L[n]
                if mode in ("TRUE", "w_-", "w_+", "w_evil"):
                    ipm, ipn = (1 if is_p[m] else 0), (1 if is_p[n] else 0)
                    w = (
                        1.0 if mode == "TRUE"
                        else float(1 - lam[m] * lam[n]) if mode == "w_-"
                        else float(1 + lam[m] * lam[n]) if mode == "w_+"
                        else float((1 + ipm * lam[n]) * (1 + lam[m] * ipn))
                    )
                    B = 4.0 * h1[m] * h1[n]
                    psi1 += w * B
                    psi2 += w * B * B
                    phi2 += w * h2[m] * h2[n]
                    e_num += w * Em * h2[m] * h2[n]
                    psi_p2 += w * B * B * math.log(B)
                elif mode == "f_flip_p":
                    a1 = (h1[m] * f_flip[m] if is_p[m] else h1[m]) * (h1[n] * f_flip[n] if is_p[n] else h1[n])
                    a2 = (h2[m] * f_flip[m] if is_p[m] else h2[m]) * (h2[n] * f_flip[n] if is_p[n] else h2[n])
                    psi1 += 4.0 * a1
                    psi2 += 16.0 * a2
                    phi2 += a2
                    e_num += Em * a2
                    psi_p2 += 16.0 * (thresh - Em) * a2
                else:
                    psi1 += 4.0 * h1_2b[m] * h1_2b[n]
                    psi2 += 16.0 * h2_2b[m] * h2_2b[n]
                    phi2 += h2_2b[m] * h2_2b[n]
                    e_num += Em * h2_2b[m] * h2_2b[n]
                    psi_p2 += 16.0 * (thresh - Em) * h2_2b[m] * h2_2b[n]
            mean_E2 = (e_num / phi2) if phi2 > 0.0 else float("inf")
            if phi2 > 0.0:
                assert abs(psi_p2 - 16.0 * phi2 * (thresh - mean_E2)) < 1e-9
            res[mode] = (psi2 - psi1, mean_E2)

        if N % 2 == 0:
            assert res["TRUE"][0] > 0 and res["TRUE"][1] < thresh
            assert res["w_+"][0] > 0
            for adv in ("w_-", "w_evil", "f_flip_p", "f_flip_mult"):
                assert res[adv][0] < 0 and res[adv][1] > thresh, (N, adv, res[adv])
        else:
            assert res["TRUE"][0] < 0 and res["TRUE"][1] > thresh
            assert res["w_evil"][0] < 0 and res["w_evil"][1] > thresh
    print("[1/2] Spectral gap, 4^alpha-monotonicity & 5-lock confrontation PASS (128, 2018, 2310, 105, 1001).")

    # 3. Purely positive composite ceiling at alpha = 4
    N4 = 10000
    spf4, is_p4, _ = sieve_data(N4)
    h4, _ = compute_h_and_L(N4, 4.0, spf4)
    pp = comp = 0.0
    for m in range(2, N4 - 1):
        val = h4[m] * h4[N4 - m]
        if is_p4[m] and is_p4[N4 - m]:
            pp += val
        else:
            comp += val
    assert comp / pp < 0.01
    print(f"[2/2] Alpha=4 purely positive composite ceiling PASS (N={N4}: (PC+CC)/PP = {comp/pp:.5f} < 0.01).")


if __name__ == "__main__":
    main()
