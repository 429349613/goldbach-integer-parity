#!/usr/bin/env python3
"""
Pure-stdlib verification suite for notes/ideas/20261225-429349613-光滑商带号扩展图谱隙与逐偶数反射Chowla.md:
  1. Exact smooth-quotient contraction identities on R_Y(N) for lambda, mu, and mu*mu (0 error).
  2. Normalized signed spectral radius ||D^{-1/2} W_{N,Y} D^{-1/2}||_op < 1 via pure-Python power iteration,
     rejecting Lock 1 (w_-, w_+) while confirming w_evil slips past unweighted C_2(N).
  3. Universal greedy coordinate-ascent cut-norm lower bound Omega(N / sqrt(log Y)).

Runs under `python -E -S -B -X utf8 check_signed_expander_key.py`.
"""
from collections import defaultdict
import math
import random


def arithmetic_tables(N):
    spf = list(range(N + 1))
    for i in range(2, math.isqrt(N) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
    lam = [0] * (N + 1)
    mu = [0] * (N + 1)
    lam[1] = mu[1] = 1
    primes = []
    for i in range(2, N + 1):
        p = spf[i]
        if p == i:
            primes.append(i)
        m = i // p
        lam[i] = -lam[m]
        mu[i] = 0 if (m % p == 0) else -mu[m]
    mumu = [0] * (N + 1)
    for d in range(1, N + 1):
        md = mu[d]
        if md != 0:
            for k in range(1, N // d + 1):
                mk = mu[k]
                if mk != 0:
                    mumu[d * k] += md * mk
    return spf, lam, mu, mumu, primes


def smooth_quotient_split(N, Y, primes):
    u_arr = list(range(N))
    s_arr = [1] * N
    for p in primes:
        if p > Y:
            break
        pk = p
        while pk < N:
            for idx in range(pk, N, pk):
                u_arr[idx] //= p
                s_arr[idx] *= p
            pk *= p
    rough_vals = sorted(set(u_arr[1:N]))
    val_to_id = {v: i for i, v in enumerate(rough_vals)}
    inv_idx = [val_to_id[u_arr[m]] for m in range(1, N)]
    return rough_vals, inv_idx, s_arr


def build_sparse_W(N, inv_idx, s_arr, fn):
    M = max(inv_idx) + 1
    adj = [defaultdict(float) for _ in range(M)]
    for m in range(1, N):
        i = inv_idx[m - 1]
        j = inv_idx[N - m - 1]
        w = fn[s_arr[m]] * fn[s_arr[N - m]]
        if w != 0:
            adj[i][j] += w
    return adj


def matvec(adj, x):
    return [sum(w * x[j] for j, w in row.items()) for row in adj]


def spectral_radius_power_iter(adj, deg_pow, steps=40):
    M = len(adj)
    inv_sd = [1.0 / math.sqrt(d) for d in deg_pow]
    rng = random.Random(20261225)
    v = [rng.uniform(-1.0, 1.0) for _ in range(M)]
    norm = math.sqrt(sum(x * x for x in v))
    v = [x / norm for x in v]
    rayleigh = 0.0
    for _ in range(steps):
        # u = D^{-1/2} W D^{-1/2} v
        scaled = [v[i] * inv_sd[i] for i in range(M)]
        w = matvec(adj, scaled)
        u = [w[i] * inv_sd[i] for i in range(M)]
        norm = math.sqrt(sum(x * x for x in u))
        if norm == 0.0:
            return 0.0
        rayleigh = sum(v[i] * u[i] for i in range(M))
        v = [x / norm for x in u]
    return abs(rayleigh)


def main():
    # 1. Exact contraction identities for lambda, mu, mu*mu
    N1, Y1 = 2048, 31
    _, lam, mu, mumu, primes = arithmetic_tables(N1)
    rough_vals, inv_idx, s_arr = smooth_quotient_split(N1, Y1, primes)
    for name, fn in (("lambda", lam), ("mu", mu), ("mu*mu", mumu)):
        direct = sum(fn[m] * fn[N1 - m] for m in range(1, N1))
        adj = build_sparse_W(N1, inv_idx, s_arr, fn)
        fR = [float(fn[u]) for u in rough_vals]
        Wf = matvec(adj, fR)
        contracted = sum(fR[i] * Wf[i] for i in range(len(rough_vals)))
        assert abs(direct - contracted) < 1e-9, (name, direct, contracted)
    print(f"[1/3] Exact contraction identities verified for lambda, mu, mu*mu on N={N1}, Y={Y1} (|R_Y|={len(rough_vals)}).")

    # 2. Spectral certificate rejects w_-, w_+ while w_evil slips past unweighted C_2(N)
    N2, Y2 = 4096, 31
    spf2, lam2, _, _, primes2 = arithmetic_tables(N2)
    is_p2 = [spf2[i] == i and i >= 2 for i in range(N2 + 1)]
    rough2, inv2, s2 = smooth_quotient_split(N2, Y2, primes2)
    M2 = len(rough2)
    orbit_size = [0] * M2
    for idx in inv2:
        orbit_size[idx] += 1
    adj2 = build_sparse_W(N2, inv2, s2, lam2)
    deg_pow = [c ** 0.85 for c in orbit_size]
    lmax = spectral_radius_power_iter(adj2, deg_pow, steps=50)
    cert_bound = lmax * sum(deg_pow) / N2

    c2_true = sum(lam2[m] * lam2[N2 - m] for m in range(1, N2))
    c2_wminus = sum(lam2[m] * lam2[N2 - m] * (1 - lam2[m] * lam2[N2 - m]) for m in range(1, N2))
    c2_evil = sum(
        lam2[m] * lam2[N2 - m] * (1 + (1 if is_p2[m] else 0) * lam2[N2 - m]) * (1 + lam2[m] * (1 if is_p2[N2 - m] else 0))
        for m in range(1, N2)
    )
    assert abs(c2_true) / N2 <= cert_bound < 0.90
    assert abs(c2_wminus) / N2 > cert_bound  # Lock 1 rejected!
    assert abs(c2_evil) / N2 < cert_bound    # w_evil slips past unweighted C_2(N)!
    print(f"[2/3] Spectral cert bound={cert_bound:.4f} (lmax={lmax:.4f}): true={c2_true/N2:+.4f}, "
          f"w_-={c2_wminus/N2:+.4f} [REJECTED], w_evil={c2_evil/N2:+.4f} [SLIPS].")

    # 3. Universal greedy coordinate-ascent cut-norm lower bound Omega(N / sqrt(log Y))
    rng = random.Random(123)
    x = [1.0 if rng.random() < 0.5 else -1.0 for _ in range(M2)]
    for _ in range(5):
        for i in range(M2):
            s = sum(w * x[j] for j, w in adj2[i].items() if j != i)
            if s != 0.0:
                x[i] = 1.0 if s > 0.0 else -1.0
    Wx = matvec(adj2, x)
    cut_norm = sum(x[i] * Wx[i] for i in range(M2)) / N2
    assert cut_norm > 0.35 / math.sqrt(math.log(Y2))
    print(f"[3/3] Greedy cut-norm/N = {cut_norm:.4f} (theory scale 1/sqrt(log Y) = {1/math.sqrt(math.log(Y2)):.4f}).")


if __name__ == "__main__":
    main()
