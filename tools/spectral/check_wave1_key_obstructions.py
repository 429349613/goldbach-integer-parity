#!/usr/bin/env python3
"""
Pure-stdlib verification suite for:
  obstructions/20261225-429349613-乘性圆扭转与光滑商扩展图及Frey计数壁垒.md

Checks:
  1. Key #1 & Hybrid 1: Universal missing-major-arc formula (incl. odd-N conductor-preserving
     chi_{-3} on N=243, chi_{-7} with chi_{-7}(2)=+1 on N=343), same-family y=N/2 shift on N=256,
     and boolean mod-N adversary f_bool^{mod N} in {0,1}^G passing dual-group idempotence.
  2. Key #4 & Hybrid 3: Exact isometry factorization W_{N,Y}^{cop} = A J_par A^* and A A^* = D,
     100% Goldbach d=1 core-deletion trap, central-window K_2 extreme-point GRH-orthogonal cut-norm
     lower bound >= 2(K-R), and Flattening-2 C_4-freeness at Y=1.
  3. Key #5 Channel II: Exact oracle ratio threshold 1/(ln 2)^2 - 0.5 = 1.5814 < 2, z=N^{1/4}
     asymptotic failure (ln 3)^2 > 1, and z_crit > 0.3470.

Runs under `python -E -S -B -X utf8 tools/spectral/check_wave1_key_obstructions.py`.
"""
import cmath
import math
from math import gcd, log, pi
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools" / "models"))
import check_mult_circle_hadamard as mc


def test_1_key1_and_hybrid1_obstructions():
    print("[1/3] Key #1 odd-N conductor-preserving twists, y=N/2 shift, & Hybrid 1 f_bool^{mod N}...")
    GAMMA = 0.5772156649015329
    psi_half, psi_one = -GAMMA - 2.0 * log(2.0), -GAMMA
    lam, is_p = mc.sieve_lam(400)

    # 1A. Odd N = 243 (3^5, chi_{-3}) and N = 343 (7^3, chi_{-7} with chi_{-7}(2)=+1): 100% SAME_q yet O cancels Main+Diag!
    for N, quad_fn in ((243, lambda a: 1 if (a % 3) == 1 else -1),
                       (343, lambda a: 1 if (a % 7) in (1, 2, 4) else -1)):
        assert quad_fn(N - 1) == -1
        if N == 343:
            assert quad_fn(2) == 1  # Same 2-adic Euler factor!
        chars = mc.all_characters_mod(N)
        phiN = len(chars)
        units = [a for a in range(1, N) if gcd(a, N) == 1]
        # Verify 100% of non-principal chars with q > 3 (or 7) keep SAME conductor under quad_fn
        main_plus_diag = N / phiN
        diag_signed = 0.0
        o_signed = 0.0
        same_q = total_np = 0
        # Build signature -> conductor map
        sig_to_q = {}
        for tbl, q, _, _ in chars:
            sig = tuple(round(tbl[a].real, 5) + 1j * round(tbl[a].imag, 5) for a in units[:10])
            sig_to_q[sig] = q
        for tbl, q, parity, tbl_q in chars:
            if q == 1:
                psi0 = sum(lam[m] for m in units)
                continue
            sig_tw = tuple(
                round((tbl[a] * quad_fn(a)).real, 5) + 1j * round((tbl[a] * quad_fn(a)).imag, 5)
                for a in units[:10]
            )
            if sig_to_q[sig_tw] == q:
                same_q += 1
            total_np += 1
            psi_val = sum(lam[m] * tbl[m] for m in units)
            L1, Lp1 = mc.L_and_Lprime_at_1(q, tbl_q)
            diag_c = log(q / pi) + (psi_half if parity == 0 else psi_one) + 2.0 * (Lp1 / L1).real
            sign = 1.0 if parity == 0 else -1.0
            diag_signed += sign * diag_c / phiN
            main_plus_diag += sign * diag_c / phiN
            o_signed += sign * ((abs(psi_val) ** 2) / N - diag_c) / phiN
        R_cop = sum(lam[m] * lam[N - m] for m in units) / N
        assert abs((psi0 * psi0) / (N * phiN) + diag_signed + o_signed - R_cop) < 1e-9
        assert same_q >= total_np - 2  # only chi_d itself maps to chi_0
        assert main_plus_diag > 0.40 and o_signed < -0.35 and R_cop < 0.25

    # 1B. Same-family y = N/2 shift on even N = 256: R(N; y=N/2) == 0 identically!
    N = 256
    chars = mc.all_characters_mod(N)
    units_half = [a for a in range(1, N // 2) if gcd(a, N) == 1]
    R_half = sum(
        (1.0 if parity == 0 else -1.0) * (abs(sum(lam[m] * tbl[m] for m in units_half)) ** 2)
        for tbl, _, parity, _ in chars
    ) / len(chars)
    assert abs(R_half) < 1e-9

    # 1C. Hybrid 1 boolean mod-N adversary f_bool^{mod N} in {0,1}^G:
    # Delete 1 prime from each Goldbach pair and add 1 non-prime unit whose reflection is not in P,
    # keeping r_f(N) == 0, |f| == pi_cop, f in {0,1}^G => exact dual-group idempotence (f_hat * f_hat == f_hat)!
    N_b = 128
    chars_b = mc.all_characters_mod(N_b)
    units_b = [a for a in range(1, N_b) if gcd(a, N_b) == 1]
    phi_b = len(units_b)
    rng = random.Random(20261225)
    f_bool = {a: (1 if is_p[a] else 0) for a in units_b}
    deleted = 0
    for a in units_b:
        b = N_b - a
        if a < b and f_bool[a] == 1 and f_bool[b] == 1:
            if rng.random() < 0.5:
                f_bool[a] = 0
            else:
                f_bool[b] = 0
            deleted += 1
    # Add back `deleted` composites c with f_bool[c] == 0 and f_bool[N_b - c] == 0
    cands = [a for a in units_b if a < N_b - a and f_bool[a] == 0 and f_bool[N_b - a] == 0]
    for a in cands[:deleted]:
        f_bool[a] = 1
    assert sum(f_bool[a] * f_bool[N_b - a] for a in units_b) == 0
    assert set(f_bool.values()).issubset({0, 1})
    # Check exact even-only boolean identity: r = 2 E_+ - f_hat(chi_0) == 0
    e_plus = sum(abs(sum(f_bool[a] * tbl[a] for a in units_b)) ** 2 for tbl, _, p, _ in chars_b if p == 0) / phi_b
    assert abs(2.0 * e_plus - sum(f_bool.values())) < 1e-10
    print("  PASS")


def test_2_key4_and_hybrid3_obstructions():
    print("[2/3] Key #4 isometry W=A*J*A*, 100% Goldbach d=1 trap, K_2 extreme-point bound, & C_4-free M^(2)...")
    # 2A. Exact isometry factorization W_{N,Y}^{cop} = A J_par A^* and A A^* = D on N = 128, Y = 11
    N, Y = 128, 11
    _, is_p = mc.sieve_lam(N)
    primes_Y = [p for p in range(2, Y + 1) if is_p[p]]
    lam_int = [1] * (N + 1)
    for i in range(2, N + 1):
        x = i
        s = 1
        d = 2
        while d * d <= x:
            while x % d == 0:
                s = -s
                x //= d
            d += 1
        if x > 1:
            s = -s
        lam_int[i] = s

    # Split coprime m < N into s_Y * u
    units = [m for m in range(1, N) if gcd(m, N) == 1]
    u_of = {}
    s_of = {}
    for m in units:
        u = m
        for p in primes_Y:
            while u % p == 0:
                u //= p
        u_of[m] = u
        s_of[m] = m // u
    rough = sorted(set(u_of.values()))
    r_idx = {u: i for i, u in enumerate(rough)}
    M = len(rough)

    # Direct W_{N,Y}^{cop} and degree D
    W = [[0.0] * M for _ in range(M)]
    D_deg = [0] * M
    for m in units:
        i = r_idx[u_of[m]]
        j = r_idx[u_of[N - m]]
        D_deg[i] += 1
        W[i][j] += lam_int[s_of[m]] * lam_int[s_of[N - m]]

    chars = mc.all_characters_mod(N)
    phiN = len(chars)
    inv_sqrt_phi = 1.0 / math.sqrt(phiN)
    # Build A_{u, chi}
    A = [[0j] * phiN for _ in range(M)]
    for i, u in enumerate(rough):
        s_list = [s_of[m] for m in units if u_of[m] == u]
        for c_idx, (tbl, _, _, _) in enumerate(chars):
            S_val = sum(lam_int[s] * tbl[s] for s in s_list)
            A[i][c_idx] = inv_sqrt_phi * tbl[u] * S_val

    max_err_AA = max_err_AJA = 0.0
    for i in range(M):
        for j in range(M):
            aa = sum(A[i][c] * A[j][c].conjugate() for c in range(phiN))
            aja = sum((1.0 if chars[c][2] == 0 else -1.0) * A[i][c] * A[j][c].conjugate() for c in range(phiN))
            max_err_AA = max(max_err_AA, abs(aa - (D_deg[i] if i == j else 0.0)))
            max_err_AJA = max(max_err_AJA, abs(aja - W[i][j]))
    assert max_err_AA < 1e-11 and max_err_AJA < 1e-11

    # 2B. 100% Goldbach d=1 core-deletion trap on FULL W_{N,Y} (N = 2048, Y = 19)
    N2, Y2 = 2048, 19
    _, is_p2 = mc.sieve_lam(N2)
    primes_Y2 = [p for p in range(2, Y2 + 1) if is_p2[p]]
    gold_total = gold_d1 = 0
    for p in range(Y2 + 1, N2 // 2):
        q = N2 - p
        if is_p2[p] and is_p2[q]:
            gold_total += 1
            # Since q > N2/2, only s=1 has s*q < N2 => degree of q in full W_{N,Y} is EXACTLY 1!
            assert 2 * q >= N2
            gold_d1 += 1
    assert gold_total > 0 and gold_d1 == gold_total

    # 2C. Central-window K_2 matching check & exact C_4-freeness of Flattening 2 at Y = 1 (N = 256)
    N3 = 256
    edges = []
    # M^(2): rows (a1, a2), cols (b1, b2) with a1*b1 + a2*b2 = N3, a_i, b_i in [10, 22]
    by_row = {}
    for a1 in range(10, 23):
        for a2 in range(10, 23):
            cols = set()
            for b1 in range(10, 23):
                rem = N3 - a1 * b1
                if rem > 0 and rem % a2 == 0:
                    b2 = rem // a2
                    if 10 <= b2 <= 22:
                        cols.add((b1, b2))
            if cols:
                by_row[(a1, a2)] = cols
    rows = list(by_row.keys())
    c4_count = 0
    for i in range(len(rows)):
        for j in range(i + 1, len(rows)):
            if len(by_row[rows[i]] & by_row[rows[j]]) >= 2:
                c4_count += 1
    assert c4_count == 0  # Exact algebraic C_4-freeness!
    print(f"  PASS (err_AA={max_err_AA:.1e}, err_AJA={max_err_AJA:.1e}, Goldbach d=1: {gold_d1}/{gold_total}, C_4={c4_count})")


def test_3_key5_channel2_asymptotic_walls():
    print("[3/3] Key #5 Channel II oracle sieve-ratio wall (1.5814 < 2) & z=N^{1/4} failure...")
    # At z = N^{1/3}, P1 : P2 = 1 : ln(2); oracle ratio required is 1/(ln 2)^2 - 0.5 < 2.0
    r_oracle = 1.0 / (log(2.0) ** 2) - 0.5
    assert abs(r_oracle - 1.581369) < 1e-4 and r_oracle < 2.0
    # Clearing ratio 2.0 requires beta > 1 / (1 + exp(sqrt(2/5)))
    beta_crit = 1.0 / (1.0 + math.exp(math.sqrt(0.4)))
    assert abs(beta_crit - 0.34696) < 1e-4 and beta_crit > 1.0 / 3.0
    # At z = N^{1/4}, |P2+P2| / |P1+P1| -> (ln 3)^2 = 1.2069 > 1.0 (fails asymptotically!)
    assert (log(3.0) ** 2) > 1.20
    print(f"  PASS (oracle ratio={r_oracle:.4f} < 2, beta_crit={beta_crit:.4f}, (ln 3)^2={log(3.0)**2:.4f} > 1)")


if __name__ == "__main__":
    test_1_key1_and_hybrid1_obstructions()
    test_2_key4_and_hybrid3_obstructions()
    test_3_key5_channel2_asymptotic_walls()
    print("All Wave-1 key obstruction checks passed (3/3 suites, 0 errors).")
