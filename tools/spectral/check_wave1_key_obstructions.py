#!/usr/bin/env python3
"""
Pure-stdlib verification suite for:
  obstructions/20261225-429349613-乘性圆扭转与光滑商扩展图及Frey计数壁垒.md

Finite tests for odd prime-power twists (one nonprincipal exception each),
the N=128 Boolean example, the normalized signed graph, and oracle arithmetic.
No zero statistics or asymptotic prime-pair estimate is asserted.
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
    print("[1/3] Odd prime-power twists, half cutoff and Boolean idempotence")
    GAMMA = 0.5772156649015329
    psi_half, psi_one = -GAMMA - 2.0 * log(2.0), -GAMMA
    lam, is_p = mc.sieve_lam(400)

    # 1A. The conductor-p quadratic character twists to the principal character.
    for N, quad_fn in ((243, lambda a: 1 if (a % 3) == 1 else -1),
                       (343, lambda a: 1 if (a % 7) in (1, 2, 4) else -1)):
        assert quad_fn(N - 1) == -1
        if N == 343:
            assert quad_fn(2) == 1  # Same 2-adic Euler factor!
        chars = mc.all_characters_mod(N)
        phiN = len(chars)
        units = [a for a in range(1, N) if gcd(a, N) == 1]
        # A full vector of values on units identifies the character.
        main_plus_diag = N / phiN
        diag_signed = 0.0
        o_signed = 0.0
        same_q = total_np = 0
        # Build signature -> conductor map
        sig_to_q = {}
        for tbl, q, _, _ in chars:
            sig = tuple((round(tbl[a].real, 7), round(tbl[a].imag, 7)) for a in units)
            assert sig not in sig_to_q
            sig_to_q[sig] = q
        for tbl, q, parity, tbl_q in chars:
            if q == 1:
                psi0 = sum(lam[m] for m in units)
                continue
            sig_tw = tuple(
                (round((tbl[a] * quad_fn(a)).real, 7), round((tbl[a] * quad_fn(a)).imag, 7))
                for a in units
            )
            if sig_to_q[sig_tw] == q:
                same_q += 1
            else:
                assert sig_to_q[sig_tw] == 1 and q == (3 if N == 243 else 7)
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
        assert same_q == total_np - 1 == phiN - 2
        assert main_plus_diag > 0.40 and o_signed < -0.35 and 0 < R_cop < 0.25
        print(f"  N={N} unchanged conductors={same_q}/{total_np} R_Lambda^cop/N={R_cop:.9f}")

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
    cands = [a for a in units_b if 1 < a < N_b - a and f_bool[a] == 0 and f_bool[N_b - a] == 0]
    assert len(cands) >= deleted == 3
    for a in cands[:deleted]:
        f_bool[a] = 1
    assert sum(f_bool[a] * f_bool[N_b - a] for a in units_b) == 0
    assert set(f_bool.values()).issubset({0, 1})
    # Check exact even-only boolean identity: r = 2 E_+ - f_hat(chi_0) == 0
    e_plus = sum(abs(sum(f_bool[a] * tbl[a] for a in units_b)) ** 2 for tbl, _, p, _ in chars_b if p == 0) / phi_b
    assert abs(2.0 * e_plus - sum(f_bool.values())) < 1e-10
    assert sum(f_bool.values()) == sum(is_p[a] for a in units_b) == 30
    # Evaluate every normalized dual convolution, not only the parity sum.
    def sig(row):
        return tuple((round(row[a].real, 7), round(row[a].imag, 7)) for a in units_b)
    hats = {sig(t): sum(f_bool[a]*t[a] for a in units_b) for t, *_ in chars_b}
    assert len(hats) == phi_b
    for t, *_ in chars_b:
        conv = sum(hats[sig(u)]*hats[sig({a:t[a]*u[a].conjugate() for a in units_b})]
                   for u, *_ in chars_b) / phi_b
        assert abs(conv - hats[sig(t)]) < 1e-10
    print(f"  y<128 on N=256 gives {abs(R_half):.2e}. N=128 mass=30, 64 idempotence tests, R=0")


def test_2_key4_and_hybrid3_obstructions():
    print("[2/3] Signed graph identities and C4-free sample")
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

    # 2B. Distinct prime endpoints above Y in the full graph.
    N2, Y2 = 2048, 19
    _, is_p2 = mc.sieve_lam(N2)
    gold_total = gold_d1 = 0
    for p in range(Y2 + 1, N2 // 2):
        q = N2 - p
        if is_p2[p] and is_p2[q]:
            gold_total += 1
            # Since q > N2/2, only s=1 has s*q < N2 => degree of q in full W_{N,Y} is EXACTLY 1!
            assert q > N2 // 2 and (N2 - 1)//q == 1
            gold_d1 += 1
    assert gold_d1 == gold_total == 24
    central = [u for u in range(N2//3+1, (2*N2+2)//3)
               if all(u % p for p in range(2, Y2+1) if is_p2[p])]
    edges = [(a, N2-a) for a in central if a < N2-a and N2-a in central]
    assert len(edges) == 14 and len(set(x for pair in edges for x in pair)) == 28
    assert all(2*a+b > N2 and a+2*b > N2 for a in central for b in central)
    print(f"  central matching K={len(edges)}, fixing K-1 edge variables leaves maximum 2")

    # 2C. Exact C4-freeness of the product flattening.
    N3 = 256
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


def test_3_key5_oracle_arithmetic():
    print("[3/3] Key #5 oracle model, no Selmer asymptotic inferred")
    # Conditional on the model ratio 1 : log(2).
    r_oracle = 1.0 / (log(2.0) ** 2) - 0.5
    assert abs(r_oracle - 1.581369) < 1e-4 and r_oracle < 2.0
    # Clearing ratio 2.0 requires beta > 1 / (1 + exp(sqrt(2/5)))
    beta_crit = 1.0 / (1.0 + math.exp(math.sqrt(0.4)))
    assert 0.3469539 < beta_crit < 0.3469540
    # The second numerical comparison concerns the assumed model, not prime counts.
    assert (log(3.0) ** 2) > 1.20
    print(f"  ratio={r_oracle:.9f}, beta_crit={beta_crit:.9f}, log(3)^2={log(3)**2:.9f}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    test_1_key1_and_hybrid1_obstructions()
    test_2_key4_and_hybrid3_obstructions()
    test_3_key5_oracle_arithmetic()
    print("IP-29 finite checks passed.")
