"""Offline stdlib verification for SV-54 threshold refutation & unlocked outer-strip identities.

Verifies:
1. Exact algebraic identity 320*(4F(1/4)-F(1/2)-U/10) == 128 P1 - 32 P2 - 52 P3 - 47 P4
   == 78 U - 60 V - 50 M + 165 Q - 60 B across Omega = 1, 2, 3 (good/bad), 4.
2. Numerical simplex quadrature for 5th-root HL densities showing that
   SV-54's decoupled threshold V + (5/6)M <= 1.75970 A_N is incompatible with the HL model
   (V_HL + (5/6)M_HL = 2.572843 A_N >> 1.759708 A_N; even with A7 U=2.220525 A_N
   and 4*B_HL, 2.537972 < 2.572843), plus numerical w_- / w_+ values.
3. Exact real-integer enumeration at N = 600_000 and N = 1_200_000 confirming
   V + (5/6)M > 2.15 A_N >> 1.75970 A_N while the unsplit frozen inequality holds (> 0).
4. Exact complementary divisor identity for Lambda(x) (2 <= x <= 5000), exact vanishing
   H_b(x) == 0 on all primes and all squarefree even-Omega integers, and exact
   finite-difference vanishing for omega(T) >= 2 vs non-vanishing for T = p^v (2, 4).
"""
from __future__ import annotations

import math


def verify_layer_identities() -> None:
    # (name, P1, P2, P3, B, P4)
    cases = [
        ("Omega=1 (prime)",       1, 0, 0, 0, 0,  128),
        ("Omega=2 (semiprime)",   0, 1, 0, 0, 0,  -32),
        ("Omega=3 (normal)",      0, 0, 1, 0, 0,  -52),
        ("Omega=3 (bad corner)",  0, 0, 1, 1, 0,  -52),
        ("Omega=4 (4-prime)",     0, 0, 0, 0, 1,  -47),
    ]
    for name, p1, p2, p3, b, p4, expected in cases:
        u = p1 + p2 + p3 + p4
        v = p2 + 3 * (p3 - b) + 2 * b + 4 * p4
        m = -p1 + p2 - p3 + p4
        q = p4
        lhs = 78 * u - 60 * v - 50 * m + 165 * q - 60 * b
        # Direct 320 * (4*(1/4)^k - (1/2)^k - 1/10)
        f14 = p1 * 0.25 + p2 * (0.25 ** 2) + p3 * (0.25 ** 3) + p4 * (0.25 ** 4)
        f12 = p1 * 0.5 + p2 * (0.5 ** 2) + p3 * (0.5 ** 3) + p4 * (0.5 ** 4)
        direct = round(320.0 * (4.0 * f14 - f12 - u / 10.0))
        assert lhs == expected == direct, f"Layer mismatch for {name}: {lhs}, {direct}, {expected}"
    print("[OK] Layer identities (128, -32, -52, -47) verified identically.")


def compute_hl_densities() -> dict[str, float]:
    p1 = 1.0
    p2 = math.log(4.0)

    def integ_2d(a: float, b: float, upper_fn, n: int = 320) -> float:
        h1 = (b - a) / n
        total = 0.0
        for i in range(n):
            u1 = a + (i + 0.5) * h1
            hi = upper_fn(u1)
            if hi <= u1:
                continue
            h2 = (hi - u1) / n
            s = 0.0
            for j in range(n):
                u2 = u1 + (j + 0.5) * h2
                u3 = 1.0 - u1 - u2
                s += 1.0 / (u1 * u2 * u3)
            total += s * h2 * h1
        return total

    p3 = integ_2d(0.2, 1.0 / 3.0, lambda u1: 0.5 * (1.0 - u1), 320)
    bad = integ_2d(0.2, 0.25, lambda u1: 0.5 - u1, 320)

    # P4 integral: u1 < u2 < u3 < u4, u1 > 0.2, sum = 1
    m = 80
    h1 = (0.25 - 0.2) / m
    p4 = 0.0
    for i in range(m):
        u1 = 0.2 + (i + 0.5) * h1
        hi2 = (1.0 - u1) / 3.0
        h2 = (hi2 - u1) / m
        for j in range(m):
            u2 = u1 + (j + 0.5) * h2
            hi3 = 0.5 * (1.0 - u1 - u2)
            h3 = (hi3 - u2) / m
            s = 0.0
            for k in range(m):
                u3 = u2 + (k + 0.5) * h3
                u4 = 1.0 - u1 - u2 - u3
                s += 1.0 / (u1 * u2 * u3 * u4)
            p4 += s * h3 * h2 * h1

    u = p1 + p2 + p3 + p4
    v = p2 + 3.0 * (p3 - bad) + 2.0 * bad + 4.0 * p4
    m_val = -p1 + p2 - p3 + p4
    lhs = 78.0 * u - 60.0 * v - 50.0 * m_val + 165.0 * p4 - 60.0 * bad
    vm = v + (5.0 / 6.0) * m_val

    # Reconstruct SV-54 / Z0001 threshold
    u_low = 4.0 * math.log(1.5)
    sv54_gate = 1.3 * u_low - 4.0 * bad
    a7_u = 1.48035 * 1.5
    a7_gate = 1.3 * a7_u - 4.0 * bad

    # w_- and w_+ adversaries
    u_minus = 2.0 * (p2 + p4)
    v_minus = 2.0 * (p2 + 4.0 * p4)
    m_minus = u_minus
    lhs_minus = 78.0 * u_minus - 60.0 * v_minus - 50.0 * m_minus + 165.0 * (2.0 * p4)
    vm_minus = v_minus + (5.0 / 6.0) * m_minus

    u_plus = 2.0 * (p1 + p3)
    v_plus = 2.0 * (3.0 * (p3 - bad) + 2.0 * bad)
    m_plus = -u_plus
    lhs_plus = 78.0 * u_plus - 60.0 * v_plus - 50.0 * m_plus - 60.0 * (2.0 * bad)

    assert abs(bad - 0.087178) < 2e-5
    assert abs(4.0 * bad - 0.348711) < 5e-5
    assert abs(sv54_gate - 1.759708) < 5e-5
    assert abs(vm - 2.572843) < 2e-4
    assert vm > sv54_gate + 0.81, "The HL prediction must exceed SV-54 1.75970 threshold!"
    assert vm > a7_gate + 0.03, "Even A7 + 4*B_HL stays below the HL prediction!"
    assert lhs > 61.5
    assert lhs_minus < -90.0 and vm_minus > 5.22
    assert lhs_plus > 213.5

    print(
        f"[OK] HL quadrature: U={u:.6f}, V={v:.6f}, M={m_val:.6f}, B={bad:.6f}, 4B={4*bad:.6f}\n"
        f"     V+(5/6)M = {vm:.6f} A_N >> SV-54 gate {sv54_gate:.6f} A_N (A7+4B gate {a7_gate:.6f} A_N)\n"
        f"     LHS(HL)=+{lhs:.3f} A_N, LHS(w_-)={lhs_minus:.3f} A_N, LHS(w_+)=+{lhs_plus:.3f} A_N"
    )
    return {"vm": vm, "sv54_gate": sv54_gate}


def singular_series_goldbach(n: int) -> float:
    # Twin prime constant C2 * 2 * prod_{p|n, p>2} (p-1)/(p-2)
    c2 = 0.6601618158468696
    s = 2.0 * c2
    x = n
    while x % 2 == 0:
        x //= 2
    d = 3
    while d * d <= x:
        if x % d == 0:
            s *= (d - 1.0) / (d - 2.0)
            while x % d == 0:
                x //= d
        d += 2
    if x > 1:
        s *= (x - 1.0) / (x - 2.0)
    return s


def verify_real_even_targets() -> None:
    max_n = 1_200_000
    spf = list(range(max_n + 1))
    for i in range(2, int(max_n ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, max_n + 1, i):
                if spf[j] == j:
                    spf[j] = i

    for n in (600_000, 1_200_000):
        lo = n // 3 + 1
        hi = (2 * n - 1) // 3
        a_n = singular_series_goldbach(n) * n / (3.0 * (math.log(n) ** 2))
        u_cnt = 0
        v_sum = 0.0
        m_sum = 0
        q_cnt = 0
        b_cnt = 0
        for p in range(lo, hi + 1):
            if spf[p] != p:
                continue
            m = n - p
            if m <= 1:
                continue
            if spf[m] ** 5 <= n:
                continue
            # Factor m completely (at most 4 prime factors since P^-(m)^5 > n)
            factors = []
            tmp = m
            while tmp > 1:
                f = spf[tmp]
                factors.append(f)
                tmp //= f
            k = len(factors)
            assert 1 <= k <= 4
            u_cnt += 1
            m_sum += -1 if (k % 2 == 1) else 1
            if k == 4:
                q_cnt += 1
            if k == 3 and factors[-1] * factors[-1] > m:
                b_cnt += 1
            # V: count prime factors (with multiplicity) strictly below sqrt(m), half if equal
            for f in factors:
                sq = f * f
                if sq < m:
                    v_sum += 1.0
                elif sq == m:
                    v_sum += 0.5
        lhs = 78.0 * u_cnt - 60.0 * v_sum - 50.0 * m_sum + 165.0 * q_cnt - 60.0 * b_cnt
        vm_ratio = (v_sum + (5.0 / 6.0) * m_sum) / a_n
        lhs_ratio = lhs / a_n
        assert lhs > 0.0, f"Frozen inequality should hold on true integers at N={n}"
        assert vm_ratio > 2.15, f"Expected real-integer V+(5/6)M > 2.15 A_N at N={n}, got {vm_ratio:.4f}"
        print(
            f"[OK] Real even N={n:,}: U={u_cnt}, LHS/A_N=+{lhs_ratio:.2f}, "
            f"(V+(5/6)M)/A_N={vm_ratio:.4f} >> 1.75970"
        )


def verify_complementary_and_hb() -> None:
    limit = 5000
    spf = list(range(limit + 1))
    for i in range(2, int(limit ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i

    def mu(x: int) -> int:
        res = 1
        tmp = x
        while tmp > 1:
            p = spf[tmp]
            tmp //= p
            if tmp % p == 0:
                return 0
            res = -res
        return res

    def von_mangoldt(x: int) -> float:
        p = spf[x]
        tmp = x
        while tmp % p == 0:
            tmp //= p
        return math.log(p) if tmp == 1 else 0.0

    def divisors(x: int) -> list[int]:
        divs = [1]
        tmp = x
        while tmp > 1:
            p = spf[tmp]
            cnt = 0
            while tmp % p == 0:
                tmp //= p
                cnt += 1
            cur = list(divs)
            pow_p = 1
            for _ in range(cnt):
                pow_p *= p
                divs.extend(d * pow_p for d in cur)
        return divs

    # 1. Exact complementary divisor identity for all 2 <= x <= 5000
    max_err = 0.0
    for x in range(2, limit + 1):
        lx = math.log(x)
        rhs = 0.0
        for d in divisors(x):
            if d * d < x:
                rhs += (0.5 * lx - math.log(d)) * (mu(d) - mu(x // d))
        err = abs(rhs - von_mangoldt(x))
        if err > max_err:
            max_err = err
    assert max_err < 1e-11, f"Complementary identity error too large: {max_err}"

    # 2. H_b(x) == 0 identically on all primes and all squarefree even-Omega integers
    x_scale = 3000.0
    b_cut = x_scale ** 0.35
    checked_primes = 0
    checked_even_sqf = 0
    for x in range(1000, 3001):
        divs = divisors(x)
        hb = sum(
            mu(d) * (0.5 * math.log(x) - math.log(d))
            for d in divs
            if b_cut <= d <= x / b_cut
        )
        if spf[x] == x:
            assert hb == 0.0
            checked_primes += 1
        elif mu(x) == 1:
            assert abs(hb) < 1e-12, f"Nonzero H_b on squarefree even-Omega x={x}: {hb}"
            checked_even_sqf += 1

    # 3. Finite-difference vanishing for omega(T) >= 2 vs non-vanishing for T = p^v (2, 4)
    for t_val, expected_zero in [(6, True), (30, True), (12, True), (2, False), (4, False), (8, False)]:
        t_divs = divisors(t_val)
        s_val = sum(mu(t) * (3.7 - math.log(t)) for t in t_divs)
        if expected_zero:
            assert abs(s_val) < 1e-12
        else:
            assert abs(s_val - math.log(2.0)) < 1e-12

    print(
        f"[OK] Complementary Lambda identity verified on [2, 5000] (max err={max_err:.2e});\n"
        f"     H_b==0 verified on {checked_primes} primes & {checked_even_sqf} squarefree even-Omega ints;\n"
        f"     Finite-difference vanishing (omega(T)>=2) & prime-power witness (2,4,8) verified."
    )


def main() -> None:
    verify_layer_identities()
    compute_hl_densities()
    verify_real_even_targets()
    verify_complementary_and_hb()
    print("All SV-54 refutation and unlocked-strip checks passed.")


if __name__ == "__main__":
    main()
