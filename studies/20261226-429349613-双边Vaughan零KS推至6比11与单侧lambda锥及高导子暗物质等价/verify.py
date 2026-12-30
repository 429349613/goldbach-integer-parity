"""Offline pure-stdlib verification for SV-91 (Referee-patched Wave 26-27 advances)."""
from __future__ import annotations

import cmath
from fractions import Fraction
import math


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(limit**0.5) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i, v in enumerate(is_p) if v]


def mobius_and_liouville(limit: int) -> tuple[list[int], list[int]]:
    mu = [1] * (limit + 1)
    lam = [1] * (limit + 1)
    mu[0] = lam[0] = 0
    spf = list(range(limit + 1))
    for i in range(2, int(limit**0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        lam[n] = -lam[m]
        mu[n] = 0 if m % p == 0 else -mu[m]
    return mu, lam


def poly_area(pts: list[tuple[Fraction, Fraction]]) -> Fraction:
    s = Fraction(0)
    k = len(pts)
    for i in range(k):
        x1, y1 = pts[i]
        x2, y2 = pts[(i + 1) % k]
        s += x1 * y2 - x2 * y1
    return abs(s) / 2


def intervals_w26_1(u: Fraction, v: Fraction, mode: str) -> list[tuple[Fraction, Fraction]]:
    h = u + v - 1
    ivs: list[tuple[Fraction, Fraction]] = []

    def add_sym(lo: Fraction, hi: Fraction) -> None:
        if lo < hi:
            ivs.append((lo, hi))
            ivs.append((u - hi, u - lo))

    add_sym(h, 4 - 5 * u - 2 * v)  # I_2
    if 4 * u + 3 * v < 4:
        add_sym(max(h, u + 3 * v - 2), 4 - 3 * u - 4 * v)  # I_E
        add_sym(max(2 * u + 4 * v - 3, 2 * h), 3 - 2 * u - 3 * v)  # I_A
    if 2 * v < 1 and 2 * u + v < 2:
        add_sym(h, 2 - u - 2 * v)  # I_B
    if mode == "hdi4" and u <= v:
        s = u + v
        add_sym(h, min(1 - Fraction(2, 3) * s, Fraction(5, 2) - 2 * s))
    if mode == "hdi6" and u <= v:
        s = u + v
        add_sym(h, min((8 - 5 * s) / 9, (13 - 10 * s) / 6))
    return ivs


def covers_splicing_w26_1(x: Fraction, y: Fraction, mode: str, require_c1: bool = True) -> bool:
    if x + y < 1:
        return True
    for u, v in [(x, y), (y, x)]:
        h = u + v - 1
        T = 1 - Fraction(3, 2) * v
        if not (h < T and 3 * h < u):
            continue
        if require_c1 and not (u - h > Fraction(6, 25)):
            continue
        ivs = sorted(intervals_w26_1(u, v, mode))
        if not ivs:
            continue
        merged = [ivs[0]]
        for lo, hi in ivs[1:]:
            pl, ph = merged[-1]
            if lo < ph:
                merged[-1] = (pl, max(ph, hi))
            else:
                merged.append((lo, hi))
        if any(lo <= h and hi >= u - h for lo, hi in merged):
            return True
    return False


def exact_sym_area(pts: list[tuple[Fraction, Fraction]], lo: Fraction, hi: Fraction) -> Fraction:
    tot2 = Fraction(0)
    for (x0, y0), (x1, y1) in zip(pts, pts[1:]):
        if x1 == x0:
            continue
        a, b = max(x0, lo), min(x1, hi)
        if b <= a:
            continue
        sl = (y1 - y0) / (x1 - x0)
        cuts = [a, b]
        if sl != 0:
            xh = x0 + (hi - y0) / sl
            if a < xh < b:
                cuts.append(xh)
        if sl != 1:
            xd = (y0 - sl * x0) / (1 - sl)
            if a < xd < b:
                cuts.append(xd)
        cuts = sorted(set(cuts))
        for u, v in zip(cuts, cuts[1:]):
            fu = y0 + sl * (u - x0)
            fv = y0 + sl * (v - x0)
            tot2 += (v - u) * (max(Fraction(0), min(hi, fu) - u) + max(Fraction(0), min(hi, fv) - v))
    return tot2 / ((hi - lo) ** 2)


def suite1_double_vaughan_and_patches() -> None:
    """Suite 1: Zero-KS 6/11 exact area, non-squarefree patch, M3/M4 shift, 32/29 refutation."""
    pts_sv89 = [
        (Fraction(6, 25), Fraction(19, 25)), (Fraction(43, 100), Fraction(19, 25)),
        (Fraction(1, 2), Fraction(2, 3)), (Fraction(1, 2), Fraction(3, 5)),
        (Fraction(24, 47), Fraction(28, 47)), (Fraction(12, 23), Fraction(13, 23)),
        (Fraction(7, 13), Fraction(7, 13)),
    ]
    pts_hdi4 = [
        (Fraction(6, 25), Fraction(19, 25)), (Fraction(43, 100), Fraction(19, 25)),
        (Fraction(1, 2), Fraction(2, 3)), (Fraction(1, 2), Fraction(3, 5)),
        (Fraction(14, 27), Fraction(16, 27)), (Fraction(6, 11), Fraction(6, 11)),
    ]
    old_full = exact_sym_area(pts_sv89, Fraction(6, 25), Fraction(19, 25))
    new_full = exact_sym_area(pts_hdi4, Fraction(6, 25), Fraction(19, 25))
    old_core = exact_sym_area(pts_sv89, Fraction(1, 2), Fraction(37, 50))
    new_core = exact_sym_area(pts_hdi4, Fraction(1, 2), Fraction(37, 50))
    assert old_full == Fraction(21120641, 28499484)
    assert new_full == Fraction(149603, 200772)
    assert old_core == Fraction(144875, 2023632)
    assert new_core == Fraction(3875, 42768)
    assert (new_core - old_core) / old_core == Fraction(91420, 344223)
    gain_pct = float((new_core - old_core) / old_core * 100)
    assert abs(gain_pct - float(Fraction(9142000, 344223))) < 1e-9, f"unexpected gain {gain_pct}"

    # Diagonal strictly below 6/11 covered; at 6/11 fails; 27/50 beats SV-89
    assert not covers_splicing_w26_1(Fraction(27, 50), Fraction(27, 50), "sv89")
    assert covers_splicing_w26_1(Fraction(27, 50), Fraction(27, 50), "hdi4")
    assert covers_splicing_w26_1(Fraction(6, 11) - Fraction(1, 10000), Fraction(6, 11) - Fraction(1, 10000), "hdi4")
    assert not covers_splicing_w26_1(Fraction(6, 11), Fraction(6, 11), "hdi4")

    # W27-R1 Patch 1: Vaughan terms produce non-squarefree numbers (W=10),
    # and division-free Hecke square holds at non-squarefree levels K' in {12, 36, 45, 100}.
    mu, _ = mobius_and_liouville(600)
    W = 10
    conv_le = sum(mu[d] * mu[4 // d] for d in range(1, 5) if 4 % d == 0 and d <= W and (4 // d) <= W)
    assert conv_le == 1, "expected (mu_<=W * mu_<=W)(p^2) = +1"
    conv_gt = sum(mu[d] for d in range(1, 29) if 28 % d == 0 and d > W)
    assert conv_gt == 1, "expected (mu_>W * 1)(4*7) = +1"
    conv_gt_121 = sum(mu[d] for d in range(1, 122) if 121 % d == 0 and d > W)
    assert conv_gt_121 == -1, "expected (mu_>W * 1)(11^2) = -1"

    # Non-squarefree Hecke multiplicativity test (trivial nebentypus: lambda(p^e)=0 when p^2 | K')
    primes = sieve_primes(50)
    base_lam = {p: math.cos(0.7 * p) for p in primes}
    for K in (12, 36, 45, 100):
        sq_primes = {p for p in primes if K % (p * p) == 0}

        def hecke(n: int) -> float:
            val = 1.0
            m = n
            for p in primes:
                if p * p > m:
                    break
                if m % p == 0:
                    e = 0
                    while m % p == 0:
                        m //= p
                        e += 1
                    if p in sq_primes:
                        return 0.0
                    lp = base_lam[p]
                    if K % p == 0:
                        val *= lp**e
                    else:
                        a, b = 1.0, lp
                        for _ in range(e - 1):
                            a, b = b, lp * b - a
                        val *= b
            if m > 1:
                if m in sq_primes:
                    return 0.0
                val *= base_lam[m]
            return val

        max_err = 0.0
        for n1 in range(1, 25):
            for n2 in range(1, 25):
                lhs = hecke(n1) * hecke(n2)
                g = math.gcd(n1, n2)
                rhs = sum(
                    hecke((n1 * n2) // (r * r))
                    for r in range(1, g + 1)
                    if g % r == 0 and math.gcd(r, K) == 1
                )
                max_err = max(max_err, abs(lhs - rhs))
        assert max_err < 1e-11, f"Hecke square failed at K={K}: {max_err}"

    # W27-R1 Patch 2: Weight-8 12/11 M3/M4 shift from 9/50 to 2/11 + delta < 1/4
    x_old = Fraction(9, 50)
    y_old = Fraction(12, 11) - x_old - Fraction(1, 10000)
    assert 2 * y_old + x_old > 2, "old M3 left endpoint 9/50 fails 2y+x < 2 at 12/11"
    x_new = Fraction(2, 11) + Fraction(1, 10000)
    assert x_new < Fraction(1, 4)
    for k in range(50):
        x = x_new + (Fraction(6, 11) - x_new) * Fraction(k, 50)
        y = Fraction(12, 11) - x - Fraction(1, 10000)
        assert covers_splicing_w26_1(x, y, "hdi4", require_c1=False), (
            f"12/11 uncovered at {(x, y)}"
        )
    # Regression guard: (11/20, 11/20) satisfies 2x+5y<4 yet lies outside 6/11
    assert not covers_splicing_w26_1(Fraction(11, 20), Fraction(11, 20), "hdi4", require_c1=False)

    # W27-R1 REJECT witness for weight-8 32/29 (ceiling 11/10 at (1/2, 3/5))
    bx, by = Fraction(501, 1000), Fraction(601, 1000)
    assert bx + by < Fraction(32, 29)
    assert 2 * bx + 5 * by > 4
    assert not covers_splicing_w26_1(bx, by, "hdi6", require_c1=False), (
        "expected (501/1000,601/1000) to refute 32/29"
    )
    print(f"[Suite 1 PASS] 6/11 area={float(new_full):.6f}, Core-I +{gain_pct:.2f}%, "
          f"non-sqf Hecke<1e-11, 12/11 M3/M4 patched, 32/29 refuted.", flush=True)


def suite2_flat_km_and_tier1_cone() -> None:
    """Suite 2: Buchstab-Dickman Jensen deficit I_2, flat-K_H peak, Tier I vs SV-86 calibration."""
    N_STEP = 2000
    h = 1.0 / N_STEP
    U_MAX = 22
    M_grid = U_MAX * N_STEP
    B = [0.0] * (M_grid + 1)
    rho = [0.0] * (M_grid + 1)
    for i in range(N_STEP, 2 * N_STEP + 1):
        B[i] = 1.0
    for i in range(2 * N_STEP, M_grid):
        t = i * h
        b0 = B[i - N_STEP]
        b1 = 0.5 * (b0 + B[i - N_STEP + 1])
        b2 = B[i - N_STEP + 1]
        B[i + 1] = B[i] + (h / 6.0) * (b0 / (t - 1.0) + 4.0 * b1 / (t + 0.5 * h - 1.0) + b2 / (t + h - 1.0))
    for i in range(0, N_STEP + 1):
        rho[i] = 1.0
    for i in range(N_STEP, M_grid):
        v = i * h
        r0 = rho[i - N_STEP]
        r1 = 0.5 * (r0 + rho[i - N_STEP + 1])
        r2 = rho[i - N_STEP + 1]
        rho[i + 1] = rho[i] - (h / 6.0) * (r0 / v + 4.0 * r1 / (v + 0.5 * h) + r2 / (v + h))

    def B_at(x: float) -> float:
        idx = x * N_STEP
        i0 = int(idx)
        frac = idx - i0
        return B[i0] * (1.0 - frac) + B[min(i0 + 1, M_grid)] * frac

    def rho_at(x: float) -> float:
        if x <= 0.0:
            return 1.0
        idx = x * N_STEP
        i0 = int(idx)
        frac = idx - i0
        return rho[i0] * (1.0 - frac) + rho[min(i0 + 1, M_grid)] * frac

    ln2 = math.log(2.0)
    # Exact Jensen deficit I_2 = int_2^inf rho(s-1)^2 / (s*B(s)) ds
    i2 = 0.0
    cum_km = [0.0] * (M_grid + 1)
    for j in range(2 * N_STEP, (U_MAX - 1) * N_STEP):
        s0, s1 = j * h, (j + 1) * h
        i2 += 0.5 * h * ((rho[j - N_STEP] ** 2) / (s0 * B[j]) + (rho[j + 1 - N_STEP] ** 2) / (s1 * B[j + 1]))
        f0 = ((1.0 + rho[j - N_STEP] / B[j]) ** 2) * (B[j] / s0)
        f1 = ((1.0 + rho[j + 1 - N_STEP] / B[j + 1]) ** 2) * (B[j + 1] / s1)
        cum_km[j + 1] = cum_km[j] + 0.5 * h * (f0 + f1)
    kh_flat_inf = (2.0 - 0.5 * i2 / ln2) ** 2
    assert abs(i2 - 0.15213877) < 2e-5, f"I_2 mismatch: {i2}"
    assert abs(kh_flat_inf - 3.573064) < 1e-4, f"K_H^flat(inf) mismatch: {kh_flat_inf}"

    def eval_flat_kh(u: float) -> float:
        Bu = B_at(u)
        VM = Bu - 1.0 - ln2
        Llin = 2.0 * (B_at(u / 2.0) - rho_at(u / 2.0 - 1.0))
        KM = cum_km[round((u - 1.0) * N_STEP)] / VM
        return ((Llin - VM * math.sqrt(KM)) / ln2) ** 2

    kh_9 = eval_flat_kh(9.0)
    best_u, best_kh = 0.0, -1.0
    for u_int in range(765, 2101, 5):
        u = u_int / 100.0
        kf = eval_flat_kh(u)
        if kf > best_kh:
            best_kh = kf
            best_u = u
    assert abs(kh_9 - 3.504946) < 2e-4, f"K_H^flat(9.00) mismatch: {kh_9}"
    assert abs(best_u - 11.70) <= 0.10 and abs(best_kh - 3.643724) < 2e-4, f"peak mismatch {(best_u, best_kh)}"
    assert best_kh < 4.0

    # Pure Published Tier I (BFI86+DI82+KS03, theta=7/32, SV-72 W3/P1) vs conditional SV-86 M6
    def max_theta1(u: Fraction, tier: str) -> Fraction:
        if tier == "sv86_l6":
            b1 = (Fraction(185, 96) - 2 * u) / 5
            if b1 >= Fraction(1, 4):
                b_spec = b1
            else:
                b2 = (Fraction(153, 96) - 2 * u) * Fraction(3, 11)
                b_spec = b2 if (Fraction(9, 64) <= b2 <= Fraction(1, 4)) else (Fraction(57, 32) - 2 * u) / 5
        else:
            b_spec = (Fraction(57, 32) - 2 * u) / 5
        return u + min(1 - 2 * u, Fraction(2, 3) - u, b_spec)

    assert max_theta1(Fraction(1, 3), "tier1_ks") == Fraction(89, 160)
    assert max_theta1(Fraction(3, 8), "tier1_ks") == Fraction(93, 160)
    assert max_theta1(Fraction(2, 5), "tier1_ks") == Fraction(477, 800)
    assert max_theta1(Fraction(5, 12), "tier1_ks") == Fraction(7, 12)
    assert max_theta1(Fraction(1, 3), "sv86_l6") == Fraction(281, 480)
    assert max_theta1(Fraction(3, 8), "sv86_l6") == Fraction(213, 352)
    assert max_theta1(Fraction(2, 5), "sv86_l6") == Fraction(3, 5)

    # Integrate c_H^TierI, K_H^strip,TierI and conditional SV-86 values over [1/3, 1/2]
    M = 600
    dg = (0.5 - 1.0 / 3.0) / M
    c_h_t1 = k_strip_t1 = c_h_s = k_strip_s = 0.0
    for i in range(M):
        u_r = Fraction(1, 3) + Fraction(2 * i + 1, 12 * M)
        u_f = float(u_r)
        w = dg / (u_f * (1.0 - u_f))
        th_t = float(max_theta1(u_r, "tier1_ks"))
        th_s = float(max_theta1(u_r, "sv86_l6"))
        c_h_t1 += w / th_t
        k_strip_t1 += w / (th_t * th_t)
        c_h_s += w / th_s
        k_strip_s += w / (th_s * th_s)
    ln2 = math.log(2.0)
    c_h_t1 /= ln2
    k_strip_t1 /= ln2
    c_h_s /= ln2
    k_strip_s /= ln2
    alpha_t1 = 2.0 / c_h_t1 - 1.0
    assert abs(c_h_t1 - 1.786784) < 5e-4, f"c_H^TierI mismatch: {c_h_t1}"
    assert c_h_t1 < 2.0 and c_h_t1**2 < 3.20 < k_strip_t1
    assert abs(alpha_t1 - 0.11933) < 5e-4, f"alpha_*^TierI mismatch: {alpha_t1}"
    assert abs(c_h_s - 1.757988) < 5e-4 and k_strip_s > c_h_s**2 + 0.002

    # Verify GRH dark-matter conductor exponents: sampled nodes vs exact continuous interior peaks
    exp_t1_sampled = 1 - Fraction(477, 800) / 2
    exp_sv86_sampled = 1 - Fraction(213, 352) / 2
    assert exp_t1_sampled == Fraction(1123, 1600) and exp_t1_sampled > Fraction(7, 10)
    assert exp_sv86_sampled == Fraction(491, 704) and exp_sv86_sampled > Fraction(697, 1000)
    # Exact continuous piecewise-linear interior peaks on [1/3, 1/2]
    assert max_theta1(Fraction(103, 256), "tier1_ks") == Fraction(153, 256)
    assert max_theta1(Fraction(199, 512), "sv86_l6") == Fraction(313, 512)
    exp_t1 = 1 - Fraction(153, 256) / 2
    exp_sv86 = 1 - Fraction(313, 512) / 2
    assert exp_t1 == Fraction(359, 512) and Fraction(7, 10) < exp_t1 < exp_t1_sampled
    assert exp_sv86 == Fraction(711, 1024) and exp_sv86 < Fraction(697, 1000) < exp_sv86_sampled

    print(f"[Suite 2 PASS] I_2={i2:.6f}, K_H^flat(u*={best_u:.2f})={best_kh:.6f}<4, "
          f"c_H^TierI={c_h_t1:.6f}<2 (alpha_*={alpha_t1:.5f}, K_strip={k_strip_t1:.4f}), "
          f"DM exp TierI={exp_t1} ({float(exp_t1):.6f}).", flush=True)


def ri_upper_beta(n: int, z: int, D: int, primes: list[int], mu: list[int], N: int) -> int:
    """Exact Rosser-Iwaniec upper-sieve weight beta^+ (coprime to N)."""
    # Enumerate squarefree d | n with P^+(d) <= z, (d, N) = 1, and RI upper condition
    ps = [p for p in primes if p <= z and n % p == 0 and N % p != 0]
    total = 0

    def rec(idx: int, d: int, omega_d: int, p_last: int) -> None:
        nonlocal total
        total += 1 if omega_d % 2 == 0 else -1
        for j in range(idx, len(ps)):
            p = ps[j]
            nd = d * p
            if nd > D:
                continue
            # Standard Rosser-Iwaniec linear upper sieve (beta=2, Lichtman eq. (3.1)):
            # on odd steps (new omega odd), require d * p^(beta+1) = (d*p) * p^2 = nd * p^2 <= D
            if (omega_d + 1) % 2 == 1 and nd * p * p > D:
                continue
            rec(j + 1, nd, omega_d + 1, p)

    # Sort descending for standard Buchstab/RI order
    ps.sort(reverse=True)
    rec(0, 1, 0, 0)
    return total


def suite3_single_sided_cone_and_plancherel() -> None:
    """Suite 3: Single-sided lambda-cone chain inequality & full (Z/NZ)* Plancherel DM check."""
    primes = sieve_primes(11000)
    pset = set(primes)
    mu, lam = mobius_and_liouville(11000)

    # Chain inequality R_{1,2}^{(>z1)} <= (U0 - U1)/2 on real evens + odd control 1001
    for N in (210, 1000, 2310, 10004, 1001):
        p1_lo = int(math.ceil(N ** (1 / 3)))
        p1_hi = int(math.isqrt(N - 1))
        D1 = max(4, int(N ** 0.56))
        z1 = max(3, int(D1 ** (1 / 3)))
        R12, U0, U1, U0_wm, U1_wm = 0, 0, 0, 0, 0
        for p1 in primes:
            if p1 < p1_lo:
                continue
            if p1 > p1_hi:
                break
            if N % p1 == 0:
                continue
            for p2 in primes:
                if p2 < p1:
                    continue
                b = p1 * p2
                if b >= N:
                    break
                if N % p2 == 0:
                    continue
                n1 = N - b
                if n1 <= z1:
                    continue
                beta = ri_upper_beta(n1, z1, D1, primes, mu, N)
                assert beta >= (1 if n1 in pset else 0)
                if n1 in pset:
                    R12 += 1
                U0 += beta
                U1 += lam[n1] * beta
                wm = 1 - lam[n1]  # since lam(p1*p2) = +1
                U0_wm += wm * beta
                U1_wm += wm * lam[n1] * beta
        if N % 2 == 1:
            assert R12 == 0 and U0 == 0 and U1 == 0
        else:
            assert 2 * R12 <= U0 - U1, f"cone bound failed at N={N}"
            assert U1_wm == -U0_wm and U0_wm > 0, f"w_- identity failed at N={N}"

    # Regression check for cubic odd-step RI upper sieve (N=97424, p=307, q=317, n1=105, D=621, z=8)
    assert ri_upper_beta(105, 8, 621, primes, mu, 97424) == 1

    # Exact (Z/NZ)* character-table Plancherel verification for N = 210 (phi = 48)
    # Factor 210 = 2 * 3 * 5 * 7 -> units = Z/1 x Z/2 x Z/4 x Z/6
    N = 210
    units = [a for a in range(1, N) if math.gcd(a, N) == 1]
    assert len(units) == 48
    # Discrete logs mod 3 (g=2), mod 5 (g=2), mod 7 (g=3)
    dlog3 = {pow(2, k, 3): k for k in range(2)}
    dlog5 = {pow(2, k, 5): k for k in range(4)}
    dlog7 = {pow(3, k, 7): k for k in range(6)}

    D1 = max(4, int(N ** 0.56))
    z1 = max(3, int(D1 ** (1 / 3)))
    f1 = [0.0] * N
    gsemi = [0.0] * N
    for n in units:
        if n > z1:
            f1[n] = float(lam[n] * ri_upper_beta(n, z1, D1, primes, mu, N))
    p1_lo, p1_hi = int(math.ceil(N ** (1 / 3))), int(math.isqrt(N - 1))
    for p1 in primes:
        if p1 < p1_lo or p1 > p1_hi or N % p1 == 0:
            continue
        for p2 in primes:
            if p2 < p1:
                continue
            b = p1 * p2
            if b >= N:
                break
            if N % p2 == 0:
                continue
            gsemi[b] = 1.0

    direct_u1 = sum(f1[N - b] * gsemi[b] for b in units)
    spec_u1 = 0.0 + 0.0j
    l1_env = 0.0
    l1_dm = 0.0
    sqrt_n = math.sqrt(N)
    for e3 in range(2):
        for e5 in range(4):
            for e7 in range(6):
                q_cond = (3 if e3 else 1) * (5 if e5 else 1) * (7 if e7 else 1)
                chi_m1 = ((-1) ** e3) * ((-1) ** e5) * ((-1) ** e7)
                sf, sg = 0.0 + 0.0j, 0.0 + 0.0j
                for a in units:
                    ang = 2 * math.pi * (e3 * dlog3[a % 3] / 2 + e5 * dlog5[a % 5] / 4 + e7 * dlog7[a % 7] / 6)
                    c = cmath.exp(1j * ang)
                    sf += f1[a] * c
                    sg += gsemi[a] * c.conjugate()
                term = chi_m1 * sf * sg
                spec_u1 += term
                mag = abs(sf) * abs(sg)
                l1_env += mag
                if q_cond > sqrt_n:
                    l1_dm += mag
    spec_u1 /= len(units)
    assert abs(spec_u1.real - direct_u1) < 1e-9 and abs(spec_u1.imag) < 1e-9
    dm_share = l1_dm / l1_env
    assert dm_share > 0.5, f"expected majority dark-matter L1 share, got {dm_share}"
    print(f"[Suite 3 PASS] Single-sided lambda-cone verified on 5 targets; "
          f"N=210 Plancherel err={abs(spec_u1 - direct_u1):.2e}, DM L1 share={dm_share*100:.1f}%.", flush=True)


def suite4_carry_clearance_and_comb_reciprocity() -> None:
    """Suite 4: Prime-free carry clearance W_N & coprimorial antipodal cosine = Kloosterman reciprocity."""
    primes = sieve_primes(2500)
    pset = set(primes)

    # Carry clearance: W_N(x) = 1 iff for all p <= sqrt(N), p does not divide x and p does not divide N-x
    # (expressed purely via fractional-part carry clearance min_{p<=sqrt N} min(x%p, (N-x)%p) / p > 0)
    for N in (105, 210, 1001, 2018, 2310):
        sq = int(math.isqrt(N))
        small_p = [p for p in primes if p <= sq]
        hits = []
        for x in range(sq + 1, N - sq):
            w_val = 1 if all((x % p != 0) and ((N - x) % p != 0) for p in small_p) else 0
            is_gp = 1 if (x in pset and (N - x) in pset) else 0
            assert w_val == is_gp, f"carry clearance mismatch at N={N}, x={x}"
            if w_val:
                hits.append(x)
        if N % 2 == 1:
            assert len(hits) == 0, f"odd N={N} must have 0 hits"
        else:
            assert len(hits) > 0, f"even N={N} expected hits"

    # Coprimorial antipodal cosine = Kloosterman reciprocity identity (W27-1 Thm H1)
    # For squarefree odd D with gcd(D, N) = 1 and integer s:
    # prod_{p|D} (2*(-1)^{m_p}*cos(pi*m_p/p)) == e(-sN/(2D)) * sum_{d1*d2=D} e(sN * inv(d1, d2) / d2)
    # where m_p in (-(p-1)/2, (p-1)/2] satisfies m_p == s*N*(D/p)^{-1} mod p?
    # Exact identity: e(sN/(2D)) * prod_{p|D} (1 + e(-sN * inv(D/p, p) / p))?
    # Let's verify exact W27-1 form:
    # For each p | D, let u_p = s*N * inv(D//p, p) mod p; then by CRT:
    # sum_{d1*d2=D} e(sN * inv(d1, d2)/d2) = prod_{p|D} (1 + e(u_p / p))
    # and e(-sN/(2D)) * prod_{p|D} (1 + e(u_p / p)) = prod_{p|D} (e(-u_p/(2p)) + e(u_p/(2p))) ... wait:
    # Check CRT relation: sum_{p|D} u_p / p == sN / D (mod 1), so
    # sN/(2D) = (1/2) sum_{p|D} (u_p / p) + (k/2) where k = sum_{p|D} u_p*(D//p) - sN divided by D!
    # Choosing odd-centered m_p = u_p if u_p <= p//2 else u_p - p gives:
    # e(-m_p/(2p))*(1 + e(m_p/p)) = 2*cos(pi*m_p/p), with exact sign (-1)^{m_p} if centered via m_p + p!
    # Let's verify exact identity with zero sign ambiguity:
    max_err = 0.0
    for N, D in ((210, 11 * 13 * 17), (1000, 3 * 7 * 11), (2310, 13 * 17 * 19)):
        facs = [p for p in primes if p <= 25 and D % p == 0]
        # Build divisors of D
        divs = [1]
        for p in facs:
            divs += [d * p for d in divs]
        for s in (1, 2, 5, 11, 23):
            # RHS: e(-sN/(2D)) * sum_{d1*d2=D} e(sN * inv(d1, d2) / d2)
            klo = 0.0 + 0.0j
            for d1 in divs:
                d2 = D // d1
                inv = pow(d1, -1, d2) if d2 > 1 else 0
                klo += cmath.exp(2j * math.pi * ((s * N * inv) % d2) / d2) if d2 > 1 else 1.0
            rhs = cmath.exp(-1j * math.pi * s * N / D) * klo

            # LHS: exact product over p | D using Chinese remainder integers c_p with sum c_p*(D/p) = s*N
            # Find unique m_p mod p such that s*N == m_p*(D/p) mod p, and adjust by even multiples of p
            # Wait: sum_{p|D} m_p/p - sN/D is an integer k; choose each m_p in {0..2p-1} or track (-1)^k!
            # Notice: (1 + e(u_p/p)) * e(-u_p/(2p)) = 2*cos(pi*u_p/p), and
            # sum u_p/p - sN/D = K (integer) => e(-sN/(2D)) = (-1)^K * prod e(-u_p/(2p))!
            lhs = 1.0
            frac_sum = Fraction(0)
            for p in facs:
                dp = D // p
                u_p = (s * N * pow(dp, -1, p)) % p
                # Shift u_p by p if needed so u_p is EVEN -> then (-1)^K simplifies; or track exact K:
                lhs *= 2.0 * math.cos(math.pi * u_p / p)
                frac_sum += Fraction(u_p, p)
            k_int = frac_sum - Fraction(s * N, D)
            assert k_int.denominator == 1
            if int(k_int) % 2 != 0:
                lhs = -lhs
            max_err = max(max_err, abs(lhs - rhs))
    assert max_err < 1e-12, f"comb-Kloosterman reciprocity error {max_err}"
    print(f"[Suite 4 PASS] Carry clearance exact on 5 targets; "
          f"coprimorial cosine = Kloosterman reciprocity max err={max_err:.2e}.", flush=True)


def main() -> None:
    suite1_double_vaughan_and_patches()
    suite2_flat_km_and_tier1_cone()
    suite3_single_sided_cone_and_plancherel()
    suite4_carry_clearance_and_comb_reciprocity()
    print("ALL SV-91 VERIFICATION SUITES PASSED.", flush=True)


if __name__ == "__main__":
    main()
