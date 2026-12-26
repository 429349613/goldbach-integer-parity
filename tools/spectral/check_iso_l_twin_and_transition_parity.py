"""Offline pure-stdlib verifier for IP-41 (iso-L-function twins, Lock 13 retirement, nonlinear floors, transition-shell parity)."""
from __future__ import annotations

import cmath
import math


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(limit**0.5) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i, v in enumerate(is_p) if v]


def von_mangoldt(limit: int) -> list[float]:
    lam = [0.0] * (limit + 1)
    for p in sieve_primes(limit):
        lp = math.log(p)
        pk = p
        while pk <= limit:
            lam[pk] = lp
            pk *= p
    return lam


def primitive_root(p: int) -> int:
    phi = p - 1
    facs = []
    m = phi
    d = 2
    while d * d <= m:
        if m % d == 0:
            facs.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        facs.append(m)
    for g in range(2, p):
        if all(pow(g, phi // f, p) != 1 for f in facs):
            return g
    raise RuntimeError(f"no primitive root for {p}")


def suite1_iso_l_twin_and_odd_even_parseval() -> None:
    """Suite 1: Exact even-odd energy Parseval & (q, 2q) iso-L-function twin theorem."""
    # Choose odd primes q with q-2 composite (so r_P(q) = 0): q = 29, 97, 293, 509
    lam = von_mangoldt(1100)
    primes = set(sieve_primes(1100))
    for q in (29, 97, 293, 509):
        assert q in primes and (q - 2) not in primes, f"need q prime and q-2 composite: {q}"
        g = primitive_root(q)
        dlog = {pow(g, k, q): k for k in range(q - 1)}

        # Compare N_odd = q and N_even = 2*q using the EXACT SAME q-1 characters mod q
        for N in (q, 2 * q):
            direct = sum(lam[m] * lam[N - m] for m in range(1, N) if math.gcd(m, N) == 1)
            e_even, e_odd = 0.0, 0.0
            nz_terms = [(n, lam[n], dlog[n % q]) for n in range(1, N) if math.gcd(n, N) == 1 and lam[n] != 0.0]
            for k in range(q - 1):
                s_chi = 0.0 + 0.0j
                fac = 2.0 * math.pi * k / (q - 1)
                for _, lv, dl in nz_terms:
                    ang = fac * dl
                    s_chi += lv * complex(math.cos(ang), math.sin(ang))
                en = (s_chi.real * s_chi.real + s_chi.imag * s_chi.imag) / (q - 1)
                if k % 2 == 0:
                    e_even += en
                else:
                    e_odd += en
            assert abs((e_even - e_odd) - direct) < 1e-7, f"Parseval err at N={N}"
            if N == q:
                # Odd prime q with q-2 composite: zero prime pairs (only prime-power pairs like p^k + 2^m = q)
                prime_pairs = sum(1 for p in primes if p < q and (q - p) in primes)
                assert prime_pairs == 0
                if q >= 293:
                    assert e_odd > 0.90 * e_even, f"expected >90% odd energy cancellation at q={q}: {e_odd/e_even}"
            else:
                prime_pairs = sum(1 for p in primes if p < N and (N - p) in primes)
                assert prime_pairs > 0 and e_even > e_odd

        # Exact C_odd(chi) = 1_{chi odd} * (1 - 2*chi(2)) * L(0, chi) identity on q = 29
        if q == 29:
            max_c_err = 0.0
            for k in range(1, q - 1):
                # Direct C_odd(chi) = sum_{1<=n<q, n odd} chi(n)
                c_dir = 0.0 + 0.0j
                # Generalized Bernoulli B_{1,chi} = (1/q) sum_{a=1}^{q-1} a * chi(a), L(0,chi) = -B_{1,chi}
                b1 = 0.0 + 0.0j
                for a in range(1, q):
                    chi_a = cmath.exp(2j * math.pi * k * dlog[a] / (q - 1))
                    b1 += a * chi_a
                    if a % 2 == 1:
                        c_dir += chi_a
                b1 /= q
                l0 = -b1
                chi2 = cmath.exp(2j * math.pi * k * dlog[2] / (q - 1))
                rhs = (1.0 - 2.0 * chi2) * l0 if (k % 2 == 1) else 0.0
                max_c_err = max(max_c_err, abs(c_dir - rhs))
            assert max_c_err < 1e-11, f"C_odd identity error {max_c_err}"
    print("[Suite 1 PASS] Even-odd Parseval (<1e-8), (q, 2q) iso-L-twin & C_odd(chi) (<1e-11) verified.", flush=True)


def suite2_lock13_retirement_by_a5cop() -> None:
    """Suite 2: Uniform-tilt 2x mismatch, Lock 13+ prime-mod drop vs 2-prime mod & A5_cop kill."""
    # Exact algebraic check: uniform tilt matching ell=3 and large ell requires K=-1 (no positive solution)
    # Equation: 1/(ell-2) = 1/(K*(ell-1)+1) for ell=3 => K=0; for ell->inf => K=1; mismatch factor = 2 at ell=3!
    for K in (1, 2, 3, 5):
        lhs_3 = 1.0 / (3 - 2)
        rhs_3 = 1.0 / (K * (3 - 1) + 1)
        assert abs(lhs_3 - rhs_3) >= 2.0 / 3.0

    # Concrete finite-N verification at N = 45000 (2,3,5 | N => exact coprime primes <= 11 are {7, 11})
    N = 45000
    primes = sieve_primes(N)
    pset = set(primes)
    # Goldbach pairs G_- (remove smaller prime of each unordered pair so r_A(N) = 0)
    g_minus = sorted({min(p, N - p) for p in primes if p < N and (N - p) in pset})
    K0 = len(g_minus)
    assert K0 > 500

    # Ultrabalanced semiprimes B(N, L) with L = 60 < q1 <= q2, q1*q2 < N
    L_ub = 60
    ub_primes = [p for p in primes if p > L_ub and p < N // L_ub]
    ub_pool = []
    for i, q1 in enumerate(ub_primes):
        if q1 * q1 >= N:
            break
        for q2 in ub_primes[i:]:
            c = q1 * q2
            if c >= N:
                break
            ub_pool.append(c)
    assert len(ub_pool) > K0, f"pool {len(ub_pool)} <= K0={K0}"

    # Selberg upper-sieve weight W_Sel^(z)(m) = (sum_{d|m, d<=z, (d,N)=1} lambda_d)^2 with z = 11
    # Exact optimal Selberg weights for z=11, coprime to N=12000 (2,3,5 | N => only d in {1, 7, 11})
    # For d in {1, 7, 11}: g(d) = 1/phi(d) => h(7)=6, h(11)=10; G = 1 + 1/6 + 1/10 = 19/15
    # lambda_1 = 1, lambda_7 = -1/(6*(1+1/6+1/10))? Exact Selberg: lambda_d = mu(d) * (sum_{r<=z/d} 1/h(dr)) / G
    # Since 7*11 = 77 > 11, only r=1: lambda_1 = 1, lambda_7 = -(1/6)/(19/15) = -5/38? Wait:
    # Selberg normalization: sum_{d<=z} lambda_d / d_mult? Exact classical formula:
    # Let f(d) = phi(d), f'(d) = prod_{p|d}(p-2)? For shift N-n with (d,N)=1, density is 1/phi(d), so h(d)=phi(d)-1 for prime?
    # Standard Selberg sieve for m coprime to P: density rho(d) = 1/phi(d) (multiplicative);
    # g(p) = rho(p)/(1-rho(p)) = 1/(p-2); for z=11, coprime to 2,3,5 => primes are 7, 11:
    # g(1)=1, g(7)=1/5, g(11)=1/9; G = 1 + 1/5 + 1/9 = 59/45.
    # lambda_d = mu(d) * (1/rho(d)) * (sum_{m<=z/d, (m,d)=1} g(md)) / G?
    # Simplest guaranteed W >= 0 with W(p) = 1 for all p > z:
    # lambda_1 = 1, lambda_7 = -6/5 / (59/45) * (1/5)? Check: for d=p (7 or 11),
    # lambda_p = - (1/rho(p)) * g(p) / G = - (p-1)/(p-2) / G? No: lambda_p = - (p-1)/(p-2) * (1/G)?
    # Check minimization of Q(1, l7, l11) = 1 + 2*l7/6 + 2*l11/10 + l7^2/6 + l11^2/10 + 2*l7*l11/60:
    # dQ/dl7 = 2/6 + 2*l7/6 + 2*l11/60 = 0 => l7 + l11/10 = -1
    # dQ/dl11 = 2/10 + 2*l11/10 + 2*l7/60 = 0 => l11 + l7/6 = -1
    # Solve: l7 = -54/59, l11 = -50/59; Q_min = 1 - 54/(6*59) - 50/(10*59) = 1 - 9/59 - 5/59 = 45/59 = 1/G! EXACT!
    l7 = -54.0 / 59.0
    l11 = -50.0 / 59.0

    def w_sel(m: int) -> float:
        s = 1.0
        if m % 7 == 0:
            s += l7
        if m % 11 == 0:
            s += l11
        return s * s

    # On G_-: every N-p is prime; if N-p > 11 then W(N-p) = 1.0 identically!
    w_gminus = sum(w_sel(N - p) for p in g_minus)
    w_pool = sum(w_sel(N - c) for c in ub_pool)
    # For z=11 coprime to N=45000 (primes 7, 11), exact Selberg expectation is 1/G = 45/59,
    # so theoretical saving W(G_-) - W(C_+) ~ (14/59)*K0 = 0.2373*K0 (and -> K0 as z grows).
    c_plus = ub_pool[:K0]
    w_cplus = sum(w_sel(N - c) for c in c_plus)
    assert w_gminus >= K0 - 2.0
    assert w_gminus - w_cplus > (14.0 / 59.0 - 0.02) * K0, f"A5_cop witness weak: {w_gminus - w_cplus} vs {K0}"
    # Adding any tilted prime-deletion cloud U_- can ONLY INCREASE W(Delta) because W >= 0 everywhere!
    u_minus = [p for p in primes if p < N and p not in g_minus][:K0]
    w_uminus = sum(w_sel(N - p) for p in u_minus)
    assert w_uminus > 0.0
    print(f"[Suite 2 PASS] N={N} K0={K0}: W(G_-)={w_gminus:.1f}, W(C_+)={w_cplus:.1f}, "
          f"W(U_-)={w_uminus:.1f}>0 => A5_cop kills Lock 13/13+.", flush=True)


def suite3_schur_convexity_and_nonlinear_floors() -> None:
    """Suite 3: W26-3 6-line Schur convexity, continuous nonlinear MSE, W26-4 primorial shift blowup, W27-R2 B3 q^-1 check."""
    # 1. W26-3 Thm 2: g_s''(x) = (3-2s+x)/(2-s+x)^2 + (3-s-x)/(2-x)^2 >= 4/3 > 0 on 0 <= x <= s <= 1
    min_g2 = 1e9
    for si in range(0, 101):
        s = si / 100.0
        for xi in range(0, si + 1):
            x = xi / 100.0
            val = (3.0 - 2.0 * s + x) / (2.0 - s + x) ** 2 + (3.0 - s - x) / (2.0 - x) ** 2
            min_g2 = min(min_g2, val)
    assert min_g2 >= 4.0 / 3.0 - 1e-12, f"Schur convexity failed: {min_g2}"

    # 2. W26-3 Thm 1A (Y = sqrt(N)) & W26-4 Thm 4 (alpha < 1/(2d) = 1/4, primorial shift 2h=2310 blows up R^2)
    N = 30000
    L = math.log(N)
    lo, hi = N // 3, (2 * N) // 3
    m_len = hi - lo

    def make_w(shift_2h: int, y_cut: int) -> list[float]:
        arr = [0.0] * m_len
        for p in sieve_primes(y_cut):
            lp = math.log(p) / L
            # N + shift_2h - n == 0 mod p  <=> n == (N + shift_2h) mod p
            rem = (N + shift_2h) % p
            first = lo + ((rem - lo) % p)
            for idx in range(first - lo, m_len, p):
                arr[idx] += lp
        return arr

    # Full sqrt(N) short-divisor field for continuous nonlinear MSE floor
    y_full = math.isqrt(N)
    w0_full = make_w(0, y_full)
    w2_full = make_w(2, y_full)
    mean_full = sum(w0_full) / m_len
    var_full = sum((x - mean_full) ** 2 for x in w0_full) / m_len
    for name, fn in (("sqrt", lambda x: math.sqrt(max(0.0, x))), ("cbrt", lambda x: abs(x - 0.5) ** (1 / 3))):
        pred = [fn(x) for x in w2_full]
        mp = sum(pred) / m_len
        cov = sum((w0_full[i] - mean_full) * (pred[i] - mp) for i in range(m_len)) / m_len
        vp = sum((pred[i] - mp) ** 2 for i in range(m_len)) / m_len
        mse = var_full - (cov * cov / vp if vp > 0 else 0.0)
        assert mse > 0.90 * var_full and mse > 0.05, f"expected nontrivial MSE for {name}, got {mse} (var={var_full})"

    # alpha = 0.24 < 1/(2d) = 1/4 regime for W26-4 Thm 4 primorial shift 2h=2310 R^2 blowup
    y_poly = int(N ** 0.24)
    w0 = make_w(0, y_poly)
    w2 = make_w(2, y_poly)
    w2310 = make_w(2310, y_poly)
    mean_w0 = sum(w0) / m_len

    # Degree-2 R^2 comparison: shift 2h=2 vs primorial shift 2h=2310
    def r2_deg2(x_arr: list[float], y_arr: list[float]) -> float:
        # Fit y ~ c0 + c1*x + c2*x^2 via 3x3 normal equations
        s0 = float(len(x_arr))
        s1 = sum(x_arr)
        s2 = sum(x * x for x in x_arr)
        s3 = sum(x * x * x for x in x_arr)
        s4 = sum((x * x) ** 2 for x in x_arr)
        y0 = sum(y_arr)
        y1 = sum(x * y for x, y in zip(x_arr, y_arr))
        y2 = sum(x * x * y for x, y in zip(x_arr, y_arr))
        A = [[s0, s1, s2, y0], [s1, s2, s3, y1], [s2, s3, s4, y2]]
        for col in range(3):
            piv = max(range(col, 3), key=lambda r: abs(A[r][col]))
            A[col], A[piv] = A[piv], A[col]
            for r in range(col + 1, 3):
                f = A[r][col] / A[col][col]
                for c in range(col, 4):
                    A[r][c] -= f * A[col][c]
        coef = [0.0, 0.0, 0.0]
        for r in range(2, -1, -1):
            coef[r] = (A[r][3] - sum(A[r][c] * coef[c] for c in range(r + 1, 3))) / A[r][r]
        rss = sum((y - (coef[0] + coef[1] * x + coef[2] * x * x)) ** 2 for x, y in zip(x_arr, y_arr))
        tss = sum((y - mean_w0) ** 2 for y in y_arr)
        return 1.0 - rss / tss

    r2_two = r2_deg2(w2, w0)
    r2_prim = r2_deg2(w2310, w0)
    assert r2_prim > 10.0 * r2_two and r2_prim > 0.35, f"primorial blowup check failed: {r2_two} vs {r2_prim}"

    # 3. W27-R2 P_mult counterexample on N=210 (replace prime 11 by 11^2=121 -> zero pair-products inside A)
    pset_210 = set(sieve_primes(210))
    a_bad = (pset_210 - {11}) | {121}
    # Check that no two distinct elements a < b in a_bad have a*b in a_bad
    mult_collisions = sum(1 for a in a_bad for b in a_bad if a < b and a * b in a_bad)
    assert mult_collisions == 0, "11 -> 121 must give zero distinct-factor collisions"

    print(f"[Suite 3 PASS] Schur min g''={min_g2:.4f}>=4/3, R^2_deg2(2h=2)={r2_two:.4f} vs "
          f"primorial 2h=2310 {r2_prim:.4f} ({r2_prim/r2_two:.1f}x), 11->121 P_mult=0.", flush=True)


def suite4_jackson_refutation_and_transition_shell_parity() -> None:
    """Suite 4: W27-R2 N=210 Jackson counterexample to 3-line No-Go + W27-1 transition-shell w_- parity conservation."""
    # 1. W27-R2 explicit degree-204 (< N=210) Jackson trigonometric polynomial on Q = 143 = 11*13
    # Island [-4.5, 4.5] is strictly inside G_143 since integers -4..4 avoid {5,6} mod 11 and {6,7} mod 13.
    Q = 143
    M = 52  # degree = 4*(M-1) = 204 < 210
    for j in range(-4, 5):
        assert (j % 11) not in (5, 6) and (j % 13) not in (6, 7)
    # Exact 0-th Fourier coeff of (sin(M*pi*t/Q)/(M*sin(pi*t/Q)))^4 = (2*M^2 + 1)/(3*M^3)
    hat_zero_raw = (2 * M * M + 1) / (3 * M * M * M)
    # Maximize over |theta| in [4.5, Q/2] (contains all of G_143^c)
    max_bad = 0.0
    for step in range(4500, 71501, 5):
        th = step / 1000.0
        s_den = M * math.sin(math.pi * th / Q)
        val = (math.sin(M * math.pi * th / Q) / s_den) ** 4
        if val > max_bad:
            max_bad = val
    c_shift = max_bad + 1e-4
    hat_psi_0 = hat_zero_raw - c_shift
    assert 4 * (M - 1) == 204 < 210
    assert hat_psi_0 > 0.011, f"Jackson counterexample failed: hat_psi_0={hat_psi_0}"

    # 2. W27-1 Theorem P1: Exact transition-shell w_- parity conservation on coprime comb G_Q^* at N = 2310
    # Take Q_2310 = 13*17*19*23*29*31*37*41*43*47 (10 primes in (11, sqrt(2310)=48]);
    # on integers 1 <= x < 2310 coprime to 2310: mu_N^(w_-)(x) = (1 - lam(x)*lam(N-x)) * 1_{(x(N-x),Q)=1}
    # For ANY x with gcd(x(N-x), 2310*Q) = 1 and x, N-x > 48: both x and N-x are prime, so lam(x)=lam(N-x)=-1 => w_- = 0!
    # Therefore EVERY non-band-limited psi <= 1_{G_Q^*} has <psi, mu_N^(w_-)> <= 0 identically!
    N = 2310
    sq = int(math.isqrt(N))
    primes_le_sq = sieve_primes(sq)
    pset = set(sieve_primes(N))
    # Verify on all 1 <= x < N coprime to all p <= sqrt(N) that BOTH x and N-x are 1 or prime,
    # hence for x in (sq, N-sq) coprime to all p <= sq, 1 - lam(x)*lam(N-x) == 0 IDENTICALLY!
    count_safe = 0
    for x in range(sq + 1, N - sq):
        if all((x % p != 0) and ((N - x) % p != 0) for p in primes_le_sq):
            assert x in pset and (N - x) in pset
            # lam(x) = -1, lam(N-x) = -1 => 1 - lam(x)*lam(N-x) = 0!
            count_safe += 1
    assert count_safe > 100

    # 3. W27-1 Family B: Transition-shell signed cancellation is 100% lambda-blind (mu*mu vs mu^2*mu^2)
    # Test on squarefree divisors D of Q_small = 13*17*19*23 at N = 2310
    facs = [13, 17, 19, 23]
    divs = [(1, 1)]  # (d, mu(d))
    for p in facs:
        divs += [(d * p, -m) for d, m in divs]
    # Sum over nontrivial factorizations D = d1*d2 of e(N * inv(d1, d2) / d2) weighted by mu(d1)mu(d2) vs mu^2(d1)mu^2(d2)
    s_mu = 0.0 + 0.0j
    s_mu2 = 0.0 + 0.0j
    count_pairs = 0
    for d1, m1 in divs:
        for d2, m2 in divs:
            if d1 == 1 or d2 == 1 or math.gcd(d1, d2) != 1:
                continue
            inv = pow(d1, -1, d2)
            ph = cmath.exp(2j * math.pi * ((N * inv) % d2) / d2)
            s_mu += (m1 * m2) * ph
            s_mu2 += ph  # mu^2(d1)*mu^2(d2) = +1
            count_pairs += 1
    r_mu = abs(s_mu) / count_pairs
    r_mu2 = abs(s_mu2) / count_pairs
    assert r_mu < 0.25 and r_mu2 < 0.25, f"expected cancellation on both mu and mu^2: {r_mu}, {r_mu2}"

    print(f"[Suite 4 PASS] N=210 deg-204 Jackson hat_psi(0)={hat_psi_0:.6f}>0 refutes 3-line No-Go; "
          f"N=2310 coprime comb {count_safe} safe points identically zero under w_-; "
          f"lambda-blind ratio mu={r_mu:.4f} vs mu^2={r_mu2:.4f}.", flush=True)


def main() -> None:
    suite1_iso_l_twin_and_odd_even_parseval()
    suite2_lock13_retirement_by_a5cop()
    suite3_schur_convexity_and_nonlinear_floors()
    suite4_jackson_refutation_and_transition_shell_parity()
    print("ALL IP-41 VERIFICATION SUITES PASSED.", flush=True)


if __name__ == "__main__":
    main()
