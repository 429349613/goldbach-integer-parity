"""SV-92 Exact Rational Certificate & Empirical Verification Suite (W25-5 / LPF-C4R).

Pure Python 3.12+ standard library only (runs cleanly under `python3 -E -S -B -X utf8`).
Certifies with exact integer & `fractions.Fraction` outward-rounded arithmetic:
  1. Buchstab-Dickman exact linear sieve representation & delay ODE enclosures (B, -rho, H_2, Q_2, Q_3).
  2. Theorem 1: Unique global maximizer u* in (7.6513051116, 7.6513051117) over ALL u in (4, inf)
     (with guarded interval sign check for w_prime_lo) + all 5 pre-sieve W_0 finite budgets
     (6, 30, 210, 2310, 30030) including explicit proof that 2.409 FAILS for W_0 = 6 while 2.408 PASSES.
  3. Theorem 2: Multi-band split (u=8.44, u=8.90, 3-band u=10), convex-dual weighted pincer,
     split-band 4th-moment pincers, Lean-ready rational budgets, and strictly isolated conditional
     distribution-level theta > 1/2 scaling (including the exact EH parity wall at theta = 1).
  4. Theorem 3: Exact w_-, w_evil, w_+ parity floors, global/split/3-band/continuous margins,
     and the exact 4th-moment identity q_bar(w_+-) = 4 K_all(w_+-) (showing w_+ fails q_bar for u >= 7.65).
  5. Theorem 4A & 4B: Exact prime-by-prime C_N cancellation identity and certified unconditional
     (Zero-GL2, Zero-RH) B6 upper-sieve constants (BV + Mixed Selberg & Zero-BV elementary).
  6. Real-integer empirical checks up to N = 500,000, odd control N = 10,001, primorial N = 30,030,
     weighted-split pass on N = 246,868, and 100% legal C-rectangle 4th-moment scaling checks.

Scope & Honesty: Integer binary Goldbach (1+1) is NOT proved here, and the fixed-even parity
barrier w_- = 1 - lambda (x) lambda is NOT broken.
"""
from fractions import Fraction as Q
from functools import cache
from math import comb, gcd, isqrt, log
import time


# =============================================================================
# 0. EXACT RATIONAL LOGARITHM & OUTWARD-ROUNDING INTERVAL HELPERS
# =============================================================================

LOG_SCALE = 10**24
IV_SCALE = 10**16


def round_iv(iv: tuple[Q, Q], scale: int = IV_SCALE) -> tuple[Q, Q]:
    """Outward-round [lo, hi] to denominator `scale` so lo_new <= lo <= hi <= hi_new."""
    lo, hi = iv
    lo_n = (lo.numerator * scale) // lo.denominator
    hi_n = -((-hi.numerator * scale) // hi.denominator)
    res = (Q(lo_n, scale), Q(hi_n, scale))
    assert res[0] <= lo and hi <= res[1]
    return res


def iv_add(a, b): return (a[0] + b[0], a[1] + b[1])
def iv_sub(a, b): return (a[0] - b[1], a[1] - b[0])
def iv_scale(c: Q, a): return (c * a[0], c * a[1]) if c >= 0 else (c * a[1], c * a[0])


def iv_mul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(p), max(p))


def iv_div(a, b):
    assert b[0] > 0 or b[1] < 0
    return iv_mul(a, (1 / b[1], 1 / b[0]))


def iv_pow_pos(a, k: int):
    assert a[0] >= 0
    return (a[0]**k, a[1]**k)


def sqrt_rat_bounds(x: Q, digits: int = 12) -> tuple[Q, Q]:
    """Exact rational enclosure [lo, hi] of sqrt(x) with hi - lo <= 10^(-digits)."""
    assert x >= 0
    if x == 0:
        return Q(0), Q(0)
    S = 10**digits
    m = isqrt((x.numerator * (S * S)) // x.denominator)
    lo, hi = Q(m, S), Q(m + 1, S)
    assert lo * lo <= x <= hi * hi
    return lo, hi


def iv_sqrt(a, digits: int = 12):
    assert a[0] >= 0
    return (sqrt_rat_bounds(a[0], digits)[0], sqrt_rat_bounds(a[1], digits)[1])


@cache
def atanh2_bounds(num: int, den: int) -> tuple[int, int]:
    """Rigorous integer bounds for LOG_SCALE * 2 * atanh(num / den)."""
    assert 0 <= 3 * num <= den and den > 0
    if num == 0:
        return 0, 0
    terms = 28
    assert 18 * LOG_SCALE < 8 * (2 * terms + 1) * 3**(2 * terms + 1)
    lo = sum((2 * LOG_SCALE * (num**j)) // (j * (den**j))
             for j in range(1, 2 * terms, 2))
    return lo, lo + terms + 1


def log_rat_interval(x: Q) -> tuple[Q, Q]:
    """Rigorous rational interval [lo, hi] enclosing log(x) for rational x > 0."""
    assert x > 0
    if x < 1:
        lo, hi = log_rat_interval(1 / x)
        return -hi, -lo
    if x == 1:
        return Q(0), Q(0)
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < Q(1 << max(k, 0), 1 << max(-k, 0)):
        k -= 1
    y = x * Q(1 << max(-k, 0), 1 << max(k, 0))
    assert 1 <= y < 2
    lo2, hi2 = atanh2_bounds(1, 3)
    num = y.numerator - y.denominator
    den = y.numerator + y.denominator
    assert 0 <= 3 * num <= den
    loy, hiy = atanh2_bounds(num, den)
    return Q(k * lo2 + loy, LOG_SCALE), Q(k * hi2 + hiy, LOG_SCALE)


# =============================================================================
# 1. EXACT A POSTERIORI INTEGER-POLYNOMIAL DELAY ODE ENCLOSURES
# =============================================================================

class PolyDelayEnclosure:
    """Exact rational enclosure on [t_min, max_t] via cells t = (n + x)/step, x in [0, 1]."""
    def __init__(self, polys: dict[int, list[int]], errs: dict[int, int],
                 scale: int, step: int, t_min: int):
        self.polys = polys
        self.errs = errs
        self.scale = scale
        self.step = step
        self.t_min = t_min
        self._cache: dict[Q, tuple[Q, Q]] = {}

    def eval_interval(self, t: Q, rounded: bool = False) -> tuple[Q, Q]:
        if rounded and t in self._cache:
            return self._cache[t]
        ts = t * self.step
        n = ts.numerator // ts.denominator
        if n not in self.polys:
            if (n - 1) in self.polys and ts == n:
                n -= 1
            else:
                raise ValueError(f"Point t={t} outside enclosure range")
        x = ts - n
        assert 0 <= x <= 1
        val = Q(0)
        for c in reversed(self.polys[n]):
            val = val * x + c
        err = self.errs[n]
        iv = ((val - err) / self.scale, (val + err) / self.scale)
        if rounded:
            iv = round_iv(iv)
            self._cache[t] = iv
        return iv


def build_buchstab_dickman(sign: int, max_t: int = 16, step: int = 20,
                           degree: int = 34, scale_exp: int = 64) -> PolyDelayEnclosure:
    """Enclose A_+(t) = B(t) = t*omega(t) and A_-(t) = -rho(t-1) on [1, max_t].
    ODE: (t - 1) A'(t) = sign * A(t - 1), A_sign(t) = sign on [1, 2].
    """
    scale = 10**scale_exp
    polys = {n: [scale * sign] + [0] * degree for n in range(step, 2 * step)}
    errs = {n: 0 for n in range(step, 2 * step)}
    for n in range(2 * step, max_t * step):
        back = n - step
        prev = polys[back]
        poly = [sum(polys[n - 1])]
        for i in range(degree):
            poly.append((sign * prev[i] - i * poly[i]) // (back * (i + 1)))
        deriv = [(i + 1) * poly[i + 1] for i in range(degree)] + [0]
        res = sum(abs(back * deriv[i] + (deriv[i - 1] if i else 0) - sign * prev[i])
                  for i in range(degree + 1))
        errs[n] = errs[n - 1] + (errs[back] + res + back - 1) // back
        polys[n] = poly
    assert Q(errs[max_t * step - 1], scale) < Q(1, 10**30)
    return PolyDelayEnclosure(polys, errs, scale, step, t_min=1)


def build_H2(max_s: int = 8, step: int = 20, degree: int = 34,
             scale_exp: int = 64) -> PolyDelayEnclosure:
    """Enclose H_2(s) on [0, max_s]: H_2(s)=1 on [0,1], s H_2'(s) = 2 H_2(s-1) for s>1."""
    scale = 10**scale_exp
    polys = {n: [scale] + [0] * degree for n in range(0, step)}
    errs = {n: 0 for n in range(0, step)}
    for n in range(step, max_s * step):
        back = n - step
        prev = polys[back]
        poly = [sum(polys[n - 1])]
        for i in range(degree):
            poly.append((2 * prev[i] - i * poly[i]) // (n * (i + 1)))
        deriv = [(i + 1) * poly[i + 1] for i in range(degree)] + [0]
        res = sum(abs(n * deriv[i] + (deriv[i - 1] if i else 0) - 2 * prev[i])
                  for i in range(degree + 1))
        errs[n] = errs[n - 1] + (2 * errs[back] + res + n - 1) // n
        polys[n] = poly
    assert Q(errs[max_s * step - 1], scale) < Q(1, 10**30)
    return PolyDelayEnclosure(polys, errs, scale, step, t_min=0)


def build_Q_kappa(kappa: int, max_u: int = 8, step: int = 20, degree: int = 38,
                  scale_exp: int = 64) -> PolyDelayEnclosure:
    """Enclose Q_kappa(u) = J_kappa(u)/u^kappa on [0, max_u]:
    Q_kappa(u) = 1/kappa! on [0, 1],
    u^(kappa+1) Q_kappa'(u) = -kappa (u - 1)^kappa Q_kappa(u - 1) for u > 1.
    """
    scale = 10**scale_exp
    fact = 1
    for j in range(2, kappa + 1):
        fact *= j
    c_init = scale // fact
    init_err = 1 if scale % fact else 0
    polys = {n: [c_init] + [0] * degree for n in range(0, step)}
    errs = {n: init_err for n in range(0, step)}
    for n in range(step, max_u * step):
        back = n - step
        prev = polys[back]
        a_coef = [comb(kappa, j) * (back**(kappa - j)) for j in range(kappa + 1)]
        rhs = [0] * (degree + kappa + 1)
        for i, ci in enumerate(prev):
            for j, aj in enumerate(a_coef):
                rhs[i + j] -= kappa * ci * aj
        b_coef = [comb(kappa + 1, j) * (n**(kappa + 1 - j)) for j in range(kappa + 2)]
        b0 = b_coef[0]
        poly = [sum(polys[n - 1])]
        deriv = [0] * (degree + 1)
        for i in range(degree):
            acc = rhs[i]
            for j in range(1, min(i, kappa + 1) + 1):
                acc -= b_coef[j] * deriv[i - j]
            c_next = acc // (b0 * (i + 1))
            poly.append(c_next)
            deriv[i] = (i + 1) * c_next
        deg_lhs = degree + kappa + 1
        lhs = [0] * (deg_lhs + 1)
        for i in range(degree):
            for j, bj in enumerate(b_coef):
                if i + j <= deg_lhs:
                    lhs[i + j] += deriv[i] * bj
        res = sum(abs(lhs[i] - (rhs[i] if i < len(rhs) else 0))
                  for i in range(deg_lhs + 1))
        err_prop = (kappa * errs[back] + n - 1) // n
        err_res = (res + b0 - 1) // b0
        errs[n] = errs[n - 1] + err_prop + err_res
        polys[n] = poly
    assert Q(errs[max_u * step - 1], scale) < Q(1, 10**25)
    return PolyDelayEnclosure(polys, errs, scale, step, t_min=0)


def small_primes_upto(limit: int) -> list[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i:limit + 1:i] = b"\x00" * len(sieve[i * i:limit + 1:i])
    return [i for i, v in enumerate(sieve) if v]


def certify_CN_bound(min_prime: int, cutoff: int = 10000) -> tuple[Q, Q]:
    """Rigorous enclosure of prod_{l >= min_prime} (1 + (l - 2)^(-3))."""
    primes = small_primes_upto(cutoff)
    scale = 10**24
    lo = hi = scale
    for ell in primes:
        if ell < min_prime:
            continue
        d = (ell - 2)**3
        lo += lo // d
        hi += (hi + d - 1) // d
    h = Q(1, 2 * (cutoff - 2)**2)
    return Q(lo, scale), Q(hi, scale) / (1 - h)


# =============================================================================
# 2. MAIN CERTIFICATION & EMPIRICAL VERIFICATION
# =============================================================================

def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled (do not pass -O).")
    t_start = time.time()

    print("=== [1/6] BUILDING EXACT DELAY ODE ENCLOSURES ===")
    enc_B = build_buchstab_dickman(+1, max_t=16, step=20)
    enc_Am = build_buchstab_dickman(-1, max_t=16, step=20)
    enc_H2 = build_H2(max_s=8, step=20)
    enc_Q2 = build_Q_kappa(2, max_u=8, step=20)
    enc_Q3 = build_Q_kappa(3, max_u=8, step=20)
    print(f"  Built B, -rho, H2, Q2, Q3 in {time.time() - t_start:.2f}s (all errors < 10^-25).")

    def B_iv(t: Q, rd: bool = False):
        return (Q(1), Q(1)) if t <= 2 else enc_B.eval_interval(t, rounded=rd)

    def rho_iv(s: Q, rd: bool = False):
        if s <= 1:
            return (Q(1), Q(1))
        lo, hi = enc_Am.eval_interval(s + 1, rounded=rd)
        return (-hi, -lo)

    def L_iv(u: Q, theta: Q = Q(1, 2), rd: bool = False):
        s = theta * u
        if s <= 2:
            return (Q(0), Q(0))
        return iv_scale(1 / theta, iv_sub(B_iv(s, rd), rho_iv(s - 1, rd)))

    def D_iv(u: Q, rd: bool = False):
        lo, hi = B_iv(u, rd)
        return (lo - 1, hi - 1)

    def J_lo(enc_Q: PolyDelayEnclosure, kappa: int, u: Q) -> Q:
        if u <= 0:
            return Q(0)
        lo = enc_Q.eval_interval(u, rounded=True)[0]
        return round_iv((lo * (u**kappa), lo * (u**kappa)))[0]

    # Cross-check exact Buchstab-Dickman identity e^(-gamma)*s*f(s) = B(s) - rho(s-1) on [2, 4]
    for s in [Q(5, 2), Q(3), Q(153, 40), Q(4)]:
        lhs = iv_sub(B_iv(s), rho_iv(s - 1))
        rhs = iv_scale(Q(2), log_rat_interval(s - 1))
        assert lhs[0] <= rhs[1] and rhs[0] <= lhs[1]
    log2_iv = log_rat_interval(Q(2))
    b3m1 = D_iv(Q(3))
    assert b3m1[0] <= log2_iv[1] and log2_iv[0] <= b3m1[1]
    # Explicit u = 7.65 envelope assertions (Fix F4)
    u765 = Q(153, 20)
    assert Q("4.15403") < L_iv(u765)[0] and D_iv(u765)[1] < Q("3.29517")
    print("  Verified exact Buchstab-Dickman identity & u=7.65 envelopes (4.15403 < L, D < 3.29517).")

    # =========================================================================
    print("\n=== [2/6] EXACT GLOBAL OPTIMIZATION OF L_u / D_u OVER ALL u > 4 ===")
    def omega_range_iv(a: Q, b: Q) -> tuple[Q, Q]:
        assert 1 <= a <= b
        return (B_iv(a, True)[0] / b, B_iv(b, True)[1] / a)

    def deriv_num_range(a: Q, b: Q, rd: bool = True) -> tuple[Q, Q]:
        assert Q(4) < a <= b <= Q(8)
        d_lo, d_hi = D_iv(a, rd)[0], D_iv(b, rd)[1]
        l_lo, l_hi = L_iv(a, Q(1, 2), rd)[0], L_iv(b, Q(1, 2), rd)[1]
        w_lo, w_hi = (B_iv(a - 1, rd)[0] / (b - 1), B_iv(b - 1, rd)[1] / (a - 1))
        return (Q(4) / (b - 2) * d_lo - l_hi * w_hi,
                Q(4) / (a - 2) * d_hi - l_lo * w_lo)

    # Regime Ia: (4, 6.00] -> N(u) > 0 everywhere
    assert Q(4) / Q(205, 100) * D_iv(Q(4))[0] - L_iv(Q(405, 100))[1] * Q(1) > 0
    for k in range(81, 120):
        assert deriv_num_range(Q(k, 20), Q(k + 1, 20))[0] > 0

    # Regime Ib: [6.00, 8.00] -> N'(u) < -0.2 < 0 everywhere (strictly decreasing N)
    # Fix F4: guard w_prime_lo division sign explicitly!
    for k in range(120, 160):
        a, b = Q(k, 20), Q(k + 1, 20)
        w_um2 = omega_range_iv(a - 2, b - 2)
        w_um1 = omega_range_iv(a - 1, b - 1)
        num = w_um2[0] - w_um1[1]
        w_prime_lo = num / (a - 1) if num < 0 else num / (b - 1)
        term2_hi = (-L_iv(b, Q(1, 2), True)[1] * w_prime_lo
                    if w_prime_lo < 0 else -L_iv(a, Q(1, 2), True)[0] * w_prime_lo)
        n_prime_hi = -Q(4) / ((b - 2)**2) * D_iv(a, True)[0] + term2_hi
        assert n_prime_hi < Q(-1, 5)

    # Unique critical point u* in (ua, ub) to 10+ exact digits:
    ua, ub = Q(76513051116, 10000000000), Q(76513051117, 10000000000)
    assert deriv_num_range(ua, ua, rd=False)[0] > 0
    assert deriv_num_range(ub, ub, rd=False)[1] < 0
    r_star_lo = L_iv(ua)[0] / D_iv(ub)[1]
    r_star_hi = L_iv(ub)[1] / D_iv(ua)[0]
    k_star_lo, k_star_hi = r_star_lo**2, r_star_hi**2
    q4_star_lo, q4_star_hi = r_star_lo**4, r_star_hi**4
    assert Q("1.2606450658") < r_star_lo < r_star_hi < Q("1.2606450661")
    assert Q("1.5892259822") < k_star_lo < k_star_hi < Q("1.5892259825")
    assert Q("2.5256392226") < q4_star_lo < q4_star_hi < Q("2.5256392232")

    # Regime II: [8.00, 12.00] -> R(u) < r_star_lo everywhere
    for k in range(8 * 200, 84 * 20):
        a, b = Q(k, 200), Q(k + 1, 200)
        assert L_iv(b, Q(1, 2), True)[1] / D_iv(a, True)[0] < r_star_lo
    for k in range(84 * 2, 120 * 2):
        a, b = Q(k, 20), Q(k + 1, 20)
        assert L_iv(b, Q(1, 2), True)[1] / D_iv(a, True)[0] < r_star_lo

    # Regime III: u >= 12 -> maximum principle on omega(t) gives R(u) < 1.2215 < r_star_lo
    for n in range(6 * 20, 7 * 20):
        assert omega_range_iv(Q(n, 20), Q(n + 1, 20))[1] < Q("0.57")
    for n in range(11 * 20, 12 * 20):
        assert omega_range_iv(Q(n, 20), Q(n + 1, 20))[0] > Q("0.55")
    tail_bound = (Q("0.57") * 12) / (Q("0.55") * 12 - 1)
    assert tail_bound < Q("1.2215") < r_star_lo
    print(f"  CERTIFIED UNIQUE GLOBAL MAXIMIZER u* in ({float(ua):.10f}, {float(ub):.10f}) over ALL u > 4!")
    print(f"    L(u*)/D(u*)    in ({float(r_star_lo):.10f}, {float(r_star_hi):.10f})")
    print(f"    K_all*=(L/D)^2 in ({float(k_star_lo):.10f}, {float(k_star_hi):.10f})")
    print(f"    (L/D)^4        in ({float(q4_star_lo):.10f}, {float(q4_star_hi):.10f})")
    print(f"    Global tail u>=12 strictly < {float(tail_bound):.6f} < L(u*)/D(u*).")

    # Fix F1: Certify ALL FIVE pre-sieve W_0 finite budgets at u = 7.65 AND prove 2.409 fails for W_0 = 6!
    print("  Pre-sieve modulus W_0 local product C_N and ALL FIVE u=7.65 Lean-ready budgets (Fix F1):")
    sieve765, vol765, loss_b = Q("4.15403"), Q("3.29517"), Q("0.00001")
    d_max_765 = (sieve765 - loss_b) / vol765
    cn_bounds = {}
    w0_specs = [
        (6,     5,  Q("1.048403"), Q("2.408"), Q("1.260510"), Q("0.00040")),
        (30,    7,  Q("1.010960"), Q("2.498"), Q("1.260613"), Q("0.00008")),
        (210,   11, Q("1.002936"), Q("2.518"), Q("1.260615"), Q("0.00007")),
        (2310,  13, Q("1.001563"), Q("2.521"), Q("1.260558"), Q("0.00026")),
        (30030, 17, Q("1.000811"), Q("2.523"), Q("1.260572"), Q("0.00022")),
    ]
    for W0, pmin, cn_cap, q_cap, d_out, min_net in w0_specs:
        lo_c, hi_c = certify_CN_bound(pmin)
        cn_bounds[W0] = (lo_c, hi_c)
        assert hi_c < cn_cap, f"W0={W0}: hi_c={hi_c} >= {cn_cap}"
        assert q_cap * cn_cap < d_out**4
        net = sieve765 - d_out * vol765 - loss_b
        assert net > min_net, f"W0={W0}: net={net} <= {min_net}"
        cstar_lo, cstar_hi = q4_star_lo / hi_c, q4_star_hi / lo_c
        print(f"    W0={W0:5d} (l>={pmin:2d}): C_N in ({float(lo_c):.7f}, {float(hi_c):.7f}) < {float(cn_cap):.6f} | "
              f"C*(u*) in ({float(cstar_lo):.6f}, {float(cstar_hi):.6f}) | cap={float(q_cap):.3f}, d={float(d_out):.6f}, net={float(net):.10f} > {float(min_net):.5f}")
    # Explicitly assert 2.409 FAILS at u=7.65 for W_0 = 6 (even using lower bound on C_N(6)!)
    assert Q("2.409") * cn_bounds[6][0] > d_max_765**4
    assert Q("2.409") * Q("1.048403") > d_max_765**4
    print("    [F1 red-team check] Confirmed 2.409 FAILS W_0=6 finite budget at u=7.65 (2.409*C_N(6) > d_max^4); 2.408 PASSES!")

    # =========================================================================
    print("\n=== [3/6] MULTI-BAND, WEIGHTED PINCERS & LEAN-READY FINITE BUDGETS ===")
    u844 = Q(211, 25)
    L844, D844 = L_iv(u844), D_iv(u844)
    assert Q("4.6785362") < L844[0] < L844[1] < Q("4.6785363")
    assert Q("3.7387180") < D844[0] < D844[1] < Q("3.7387181")
    sqrt125 = sqrt_rat_bounds(Q(5, 4), 12)
    kh844_lo = ((L844[0] - (D844[1] - log2_iv[0]) * sqrt125[1]) / log2_iv[1])**2
    kh844_hi = ((L844[1] - (D844[0] - log2_iv[1]) * sqrt125[0]) / log2_iv[0])**2
    assert Q("3.375486") < kh844_lo < kh844_hi < Q("3.375488")
    print(f"  Split-band u=211/25=8.44 (K_M<=1.25): K_H^max in ({float(kh844_lo):.7f}, {float(kh844_hi):.7f}) [vs 3.2256 at u=7.65]")

    # Lean-ready finite budgets (exact outward-rounded rational arithmetic):
    sieve844, vol844, high_v = Q("4.67853"), Q("3.73872"), Q("0.69315")
    assert sieve844 < L844[0] and D844[1] < vol844 and log2_iv[1] < high_v

    # Budget 1: split_pairs_u844 & weighted_split_u844 (K_M <= 1.25, K_H <= 3.37)
    dm_844, dh_844 = Q("1.11804"), Q("1.83576")
    assert Q("1.25") < dm_844**2 and Q("3.37") < dh_844**2 and dm_844 < dh_844
    net_split844 = sieve844 - (dm_844 * vol844 + (dh_844 - dm_844) * high_v) - loss_b
    assert net_split844 == Q("0.0009938732") and net_split844 > Q("0.0009")

    # Budget 2: fourth_pairs_W210 at u = 153/20 (C <= 1.002936, q_bar < 2.518)
    d4_210 = Q("1.260615")
    assert Q("2.518") * Q("1.002936") < d4_210**4
    net_4_210 = sieve765 - d4_210 * vol765 - loss_b
    assert net_4_210 == Q("0.00007927045") and net_4_210 > Q("0.00007")

    # Budget 3: split_fourth_u844 (W0=30: q_M<=1.5625, q_H<=10.90; W0=210: q_M<=1.5625, q_H<=11.25)
    dm4, dh4 = Q("1.12110"), Q("1.82198")
    assert Q("1.5625") * Q("1.010960") < dm4**4 and Q("10.90") * Q("1.010960") < dh4**4 and dm4 < dh4
    net_4split = sieve844 - (dm4 * vol844 + (dh4 - dm4) * high_v) - loss_b
    assert net_4split > Q("0.0012")
    dm4_210, dh4_210 = Q("1.11886"), Q("1.83282")
    assert Q("1.5625") * Q("1.002936") < dm4_210**4 and Q("11.25") * Q("1.002936") < dh4_210**4 and dm4_210 < dh4_210
    net_4split_210 = sieve844 - (dm4_210 * vol844 + (dh4_210 - dm4_210) * high_v) - loss_b
    assert net_4split_210 > Q("0.0005")

    # Budget 4: split_pairs_u890 (K_M <= 1.15, K_H <= 4.18)
    u890 = Q(89, 10)
    L890, D890 = L_iv(u890), D_iv(u890)
    sieve890, vol890 = Q("4.96093"), Q("3.99699")
    dm_890, dh_890 = Q("1.07239"), Q("2.04451")
    assert sieve890 < L890[0] and D890[1] < vol890
    assert Q("1.15") < dm_890**2 and Q("4.18") < dh_890**2 and dm_890 < dh_890
    net_890 = sieve890 - (dm_890 * vol890 + (dh_890 - dm_890) * high_v) - loss_b
    assert net_890 > Q("0.0007")

    # Budget 5: triband_pairs_u10 (K_low <= 1.05, K_3 <= 1.25, K_H <= 4.90)
    L10, D10, B4 = L_iv(Q(10)), D_iv(Q(10)), B_iv(Q(4))
    sieve10, vol10, vol3H = Q("5.60472"), Q("4.61460"), Q("1.24584")
    assert sieve10 < L10[0] and D10[1] < vol10 and B4[1] - 1 < vol3H
    dL, d3, dH = Q("1.02470"), Q("1.11804"), Q("2.21360")
    assert Q("1.05") < dL**2 and Q("1.25") < d3**2 and Q("4.90") < dH**2 and dL < d3 < dH
    net_3band = sieve10 - (dL * vol10 + (d3 - dL) * vol3H + (dH - d3) * high_v) - loss_b
    assert net_3band > Q("0.0004")

    print(f"  Lean budget fourth_W210 (u=7.65, C<=1.002936, q_bar<2.518):      net = {float(net_4_210):.10f} > 0.00007")
    print(f"  Lean budget split_u844  (K_M<=1.25, K_H<=3.37):                  net = {float(net_split844):.10f} > 0.0009")
    print(f"  Lean budget split4_u844 (q_M<=1.5625, q_H<=10.90, W0=30):        net = {float(net_4split):.10f} > 0.0012")
    print(f"  Lean budget split4_W210 (q_M<=1.5625, q_H<=11.25, W0=210):       net = {float(net_4split_210):.10f} > 0.0005")
    print(f"  Lean budget split_u890  (K_M<=1.15, K_H<=4.18):                  net = {float(net_890):.10f} > 0.0007")
    print(f"  Lean budget triband_u10 (K_low<=1.05, K_3<=1.25, K_H<=4.90):     net = {float(net_3band):.10f} > 0.0004")

    print("  Conditional distribution-level scaling benchmark (strictly conditional for theta > 1/2):")
    for label, th, ut in [
        ("1/2 (BV, uncond.)", Q(1, 2), Q(7651305, 1000000)),
        ("0.525 (cond.)", Q(21, 40), Q(720, 100)),
        ("4/7 (cond.)", Q(4, 7), Q(648, 100)),
        ("3/5 (cond.)", Q(3, 5), Q(608, 100)),
        ("2/3 (cond.)", Q(2, 3), Q(529, 100)),
        ("3/4 (cond.)", Q(3, 4), Q(448, 100)),
        ("1 (EH, exact wall)", Q(1), Q(5, 2)),
    ]:
        r_t = iv_div(L_iv(ut, th, True), D_iv(ut, True))
        k_t, q_t = iv_pow_pos(r_t, 2), iv_pow_pos(r_t, 4)
        print(f"    theta={label:19s} u={float(ut):6.3f}: K_all*={float(k_t[0]):.6f}, (L/D)^4={float(q_t[0]):.6f}")
    for ut in [Q(21, 10), Q(5, 2), Q(3)]:
        l_1, d_1 = L_iv(ut, Q(1)), D_iv(ut)
        assert l_1[0] <= 2 * d_1[1] and 2 * d_1[0] <= l_1[1]

    # =========================================================================
    print("\n=== [4/6] EXACT CERTIFIED w_-, w_evil, w_+ PARITY-FLOOR ENCLOSURES ===")
    def M_minus_iv(v: Q):
        return round_iv(iv_add((Q(1), Q(1)), iv_div(rho_iv(v - 2, True), B_iv(v - 1, True))))

    def parity_energy_iv(a: Q, b: Q, n_steps: int = 200):
        assert Q(2) <= a <= b
        if b == a:
            return (Q(0), Q(0)), (Q(0), Q(0))
        if b <= 3:
            vol = iv_sub(B_iv(b, True), B_iv(a, True))
            return iv_scale(Q(4), vol), (Q(0), Q(0))
        step = (b - a) / n_steps
        em_lo = em_hi = ep_lo = ep_hi = Q(0)
        b_prev = B_iv(a, True)
        mm_prev = M_minus_iv(a)
        for i in range(1, n_steps + 1):
            v_next = a + i * step
            b_next = B_iv(v_next, True)
            mm_next = M_minus_iv(v_next)
            dv_lo = b_next[0] - b_prev[1]
            dv_hi = b_next[1] - b_prev[0]
            assert dv_lo > 0
            em_lo += (mm_next[0]**2) * dv_lo
            em_hi += (mm_prev[1]**2) * dv_hi
            mp_lo = max(Q(0), 2 - mm_prev[1])
            mp_hi = 2 - mm_next[0]
            ep_lo += (mp_lo**2) * dv_lo
            ep_hi += (mp_hi**2) * dv_hi
            b_prev, mm_prev = b_next, mm_next
        return round_iv((em_lo, em_hi)), round_iv((ep_lo, ep_hi))

    print("  Per-band exact certified K_j(w_-) and K_j(w_+):")
    band_em, band_ep = {}, {}
    for j in range(2, 10):
        em, ep = parity_energy_iv(Q(j), Q(j + 1), n_steps=250 if j <= 4 else 60)
        vol = iv_sub(B_iv(Q(j + 1), True), B_iv(Q(j), True))
        km, kp = iv_div(em, vol), iv_div(ep, vol)
        band_em[j], band_ep[j] = em, ep
        print(f"    I_{j}=[{j},{j+1}]: vol={float(vol[0]):.6f}, K_{j}(w-) in ({float(km[0]):.5f}, {float(km[1]):.5f}), K_{j}(w+) in ({float(kp[0]):.5f}, {float(kp[1]):.5f})")

    # Verify u=8.90 mixed-band floor K_M(w_-) > 1.15 and u=10 3-band floor > L_10
    em_890 = (Q(0), Q(0))
    for j in range(3, 8):
        em_890 = iv_add(em_890, band_em[j])
    em_890 = iv_add(em_890, parity_energy_iv(Q(8), u890, n_steps=40)[0])
    KM_890 = iv_div(em_890, iv_sub(D_iv(u890, True), round_iv(log2_iv)))
    assert Q("1.230") < KM_890[0] and KM_890[1] < Q("1.234") and KM_890[0] > Q("1.15")
    em_low10 = (Q(0), Q(0))
    for j in range(4, 10):
        em_low10 = iv_add(em_low10, band_em[j])
    vol_low10 = iv_sub(B_iv(Q(10), True), B_iv(Q(4), True))
    vol_3_10 = iv_sub(B_iv(Q(4), True), B_iv(Q(3), True))
    Klow10 = iv_div(em_low10, vol_low10)
    K3_10 = iv_div(band_em[3], vol_3_10)
    bill_3b10 = iv_add(iv_add(iv_mul(vol_low10, iv_sqrt(Klow10, 8)), iv_mul(vol_3_10, iv_sqrt(K3_10, 8))), iv_scale(Q(2), round_iv(log2_iv)))
    assert bill_3b10[0] > L_iv(Q(10), Q(1, 2), True)[1]
    print(f"  Certified u=8.90 K_M(w-) in ({float(KM_890[0]):.5f}, {float(KM_890[1]):.5f}) > 1.15; "
          f"u=10 3-band bill(w-) > {float(bill_3b10[0]):.5f} > L_10.")

    print("  Certified global/split/continuous/4th-moment parity floors and margins:")
    for u_val in [Q(7), Q(153, 20), Q(211, 25), Q(10), Q(12)]:
        vol_H = round_iv(log2_iv)
        vol_all = D_iv(u_val, True)
        vol_M = iv_sub(vol_all, vol_H)
        em_H = iv_scale(Q(4), vol_H)
        u_int = u_val.numerator // u_val.denominator
        em_M = ep_M = (Q(0), Q(0))
        for j in range(3, min(u_int, 10)):
            em_M = iv_add(em_M, band_em[j])
            ep_M = iv_add(ep_M, band_ep[j])
        if u_int > 10:
            em_x, ep_x = parity_energy_iv(Q(10), Q(u_int), n_steps=40)
            em_M, ep_M = iv_add(em_M, em_x), iv_add(ep_M, ep_x)
        if u_val > u_int:
            em_t, ep_t = parity_energy_iv(Q(u_int), u_val, n_steps=60)
            em_M, ep_M = iv_add(em_M, em_t), iv_add(ep_M, ep_t)
        KM_m = iv_div(em_M, vol_M)
        Kall_m = iv_div(iv_add(em_H, em_M), vol_all)
        qbar_m = iv_scale(Q(4), Kall_m)
        Kall_p = iv_div(ep_M, vol_all)
        qbar_p = iv_scale(Q(4), Kall_p)
        lu = L_iv(u_val, Q(1, 2), True)
        k_thresh = iv_pow_pos(iv_div(lu, vol_all), 2)
        q_thresh_raw = iv_pow_pos(iv_div(lu, vol_all), 4)
        q_thresh_W30 = iv_div(q_thresh_raw, cn_bounds[30])
        cont_m = iv_sub(B_iv(u_val, True), rho_iv(u_val - 1, True))
        split_m = iv_add(iv_mul(vol_M, iv_sqrt(KM_m, 8)), iv_scale(Q(2), vol_H))
        glob_m = iv_mul(vol_all, iv_sqrt(Kall_m, 8))
        assert cont_m[0] > lu[1] and split_m[0] > cont_m[1] and glob_m[0] > split_m[1]
        assert Kall_m[0] > k_thresh[1] and qbar_m[0] > q_thresh_W30[1]
        assert Kall_p[1] < Q(1) < k_thresh[0] and qbar_p[0] > q_thresh_W30[1]
        if u_val >= Q(153, 20):
            assert qbar_p[0] > q_thresh_raw[1]
        else:
            assert q_thresh_W30[1] < qbar_p[0] < qbar_p[1] < q_thresh_raw[0]
        print(f"    u={float(u_val):5.2f}: K_all(w-) in ({float(Kall_m[0]):.5f}, {float(Kall_m[1]):.5f}) > {float(k_thresh[1]):.5f} | "
              f"K_M(w-) in ({float(KM_m[0]):.5f}, {float(KM_m[1]):.5f}) | q_bar(w-) in ({float(qbar_m[0]):.4f}, {float(qbar_m[1]):.4f})")
        print(f"            margins (bill-L_u): cont>{float(cont_m[0]-lu[1]):.6f}, split>{float(split_m[0]-lu[1]):.6f}, glob>{float(glob_m[0]-lu[1]):.6f}")
        print(f"            w_+ check: K_all(w+) in ({float(Kall_p[0]):.5f}, {float(Kall_p[1]):.5f}) < 1 | "
              f"q_bar(w+) in ({float(qbar_p[0]):.4f}, {float(qbar_p[1]):.4f}) vs (L/D)^4={float(q_thresh_raw[0]):.4f}, C*_W30={float(q_thresh_W30[1]):.4f}")

    # =========================================================================
    print("\n=== [5/6] EXPLICIT CERTIFIED UNCONDITIONAL B6 UPPER-SIEVE CONSTANTS ===")
    for ell in small_primes_upto(5000):
        if ell >= 7:
            assert (1 - Q(1, (ell - 2)**2))**2 * (1 + Q(2 * ell - 5, (ell - 1) * (ell - 3)**2)) == 1 + Q(1, (ell - 2)**3)
    print("  Verified exact C_N cancellation identity for all primes 7 <= l <= 5000.")

    KH_bv_chen_hi = Q(16) + Q(8) / log2_iv[0]
    KH_bv_pt_hi = Q(16) + Q(22) / log2_iv[0]
    KH_sel2d_hi = Q(64) + Q(88) / log2_iv[0]
    assert Q("27.54155") < KH_bv_chen_hi < Q("27.54157")
    assert Q("47.73929") < KH_bv_pt_hi < Q("47.73930")
    assert Q("190.95716") < KH_sel2d_hi < Q("190.95717")
    print(f"  Certified K_H <= 16 + 8/log(2)  < {float(KH_bv_chen_hi):.6f} (BV + Chen L1)")
    print(f"  Certified K_H <= 16 + 22/log(2) < {float(KH_bv_pt_hi):.6f} (Pointwise BV only)")
    print(f"  Certified K_H <= 64 + 88/log(2) < {float(KH_sel2d_hi):.6f} (Zero-BV pure 2D Selberg)")

    def G_cal_lo_grid(r: Q, s_den: int = 40) -> Q:
        """Rigorous Stieltjes lower bound on G(r) = J_2(r) + int_1^r J_2(r-s) omega(s) ds."""
        j_r = J_lo(enc_Q2, 2, r)
        if r <= 1:
            return j_r
        tot = j_r
        b_prev_hi = B_iv(Q(2), True)[1]
        k = s_den + 1
        while Q(k, s_den) < r:
            s_hi = Q(k, s_den)
            b_next_lo, b_next_hi = B_iv(s_hi + 1, True)
            dv_lo = b_next_lo - b_prev_hi
            assert dv_lo >= 0
            tot += J_lo(enc_Q2, 2, r - s_hi) * dv_lo
            b_prev_hi = b_next_hi
            k += 1
        return round_iv((tot, tot))[0]

    def G3_cal_lo_grid(r: Q, s_den: int = 40) -> Q:
        """Rigorous Stieltjes lower bound on G_3(r) = J_3(r) + int_1^r J_3(r-s) H_2'(s) ds."""
        j_r = J_lo(enc_Q3, 3, r)
        if r <= 1:
            return j_r
        tot = j_r
        h_prev_hi = enc_H2.eval_interval(Q(1), rounded=True)[1]
        k = s_den + 1
        while Q(k, s_den) < r:
            s_hi = Q(k, s_den)
            h_next_lo, h_next_hi = enc_H2.eval_interval(s_hi, rounded=True)
            dh_lo = h_next_lo - h_prev_hi
            assert dh_lo >= 0
            tot += J_lo(enc_Q3, 3, r - s_hi) * dh_lo
            h_prev_hi = h_next_hi
            k += 1
        return round_iv((tot, tot))[0]

    def certify_B6_at_u(u_val: Q, v_den: int = 25):
        vol_H_lo, vol_H_hi = round_iv(log2_iv)
        vol_all_lo, vol_all_hi = D_iv(u_val, True)
        vol_M_lo = vol_all_lo - vol_H_hi
        s_den = 2 * v_den
        v_pts = [Q(3)]
        k = 3 * v_den + 1
        while Q(k, v_den) < u_val:
            v_pts.append(Q(k, v_den))
            k += 1
        v_pts.append(u_val)

        em_sel_hi = em_hyb_hi = qm_sel_hi = qm_hyb_hi = Q(0)
        b_prev_lo = B_iv(Q(3), True)[0]
        for idx in range(len(v_pts) - 1):
            v0, v1 = v_pts[idx], v_pts[idx + 1]
            b_next_lo, b_next_hi = B_iv(v1, True)
            dv_hi = b_next_hi - b_prev_lo
            b_prev_lo = b_next_lo
            w_min = B_iv(v0 - 1, True)[0] / (v1 - 1)
            r0 = (v0 - 1) / 2
            c_sel = round_iv((v1 / (w_min * G_cal_lo_grid(r0, s_den)),) * 2)[1]
            c_bv = 4 * v0 / (v0 - 1)
            c_pt, c_l1 = min(c_sel, c_bv), min(c_sel, Q(4))
            em_sel_hi += (c_sel**2) * dv_hi
            em_hyb_hi += (c_pt * c_l1) * dv_hi
            c4_sel = round_iv(((v1 * v1) / (w_min * G3_cal_lo_grid(r0, s_den)),) * 2)[1]
            c4_min = min(c4_sel, 32 * (v0 / (v0 - 1))**2) if v1 <= 5 else c4_sel
            qm_sel_hi += (c4_sel**2) * dv_hi
            qm_hyb_hi += (c4_min**2) * dv_hi
        qH_bv_energy_hi = Q(1024) * (vol_H_hi + Q(1085, 192))
        qH_sel_energy_hi = Q(9, 4) * qH_bv_energy_hi
        return {
            "KM_sel": em_sel_hi / vol_M_lo,
            "Kall_sel": (KH_sel2d_hi * vol_H_hi + em_sel_hi) / vol_all_lo,
            "KM_hyb": em_hyb_hi / vol_M_lo,
            "Kall_hyb": (KH_bv_chen_hi * vol_H_hi + em_hyb_hi) / vol_all_lo,
            "qH_bv": qH_bv_energy_hi / vol_H_lo,
            "qH_sel": qH_sel_energy_hi / vol_H_lo,
            "qM_hyb": qm_hyb_hi / vol_M_lo,
            "qbar_hyb": (qH_bv_energy_hi + qm_hyb_hi) / vol_all_lo,
            "qbar_sel": (qH_sel_energy_hi + qm_sel_hi) / vol_all_lo,
        }

    b6_results = {}
    for u_val in [Q(153, 20), Q(211, 25), Q(10)]:
        res = certify_B6_at_u(u_val, v_den=25)
        b6_results[u_val] = res
        print(f"  Certified B6 upper bounds at u={float(u_val):5.2f}:")
        print(f"    BV+Mixed-Selberg: K_H <= {float(KH_bv_chen_hi):.3f}, K_M <= {float(res['KM_hyb']):.3f}, K_all <= {float(res['Kall_hyb']):.3f}, "
              f"q_bar <= {float(res['qbar_hyb']):.1f} (q_H <= {float(res['qH_bv']):.1f}, q_M <= {float(res['qM_hyb']):.1f})")
        print(f"    Zero-BV (elem.):  K_H <= {float(KH_sel2d_hi):.3f}, K_M <= {float(res['KM_sel']):.3f}, K_all <= {float(res['Kall_sel']):.3f}, "
              f"q_bar <= {float(res['qbar_sel']):.1f} (q_H <= {float(res['qH_sel']):.1f})")

    assert KH_bv_chen_hi < Q("27.55")
    assert b6_results[Q(153, 20)]["KM_hyb"] < Q("17.85")
    assert b6_results[Q(153, 20)]["Kall_hyb"] < Q("19.90")
    assert b6_results[Q(153, 20)]["qbar_hyb"] < Q("3290")
    assert b6_results[Q(211, 25)]["KM_hyb"] < Q("16.80")
    assert b6_results[Q(211, 25)]["Kall_hyb"] < Q("18.80")
    assert b6_results[Q(211, 25)]["qbar_hyb"] < Q("2960")

    # =========================================================================
    print("\n=== [6/6] REAL-INTEGER EMPIRICAL & LEGAL C-RECTANGLE VERIFICATION ===")
    LIMIT = 500000
    spf = list(range(LIMIT + 1))
    lam = [1] * (LIMIT + 1)
    is_p = bytearray(LIMIT + 1)
    Lambda = [0.0] * (LIMIT + 1)
    for i in range(2, LIMIT + 1):
        if spf[i] == i:
            is_p[i] = 1
            lp = log(i)
            for j in range(i, LIMIT + 1, i):
                if spf[j] == j:
                    spf[j] = i
            pk = i
            while pk <= LIMIT:
                Lambda[pk] = lp
                pk *= i
    for i in range(2, LIMIT + 1):
        lam[i] = -lam[i // spf[i]]

    C2 = 1.0
    for p in range(3, LIMIT + 1):
        if is_p[p]:
            C2 *= 1.0 - 1.0 / ((p - 1)**2)

    def mu_N_val(N):
        fac = 16.0 / 3.0
        x = N
        while x > 1:
            p = spf[x]
            if p > 5:
                fac *= (p - 1.0) / (p - 2.0)
            while x % p == 0:
                x //= p
        return C2 * fac

    def eval_target(N, u_num, u_den):
        z = 2
        while z**u_num < N**u_den:
            z += 1
        mu = mu_N_val(N)
        rows = {k: {} for k in ("true", "wm", "wev", "wp")}
        rlen = {}
        lim_p = isqrt(N - 1)
        for p in range(z, lim_p + 1):
            if not is_p[p]:
                continue
            cnt = 0
            st = swm = swev = swp = 0.0
            for m in range(p, (N - 1) // p + 1):
                if spf[m] >= p:
                    a = N - p * m
                    if gcd(a, 30) == 1:
                        cnt += 1
                        w = Lambda[a]
                        if w > 0.0:
                            st += w
                            la = lam[a]
                            lb = -lam[m]
                            swm += w * (1 - la * lb)
                            swp += w * (1 + la * lb)
                            swev += w * (1 + (1 if is_p[a] else 0) * lb)
            if cnt:
                rlen[p] = cnt
                rows["true"][p] = st
                rows["wm"][p] = swm
                rows["wev"][p] = swev
                rows["wp"][p] = swp
        def k_band(name, pred):
            T = sum(rlen[p] for p in rlen if pred(p))
            E = sum(rows[name][p]**2 / rlen[p] for p in rlen if pred(p))
            return T, (E / (mu * mu * T) if T else 0.0), E
        res = {"z": z, "mu": mu}
        for name in ("true", "wm", "wev", "wp"):
            tm, km, em = k_band(name, lambda p: p**3 < N)
            th, kh, eh = k_band(name, lambda p: p**3 >= N)
            ta, ka, ea = k_band(name, lambda p: True)
            res[name] = (tm, th, km, kh, ka, em, eh)
        return res

    for N in [10000, 30030, 100000, 246868, 500000]:
        r = eval_target(N, 153, 20)
        tm, th, km, kh, ka, em, eh = r["true"]
        _, _, km_m, kh_m, ka_m, _, _ = r["wm"]
        _, _, km_e, kh_e, ka_e, _, _ = r["wev"]
        _, _, km_p, kh_p, ka_p, _, _ = r["wp"]
        print(f"  N={N:6d} (u=7.65, z={r['z']:2d}): TRUE K=({km:.4f},{kh:.4f},{ka:.4f}) | "
              f"w_- K=({km_m:.4f},{kh_m:.4f},{ka_m:.4f}) | w_+ K=({km_p:.4f},{kh_p:.4f},{ka_p:.4f}) | |wev-wm|={abs(ka_e-ka_m):.2e}")
        assert ka_m > 1.5892 and kh_m > 3.90 and kh_p < 0.01 and abs(ka_e - ka_m) < 0.01
        if N == 246868:
            assert abs(km - 1.32184) < 1e-4 and abs(kh - 1.03211) < 1e-4 and abs(ka - 1.25104) < 1e-4
            dm, dh = 1.11804, 1.78886
            lhs_w = em / dm + eh / dh
            rhs_w = (r["mu"]**2) * (dm * tm + dh * th)
            assert lhs_w < rhs_w
            print(f"    -> N=246868 (u=7.65) weighted split pincer: LHS/RHS = {lhs_w/rhs_w:.5f} < 1 (PASSES with row 7!)")
            r844 = eval_target(N, 211, 25)
            _, _, km8, kh8, ka8, _, _ = r844["true"]
            assert km8 < 1.25 and kh8 < 3.37
            print(f"    -> N=246868 (u=8.44, z={r844['z']}): TRUE K_M={km8:.4f} < 1.25, K_H={kh8:.4f} < 3.37 (BOTH caps pass!)")

    r_odd = eval_target(10001, 153, 20)
    assert r_odd["true"][0] == 0 and r_odd["true"][1] == 0
    print("  Odd control N=10001: T_M = T_H = 0 (zero coprime-to-30 composite cells).")

    # Fix F2: 100% VALID C-rectangles at N = 500000 (strictly verifying spf[m] >= p, m > 1, p*m < N, gcd(N-pm, 30) == 1!)
    # 500000 mod 30 = 20; p == 7 mod 30, m == 1 mod 30 => N - pm == 13 mod 30 (coprime to 30).
    N_rect = 500000
    # 1. Pure-semiprime legal C-rectangle: p in [97, 307], m in [1021, 1600) with P^-(m) >= 311 > max(U_hi)
    U_hi = [p for p in range(97, 310, 30) if is_p[p]]
    V_hi = [m for m in range(1021, 1600, 30) if spf[m] >= 311]
    assert all(is_p[p] for p in U_hi)
    assert all(spf[m] >= p and m > 1 and p * m < N_rect and gcd(N_rect - p * m, 30) == 1 and is_p[m]
               for p in U_hi for m in V_hi)
    # 2. Mixed legal B3-type C-rectangles: U_mix = [7, 37] (p == 7 mod 30), P^-(m) >= 41 > max(U_mix) = 37
    U_mix = [7, 37]
    V_mix_lo = [m for m in range(1000, 13000) if m % 30 == 1 and spf[m] >= 41]  # theta_+ ~ 0.235 < 0.25
    V_mix_hi = [m for m in range(2500, 13500) if m % 30 == 1 and spf[m] >= 41]  # theta_+ ~ 0.266 > 0.25
    assert all(is_p[p] for p in U_mix)
    for V_chk in (V_mix_lo, V_mix_hi):
        assert all(spf[m] >= p and m > 1 and p * m < N_rect and gcd(N_rect - p * m, 30) == 1
                   for p in U_mix for m in V_chk)
        assert all(spf[m] > max(U_mix) for m in V_chk)

    def rect_Q_offdiag(U_r, V_r, mode):
        W = []
        for p in U_r:
            row = []
            for m in V_r:
                a = N_rect - p * m
                w = Lambda[a]
                if w > 0:
                    la = lam[a]
                    lb = -lam[m]
                    if mode == "wm":
                        w *= (1 - la * lb)
                    elif mode == "wp":
                        w *= (1 + la * lb)
                row.append(w)
            W.append(row)
        tot = off = 0.0
        for i, r1 in enumerate(W):
            for j, r2 in enumerate(W):
                ip = sum(x * y for x, y in zip(r1, r2))
                tot += ip * ip
                if i != j:
                    off += ip * ip
        return tot, off

    qhi_tr, _ = rect_Q_offdiag(U_hi, V_hi, "true")
    qhi_wm, _ = rect_Q_offdiag(U_hi, V_hi, "wm")
    qhi_wp, _ = rect_Q_offdiag(U_hi, V_hi, "wp")
    assert abs(qhi_wm / qhi_tr - 16.0) < 0.2 and qhi_wp / qhi_tr < 0.01

    print(f"  Empirical 4th-moment check on 100% legal C-rectangles at N={N_rect} (Fix F2):")
    print(f"    Pure-semiprime rect (|U|={len(U_hi)}, |V|={len(V_hi)}): Q(w_-)/Q(true)={qhi_wm/qhi_tr:.3f} (~16), Q(w_+)/Q(true)={qhi_wp/qhi_tr:.4f} (~0)")
    for tag, V_r in [("Mixed rect A (m in [1000,13000), P^->=41)", V_mix_lo),
                     ("Mixed rect B (m in [2500,13500), P^->=41)", V_mix_hi)]:
        th_m = sum(1 for m in V_r if lam[m] == -1) / len(V_r)
        th_p = 1.0 - th_m
        _, off_tr = rect_Q_offdiag(U_mix, V_r, "true")
        _, off_wm = rect_Q_offdiag(U_mix, V_r, "wm")
        _, off_wp = rect_Q_offdiag(U_mix, V_r, "wp")
        r_wm, r_wp = off_wm / off_tr, off_wp / off_tr
        m_wm, m_wp = 16 * th_m**2, 16 * th_p**2
        print(f"    {tag}: |U|={len(U_mix)}, |V|={len(V_r)}, theta_-={th_m:.3f}, theta_+={th_p:.3f}")
        print(f"      Q_off(w_-)/Q_off(true) = {r_wm:.3f} (model 16*theta_-^2 = {m_wm:.3f})")
        print(f"      Q_off(w_+)/Q_off(true) = {r_wp:.3f} (model 16*theta_+^2 = {m_wp:.3f})")
        assert abs(r_wm / m_wm - 1.0) < 0.05 and abs(r_wp / m_wp - 1.0) < 0.10
        if th_p > 0.25:
            assert r_wp > 1.0 and m_wp > 1.0

    elapsed = time.time() - t_start
    print(f"\nPASS: All SV-92 exact rational certificates & legal empirical checks passed in {elapsed:.2f}s!")
    print("Reminder: Integer binary Goldbach (1+1) is NOT proved; fixed-even parity barrier w_- is NOT broken.")


if __name__ == "__main__":
    main()
