#!/usr/bin/env python3
"""
Pure-stdlib verification suite for notes/ideas/20261225-429349613-哥德巴赫Frey椭圆曲线与2Selmer确定性刚性.md:
  1. Exact local Kummer 2-descent dim_F2 Sel_2(E_{m,n}) and exact closed-form psi_N(m) on 27 even N (0 errors).
  2. Deterministic |Sel_2(E_{p,q})| == 4 (100%) vs |Sel_2(E_{p,q1*q2})| >= 8 (100%) on N = 2^k and N = 2*R
     at p == 3 (mod 8), psi_N(p) = +1.
  3. Channel I zero-semiprime L-value sieve positive margin at plain theta = 1/2 (s = 2.5, beta = 1/5).

Runs under `python -E -S -B -X utf8 check_frey_selmer_key.py`.
"""
from collections import Counter
import math


def sieve_primes(limit):
    is_p = bytearray([1]) * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i, v in enumerate(is_p) if v], is_p


def factorize(n):
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def is_squarefree(n):
    fac = factorize(n)
    return all(e == 1 for e in fac.values()), fac


def mu_from_fac(fac):
    if any(e > 1 for e in fac.values()):
        return 0
    return -1 if (len(fac) & 1) else 1


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def jacobi(a, n):
    res = 1
    a %= n
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            if (n & 7) in (3, 5):
                res = -res
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def rad_odd(n):
    while (n & 1) == 0:
        n >>= 1
    r = 1
    for p in factorize(n):
        r *= p
    return r


def sq_class_odd(x, l):
    v = 0
    while x % l == 0:
        x //= l
        v += 1
    ns = 0 if legendre(x, l) == 1 else 1
    return (v & 1) | (ns << 1)


def sq_class_2(x):
    v = 0
    while (x & 1) == 0:
        x >>= 1
        v += 1
    r = x & 7
    b1 = 1 if r in (3, 7) else 0
    b2 = 1 if r in (5, 7) else 0
    return (v & 1) | (b1 << 1) | (b2 << 2)


def sq_class_inf(x):
    return 1 if x < 0 else 0


def add_to_basis(basis, vec):
    for b in basis:
        vec = min(vec, vec ^ b)
    if vec:
        basis.append(vec)
        basis.sort(reverse=True)
        return True
    return False


def local_kummer_odd(m, n, l):
    basis = []
    N = m + n
    for d1, d2 in ((-m * n, -m), (m, m * N), (-n, -N)):
        add_to_basis(basis, sq_class_odd(d1, l) | (sq_class_odd(d2, l) << 2))
    if len(basis) == 2:
        return basis

    def try_x(num, den):
        a, b, c = num, num - m * den, num + n * den
        if a == 0 or b == 0 or c == 0:
            return False
        if sq_class_odd(a * b * c * den, l) == 0:
            add_to_basis(basis, sq_class_odd(a * den, l) | (sq_class_odd(b * den, l) << 2))
            return len(basis) == 2
        return False

    for base in (0, m, -n):
        for k in range(5):
            pk = l ** k
            for u in range(1, min(l, 40)):
                if try_x(base + pk * u, 1) or try_x(base - pk * u, 1):
                    return basis
    for den_pow in range(4):
        den = l ** den_pow
        for num in range(-30, 31):
            if num != 0 and try_x(num, den):
                return basis
    rng = 1234567
    for _ in range(500):
        rng = (rng * 1103515245 + 12345) & 0x7FFFFFFF
        u = (rng % (l - 1)) + 1
        for base in (0, m, -n):
            if try_x(base + u, 1) or try_x(base + l * u, 1) or try_x(base + l * l * u, 1):
                return basis
    raise RuntimeError(f"local_kummer_odd failed at l={l}, m={m}, n={n}")


def local_kummer_2(m, n):
    basis = []
    N = m + n
    for d1, d2 in ((-m * n, -m), (m, m * N), (-n, -N)):
        add_to_basis(basis, sq_class_2(d1) | (sq_class_2(d2) << 3))
    if len(basis) == 3:
        return basis

    def try_x(num, den):
        a, b, c = num, num - m * den, num + n * den
        if a == 0 or b == 0 or c == 0:
            return False
        if sq_class_2(a * b * c * den) == 0:
            add_to_basis(basis, sq_class_2(a * den) | (sq_class_2(b * den) << 3))
            return len(basis) == 3
        return False

    for base in (0, m, -n):
        for k in range(8):
            pk = 1 << k
            for u in range(-15, 16, 2):
                if try_x(base + pk * u, 1):
                    return basis
    for den_pow in range(1, 8):
        den = 1 << den_pow
        for num in range(-31, 32, 2):
            if try_x(num, den):
                return basis
    for base in (0, m, -n):
        for den_pow in range(1, 6):
            den = 1 << den_pow
            for off in range(-31, 32):
                if try_x(base * den + off, den):
                    return basis
    raise RuntimeError(f"local_kummer_2 failed at m={m}, n={n}")


def compute_sel2_dim(m, n):
    N = m + n
    odd_primes = sorted((set(factorize(m)) | set(factorize(n)) | set(factorize(N))) - {2})
    gens = [-1, 2] + odd_primes
    k = len(gens)
    eqs = []

    def add_place(D, J_basis, sq_fn):
        ann = []
        for mask in range(1, 1 << D):
            if all((bin(mask & b).count("1") & 1) == 0 for b in J_basis):
                add_to_basis(ann, mask)
        half = D // 2
        g_imgs = [sq_fn(g) for g in gens]
        for a in ann:
            a1, a2 = a & ((1 << half) - 1), a >> half
            row = 0
            for j in range(k):
                if bin(a1 & g_imgs[j]).count("1") & 1:
                    row |= 1 << j
                if bin(a2 & g_imgs[j]).count("1") & 1:
                    row |= 1 << (k + j)
            add_to_basis(eqs, row)

    add_place(2, [3], sq_class_inf)
    add_place(6, local_kummer_2(m, n), sq_class_2)
    for l in odd_primes:
        add_place(4, local_kummer_odd(m, n, l), lambda x, l=l: sq_class_odd(x, l))
    return 2 * k - len(eqs)


def exact_w2(m, N):
    v2, t = 0, N
    while (t & 1) == 0:
        t >>= 1
        v2 += 1
    Nodd8, m8 = t & 7, m & 7
    if v2 == 1:
        return (1 if m8 in (5, 7) else -1) if Nodd8 in (1, 5) else (1 if m8 in (3, 5) else -1)
    if v2 == 2:
        return (-1 if m8 == 1 else 1) if Nodd8 in (1, 5) else (-1 if m8 == 5 else 1)
    if v2 == 3:
        return -1 if m8 == 1 else 1
    if v2 == 4:
        return 1 if m8 in (1, 5) else -1
    return 1 if m8 == 5 else -1


def exact_psi(m, N):
    n = N - m
    ro = rad_odd(N)
    sign_N = 1 if (len(factorize(ro)) % 2 == 0) else -1
    rec_sign = 1 if (N % 4 == 2) else (1 if (n % 4 == 1) else -1)
    return (-1) * exact_w2(m, N) * sign_N * jacobi(m, ro) * rec_sign


def T3_exact(beta, steps=400):
    du1 = (1.0 / 3.0 - beta) / steps
    total = 0.0
    for i in range(steps):
        u1 = beta + (i + 0.5) * du1
        inner = -(1.0 / (1.0 - u1)) * math.log(u1 / (1.0 - 2.0 * u1))
        total += (inner / u1) * du1
    return total


def main():
    # 1. Steinberg-Reciprocity Parity Transducer across 27 diverse even N
    checked = 0
    for N in (6, 8, 10, 12, 14, 16, 18, 20, 24, 30, 32, 36, 42, 48, 60, 64, 72, 96, 100, 120, 128, 210, 256, 300, 512, 1000, 2310):
        for m in range(1, min(N, 150), 2):
            n = N - m
            if math.gcd(m, n) != 1:
                continue
            sqm, fm = is_squarefree(m)
            sqn, fn = is_squarefree(n)
            if not (sqm and sqn):
                continue
            d = compute_sel2_dim(m, n)
            w_sel = 1 if (d % 2 == 0) else -1
            assert w_sel == exact_psi(m, N) * mu_from_fac(fm) * mu_from_fac(fn)
            checked += 1
    assert checked == 511
    print(f"[1/3] Steinberg-Reciprocity transducer verified on {checked}/511 pairs across 27 even N (0 errors).")

    # 2. Deterministic |Sel_2(E_{p,q})| == 4 vs |Sel_2(E_{p,q1*q2})| >= 8 on N = 2^k and N = 2*R
    primes, _ = sieve_primes(17000)
    pp_total = ps_total = 0
    for N in (256, 512, 1024, 2048, 4096, 8192, 2 * 1009, 2 * 1013, 2 * 1019, 2 * 1021, 2 * 2003, 2 * 5003, 2 * 5009):
        c_pp, c_ps = Counter(), Counter()
        for p in primes:
            if p >= N:
                break
            if p == 2 or N % p == 0 or (p & 7) != 3 or exact_psi(p, N) != 1:
                continue
            n = N - p
            sqm, fn = is_squarefree(n)
            if not sqm:
                continue
            sz = 1 << compute_sel2_dim(p, n)
            if len(fn) == 1:
                assert sz == 4, (N, p, n, sz)
                c_pp[sz] += 1
            elif len(fn) == 2:
                assert sz >= 8, (N, p, n, sz)
                c_ps[sz] += 1
        pp_total += sum(c_pp.values())
        ps_total += sum(c_ps.values())
    assert pp_total >= 150 and ps_total >= 400, (pp_total, ps_total)
    print(f"[2/3] Deterministic rigidity verified: {pp_total}/{pp_total} Goldbach pairs have |Sel_2|==4, "
          f"{ps_total}/{ps_total} prime+semiprime pairs have |Sel_2|>=8.")

    # 3. Channel I zero-semiprime L-value sieve margin at theta = 1/2
    beta = 0.20  # s = 0.5 / 0.2 = 2.5 (5-primes impossible since 5*0.2 = 1)
    L_sieve = 4.0 * math.log(2.5 - 1.0)
    t3 = T3_exact(beta)
    margin_true = L_sieve - 2.0 * t3
    assert abs(margin_true - 0.8097) < 1e-3
    L_26 = 4.0 * math.log(2.6 - 1.0)
    t3_26 = T3_exact(0.5 / 2.6)
    assert L_26 - 4.0 * t3_26 > 0.03
    print(f"[3/3] Channel I theta=1/2 sieve margin: beta=0.20 => L={L_sieve:.4f}, 2*T3={2*t3:.4f}, "
          f"L-2*T3={margin_true:+.4f} > 0; s=2.6 => L-4*T3={L_26 - 4*t3_26:+.4f} > 0.")


if __name__ == "__main__":
    main()
