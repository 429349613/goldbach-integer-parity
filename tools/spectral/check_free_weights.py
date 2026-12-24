"""Finite integer checks. Run with python3 -I -B tools/spectral/check_free_weights.py."""

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt, lcm, log, prod

SAMPLES = (12014, 16646, 30030, 131078)
SMALL = (2, 3, 5)
BANDS = ((7, 11, 13, 17, 19, 23), (29, 31, 37, 41, 43))
ROWS = (1, 2, 3, 6, 7, 11, 17, 29, 31, 34, 55, 121)
COLS = (*range(1, 65), 11 * 11, 17 * 29, 23 * 23, 31 * 43)


def sieve(n):
    spf = list(range(n + 1))
    for p in range(2, isqrt(n) + 1):
        if spf[p] == p:
            for i in range(p * p, n + 1, p):
                if spf[i] == i:
                    spf[i] = p
    return spf


SPF = sieve(max(SAMPLES))


def factors(n):
    while n > 1:
        yield SPF[n]
        n //= SPF[n]


def subsets(xs):
    for r in range(len(xs) + 1):
        yield from combinations(xs, r)


def harmonic(ps):
    return sum((F(1, p) for p in ps), F(0))


def source(N, d):
    if gcd(N, d) > 1:
        return F(0)
    phi = d
    for p in set(factors(d)):
        phi -= phi // p
    return F(1, phi)


def labels(N, d):
    out = [tuple(p for p in ps if d * N % p) for ps in BANDS]
    assert all(out), (N, d)
    return out


def crt(N, d, e):
    g = gcd(d, e)
    if N % g:
        return 0, F(0)
    m = d * (e // g)
    r = d * ((N // g) * pow(d // g, -1, e // g) % (e // g))
    count = ((2 * N - 1) // 3 - r) // m - (N // 3 - r) // m
    assert abs(3 * m * count - N) <= 3 * m
    return count, F(1, m)


def check_rows(N, I):
    collisions = incompatible = 0
    for d in ROWS:
        groups = labels(N, d)
        mass = prod(map(harmonic, groups))
        mods = [d * prod(qs) for qs in product(*groups)]
        expected = source(N, d) * prod(harmonic(q-1 for q in ps) for ps in groups)
        assert sum(source(N, m) for m in mods) == expected
        actual = Counter()
        base = Counter()
        for n in I:
            if n % d:
                continue
            marks = prod(sum(n % q == 0 for q in ps) for ps in groups)
            for e in COLS:
                if (N - n) % e == 0:
                    base[e] += 1
                    actual[e] += marks
        for e in COLS:
            old, D = crt(N, d, e)
            count, density = zip(*(crt(N, m, e) for m in mods))
            assert old == base[e] and sum(count) == actual[e]
            keep = prod(harmonic(q for q in ps if e % q) for ps in groups)
            assert sum(density) / mass == D * keep / mass
            incompatible += D == 0
            collisions += bool(D and keep < mass)
    assert collisions and incompatible
    # Inject forbidden markers. The same-q covariance changes sign.
    bad = [p for ps in BANDS for p in ps if not N % p]
    for q in [2] + bad:
        count, D = crt(N, q, q)
        assert count == sum(not x % q and not (N - x) % q for x in I) > 0
        assert D - F(1, q * q) == F(q - 1, q * q)
        assert source(N, q) == 0 < F(1, q-1)
        if N == 16646 and q == 7:
            assert count == 793
    ps = labels(N, 1)[0]
    for qs in (ps, ps + (2,)):
        h = harmonic(qs)
        mean = 1 - 2 * harmonic(qs) / h + sum(
            crt(N, p, q)[1] for p in qs for q in qs) / h**2
        correct = sum(F(q - 1 if N % q == 0 else -1, q*q) for q in qs) / h**2
        assert mean == correct and (mean > 0) == (2 in qs)
        # Compare the actual signed reflection to CRT with its rounding retained.
        hits = [sum(x % q == 0 for q in qs) for x in I]
        pair = sum(a*b for a,b in zip(hits, reversed(hits)))
        assert sum(hits) == sum(crt(N, q, 1)[0] for q in qs)
        assert pair == sum(crt(N, p, q)[0] for p in qs for q in qs)
        signed = len(I)*h*h - 2*h*sum(hits) + pair
        norm = len(I)*h*h - 2*h*sum(hits) + sum(a*a for a in hits)
        joint = Counter(a+b for a,b in zip(hits, reversed(hits)))
        assert sum(k*(2*h-i)**2 for i,k in joint.items()) == 2*(norm+signed)
    print(f"  CRT rows={len(ROWS)*len(COLS)} incompatible={incompatible}"
          f" compatible_collisions={collisions} bad_injected={[2]+bad}")


def holdout(N, I, fact):
    # epsilon=1/20, nu=1/80. No floating point at cutoffs.
    cap, lo, hi, large = N**9, N**37, N**19, N**11
    band = {p for p in range(2, isqrt(N) + 1) if SPF[p] == p
            and p**80 > lo and p**40 <= hi and N % p}
    primes = composite = repeated = 0
    for n, fs in zip(I, fact):
        if fs[-1]**20 <= large:
            continue
        a = n // fs[-1]
        # Sum over all square-free divisors of n, including the empty set.
        assert band.isdisjoint(fs)
        value = 0
        for s in subsets(set(fs)):
            d = prod(s)
            if d**20 <= cap:
                value += (-1)**len(s)
            else:
                assert d**80 >= lo
        assert value == int(a == 1)
        primes += a == 1
        composite += a > 1
        repeated += len(set(fs)) < len(fs)
    assert primes and composite and repeated
    print(f"  holdout band={sorted(band)} primes={primes}"
          f" composites={composite} repeated={repeated} mismatches=0")


def gram(N):
    cases = Counter()
    for q in range(2, 65):
        p = SPF[q]
        if set(factors(q)) != {p}:
            continue
        # c_{p^a} by the divisor sum, averaged over all residues.
        c = [q * int(i == 0) - (q // p) * int(i % (q // p) == 0)
             for i in range(q)]
        phi = q - q // p
        assert sum(x*x for x in c) == q * phi
        inner = F(sum(x * c[(i-N) % q] for i, x in enumerate(c)), q * phi)
        if N % q == 0:
            key, want = "same", F(1)
        elif N % (q // p):
            key, want = "orthogonal", F(0)
        else:
            key, want = ("opposite" if p == 2 else "negative"), -F(1, p-1)
        assert inner == want
        if key == "opposite":
            assert all(x == -c[(i-N) % q] for i, x in enumerate(c))
        cases[key] += 1
    assert len(cases) == 4
    print(f"  prime_power_Gram(q<=64)={dict(sorted(cases.items()))}")


def check_signs(N, I, fact):
    z = isqrt((N - 1) // 3)
    assert z*z < I.start and z**3 > N
    assert max(BANDS[1]) <= z and prod(map(max, BANDS)) < I.start
    medium = [p for p in range(6, z+1) if SPF[p] == p]
    # A single small-prime block, depth 2. Keep the third-order D term.
    u = {prod(s): (-1)**len(s) for s in subsets(SMALL) if len(s) <= 2}
    inv_m = 1 / sum(F(v, d) for d, v in u.items())
    t = {**u, 30: -1}
    for p in medium:
        for d, v in u.items():
            t[p*d] = -v
    assert inv_m == F(10, 3)
    # Original expansion of T and hat(V-T), by row and by every marker pair.
    cols = {}
    scales = {}
    for d in t:
        ps = labels(N, d)
        scales[d] = 1 / prod(map(harmonic, ps))
        cols[d] = [d * prod(qs) for qs in product(*ps)]
    unit = 3 * lcm(*(s.denominator for s in scales.values()))
    mult = {d: int(unit*s) for d, s in scales.items()}
    assert all(mult[d] == unit*s for d, s in scales.items())
    # Coefficient pair (a,b) means (a+b/log N)/unit. Certify both endpoints
    # of an enclosing interval for log N using the Taylor series bound on e.
    k = int(10 * log(N))
    assert F(271829, 100000)**k < N**10 < F(271828, 100000)**(k+1)
    gs, signs = [], Counter()
    semis = squares = marked = thin = 0
    all_marks = labels(N, 1)
    for n, fs in zip(I, fact):
        unique = set(fs)
        h = len(unique.intersection(SMALL))
        U, D = 1 - h + comb(h, 2), comb(h, 3)
        mids = [p for p in unique if 5 < p <= z]
        P, A = int(len(fs) == 1), int(len(fs) == 2 and fs[0] > z)
        T = U - D - U * len(mids)
        assert T <= P + A == int(fs[0] > z)
        # Independent full expansion. Scale only the nonzero rows.
        raw_t = raw_a = raw_b = 0
        for d, v in t.items():
            if n % d:
                continue
            raw_t += v
            count = sum(n % m == 0 for m in cols[d])
            raw_a -= v * mult[d] * count
            raw_b += u.get(d, 0) * (10 * mult[d] // 3) * count
        assert raw_t == T
        # Group small divisors first, with the marker p itself removed.
        def marker(d):
            return mult[d] * prod(len(unique.intersection(ps)) for ps in labels(N, d))
        M = marker(1)
        tagged = all(any(q in unique for q in ps) for ps in all_marks)
        assert tagged == bool(M)
        assert raw_a == (D-U)*M + U * sum(marker(p) for p in mids)
        assert raw_b == U * (10*M // 3)
        a, b = (P + A - T) * unit - raw_a, -raw_b
        if len(fs) <= 2:
            assert T == P + A and a == b == 0
        if not tagged:
            assert b == 0 and a >= 0
        if a or b:
            assert (a*k + 10*b) * (a*(k+1) + 10*b) > 0
            sign = 1 if a*k + 10*b > 0 else -1
        else:
            sign = 0
        if sign < 0:
            assert tagged and len(fs) >= 3
        signs[sign] += 1
        gs.append((a, b, sign))
        marked += tagged
        semis += len(fs) == 2
        squares += len(fs) == 2 and fs[0] == fs[-1]
        thin += A
    assert signs[1] and signs[-1] and semis and squares
    print(f"  miniature z={z} semis={semis} prime_squares={squares}"
          f" thin={thin} tagged={marked} G(-,0,+)={tuple(signs[i] for i in (-1,0,1))}")
    # Exact polynomial coefficients in 1/log N, including the midpoint.
    norm, signed, square, same, cross = ([0]*3 for _ in range(5))
    for (a,b,s), (c,d,r) in zip(gs, reversed(gs)):
        for target, x, y, z0, w in ((norm,a,b,a,b), (signed,a,b,c,d),
                                   (square,a+c,b+d,a+c,b+d),
                                   (same if r*s >= 0 else cross,a,b,c,d)):
            target[0] += x*z0
            target[1] += x*w + y*z0
            target[2] += y*w
    assert all(square[j] == 2*(norm[j] + signed[j]) and
               signed[j] == same[j] + cross[j] for j in range(3))
    def evaluate(poly):
        with localcontext() as ctx:
            ctx.prec = 40
            L = Decimal(N).ln()
            return sum(Decimal(v) / L**i for i, v in enumerate(poly)) / unit**2
    print("  rounded G sums " + " ".join(f"{name}={evaluate(v):.6f}" for name, v in
          zip(("norm2","signed","same","opposite","sum_square"),(norm,signed,same,cross,square))))


def main():
    if not __debug__:
        raise RuntimeError("This script requires assertions")
    partial = sum(F(1, factorial(j)) for j in range(11))
    assert F(271828, 100000) < partial < partial + F(1, 10*factorial(10)) < F(271829, 100000)
    assert all(SPF[p] == p for ps in BANDS for p in ps)
    for N in SAMPLES:
        I = range(N//3 + 1, (2*N-1)//3 + 1)
        assert I[0] + I[-1] == N and I[len(I)//2] == N//2
        print(f"N={N} I=[{I[0]},{I[-1]}] size={len(I)} midpoint={N//2}")
        fact = [tuple(factors(n)) for n in I]
        check_rows(N, I)
        holdout(N, I, fact)
        check_signs(N, I, fact)
        gram(N)
    for r, want in ((3, -2), (5, 6)):
        values = []
        for s in subsets(range(r)):
            assert 80*len(s) <= 36*r or 80*len(s) >= 37*r
            if 80*len(s) <= 36*r:
                values.append((-1)**len(s))
        assert sum(values) == want and sum(values[1:]) == want-1
        print(f"model equal factors={r} total={want} omit_empty={want-1}")
    print("PASS finite identities and holdouts only")



def verify_cost():
    """Rational bounds for the constants, not for the asymptotic remainders."""
    from math import factorial
    def exp_upper(x, degree=90):
        assert 0 <= x < degree + 2
        total = sum(x**j / factorial(j) for j in range(degree + 1))
        return total + x**(degree+1) / factorial(degree+1) / (1 - x/(degree+2))

    h = F(299, 100)
    assert exp_upper(h) < 20
    harmonic = sum(F(1, i) for i in range(1, 201))
    # gamma <= H_200 - log(200)
    assert F(200**2, 1) / exp_upper(2 * harmonic) > F(31, 100)
    error = exp_upper(F(4)) * F(2**13, factorial(13)) / (1 - F(4, 14*15))
    assert error < F(1, 1000)
    assert exp_upper(error) < F(101, 100)
    assert 1 - exp_upper(error)*error > F(99, 100)
    lower = F(6400*31, 100) * (F(99, 100)*h**2 - F(202, 100)*h - F(101, 100))
    assert lower > 3000
    print("lower constant >", lower, "> 3000; exponent bound", F(30,80) + F(1,2))


if __name__ == "__main__":
    verify_cost()
    main()
