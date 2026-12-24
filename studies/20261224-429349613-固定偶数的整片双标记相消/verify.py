"""Finite, exact replay of the fixed mark-region samples. Python 3.14, stdlib only."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import gcd, isqrt, lcm, prod


def equal(actual, expected, *where):
    if actual != expected:
        raise AssertionError((where, actual, expected))


# A linear least-prime-factor sieve. No divisor sums are precomputed by multiples.
N, Y, H, D = 500_000, 3, 6, 13
low = [0] * (N + 1)
high = [1] * (N + 1)
mu = [1] * (N + 1)
smooth = [1] * (N + 1)
primes = []
for x in range(2, N + 1):
    if not low[x]:
        low[x] = x
        primes.append(x)
    p = low[x]
    z = x // p
    high[x] = max(p, high[z])
    mu[x] = -mu[z] if z % p else 0
    smooth[x] = smooth[z] * (p if p <= Y else 1)
    for t in primes:
        if t > p or t * x > N:
            break
        low[t * x] = t


def factors(n):
    while n > 1:
        yield low[n]
        n //= low[n]


def divisors(n):
    ds = [1]
    while n > 1:
        p = low[n]
        size, power = len(ds), 1
        while n % p == 0:
            power *= p
            n //= p
            for j in range(size):
                ds.append(ds[j] * power)
    return ds


# Solve (mu*mu)*1=mu by triangular inversion. Cross-check by local coefficients.
f = {1: 1}
for d in range(2, D + 1):
    f[d] = mu[d] - sum(f[u] for u in divisors(d) if u != d)
    equal(f[d], prod({1: -2, 2: 1}.get(i, 0)
                     for i in Counter(factors(d)).values()), d)


def forward(n):
    """Construct a single mark from the sorted prime word, or return None."""
    if not mu[n] or smooth[n] > H:
        return None
    ps = list(factors(n))
    tail = ps.pop()
    if tail < D:
        b = 1
        for p in ps + [tail]:
            b *= p
            if b >= D:
                return 1, n // b, b
        raise AssertionError(n)
    if tail * tail <= n:
        b = tail * smooth[n]
        return 2, n // b, b
    if n // tail >= D:
        return 3, tail, n // tail
    return None


def inverse(n, ds, defect=""):
    """Check every cut, including cuts of non-squarefree products. No elif."""
    result = []
    for b in ds:
        if b < D or not mu[b] or smooth[b] > H:
            continue
        a = n // b
        if a < 2 or not mu[a] or low[a] <= Y:
            continue
        p, s = high[b], smooth[b]
        if (max(high[a], p, b // p) < D and
                (p < low[a] or (defect == "order" and p == low[a])) and
                (defect != "root" or b * b <= n)):
            result.append((1, a, b))
        if (p >= D and b == p * s and (defect == "max" or high[a] < p)
                and (defect == "half" or a >= (p + s - 1) // s)):
            result.append((2, a, b))
        if a == low[a] and b < a:
            result.append((3, a, b))
    return sorted(result)


@cache
def short(n):
    return tuple(d for d in divisors(n) if d <= D)


def marks():
    equal(mu[1] + f[1], 2, "C=1 outside range")
    # Independent sign and smooth-part tests use divisor sums and a single gcd.
    smooth_cap = 6**N.bit_length()
    for n in range(2, D*D+1):
        equal(sum(mu[d] for d in divisors(n)), 0, "mu inverse", n)
    tests = ((170, 2197, (7, 116, 273, 339, 836, 289, 507)),
             (2198, N, (1, 51361, 138762, 166355, 112499, 70729, 124451)))
    for start, end, expected in tests:
        counts = [0] * 7
        surviving_W = 0
        for n in range(start, end + 1):
            ds = divisors(n)
            equal(sum(mu[d] for d in ds), 0, "mu inverse", n)
            equal(gcd(n, smooth_cap), smooth[n], "smooth", n)
            label = forward(n)
            equal(inverse(n, ds), [] if label is None else [label], "cuts", n)
            direct = {d: f[d] for d in ds if d <= D}
            W = -sum(direct.values())
            value = 0
            if label:
                branch, a, b = label
                equal(gcd(a, b), 1, n)
                equal(D**2 <= b*b <= max(D**4, H*H*n), True, n)
                split = [(r*t, f[r]*f[t]) for r in short(a) for t in short(b) if r*t <= D]
                equal(len(split), len(direct), "short multiplicities", n)
                equal(dict(split), direct, "short weights", n)
                value = mu[a]*mu[b] + sum(v for _, v in split)
                counts[branch - 1] += 1
                counts[3] += int(value != 0)
            elif smooth[n] > H:
                counts[6] += 1
            elif not mu[n]:
                counts[5] += 1
                surviving_W += int(W != 0)
            else:
                equal(n // high[n] < D < high[n], True, n)
                counts[4] += 1
            bad = int(smooth[n] > H) * (mu[n] - W)
            equal(value, mu[n]**2 * (mu[n] - W - bad), "zero extension", n)
            equal(mu[n]**2 * (W + value + bad), mu[n], "full square sieve", n)
        equal(tuple(counts), expected, start, end)
        print("marks", start, end, "branches,nonzero,unmarked,nonsf,bad", counts,
              "good nonsf with nonzero W", surviving_W)
    for n, b, v in ((2310, 30, -2), (3003, 39, -6)):
        paths = inverse(n, divisors(n))
        value = mu[n] + sum(f[d] for d in short(n))
        equal((paths, value), ([(1 if n == 2310 else 2, 77, b)], v), "holdout", n)
        print("holdout", n, paths, value)
    wrong = mu[3003] + sum(f[d] for d in short(3003) if d < D)
    equal(wrong, -4)
    print("fault strict short cut", 3003, wrong)
    for n, fault, extra in ((245, "order", (1, 7, 35)), (442, "max", (2, 17, 26)),
                             (255, "half", (2, 5, 51)), (210, "root", (1, 7, 30))):
        correct, mutant = (inverse(n, divisors(n), d) for d in ("", fault))
        equal(set(correct) ^ set(mutant), {extra}, n)
        print("fault", fault, n, correct, "->", mutant)
    equal(mu[210] + sum(f[d] for d in short(210)), 2)
    print("C=1 residual 2 outside range, C=210 residual 2")


def fourier():
    """Radix-two transform of closed-form coefficients in the fixed test field."""
    P, M = 65537, 512
    w = pow(3, (P - 1)//M, P)
    equal(pow(w, M//2, P), P - 1)

    def transform(v, z):
        if len(v) == 1:
            return v
        a, b = (transform(v[i::2], z*z % P) for i in (0, 1))
        b = [x * pow(z, j, P) for j, x in enumerate(b)]
        return [(x + s*y) % P for s in (1, -1) for x, y in zip(a, b)]

    v = [M//2] + [2*pow(1 - pow(w, -h, P), -1, P) % P if h % 2 else 0
                   for h in range(1, M)]
    step = [a * pow(M, -1, P) % P for a in transform(v, w)]
    for d in range(-255, 256):
        equal(step[d], int(d >= 0), "step", d)
    for b in (30, 39, 29, 40):
        equal(step[3003//b - 77] - step[2309//b - 77], int(2310 <= 77*b <= 3003), b)
    for r, t in product(range(1, 14), repeat=2):
        equal(step[13//t - r], int(r*t <= D), r, t)
    faults = sum(step[d] != step[-d] for d in range(-255, 256))
    equal(faults, 510)
    print("Fourier differences 511, windows 4, short cuts 169, sign faults", faults)


def local():
    """Count by additive convolution of residue sets, all totals simultaneously."""
    checked = 0
    for p in (2, 3, 5, 7, 11):
        P = p*p
        rows = [range(p**i, P, p**i) for i in range(3)]
        for i, j in product(range(3), repeat=2):
            actual = Counter((a + b) % P for a in rows[i] for b in rows[j])
            for X in range(P):
                if max(i, j) == 2 or (i == j == 1 and X % p):
                    expected = 0
                elif not i + j:
                    expected = P - 2 + (X == 0)
                else:
                    expected = p - 1 - int(X != 0 and X % p == 0)
                sieve = 0
                for a, b in product((0, 2), repeat=2):
                    e, h = sorted((max(a, i), max(b, j)))
                    if X % p**e == 0:
                        sieve += (-1)**((a+b)//2) * p**(2-h)
                equal((actual[X], sieve), (expected, expected), p, X, i, j)
                checked += 1
    equal(checked, 1872)
    print("local counts", checked)


@cache
def image(R, t):
    """Map residues T*z modulo R to the first nonnegative z, no modular inverse."""
    out = {}
    z, x = 0, 0
    while x not in out:
        out[x] = z
        x = (x + t) % R
        z += 1
    equal((x, z), (0, R // gcd(R, t)))
    return out


def solution(X, R, T):
    return image(R, T % R).get(X % R)


def crt():
    c = Counter()
    for R, T in product(range(1, 37), repeat=2):
        for X in range(2, 102, 2):
            h, d = gcd(R, T), gcd(X, R)
            z = solution(X, R, T)
            equal(z is None, bool(X % h), X, R, T)
            if z is None:
                c["incompatible"] += 1
                continue
            k, M = d//h, R//d
            w = X//d * pow(T//h, -1, M) % M
            equal((z, gcd(w, M), T*k*M), (k*w, 1, lcm(R, T)), X, R, T)
            has_point = (z or R//h) * T < X
            c["compatible"] += 1
            c["nonempty k>1"] += int(has_point and k > 1)
            c["nonempty h>1"] += int(has_point and h > 1)
            c["sign fault"] += int((2*z) % (R//h) != 0)
    equal(c, dict(compatible=53843, incompatible=10957,
                  **{"nonempty k>1": 5294, "nonempty h>1": 5867, "sign fault": 41659}))
    print("CRT", dict(c))


def free(X, R, C, r, n, count):
    """Re-index only actual unweighted CRT paths in the frozen hard windows.

    Enumerate all trial groups BEFORE imposing the two coprimality conditions.
    The signed histogram must collapse to the coordinate obtained from n itself.
    """
    T = lcm(C, r*r)
    d, h = gcd(R, X), gcd(R, T)
    M = R // d
    rem = (n // T) % (R // h)
    equal(rem % (d//h), 0, X, R, T)
    unit = rem // (d//h)
    for b in short(C):
        a, V = C//b, r*r // gcd(b, r*r)
        g = gcd(R, b*V)
        expected = Counter({(gcd(a, V), h, unit): 1})
        hist, uncorrected = Counter(), Counter()
        for v0 in divisors(gcd(a, V)):
            for k0 in divisors(gcd(a//v0, d//g)):
                if gcd(k0, V//v0) != 1:
                    continue
                h0, a0 = g*k0, a//(v0*k0)
                k = d//h0
                for i in divisors(gcd(a0, k*(V//v0))):
                    a1 = a0//i
                    if not mu[i] or gcd(i, M) != 1 or gcd(a1, M) != 1:
                        continue
                    w = (X//d) * pow((b*V//g)*i, -1, M) % M
                    residue = (w * pow(a1, -1, M)) % M
                    hist[v0, h0, residue] += mu[i]
                    if i == 1:
                        uncorrected[v0, h0, residue] += 1
                    else:
                        count["signed i>1 terms"] += 1
        equal(hist, expected, "free", X, R, C, b, r, n)
        if uncorrected != expected and M > 1 and not count["M>1 fault witness"]:
            count["M>1 fault witness"] = 1
            print("omit i>1 at X,R,C,b,r,n,M", X, R, C, b, r, n, M,
                  "extra (v0,h,residue)", sorted((uncorrected - expected).items()))
        count["reindexed"] += 1
        count["v0>1"] += int(gcd(a, V) > 1)
        count["k0>1"] += int(h > g)
        count["M>1"] += int(M > 1)
        count["omit i>1 fault"] += int(uncorrected != expected)


def hard_windows():
    free_counts, totals = Counter(), []
    raw_nonsf, surviving, original, endpoint_faults = 0, 0, 0, 0
    for X in (30, 60, 84, 120, 180, 240, 300):
        row = []
        for emin, emax, jmin, jmax in ((1, 300, 1, 300), (2, 5, 3, 11), (3, 3, 1, 7)):
            paths = Counter()
            for m in range(1, X):
                n = X - m
                if not X < 3*m < 2*X:
                    continue
                if any(x % (t*t) == 0 for x in (m, n) for t in range(2, isqrt(x)+1)):
                    continue
                for e in divisors(m):
                    q = m//e
                    if not (emin <= e <= emax and 3 <= q <= 29):
                        continue
                    for j in divisors(n):
                        C = n//j
                        if jmin <= j <= jmax and 2 <= C <= 26:
                            paths[m, q, C] += 1
            # Solve for m=R*u, not n. Truncate only by the positive support.
            restored = Counter()
            for q, C in product(range(3, 30), range(2, 27)):
                if not mu[q]:
                    continue
                left = max(X//3 + 1, q*emin, X - C*jmax)
                right = min((2*X-1)//3, q*emax, X - C*jmin)
                if left > right:
                    continue
                for s in range(1, isqrt(right)+1):
                    R = lcm(q, s*s)
                    if not mu[s] or R > right:
                        continue
                    for r in range(1, isqrt(X-left)+1):
                        T = lcm(C, r*r)
                        if not mu[r] or T > X-left:
                            continue
                        u = solution(X, T, R)
                        if u is None:
                            continue
                        step = lcm(R, T)
                        first = left + (R*u - left) % step
                        for m in range(first, right+1, step):
                            restored[m, q, C] += mu[s] * mu[r]
                            original += 1
                            if not mu[C]:
                                raw_nonsf += 1
                                surviving += int(s == r == 1)
                            free(X, R, C, r, X-m, free_counts)
            equal(restored, paths, "window", X, emin)
            endpoint_faults += int(any(m//q == emin or (X-m)//C == jmin
                                       for m, q, C in paths))
            row.append(sum(mu[q] * (1 + C % 7) * mult for (m, q, C), mult in paths.items()))
        totals.extend(row)
        print("window", X, row)
    equal((len(totals), sum(x != 0 for x in totals)), (21, 19))
    equal(all(free_counts[k] > 0 for k in ("v0>1", "k0>1", "M>1", "omit i>1 fault")), True)
    equal(surviving > 0, True)
    equal(endpoint_faults > 0, True)
    print("windows changed by opening both lower mark endpoints", endpoint_faults)
    print("square paths", original, "nonsf C raw", raw_nonsf,
          "nonsf C if s=r=1 only", surviving, "after full restoration 0")
    print("free grouping", dict(free_counts))


def rough():
    c = Counter()
    for q, s, r in product(range(2, 22), range(1, 4), range(1, 4)):
        R = lcm(q, s*s)
        for X in range(2, 121, 2):
            if gcd(q, X) > 3:
                continue
            d = gcd(R, X)
            M = R//d
            for b in range(1, 17):
                T0 = lcm(b, r*r)
                V, h0 = T0//b, gcd(R, T0)
                z0 = solution(X, R, T0)
                if z0 is not None:
                    k = d // h0
                    w = z0 // k
                    equal((k*w, gcd(w, M)), (z0, 1), X, R, T0)
                    if T0//h0 < M:
                        # Recover b from (V,h0,w) without testing for duplicates.
                        c0 = X//d * pow(w, -1, M) % M
                        equal(c0*h0, b*V, X, R, b)
                        c["inverse b"] += 1
                for a in (5, 7, 11, 13, 35, 77):
                    T = lcm(a*b, r*r)
                    z = solution(X, R, T)
                    equal(T, a*T0, a, b, r)
                    equal(z is not None, z0 is not None and gcd(a, M) == 1, X, R, T)
                    c["total"] += 1
                    if z is None:
                        continue
                    h = gcd(R, T)
                    equal((h, z), (h0, k * (w*pow(a, -1, M) % M)), X, R, T)
                    c["compatible"] += 1
                    c["overlap"] += int(gcd(a, b) > 1)
                    c["d>h"] += int(d > h)
                    c["M=1"] += int(M == 1)
    equal(c, {"total": 788832, "compatible": 370248, "inverse b": 39537,
              "overlap": 65505, "d>h": 131044, "M=1": 38016})
    print("rough", dict(c))
    for X, q, r, bs, w in ((100, 41, 6, (3, 4), 21), (12, 5, 1, (6, 11), 2)):
        z = [solution(X, q, lcm(b, r*r)) for b in bs]
        equal(z, [w, w])
        print("fault collision q", q, "b", bs, "w", z)
    checked = reduced = 0
    for a in range(1, 151):
        if not mu[a] or gcd(a, 6) > 1:
            continue
        for k in range(1, a+1):
            ratio = F(k, a)
            for M in range(1, 36):
                if gcd(a, M) == 1:
                    equal(solution(k, M, a),
                          solution(ratio.numerator, M, ratio.denominator), k, M, a)
                    checked += 1
                    reduced += int(ratio.denominator != a)
    equal((checked, reduced), (111061, 8050))
    print("numerator phase", checked, "reduced", reduced)


def auxiliary():
    # Solve for n*H_C(n) from the target multiplicative coefficient by inversion.
    count = 0
    for X, C in product((6, 20, 42, 60, 90, 112), (1, 2, 6, 15, 24, 35, 77)):
        row = {}
        for n in range(1, 201):
            local = {}
            for p in set(factors(n)):
                b = int(X % (p*p) == 0)
                local[p] = F(p * (p - 1 - int(X % p == 0) + b), p*p - 2 + b)
            target = mu[n] * int(gcd(n, C) == 1) * prod(local.values())
            row[n] = target - sum(mu[n//d]*row[d] for d in divisors(n) if d < n)
            equal(row[n], prod(1 - v for p, v in local.items() if C % p), X, C, n)
            count += 1
    equal(count, 8400)
    # The coefficient of x^j in (1-x)^(-2^k), by successive squaring.
    coeff = [1] * 101
    moment = 0
    for k in range(1, 17):
        coeff = [sum(coeff[i]*coeff[j-i] for i in range(j+1)) for j in range(101)]
        for j, v in enumerate(coeff):
            equal(v >= (j+1)**k, True, k, j)
            moment += 1
    weights = {p: F(p+1, p) for p in (2, 3, 5, 7)}
    values = {}
    for n in range(1, 3001):
        powers = Counter(factors(n))
        values[n] = prod(weights.get(p, 1)**k for p, k in powers.items())
        inverse_weight = sum(mu[n//d]*values[d] for d in divisors(n))
        expected = prod((weights.get(p, 1) - 1) * weights.get(p, 1)**(k-1)
                        for p, k in powers.items())
        equal(inverse_weight, expected, n)
    print("Mertens kernel", count, "divisor moments", moment, "smooth inversion", len(values))


def margins():
    for u, v, lam, expected_hi, expected_gap in (
        (450, 450, 160, 320, 20), (390, 490, 232, 464, 4)
    ):
        # All entries below are in thousandths of an exponent.
        rho, c = 1000-v, 1000-u
        t = rho+c-1000
        upper = max(2*lam, 10 + c//2)
        equal(upper, expected_hi)
        gaps = []
        for beta in (lam, upper):
            xi = c - beta
            # Minus the three exponents in H0^4/B times the moment majorant.
            spectral = (beta, beta + 2*xi - rho - 2*t, beta + rho - xi - 3*t)
            equal(spectral, (beta, 3*v-1000-beta, 2*(beta-1500+2*u+v)))
            gaps.extend((rho-500, c-500, u, v, t, rho-beta, xi-t, *spectral))
        free_gap = min(F(2000 - 3*rho, 2)-lam, u - F(rho, 2))
        equal(min(gaps), expected_gap)
        equal(free_gap > 0 and 4*min(u,v) + 5*max(u,v) > 4000, True)
        print("per mille u,v", u, v, "beta", lam, upper, "K4", min(gaps), "free", free_gap)
    x = F(4, 9)
    equal((F(3, 2) - 3*x, (3*x - 1)/2, 9*x), (F(1, 6), F(1, 6), 4))
    print("diagonal 4/9: both lambda endpoints 1/6, no open gap")


if __name__ == "__main__":
    marks()
    fourier()
    local()
    crt()
    hard_windows()
    rough()
    auxiliary()
    margins()
    print("PASS finite samples only")
