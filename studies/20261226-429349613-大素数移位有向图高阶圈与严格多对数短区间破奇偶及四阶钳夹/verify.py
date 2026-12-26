"""SV-90. Offline finite checks only, Python 3.12+ standard library."""


def graph_and_cdgm():
    """429349613. Finite checks for the digraph and cofactor estimates G1–D3."""
    from collections import Counter
    from cmath import exp
    from math import tau
    from fractions import Fraction
    from math import comb, factorial, fsum, gcd, isclose, isqrt, log, prod


    def require(condition, message):
        if not condition:
            raise ArithmeticError(message)


    def arithmetic(limit):
        top = [1] * (limit + 1)
        primes = []
        for p in range(2, limit + 1):
            if top[p] == 1:
                primes.append(p)
                for j in range(p, limit + 1, p):
                    top[j] = p
        lam = [1] * (limit + 1)
        mu = [1] * (limit + 1)
        phi = [1] * (limit + 1)
        base = [0] * (limit + 1)
        for n in range(2, limit + 1):
            p = top[n]
            m = n // p
            lam[n] = -lam[m]
            mu[n] = -mu[m] if m % p else 0
            phi[n] = phi[m] * (p - 1 if m % p else p)
            if m == 1 or base[m] == p:
                base[n] = p
        return top, primes, lam, mu, phi, base


    def cycles_of(edges):
        seen = set()
        for root in edges:
            if root in seen:
                continue
            path = []
            pos = {}
            p = root
            while p in edges and p not in seen:
                pos[p] = len(path)
                path.append(p)
                seen.add(p)
                p = edges[p]
            if p in pos:
                yield path[pos[p]:]


    def det_one_minus(vertices, edges, z):
        # Bareiss elimination. z = 2, 3 gives no zero leading minor for these graphs.
        rows = [[int(i == j) - z * (edges.get(i) == j)
                 for j in vertices] for i in vertices]
        divisor = 1
        for k, row in enumerate(rows):
            for r in rows[k + 1:]:
                for j in range(k + 1, len(rows)):
                    r[j] = (r[j] * row[k] - r[k] * row[j]) // divisor
            divisor = row[k]
        return divisor


    def graph_checks(top, primes, mu):
        orders = Counter()
        examples = [6, 8, 9, 16, 49, 60, 105, 121, 210, 1000, 1001, 2310,
                    10000, 10001, 10012, 10076, 10328, 11992, 17590, 30030]
        for n in examples:
            v = {p for p in primes if isqrt(n) < p < n and (2 * n) % p}
            edges = {p: top[n - p] for p in v if top[n - p] in v}
            columns = {(n - t, q) for q in v for t in range(q, n, q) if n - t in v}
            require(columns == set(edges.items()), (n, "row vs column"))
            pairs = {(p, n - p) for p in v if n - p in v}
            mutual = {(p, q) for p, q in columns if (q, p) in columns}
            require(mutual == pairs, (n, "trace A^2"))
            right = {(p, q) for p, q in columns if 2 * q > n}
            left = {(p, q) for p, q in columns if 2 * p > n}
            require(right == {(p, q) for p, q in pairs if p < q}, (n, "projection"))
            require(not n % 2 or not right, (n, "odd control"))
            if n == 1000:
                require((len(right), len(left)) == (24, 44), "left/right reversal")
            if n <= 210:
                for p, q in columns:
                    k = (n - p) // q
                    for d in range(1, isqrt(n) + 1):
                        require(((n - p) % d == 0) == (k % d == 0), "divisor")
                    val = fsum(mu[d] * log(n ** .5 / d) for d in range(1, isqrt(n) + 1)
                               if (n - p) % d == 0)
                    if k == 1:
                        expected = log(n) / 2
                    else:
                        t = k
                        while t % top[k] == 0:
                            t //= top[k]
                        expected = log(top[k]) if t == 1 else 0.
                    require(abs(val - expected) < 1e-12, "truncated Mobius")
            cycles = list(cycles_of(edges))
            if n <= 210:
                for z in (2, 3):
                    require(det_one_minus(sorted(v), edges, z)
                            == prod(1 - z ** len(c) for c in cycles), "determinant")
            for c in cycles:
                r = len(c)
                if r == 2:
                    continue
                orders[r] += 1
                ks = [(n - p) // edges[p] for p in c]
                require(r >= 3 and min(ks) >= 2 and 2 * max(c) < n, "cycle")
                if not n % 2:
                    require(all(k % 2 for k in ks) and 3 * max(c) < n, "even N")
                K = prod(ks)
                g, rem = divmod(K - (-1) ** r, n)
                require(g >= 1 and rem == 0, "cycle divisibility")
                for i, p in enumerate(c):
                    alt = 1
                    prefix = 1
                    for j in range(r - 1):
                        prefix *= ks[(i + j) % r]
                        alt = prefix - alt
                    require(g * p == alt <= K // ks[i - 1], "cyclic numerator")
                require(g ** r * prod(c) <= K ** (r - 1), "geometric mean")
                require(n * g * min(c) ** r <= (n + 1) ** r, "minimum vertex")
                if r == 3:
                    require(g * g < n, "cubic multiplier")
                if n == 17590 and 149 in c:
                    require(set(c) == {149, 163, 157} and g == 79, "cubic example")
            steps = {p: p for p in v}
            for r in range(1, 13):
                steps = {p: edges[t] for p, t in steps.items() if t in edges}
                require(sum(p == t for p, t in steps.items()) ==
                        sum(len(c) for c in cycles if r % len(c) == 0), "trace A^r")
        require({3, 4, 6, 9} <= orders.keys(), "nontrivial cycles missing")
        for r in range(3, 101):
            a = Fraction(r - 1, r + 1)
            b = Fraction(-r * r, r + 1)
            require(1 - (1 + a) / r == a and 1 / (1 + a) < Fraction(3, 4),
                    "Shiu range")
            require(b + r - 1 == -1 - b / r == Fraction(-1, r + 1), "balance G")
        print("G1-G2: exact traces and higher periods", sorted(orders.items()), flush=True)


    def window_checks(top, primes, lam, base):
        # Keep coefficients as signed integers indexed by the prime underlying log q.
        for n, Q, H in [(210, 16, 19), (1000, 37, 8), (2310, 51, 12)]:
            band = [q for q in range(Q + 1, 2 * Q + 1) if base[q]]
            for odd in (False, True):
                for signed in (False, True):
                    b = [Counter() for _ in range(n + H + 1)]
                    wrong_sign = False
                    for q in band:
                        for m in range(q, n + H + 1, q):
                            k = m // q
                            if odd and not k % 2:
                                continue
                            val = lam[k] if signed else 1
                            require(not signed or val == lam[m] * lam[q], "convolution")
                            wrong_sign |= (lam[q] * val != val)
                            b[m][base[q]] += val
                    require(wrong_sign, "test must detect extra lambda(q)")
                    # Independently sum original shifts and compare to window form.
                    total = Counter()
                    direct = Counter()
                    for p in range(2, n):
                        if not base[p]:
                            continue
                        for h in range(1, H + 1):
                            for q0, val in b[n - p + h].items():
                                total[base[p], q0] += val
                    for q in band:
                        for k in range(1, (n + H) // q + 1):
                            if odd and not k % 2:
                                continue
                            for h in range(1, H + 1):
                                p = n + h - k * q
                                if 1 < p < n and base[p]:
                                    direct[base[p], base[q]] += lam[k] if signed else 1
                    require(direct == total, "window identity")
            if H > Q:
                continue
            for h in range(1, H + 1):
                t = n + h
                v = {p for p in primes if isqrt(t) < p < t and t % p}
                actual = {(p, top[t - p]) for p in v if Q < top[t - p] <= 2 * Q}
                raw = {(p, q) for p in primes if p < n for q in band if q == top[q]
                       and (t - p) % q == 0}
                require(actual == {(p, q) for p, q in raw if p * p > t and p != q},
                        "shifted graph restrictions")
                require(all(((t - p) // q) % 2 != h % 2 for p, q in actual),
                        "even shifts")
        print("G3: prime powers, both signs, odd multipliers and shifted graphs", flush=True)


    def floor_power(n, a, b):
        target = n ** a
        lo, hi = 0, n
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mid ** b <= target:
                lo = mid
            else:
                hi = mid
        return lo


    def cofactor_checks(top, primes, mu, phi, base):
        # -log(1-x) >= sum_{j=1}^d x^j/j; positive-term certificates.
        for x in [Fraction(3935, 10000), Fraction(2, 5)]:
            require(sum(x ** j / j for j in range(1, 26)) > Fraction(1, 2),
                    "D1 strict optimum")
        require(Fraction(2, 5) / (1 - Fraction(2, 5) / 2) == Fraction(1, 2),
                "flat threshold")
        for n in (210, 2310, 10000, 30030):
            for a, b, c, d in [(787, 2000, 2, 5), (643, 2500, 129, 500)]:
                m_max = floor_power(n, a, b)
                cut = floor_power(n, c, d)
                seen = {}
                for m in range(1, m_max + 1):
                    if gcd(n, m) > 1:
                        continue
                    for p in primes:
                        if m * p >= n:
                            break
                        if p > cut and n % p:
                            require(m * p not in seen, "nonunique large prime")
                            seen[m * p] = p
                expect = {t: top[t] for t in range(1, n)
                          if top[t] > cut and t // top[t] <= m_max and gcd(t, n) == 1}
                require(seen == expect, "D1 cofactor sequence")
                pairs = [t for t in seen if n - t in seen]
                require(pairs, "empty finite sample")
                rough = [1] * n
                for t in range(2, n):
                    rough[t] = rough[t // top[t]] * (-1 if top[t] > cut else 1)
                    if t in seen:
                        require(rough[t] == -1, "rough multiplier")
                require(not any(1 - rough[t] * rough[n - t] for t in pairs), "nu")
                size = phi[n]
                f = {t: log(p) for t, p in seen.items()}
                mean = fsum(f.values()) / size
                energy = fsum(w * w for w in f.values())
                cross = fsum(f[t] * f[n - t] for t in pairs)
                residual = fsum((f.get(t, 0.) - mean) ** 2
                                for t in range(1, n) if gcd(t, n) == 1)
                require(isclose(energy, residual + size * mean * mean, rel_tol=1e-12)
                        and cross >= size * mean * mean - residual - 1e-8, "D1 projection")
                if n > 2310:
                    continue
                for q in range(1, 16):
                    for v in range(q):
                        if gcd(q, v) != 1:
                            continue
                        roots = [exp(tau * 1j * (j * v % q) / q) for j in range(q)]
                        coeff = sum(w * roots[t % q] for t, w in f.items())
                        reflected = sum(w * roots[(n - t) % q] for t, w in f.items())
                        require(abs(reflected - roots[n % q] * coeff.conjugate())
                                < 1e-8, "sign of reflected frequency")
                for q in range(1, 81):
                    if not mu[q]:
                        continue
                    sub = [m for m in range(1, m_max + 1) if gcd(m, n) == 1]
                    original = sum((Fraction(mu[q // gcd(m, q)],
                                             m * phi[q // gcd(m, q)]) for m in sub),
                                   Fraction(0))
                    cop = q // gcd(q, n)
                    expanded = Fraction(mu[q], phi[q]) * sum(
                        Fraction(mu[u], t) for u in range(1, cop + 1) if cop % u == 0
                        for t in sub if t * u <= m_max)
                    require(original == expanded, "D2.2 harmonic expansion")
                    value = sum(j * mu[q // j] for j in range(1, q + 1)
                                if n % j == 0 and q % j == 0)
                    require(value == phi[gcd(q, n)] * mu[cop], "Ramanujan sum")
            # Check the endpoint log decomposition as an exact product of primes.
            factors = [1] * n
            for t in range(2, n):
                if base[t] and (t * t <= n or t > base[t]):
                    for j in range(t, n, t):
                        factors[j] *= base[t]
            for j in range(1, n):
                p = top[j] if top[j] ** 2 > n else 1
                require(factors[j] * p == j, "D3 endpoint prime powers")
        print("D1-D3: cofactor support, truncated parity and projection formulas", flush=True)


    def grid_bound(k):
        # Sorted, nonempty cells. Cache the signed truncated-power averages.
        M, cap = 32, 62
        denom = M * factorial(5)
        table = []
        for ell in range(k + 1):
            row = []
            for t in range(cap + 1):
                diff = sum((-1) ** j * comb(ell, j) * max(0, M - t - j) ** (ell + 1)
                           for j in range(ell + 1))
                row.append((-1) ** ell * diff * (factorial(5) // factorial(ell + 1)))
            table.append(row)

        def cells(left, count, low):
            if not count:
                yield ()
                return
            for j in range(low, left // count + 1):
                for tail in cells(left - j, count - 1, j):
                    yield (j,) + tail

        scale = 10 ** 15
        total = count = 0
        for js in cells(cap, k, 2):
            parts = [(0, 0)]
            for j in js:
                parts += [(s + j - 1, t + 1) for s, t in parts]
            numer = sum(table[t][s] for s, t in parts)
            repeat = prod(factorial(m) for m in Counter(js).values())
            den = denom ** 2 * repeat * prod(2 * j - 1 for j in js)
            total += (scale * (2 ** k) * numer ** 2) // den
            count += 1
        return count, Fraction(total, scale)


    def certificate():
        a = Fraction(643, 2500)
        require(a * Fraction(62, 32) == Fraction(498325, 10 ** 6) < Fraction(1, 2),
                "D2.3 modulus cap")
        lower = [Fraction(v, 100000) for v in (116088, 17884, 3375, 1797)]
        bounds = []
        for k, expected in enumerate((61, 900, 5845, 21665), start=1):
            count, bound = grid_bound(k)
            require(count == expected and bound > lower[k - 1], ("D2.3", k, bound))
            bounds.append(bound)
        margin = Fraction(5, 2) - 1 / a
        require(margin + sum(bounds) > margin + sum(lower) > Fraction(34, 10000),
                "D2 certified margin")
        print("D2.3: 28471 cells, rational lower margin", margin + sum(bounds), flush=True)


    def main():
        top, primes, lam, mu, phi, base = arithmetic(30100)
        graph_checks(top, primes, mu)
        window_checks(top, primes, lam, base)
        cofactor_checks(top, primes, mu, phi, base)
        certificate()

    main()


def short_windows():
    """Finite checks for the rough windows and Lock_12_star_sym. 429349613."""
    from fractions import Fraction
    from math import fsum, log, sqrt


    def uv_tables(limit):
        # Factor by first prime divisor. One has no prime divisor.
        first = [limit + 1] * (limit + 1)
        omega = [0] * (limit + 1)
        parity = [1] * (limit + 1)
        primes = []
        for n in range(2, limit + 1):
            if first[n] > limit:
                primes.append(n)
                for m in range(n, limit + 1, n):
                    if first[m] > limit:
                        first[m] = n
            omega[n] = omega[n // first[n]] + 1
            parity[n] = -parity[n // first[n]]
        return first, omega, parity, primes


    def uv_buchstab(sign):
        # Fixed-point interval certificate for u*f(u), expanded at RIGHT endpoints.
        # F_m(t)=F_{m-1}(0)+sign*integral_t^1 F_{m-1}(s)/(m-1-s) ds.
        degree = 288
        unit = 10**125
        coeff = [sign * unit] + [0] * degree
        err = Fraction()
        for m in range(3, 14):
            size = sum(abs(a) * 3**j * 2**(degree-j) for j, a in enumerate(coeff))
            size = Fraction(size, unit * 2**degree)
            # l1 norm on |z|=3/2 of the quotient <= 2*size.
            err = (2 * err + 2 * size * Fraction(2, 3)**degree
                   + Fraction(3 * degree, unit))
            new = [coeff[0]]
            b = 0
            for j in range(degree):
                b = (coeff[j] + b) // (m - 1)
                c = sign * (b // (j + 1))
                new[0] += c
                new.append(-c)
            coeff = new
        at_half = sum(a * 2**(degree-j) for j, a in enumerate(coeff))
        val = Fraction(at_half, unit * 2**degree) * Fraction(2, 25)
        assert err < Fraction(1, 10**35)
        return val - err, val + err


    def uv_windows():
        om_lo, om_hi = uv_buchstab(+1)
        sg_lo, sg_hi = uv_buchstab(-1)
        assert Fraction("0.56145948356688") < om_lo <= om_hi < Fraction("0.56145948356689")
        assert Fraction("-7.87812e-15") < sg_lo <= sg_hi < Fraction("-7.87811e-15")
        assert Fraction("1.96882e-28") < (sg_hi / om_hi)**2
        assert (sg_lo / om_lo)**2 < Fraction("1.96883e-28")
        first, omega, parity, primes = uv_tables(50000)
        cases = repeated = 0
        for n in (10, 27, 30, 64, 210, 512):
            for y in (1, 2, 5, 7, 11):
                rough = [a for a in range(1, n) if first[a] > y]
                for h in sorted({1, 2, 7, n // 3, n, n + 1}):
                    m = s = nu = ns = localized = 0
                    for a in rough:
                        for b in rough:
                            wt = max(0, h - abs(a + b - n))
                            if wt == 0:
                                continue
                            prod = parity[a] * parity[b]
                            m += wt
                            s += wt * prod
                            nu += wt * (1 - prod)
                            ns += wt * (1 - prod) * prod
                            localized += wt * (1 - prod * (a + b == n)) * prod
                    assert nu == m - s and ns == -nu
                    assert 0 <= s - localized <= h * (n - 1)
                    for sign, left in ((-1, s), (1, m)):
                        a = [0] * n
                        for j in rough:
                            a[j] = sign**omega[j]
                        prefix = [0]
                        for x in a:
                            prefix.append(prefix[-1] + x)
                        box = {x: prefix[min(n, x+h+1)] - prefix[max(1, x+1)]
                               for x in range(1-h, n-1)}
                        assert left == sum(b * box[n-h-1-x] for x, b in box.items())
                        assert abs(left) <= sum(b*b for b in box.values())
                    cases += 1
        # Test all marked-prime multiplicities, including squares and endpoint primes.
        for y in (2, 5, 7, 11):
            hit = [0] * 50001
            for p in primes:
                if p > y:
                    for m in range(1, 50000 // p + 1):
                        if first[m] > y:
                            hit[p*m] += 1
            for j in range(2, 50001):
                if first[j] <= y:
                    assert hit[j] == 0
                    continue
                a = j
                has_square = False
                while a > 1:
                    p = first[a]
                    a //= p
                    has_square |= a % p == 0
                assert (hit[j] < omega[j]) == has_square and 1 <= hit[j] <= omega[j]
                repeated += int(has_square)
        assert repeated > 0
        # Full additive intervals as a difference of two multiplicative intervals.
        for x in (38, 93, 256):
            for h in (1, 2, 19, 38):
                for end in range(x+h, x+2*h+1):
                    for y in (2, 7):
                        def total(a, b):
                            d = Fraction(b-a, a)
                            return sum(parity[n] for n in range(a+1, b+1)
                                       if n <= (1+d)*a and first[n] > y)
                        assert total(x, x+h) == total(x, end) - total(x+h, end)
        # Mellin energy at real part 1. Compare breakpoints with all pair overlaps.
        for step in (Fraction(1, 50), Fraction(1, 3), Fraction(2)):
            data = [j for j in range(9, 67) if first[j] > 3]
            cuts = sorted({q for j in data for q in (Fraction(j), j/(1+step))})
            direct = Fraction()
            for a, b in zip(cuts, cuts[1:]):
                t = (a+b)/2
                total = sum(parity[j] for j in data if t < j <= t*(1+step))
                direct += total**2 * (a**-2 - b**-2)/2
            overlap = sum(parity[i]*parity[j] * max(Fraction(), ((1+step)/max(i,j))**2
                                                      - Fraction(1, min(i,j)**2))/2
                          for i in data for j in data)
            assert direct == overlap
        # A nontrivial N^(2/25) cut, with fixed Liouville signs on both sides.
        n, h = 50000, 256
        y = max(p for p in primes if p**25 <= n**2)
        assert y == 2
        def averaged(a):
            s = [0]
            for v in a:
                s.append(s[-1] + v)
            return [s[min(n, x+h+1)] - s[max(1, x+1)] for x in range(1-h, n-1)]
        m = averaged([0] + [int(first[j] > y) for j in range(1, n)])
        s = averaged([0] + [parity[j] * (first[j] > y) for j in range(1, n)])
        mass = sum(a*b for a,b in zip(m, reversed(m)))
        signed = sum(a*b for a,b in zip(s, reversed(s)))
        assert mass > abs(signed)
        print(f"UV N={n} H={h} y={y}, H^2 M={mass}, H^2 P={signed}", flush=True)
        # Directly integrate the finite overlap kernel of constant Q-progression rows.
        for n, q in ((128, 2), (210, 6), (2310, 30)):
            from math import gcd
            residues = [a for a in range(1, n) if gcd(a, q) == 1]
            phi = sum(gcd(a, q) == 1 for a in range(q))
            def energy(h):
                return Fraction(sum(max(0, h - abs(a-b)//q)
                                    for a in residues for b in residues if (a-b) % q == 0),
                                h*h)
            for h in (1, 2, 4, 8):
                assert energy(h) - energy(2*h) == phi * Fraction(2*h*h+1, 6*h)
        print(f"UV windows={cases}, repeated prime rows={repeated}, "
              f"sigma(12.5)={float(sg_hi):.9e}, ratio^2={float((sg_hi/om_hi)**2):.9e}",
              flush=True)


    def uv_locks():
        first, omega, _, primes = uv_tables(50000)
        count = graphs = 0
        best = {}
        for n in (10, 14, 26, 30, 60, 64, 90):
            pts = [p for p in primes if p < n and 2*p != n]
            pairs = [(p, n-p) for p in pts if 2*p < n and first[n-p] == n-p]
            ids = {p: i for i, e in enumerate(pairs) for p in e}
            base = [0.0] * n
            for p in pts:
                base[p] = log(p)
            if n == 10:
                assert first[5] == 5 and 2*5 == n and base[5] == 0
                assert not any(omega[j] == 3 for j in range(1, n, 2))
            def corr(a):
                out = [0.0] * (2*n)
                for p in pts:
                    for q in pts:
                        out[p+q] += a[p] * a[q]
                return out
            gold = corr(base)
            for target in range(2, 2*n-1):
                if target == n:
                    continue
                adj = [set() for _ in pairs]
                for p, k in ids.items():
                    if target-p in ids:
                        j = ids[target-p]
                        if j == k:
                            assert target == 2*p
                        else:
                            adj[k].add(j)
                assert all(len(row) <= 2 for row in adj)
                color = {}
                for i, row in enumerate(adj):
                    color[i] = min(set(range(3)) - {color.get(j) for j in row})
                assert all(color[i] != color[j] for i, row in enumerate(adj) for j in row)
                graphs += 1
            # Reoptimize over every mass-preserving orientation, no random seed.
            for balanced in (True, False):
                av = [0.0] * n
                second = [0.0] * (2*n)
                prob_total = 0.0
                scores = []
                for bits in range(1 << len(pairs)):
                    w = base[:]
                    prob = 1.0
                    for i, (p, q) in enumerate(pairs):
                        if (bits >> i) & 1:
                            p, q = q, p
                        if balanced:
                            prob *= base[p] / (base[p] + base[q])
                            w[p] += w[q]
                        else:
                            prob *= 0.5
                            w[p] *= 2
                        w[q] = 0.0
                    if balanced:
                        assert all(w[j] + w[n-j] == base[j] + base[n-j] for j in range(1, n))
                        assert abs(fsum(w) - fsum(base)) < 1e-10
                    elif pairs:
                        assert any(w[p]+w[q] != base[p]+base[q] for p, q in pairs)
                    assert all(w[j] == base[j] for j in pts if first[n-j] < n-j)
                    if n == 10 and bits == 0 and balanced:
                        assert w[3] / base[3] > 2
                    prob_total += prob
                    diff = [a-b for a, b in zip(w, base)]
                    r = corr(w)
                    assert r[n] == 0 and gold[n] > 0
                    for j in pts:
                        av[j] += prob * w[j]
                    for j, v in enumerate(r):
                        second[j] += prob * v
                    if balanced:
                        tests = [abs(fsum(c[p % len(c)] * diff[p] for p in pts))
                                 for c in ((0, 1, -1), (0, 1, -1, -1, 1))]
                        shift_err = max(abs(r[j]-gold[j]) for j in range(2*n) if j != n)
                        assert abs((r[n-1]+2*r[n]+r[n+1] - gold[n-1]-2*gold[n]-gold[n+1])/4
                                   + gold[n]/2) <= shift_err/2 + 1e-9
                        scores.append(max(shift_err, *tests))
                    count += 1
                assert abs(prob_total - 1) < 1e-10
                assert max(abs(av[i]-base[i]) for i in pts) < 1e-10
                for j in range(2*n):
                    if j == n:
                        continue
                    p = j // 2
                    bias = 0.0
                    if 2*p == j and p in ids:
                        bias = base[p] * (base[n-p] if balanced else base[p])
                    assert abs(second[j] - gold[j] - bias) < 1e-8
                if balanced:
                    best[n] = min(scores)
        # Any parity-preserving composite replenishment is covered by small prime tests.
        bias_bounds = []
        for n in (2048, 10000, 50000):
            small = [p for p in primes if p**3 <= n]
            assert all(any(a % p == 0 for p in small) for a in range(2, n)
                       if omega[a] >= 3 and omega[a] % 2 == 1)
            chi = (0, 1, -1)
            edges = [(p, n-p) for p in primes if 3 < p < n//2 and first[n-p] == n-p]
            assert edges and all(chi[p % 3] == chi[q % 3] == -chi[n % 3] for p, q in edges)
            loss = fsum(min(log(p), log(q)) for p, q in edges)
            bias_bounds.append(loss / (sqrt(n)*log(n)))
            # The minima on disjoint edges are attained simultaneously.
            assert loss > fsum(log(p) for p in small)
            assert all(min(chi[p%3]**2*log(p), chi[q%3]**2*log(q)) == log(p) for p,q in edges)
        print(f"UV orientations={count}, graphs={graphs}, min max test at 60={best[60]:.6f}, "
              f"normalized forced deletion={[round(b, 4) for b in bias_bounds]}", flush=True)


    def uv_main():
        uv_windows()
        uv_locks()

    uv_main()


def curvature_and_flow():
    """Exact sieve certificate and finite checks for the curvature and reflected flows."""
    from fractions import Fraction as Q
    from math import cos, log, pi, comb, factorial


    def log_interval(x):
        r = (x-1)/(x+1)
        assert 0 < r < 1
        lo = 2*sum(r**j/j for j in range(1, 70, 2))
        return lo, lo + 2*r**71/(71*(1-r*r))


    def sieve_constant():
        v, s, u = Q(337, 100), Q(673, 200), Q(27, 4)
        assert 2*v < u and 2*s < u and 2 < s < 4
        i1 = v*v*log_interval(v)[1]-2*v*(v-1)+(v*v-1)/2
        i2 = sum(max(Q(0), v-2-Q(i+j, 64))**2/((64+i)*(64+j))
                 for i in range(1, 129) for j in range(1, 129))
        i3 = (v-3)**5/6
        j = v*v - 2*i1 + 2*i2 - Q(4, 3)*i3
        alpha = j*log_interval(s-1)[0]/(s*u)
        a = Q('0.2164')
        assert alpha > Q('0.216403') > a
        eps = (Q(11, 7)*((1-1/u)**30+u**-30))**2
        assert eps < Q('0.000164')
        c = (1-a)*eps
        bounds = 2*a-2*(1-a)*c/a, 4*a-1-4*c, 4*a*a-8*(1-a)*c
        assert all(x > Q(y) for x,y in zip(bounds, ('0.4318','-0.1350','0.1864')))
        print('Selberg lower mass',float(alpha),'curvature gates',*[float(x) for x in bounds],flush=True)


    def factors(n):
        f = [[] for _ in range(n+1)]
        for p in range(2,n+1):
            if f[p]:
                continue
            q = p
            while q <= n:
                for m in range(q,n+1,q):
                    f[m].append(p)
                q *= p
        return f


    def finite():
        F=factors(35000)
        for N in (1680,2310,10004,15014,30030):
            vals=[]
            for n in range((3*N+7)//8,5*N//8+1):
                f,g=F[n],F[N-n]
                if min(f+g)**27<=N**4 or len(set(f+g))!=len(f)+len(g):
                    continue
                phase=sum((log(p)/log(N/2))**30-log(p)/log(N/2) for p in f)
                vals.append((int(len(f)==1), (1+cos(pi*phase))/2))
            assert vals
            def avg(fn):
                return sum(fn(a,x,b,y) for (a,x),(b,y) in zip(vals,vals[::-1]))/len(vals)
            a=avg(lambda a,x,b,y:a)
            e=avg(lambda a,x,b,y:a*(1-x))
            c=avg(lambda a,x,b,y:(1-a)*x)
            p=avg(lambda a,x,b,y:a*b)
            r=avg(lambda a,x,b,y:2*x-1)
            de=avg(lambda a,x,b,y:a*(2*y-1))/a-r
            k=avg(lambda a,x,b,y:(2*x-1)*(2*y-1))
            assert abs(r-(2*(a-e+c)-1)) < 1e-12
            assert 2*p/a+1e-12 >= de+2*a-2*e-2*(1-a)*c/a
            assert 4*p+1e-12 >= k+4*a-1-4*c-4*e
            assert 4*p+1e-12 >= k-r*r+4*a*a-8*(1-a)*c-8*a*e+4*(c-e)**2
        print('Five central bands, exact supports and numerical trigonometric identities passed',flush=True)

        # Direct ordered pairs vs parity-split prefix sums. All powers below use integers.
        for N in (105,210,510,1001,2310):
            H=19
            M=N+2*H
            for z in (-2,-1,1,3):
                w=[0]+[z**len(f) for f in F[1:M+1]]
                sums=[0]*(M+1)
                for j in range(1,M+1):
                    sums[j]=w[j]+(sums[j-2] if j>=2 else 0)
                    if j%2==0:
                        assert w[j]==z*w[j//2]
                for prime_only in (True,False):
                    first=[j for j in range(1,M) if not prime_only or len(F[j])==1]
                    def left(j):
                        return 1 if prime_only else w[j]
                    direct=sum(left(j)*w[t-j] for t in range(N+2,M+1,2) for j in first if j<t)
                    split=sum(left(j)*(sums[M-j]-(sums[N-j] if N>=j else 0)) for j in first)
                    assert direct==split
                h=Q(z,2)
                assert 2*((1-h)**2+h*h)==2-2*z+z*z
                assert 4*h*(1-h)==2*z-z*z
        t=log(2)/2
        kernel=2*sum(comb(4,k)*t**(4-k)*factorial(k) for k in range(5))
        assert 1086<16*kernel<1087
        assert 0.20751<1-log(3)/log(4)<0.20753
        # Counterexample to using the high-T pointwise bound at all heights.
        assert 2*log(40*100000/(100*log(100000)))>11
        print('Reflected windows, prime-source windows, low-height kernel and three circles passed',flush=True)

    sieve_constant()
    finite()


def fourth_moments():
    """LPF-C4R finite audit and interval certificate. 429349613, Python 3.12+."""

    from collections import Counter
    from fractions import Fraction as F
    from itertools import product
    from math import gcd, isqrt


    def least_factors(limit):
        least = list(range(limit + 1))
        for p in range(2, isqrt(limit) + 1):
            if least[p] == p:
                for j in range(p * p, limit + 1, p):
                    if least[j] == j:
                        least[j] = p
        return least


    def check_bijections(least):
        for n in [*range(4, 154, 2), 210, 1024, 2048, 2310, 30030, 60000]:
            # p >= N^(20/153) without floating-point rounding.
            start = 2
            while start**153 < n**20:
                start += 1
            for threshold in {start, 2, 3, 5, 11, isqrt(n)}:
                residual = [b for b in range(2, n) if threshold <= least[b] < b]
                pairs = [
                    (p, m)
                    for p in range(threshold, isqrt(n) + 1) if least[p] == p
                    for m in range(2, (n - 1) // p + 1) if least[m] >= p
                ]
                assert sorted(p * m for p, m in pairs) == residual
                assert all(least[p * m] == p for p, m in pairs)
        # The pairs (31,7) and (7,31) would both survive a mere roughness cutoff 5.
        assert 31 % 6 == 7 % 6 == 1 and least[7] < 31 and 7 * 31 < 2048
        assert 2 + 103 == 105 and least[103] == 103


    def c4(matrix):
        return sum(
            int((z * z.conjugate()).real)
            for a, b in product(matrix, repeat=2)
            for z in [sum(x * y.conjugate() for x, y in zip(a, b))]
        )


    def check_gram():
        for entries in product((0, 1, -1, 1j), repeat=4):
            matrix = [entries[:2], entries[2:]]
            total = sum(entries)
            direct = diag = 0
            for i, j, k, r in product(range(2), repeat=4):
                term = (matrix[i][k] * matrix[i][r].conjugate()
                        * matrix[j][r] * matrix[j][k].conjugate())
                direct += term
                if i == j or k == r:
                    diag += term
            assert direct == c4(matrix)
            assert (total * total.conjugate()).real**2 <= 16 * direct.real
            assert 0 <= diag.real <= 2**2 * (2 + 2) and diag.imag == 0
        assert c4([[9]]) == 9**4
        assert c4([[0]]) == 0


    def check_local(least):
        for ell in (3, 5, 7, 11, 13):
            for n in (0, 1):
                count = sum(
                    all((x * y - n) % ell for x in (a, b) for y in (c, d))
                    for a, b, c, d in product(range(1, ell), repeat=4)
                )
                if n:
                    assert count == (ell - 1) * (ell - 2) * (ell**2 - 5 * ell + 7)
                    assert F(count, (ell - 2)**4) == 1 + F(1, (ell - 2)**3)
                else:
                    assert count == (ell - 1)**4
        units = [v for v in range(30) if gcd(v, 30) == 1]
        for n in range(0, 30, 2):
            valid = sum(gcd(a * b - n, 30) == 1 for a, b in product(units, repeat=2))
            expected = (F(1, 2) if n % 3 else 1) * (F(3, 4) if n % 5 else 1)
            assert F(valid, 64) == expected

        scale = 10**24
        cutoff = 10000
        tail = F(1, 2 * (cutoff - 2)**2)
        for bound, low, high in [(3, 1048402, 1048403), (5, 1010959, 1010960),
                                 (7, 1002935, 1002936)]:
            lo = hi = scale
            for p in range(bound + 1, cutoff + 1):
                if least[p] == p:
                    q = (p - 2)**3
                    lo += lo // q
                    hi += (hi + q - 1) // q
            assert F(low, 10**6) < F(lo, scale) <= F(hi, scale) / (1 - tail) < F(high, 10**6)


    def check_parity(least):
        # Indicator weights suffice when all but one entry vanish.
        n = 1508
        v = [m for m in range(121, 152) if m % 30 == 1 and least[m] >= 9]
        assert v == [121, 151] and 7 * 121 * 25 < n * 16
        assert [n - 7 * m for m in v] == [661, 11 * 41]
        assert gcd(n - 7 * v[0], 30) == 1 and least[661] == 661
        row = [int(least[n - 7 * m] == n - 7 * m) for m in v]
        odd_columns = [int(least[m] == m) for m in v]
        assert c4([row]) == 1 and sum(odd_columns) == 1
        assert c4([[2 * x * y for x, y in zip(row, odd_columns)]]) == 0

        n = 30030
        u = [p for p in range(32, 110) if least[p] == p]
        v = [m for m in range(110, (n - 1) // 110 + 1) if least[m] >= 110]
        assert all(least[m] == m for m in v) and min(u)**3 >= n
        truth = [[int(least[n - p * m] == n - p * m >= 7) for m in v] for p in u]
        assert c4([[2 * x for x in row] for row in truth]) == 16 * c4(truth) > 0

        # The bare cutoff 5 at N=16 does not come from u>2.
        # N=62, u=log(62)/log(5), gives a genuine B1 cell (p,m)=(5,11).
        def truncated_sign(x, cutoff):
            value = 1
            while x > 1:
                if least[x] > cutoff:
                    value = -value
                x //= least[x]
            return value
        assert 5 + 11 == 16 < 5**2 < 62 == 7 + 5*11
        assert least[11] == 11 and least[7] == 7 and least[55] == 5
        assert 1 - truncated_sign(5, 5) * truncated_sign(11, 5) == 2
        assert 1 - truncated_sign(7, 4) * truncated_sign(55, 4) == 2
        assert 1 - truncated_sign(7, 5) * truncated_sign(55, 5) == 0
        # In the fixed rational cutoff a prime cannot equal N^(20/153).
        assert gcd(20, 153) == 1
        # B7: an even-power contribution deleted by the full parity multiplier.
        assert 223856 == 73*79 + 467**2 <= 73**3
        assert 5**153 < 223856**20 < 73**153
        assert all(least[q] == q for q in (73,79,467)) and gcd(467,30) == 1
        # The odd character mod 3 has constant sign on each class mod 30.
        assert 102 == 7 * 13 + 11 and 102 % 3 == 0 and (7 * 13) % 3 == 1
        # Altering all prime-power pairs changes a cell with composite complement.
        assert 32 == 7 + 5**2 and least[25] == 5


    def polynomial_value(coefficients, x):
        result = F(0)
        for c in reversed(coefficients):
            result = result * x + c
        return result


    def buchstab_values():
        # P_k(y) approximates B(k+(y+1)/2), |y| <= 1, B(s)=s*omega(s).
        polynomial = [F(1)]
        error = F(0)
        terms = 30
        values = {}
        for k in range(1, 7):
            q = 2 * k + 1
            integral = [F(0)] * (len(polynomial) + terms)
            for j in range(terms):
                c = F((-1)**j, q**(j+1))
                for i, a in enumerate(polynomial):
                    integral[i+j+1] += a * c
            for i in range(1, len(integral)):
                integral[i] /= i
            integral[0] = sum(polynomial) - polynomial_value(integral, -1)
            polynomial = integral
            assert error < 1
            error = (1 + F(1, k)) * error + F(k+2, k * q**terms)
            center = polynomial_value(polynomial, F(3, 10))
            values[k+1] = (center - error, center + error)
        return values


    def check_threshold():
        values = buchstab_values()
        b6lo, b6hi = values[6]
        b7lo, b7hi = values[7]
        lo, hi = b7lo - 1, b7hi - 1
        u = F(153, 20)
        x = u / 2 - 1
        r = (x - 1) / (x + 1)
        terms = 26
        llo = 8 * sum(r**(2*j + 1) / (2*j + 1) for j in range(terms))
        lhi = llo + 8 * r**(2*terms + 1) / ((2*terms + 1) * (1 - r*r))
        assert F("4.15403345") < llo <= lhi < F("4.15403347")
        assert F("3.29516504") < lo <= hi < F("3.29516506")
        assert F("2.5256389") < (llo / hi)**4 < (lhi / lo)**4 < F("2.5256391")
        assert F("2.498") * F("1.010960") < (llo / hi)**4
        assert 4 * lo / (u-2) - lhi * b6hi / (u-1) > F("0.00053")
        assert 4 * hi / (u-2) - llo * b6lo / (u-1) < F("0.00055")
        assert F("1.580")**2 < F("2.498")

        # B7. The cubic threshold has rough composite volume log(2).
        def log_enclosure(t):
            assert 1 < t <= 3
            r = (t - 1) / (t + 1)
            s = 2 * sum(r**j / j for j in range(1, 72, 2))
            return s, s + 2*r**73 / (73*(1-r*r))

        def roots(t, degree):
            assert degree in (2, 4) and t > 0
            scale = 10**16
            v = isqrt(t * scale**degree // 1)
            if degree == 4:
                v = isqrt(v)
            left, right = F(v, scale), F(v+1, scale)
            assert left**degree <= t < right**degree
            return left, right

        h0, h1 = log_enclosure(F(2))
        assert F("0.21035") < h0/hi < h1/lo < F("0.21036")
        km, kh = F("1.25"), F("3.20")
        dm0, dm1 = roots(km, 2)
        dh1 = roots(kh, 2)[1]
        c0, c1 = llo - (hi-h0)*dm1, lhi - (lo-h1)*dm0
        assert F("1.24488903811") < c0 < c1 < F("1.24488903812")
        assert F("1.2448") < c0 and c1 < F("1.245")
        assert lhi-F("1.2449") < (lo-h1)*dm0
        for theta, lower, upper in [("0.925", "1.24064", "1.24066"),
                                    ("0.927", "1.24524", "1.24526")]:
            theta = F(theta)
            a, b = log_enclosure(3*theta - 1)
            assert F(lower) < 2*a/theta < 2*b/theta < F(upper)
        pooled_lo = km + (kh-km)*h0/hi
        pooled_hi = km + (kh-km)*h1/lo
        assert F("1.66018795") < pooled_lo < pooled_hi < F("1.66018796")
        assert pooled_lo > (lhi/lo)**2 > (llo/hi)**2 > F("1.5892")
        fourth = llo - hi*roots(F("2.498")*F("1.010960"), 4)[1]
        direct = llo - hi*roots(F("1.5892"), 2)[1]
        split = c0 - h1*dh1
        assert fourth > F("0.00010727")
        assert direct > F("0.00003385")
        assert split > F("0.00494966")
        print("B7 strict margins (fourth, direct, split) > 0.00010727, 0.00003385, 0.00494966")
        print("B7 mixed-only coefficient in (1.24488903811,1.24488903812); pooled caps > 1.66")

        # B8. The total and high-band upper bounds cannot be subtracted
        # to obtain an upper bound on the mixed volume.
        d4, d2, dm, dh = map(F, ("1.260613", "1.260635", "1.11804", "1.78886"))
        assert F("2.498")*F("1.010960") < d4**4 and F("1.5892") < d2**2
        assert km < dm**2 and kh < dh**2 and 0 < dm < dh
        sieve, volume, high, loss = map(F, ("4.15403", "3.29517", "0.69315", "0.00001"))
        assert sieve < llo and volume > hi and high > h1
        costs = d4*volume, d2*volume, dm*volume+(dh-dm)*high
        net = tuple(sieve - loss - cost for cost in costs)
        assert net == tuple(map(F, ("0.000085860790", "0.000013367050", "0.004909250200")))
        assert all(x > F(y) for x,y in zip(net, ("0.00008", "0.00001", "0.0049")))
        print("B8 finite net bounds (fourth, direct, split)", *net)


    def check_sieve_and_sidon():
        for ell in (7, 11, 13, 17):
            for n, p, q in product((0, 1), range(1, ell), range(1, ell)):
                roots = sum(m * (n - p*m) * (n - q*m) % ell == 0 for m in range(ell))
                assert roots == (1 if n == 0 else 2 if p == q else 3)
            assert F(ell-2, ell-3)**2 <= 1 + F(4, ell)
            assert F(ell-1, ell-3) / F(ell-1, ell-2)**2 == 1 + F(1, (ell-1)*(ell-3))

        def excess(support):
            counts = Counter(x*y for x, y in product(support, repeat=2))
            return sum(c*c for c in counts.values()) - 2 * len(support)**2 + len(support)
        assert excess([2, 3, 5, 7]) == 0
        assert excess([4, 9, 25, 49]) == 0
        assert excess([2, 4, 8]) > 0


    def main():
        least = least_factors(60000)
        check_bijections(least)
        check_gram()
        check_local(least)
        check_parity(least)
        check_threshold()
        check_sieve_and_sidon()
        print("LPF-C4R B1-B8: finite tests, counterexamples and rational bounds passed", flush=True)

    main()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    graph_and_cdgm()
    short_windows()
    curvature_and_flow()
    fourth_moments()
    print("SV-90 finite checks passed.", flush=True)
