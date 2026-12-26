"""SV-89. Offline finite checks only, Python 3.12+ standard library."""


if not __debug__:
    raise RuntimeError("Assertions required")


def vaughan():
    """Finite identities and rational regions for the two-sided Vaughan bounds.
    Author: 429349613. Python 3.12+, standard library.
    """


    def check_vaughan():
        from cmath import exp
        from collections import Counter
        from fractions import Fraction as F
        from math import gcd, isqrt, log, lcm, tau

        def divisors(n):
            return [d for d in range(1, n + 1) if n % d == 0]

        def prime(n):
            return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))

        def mu(n):
            fs = [p for p in divisors(n) if prime(p)]
            return 0 if any(n % (p * p) == 0 for p in fs) else (-1) ** len(fs)

        def phi(n):
            return sum(gcd(i, n) == 1 for i in range(n))

        def ram(q, a):
            return sum(t * mu(q // t) for t in divisors(gcd(q, a)))

        def conv(a, b):
            ends = [0.0] * len(a)
            for d in range(1, len(a)):
                for m in range(1, (len(a) - 1) // d + 1):
                    ends[d * m] += a[d] * b[m]
            return ends

        def near(a, b):
            if abs(a - b) > 1e-8:
                raise AssertionError((a, b))

        def require(ok, *data):
            if not ok:
                raise AssertionError(data)

        for n in (60, 210, 256, 462):
            z = max(k for k in range(1,n) if k**25 <= n**6)
            nums = range(n)
            one = [int(k > 0) for k in nums]
            mob = [0] + [mu(k) for k in range(1, n)]
            lam = [0.0] * n
            for p in range(2, n):
                if prime(p):
                    power = p
                    while power < n:
                        lam[power] = log(p)
                        power *= p
            ell = [log(max(1, k)) for k in nums]
            ml = [v * (k <= z) for k, v in enumerate(mob)]
            mh = [v - w for v, w in zip(mob, ml)]
            ll = [v * (k <= z) for k, v in enumerate(lam)]
            c0 = [v * (k * z < n) for k, v in enumerate(mh)]
            first = [ll[k] + a - b for k, (a, b) in
                     enumerate(zip(conv(ml, ell), conv(conv(ml, ll), one)))]
            beta = [a - b for a, b in zip(ell, conv(ll, one))]
            sec = conv(mh, beta)
            pieces = [a - b for a, b in zip(conv(c0, ell), conv(conv(c0, ll), one))]
            lo, hi = conv(conv(ml, ml), one), conv(conv(mh, mh), one)
            for k in range(1, n):
                near(first[k] + sec[k], lam[k])
                near(sec[k], pieces[k])
                near(2 * ml[k] - lo[k] + hi[k], mob[k])
                got = sum(lam[d] * sum(mob[a] for a in divisors(k // d) if a > z)
                          for d in divisors(k) if z < d and d * z < k)
                near(got, sec[k])

            def bracket(a, b):
                return sum(a[k] * b[n-k] for k in range(1, n) if gcd(k, n) == 1)

            near(bracket(lam, lam), 2 * bracket(first, lam)
                 - bracket(first, first) + bracket(sec, sec))

            # V8 and V9 have distinct inner weights. The formal check in
            # the separate rational certificate also compares coefficients.
            if n == 60:
                cap = max(k for k in range(1,n) if k**25 <= n**12)
                require((z, cap) == (2, 7))
                approx = [F(n,phi(n))*sum(F(mu(q)*ram(q,k),phi(q))
                          for q in range(1,cap+1) if gcd(n,q)==1)
                          if gcd(k,n)==1 else F(0) for k in nums]
                resid = [a-b for a,b in zip(lam,approx)]
                jr, jj = bracket(sec, resid), bracket(sec, sec)
                near(bracket(lam, lam), bracket(lam, approx)+bracket(first, resid)+jr)
                near(jj, 0)
                near(jr, (F(35,8)-log(11))*log(7))
                near(jr-jj, F(35,8)*log(7)+bracket(sec,first))
                require(abs(jr-jj)>1)
                missing = F(1,phi(11))-sum(
                    F(mu(q)**2,11*phi(q)) for q in divisors(11) if q <= cap)
                require(missing==F(1,110))
                print("V8/V9  N=60, z=2, Q=7: [J,R] differs from [J,J], d=11 deficit 1/110.")

        for n, q, d in [(30, 7, 7), (30, 77, 7), (42, 5, 25), (42, 55, 55)]:
            period = lcm(n, q, d)
            got = sum(ram(q, m) for m in range(period)
                      if gcd(m, n) == 1 and (m - n) % d == 0)
            require(got * d * n == period * phi(n) * mu(q) * (d % q == 0), d, q)
            local = sum(F(a * mu(q // a), phi(a)) for a in divisors(q))
            require(local == F(1, phi(q)), local)
        for d in range(1, 65):
            require(sum(F(mu(q)**2, phi(q)) for q in divisors(d)) == F(d, phi(d)))

        # V8: shared prime factors of d and k in the single Vaughan main term.
        def auxiliary(r, k, n):
            result = F(1)
            for p in divisors(r):
                if prime(p):
                    if n % p and k % p == 0:
                        return F(0)
                    if n % p:
                        result *= F(-1, p-1)
                    while r % p == 0:
                        result /= p
                        r //= p
            return result

        for n, k in [(30, 1), (30, 7), (30, 49), (22, 15)]:
            for d in range(1, 85):
                conv_value = sum(F(mu(d//r), d//r) * auxiliary(r, k, n) for r in divisors(d))
                exact = F(mu(d)*phi(k), phi(d*k)) if gcd(n, d) == 1 else 0
                require(conv_value == exact, n, k, d)
        # A unitary Fourier twist keeps the factor energy, but the convolution
        # identity tests the actual proper divisors. No size conjecture is used.
        n = len(lam)
        z = max(k for k in range(1,n) if k**25 <= n**6)
        block = beta[11:34]
        size = len(block)
        circle = [exp(1j*tau*j/size) for j in range(size)]
        spectrum = [sum(x*circle[-j*k % size] for k,x in enumerate(block)) for j in range(size)]
        twist = [z0*circle[j*j % size] for j,z0 in enumerate(spectrum)]
        delta_factor = [sum(twist[j]*circle[j*k % size] for j in range(size))/size
                        for k in range(size)]
        near(sum(abs(t)**2 for t in delta_factor), sum(t*t for t in block))
        require(any(abs(x-y) > 0.1 for x,y in zip(delta_factor, block)))
        # Tier 4 uses R, not Lambda. On each unstarred position the
        # coefficient is zero by the coprimality restriction in the row.
        cap = max(k for k in range(1,n) if k**25 <= n**12)
        moduli = [(q, F(mu(q),phi(q))) for q in range(1,cap+1) if gcd(q,n)==1]
        def residual(t):
            if gcd(n,t)>1:
                return 0
            return lam[t]-F(n,phi(n))*sum(c*ram(q,t) for q,c in moduli)
        measured = [sum(mob[d]*residual(n-d*k) for d in range(z+1, 12))
                    for k in range(11,34)]
        require(sum(abs(t) for t in measured) > 0)
        require(abs(sum(x*y for x,y in zip(measured,delta_factor)))**2 <=
                sum(t*t for t in measured)*sum(t*t for t in block) + 1e-8)
        perturbed = [v + int(i*z >= n) * (1+i%7) for i,v in enumerate(lam)]
        pert_beta = conv([v*(k > z) for k,v in enumerate(perturbed)], one)
        for j, value in enumerate(conv(mh, pert_beta)):
            near(value, sec[j])
        require(max(perturbed) > max(lam))

        # V3, V4: direct exponential sums, the full collision counts, and moments.
        collisions = 0
        for V, D, M, P in ((7, 11, 12, 9), (16, 25, 7, 5)):
            w = 1009
            direct = grouped = fourth = pair_count = 0
            for v in range(V, 2 * V):
                roots = [exp(1j*tau*k/v) for k in range(v)]
                ds = [d for d in range(D, 2*D) if gcd(d, v) == 1]
                ms = [m for m in range(M, 2*M) if gcd(m, v) == 1]
                inv = {m: pow(m, -1, v) for m in set(ds + ms)}
                gs = Counter(j * inv[m] % v for j in range(P, 2*P) for m in ms)
                pair_count += sum(t*t for t in gs.values())
                collisions += sum(t*(t-1) for t in gs.values())
                fs = [sum(roots[-w*t*inv[d] % v] for d in ds) for t in range(v)]
                grouped += sum(gs[t] * fs[t] for t in range(v))
                direct += sum(roots[-w*j*inv[m]*inv[d] % v] for d in ds
                              for m in ms for j in range(P, 2*P))
                hist = Counter((inv[d] + inv[k]) % v for d in ds for k in ds)
                energy = v * sum(cnt**2 for cnt in hist.values())
                near(sum(abs(f)**4 for f in fs), energy)
                fourth += energy
                for d in ds:
                    for m in ms:
                        a = d * m
                        require((pow(a, -1, v)*a + pow(v, -1, a)*v - 1) % (a*v) == 0)
            near(direct, grouped)
            require(abs(direct)**4 <= (V*P*M)**2 * pair_count * fourth)
        egypt = Counter(F(1, i) + F(1, j) for i in range(30, 60) for j in range(30, 60))
        nontrivial = sum(c*c for c in egypt.values()) - (2*30**2 - 30)
        require(collisions > 0 and nontrivial == 16)
        for i in range(30, 60):
            for j in range(30, 60):
                for k in range(30, 60):
                    a, b = i+j, i*j
                    if a*k > b and (b*k) % (a*k-b) == 0:
                        t = b*k // (a*k-b)
                        require((a*k-b)*(a*t-b) == b*b)

        # For each value of gcd(c,q), one representative suffices by a unit change.
        kl_tests = 0
        for q in (2, 3, 4, 5, 7, 8, 9, 12, 15, 16, 25, 27):
            roots = [exp(1j*tau*k/q) for k in range(q)]
            units = [a for a in range(q) if gcd(a, q) == 1]
            tau3 = sum(len(divisors(q // d)) for d in divisors(q))
            for c in divisors(q):
                for m in range(q):
                    row = [sum(roots[(c * pow(a*k, -1, q) + m*k) % q] for k in units)
                           for a in units]
                    for l in range(q):
                        value = sum(r * roots[l*a % q] for a, r in zip(units, row))
                        if l == 0:
                            near(value, ram(q, c) * ram(q, m))
                        require(abs(value) <= tau3*q*gcd(c, l, m, q) + 1e-9, q, c, l, m)
                        kl_tests += 1

        # Intersect all affine boundary lines, including the clipping square.
        def profile(stage, x):
            y = max(1-x, min(1-x/2, 2-3*x), min((17-14*x)/19, (8-7*x)/8))
            if stage >= 1:
                y = max(y, min(F(2, 3), (8-11*x)/4, 1-x/2,
                               max((10-12*x)/7, (4-2*x)/5)))
            if stage >= 2 and x < F(1, 2):
                y = max(y, min(1-x/2, (4-4*x)/3))
            if stage >= 2 and x >= F(10, 19):
                y = max(y, min((6-3*x)/8, (7-8*x)/5))
            return y

        def area(stage, lo, hi):
            lines = [(1,-1,1),(2,-1,2),(2,-3,1),(17,-14,19),(8,-7,8),
                     (2,0,3),(8,-11,4),(10,-12,7),(4,-2,5),(4,-4,3),
                     (6,-3,8),(7,-8,5),(0,1,1),(hi,0,1)]
            cuts = {lo, hi, F(1,2), F(10,19)}
            for a, b, c in lines:
                for d, e, f in lines:
                    if b*f != e*c:
                        t = F(d*c-a*f, b*f-e*c)
                        if lo < t < hi:
                            cuts.add(t)
            cuts = sorted(cuts)
            result = 0
            for l, r in zip(cuts, cuts[1:]):
                mid = (l+r)/2
                result += 2 * (r-l) * max(0, min(hi, profile(stage, mid)) - mid)
            return result / (hi-lo)**2

        expected = [(F(160499,239811), F(625,90288)),
                    (F(1147759,1644201), F(1375,20304)),
                    (F(854727577,1153609548), F(1932625,27304368))]
        for stage, target in enumerate(expected):
            actual = (area(stage, F(6,25), F(19,25)), area(stage, F(1,2), F(37,50)))
            require(actual == target, stage, actual)
        for stage, tip in enumerate([F(17,33), F(8,15), F(7,13)]):
            require(profile(stage, tip) == tip)
        alpha = F(10,19)
        require(8*alpha - 4 == 1 - 3*alpha/2 and 2*(8*alpha - 4) < 1 - alpha)
        require((4-3*F(37,50))/4 == F(89,200))
        require((4-4*F(1,2))/3 == F(2,3))
        for a, limit in [(F(1,2), F(63,200)), (F(1,4), F(151,400))]:
            require(2-a-4*limit == F(6,25))
        # Check the actual four exponents in (8), (9) before taking the interval union.
        samples = 0
        for u, v in [(F(37,50), F(44,100)), (F(53,100), F(11,20)),
                     (F(537,1000), F(537,1000)), (F(12,25), F(3,5))]:
            h = u + v - 1
            for n in range(1, 100):
                s = u*n/100
                m = u-s
                ae = 2*(v+h+m) + max(v+h+m,2*(h+m)) + max(2*v+2*s,v+4*s)
                be = max(v+h+s,2*(h+s)) + max(2*v+m,v+2*m)
                require((ae < 4*(u+v)) == (max(2*u+4*v-3,2*h) < s < 3-2*u-3*v
                                           and 4*u+3*v < 4))
                require((be < 2*(u+v)) == (h < s < u-2*h and v < F(1,2) and 2*u+v < 2))
                samples += 1

        # A signed borrower cancels the two prime moduli, the composite signal survives.
        n, z = 3542, 7
        require(z**25 <= n**6 < (z+1)**25)
        def lambda_at(m):
            primes = [p for p in divisors(m) if prime(p)]
            return log(primes[0]) if len(primes)==1 else 0.0
        qset = [p for p in range(2,z+1) if prime(p) and n % p]
        require(qset == [3,5] and prime(n-31))
        for changes, answer in [({31:-1, 9:1}, (1,0)),
                                ({31:-1, 9:1, 25:1, 15:-1}, (0,0)),
                                ({31:-1, 1:1}, (0,0))]:
            require(sum(changes.values()) == 0)
            for m in changes:
                require(prime(n-m) and gcd(m,n) == 1)
                require(not any(d > z and m//d > z for d in divisors(m)))
            def delta(q):
                return sum(v for m,v in changes.items() if m % q == 0)
            require(tuple(delta(q) for q in qset) == answer)
            if 15 in changes:
                require(delta(15) == -1)
            direct = 0.0
            for m,v in changes.items():
                # Compute the Type I weight from its definition, independently
                # of the decomposition of m into prime powers.
                terms = sum(mu(a)*log(m//a) for a in divisors(m) if a <= z)
                terms -= sum(mu(a)*lambda_at(b) for a in divisors(m) if a <= z
                             for b in divisors(m//a) if b <= z)
                direct += v*(terms + (lambda_at(m) if m <= z else 0))
            near(direct, -log(31) + changes.get(9,0)*log(3) + changes.get(25,0)*log(5))
        print(f"Vaughan: 6 areas, {kl_tests} Kl3, {samples} moment exponents, "
              f"{collisions} collisions, CRT and deletion tests passed", flush=True)

    check_vaughan()


def modular_and_asda():
    """Finite checks for M1–M6 and A1–A4. 429349613, Python 3.12+, standard library."""

    def run_w8_asda():
        from cmath import exp
        from collections import Counter
        from fractions import Fraction as Q
        from itertools import product
        from math import factorial, gcd, lcm, pi, prod

        limit = 2310
        div = [[] for _ in range(limit + 1)]
        for d in range(1, limit + 1):
            for n in range(d, limit + 1, d):
                div[n].append(d)
        primes = [p for p in range(2, limit + 1) if len(div[p]) == 2]
        fac = [[p for p in div[n] if len(div[p]) == 2] for n in range(limit + 1)]
        rad = [prod(row) for row in fac]
        mu = [(-1)**len(fac[n]) if n == rad[n] else 0 for n in range(limit + 1)]
        sigma = lambda n, a: sum(t**a for t in div[n])
        b = [sum(mu[n//d] * mu[d] * d**3 for d in div[n]) for n in range(limit + 1)]
        for n in range(1, limit + 1):
            assert sum(b[d]*sigma(n//d, 3) for d in div[n]) == (n == 1)
            # Match the coefficient of each formal log(p) separately.
            for p in fac[n]:
                def ordp(t):
                    k = 0
                    while t % p == 0:
                        t //= p
                        k += 1
                    return k
                assert -sum(b[d]*ordp(d)*sigma(n//d, 3) for d in div[n]) == (
                    (1+n**3) if len(fac[n]) == 1 else 0
                )
        for p in primes[:6]:
            z = Q(1, p**4)
            poly = [1, -(1+p**3), p**3]
            for a in range(6):
                def partial(j):
                    if j < 0:
                        return Q(0)
                    return z**(a-j)/(1+z) if j < a else Q(1)
                c = [partial(j) - partial(j-1) for j in range(a+1)]
                for t in range(a+3):
                    assert sum(c[j]*z**(2*max(j-t, 0)) for j in range(a+1)) == z**max(a-t, 0)
                    lhs = sum(Q(1, p**(4*a+3*h))/(1+z) if h < a else Q(1, p**(7*h))
                              for h in range(t+1))
                    rhs = sum(c[j]*sigma(p**(t-j), 7)/p**(7*t)
                              if p**(t-j) <= limit else
                              c[j]*(p**(7*(t-j+1))-1)/((p**7-1)*p**(7*t))
                              for j in range(min(t, a)+1))
                    assert lhs == rhs
                local = sum(poly[j]*z**max(a,j) for j in range(3))/((1-z)*(1-Q(1,p)))
                assert local == (1 if a == 0 else -Q(1,p-1) if a == 1 else 0)

        def kernel(n, u, v):
            return sum(sigma(x,3)*sigma((n-u*x)//v,3)
                       for x in range(1,(n-1)//u+1) if (n-u*x) % v == 0)

        for n in range(2, 54):
            assert 120*kernel(n,1,1) + sigma(n,3) == sigma(n,7)
            for u in range(1,n):
                v = n-u
                assert kernel(n,u,v) == 1
                g = gcd(u,v)
                x,y = u//g,v//g
                assert ((n//g)*pow(y,-1,x)-1) % x == 0
                assert ((n//g)*pow(x,-1,y)-1) % y == 0
                for j in range(1,6):
                    if v+j < n:
                        assert kernel(n,u,v+j) == 0
            for u,v in product(range(1,min(8,n)), repeat=2):
                direct = sum((x*(n-u*i*x)//(v*j))**3
                             for i in range(1, (n-1)//u+1)
                             for j in range(1, (n-1)//v+1)
                             for x in range(1, (n-1)//(u*i)+1)
                             if (n-u*i*x) % (v*j) == 0)
                assert kernel(n,u,v) == direct
                for a in range(1,n//u+1):
                    if (n-u*a) % v == 0 and gcd(u,v) == 1:
                        assert (n*pow(v,-1,u)-(n-u*a)//v) % u == 0
        print("M1/M2/M6: divisor inverse, formal log coefficients, cusp constants, grid and phases OK", flush=True)

        # Fourier diagnostics are numerical. All arithmetic above and below is exact.
        def fourier(t):
            if abs(t) <= 1:
                return sum((-2j*pi*t)**k*6/factorial(k)/
                           prod(range(k+4,k+8)) for k in range(55))
            z = 2j*pi*t
            return sum(c*(1+(-1)**j*exp(-z))/z**j
                       for j,c in [(4,6),(5,-72),(6,360),(7,-720)])
        for n,u,v in [(120,11,13),(210,17,19),(36,19,13),(60,3,7),(37,17,29)]:
            H = u*v/n
            length = 1200
            value = (fourier(0) + 2*sum(
                (fourier(h/H)*exp(2j*pi*(h*n*pow(u,-1,v)%v)/v)).real
                for h in range(1,length+1)))/H
            direct = sum(Q(u*x*(n-u*x),n*n)**3 for x in range(1,(n-1)//u+1)
                         if (n-u*x) % v == 0)
            # Integration by parts gives |W_hat(t)| <= 3/t^4 for |t| >= 1.
            assert abs(value-float(direct)) < 2*H**3/length**3 + 1e-11
        for x in range(1,26):
            for y in range(1,20):
                g = gcd(x,y)
                for n in (16,30,36,53,60,210,2310):
                    c1,c2 = gcd(x,n),gcd(y,n)
                    m,k = x//c1,y//c2
                    assert (n % g == 0) == (gcd(m,k) == 1)
                    if n % g:
                        continue
                    z = n//lcm(c1,c2)
                    assert gcd(z,m*k) == 1
                    assert Q(x*y,g*n) == Q(m*k,z)
                    assert (gcd(c2//g,m),gcd(c1//g,k)) == (1,1)
        # Split h at 0 for the positive part. At each horizontal edge
        # include the intersection with h=2a-1, not just the vertical sides.
        vertices = 0
        kinks = set()
        for i,(lo,hi) in enumerate(((Q(9,50),Q(47,100)),
                                      (Q(47,100),Q(21,40)),(Q(21,40),Q(7,13)))):
            for bot,top in ((-Q(1,100),Q(0)),(Q(0),Q(1,13))):
                corners = {(a,h) for a in (lo,hi) for h in (bot,top) if 2*a-1 <= h}
                corners.update((a,2*a-1) for a in (lo,hi) if bot<=2*a-1<=top)
                corners.update(((h+1)/2,h) for h in (bot,top) if lo<=(h+1)/2<=hi)
                for a,h in corners:
                    vertices += 1
                    if a not in (lo,hi):
                        kinks.add((a,h))
                    b0 = 1+h-a
                    assert a <= b0
                    w = max(h,0)
                    if i == 0:
                        assert a < Q(1,2) and b0+a/2 < 1 and b0 > 4*h
                        assert w < 1-3*a/2 and 3*w < b0
                    else:
                        assert a+b0/2 < 1 and 2*a+3*b0 < 3
                        assert w < 1-3*b0/2 and 3*w < a
                        if i == 1:
                            assert 7*a+4*h < 4
                        else:
                            assert 4*a+3*b0 < 4 and 5*a > 2+8*h and a > 6*h
                            assert a+6*h <= 1 and (a+6*h == 1) == (a == Q(7,13))
        assert vertices == 20
        assert kinks == {(Q(99,200),-Q(1,100)), (Q(1,2),Q(0))}
        a,y = Q(48,125),Q(96,125)
        assert 12*a+7*y < 10 and 12*a+5*y < 9 and 3*a+5*y < 5
        assert 5*a+8*y == Q(1008,125)
        d = min(1-y,4-2*a-4*y)
        assert (d,a-d) == (Q(4,25),Q(28,125))
        assert 2*Q(7,13) == Q(14,13) and Q(17,33) < Q(8,15) < Q(7,13)
        for a,y in ((Q(12,25),Q(3,5)),(Q(10,19)-Q(1,10000),)*2):
            assert 12*a+7*y < 10 and 12*a+5*y < 9 and 3*a+5*y < 5 and 5*a+8*y < 8
            lo,hi=6*a+2*y-4,min(1-y,4-2*a-4*y)
            assert lo < 1-3*y/2 and 2*lo < hi and 2*hi > a
        assert 19*Q(10,19)==10
        print("M2/M3: Fourier grid (numerical), gcd scaling, 20 strip vertices incl. two interior kinks OK", flush=True)

        for n in (16,36,60,105,121,210,420,2310):
            for d in range(1,61):
                c = lambda t: sum(r*mu[t//r] for r in div[gcd(n,t)])
                assert abs(c(d)) <= gcd(n,d)
                assert sum(c(t) for t in div[d]) == (d if n%d==0 else 0)
                for m in range(1,45):
                    assert sum(mu[m//z] for z in div[m] if d%rad[z]==0) == (
                        mu[m] if gcd(m,d)==1 else 0)
            for i,j in product(range(1,19),repeat=2):
                g = gcd(i,j)
                if n % g:
                    continue
                l = gcd(n//g, i//g)
                q = i//(g*l)
                a = (n//(l*g))*pow(j//g,-1,q)%q
                assert gcd(a,q) == 1
                for t in range(1,2*i+2):
                    assert ((j*t-n)%i==0) == (t%l==0 and (t//l-a)%q==0)
        print("M4/M5: imprimitive progressions, Mobius restriction and Ramanujan sums OK", flush=True)

        def generator(x,y,m,k):
            u,v = x**m,y**m
            return x**k*y**k*((2**m+1)*u*v-u-v)/(2**m-1)
        for x,y,m,k in product([Q(j,8) for j in range(9)], [Q(j,8) for j in range(9)], (1,2,5), (0,2)):
            assert generator(x,y,m,k) <= int(min(x,y)>Q(1,2))
        assert 0 > generator(Q(51,100),Q(55,100),1,2) > generator(Q(52,100),Q(55,100),1,2)
        for n in range(4,limit+1,2):
            lhs = sum(Q(1,d) for d in div[n] if d%2)
            rhs = prod(Q(p-1,p-2) for p in fac[n] if p>2)
            assert lhs <= rhs and (lhs==rhs) == (rad[n]==2)
        assert 9**13 < 60**7 < 10**13
        t = Q(3,10)
        eta_lo = 10*sum(t**(2*j+1)/(2*j+1) for j in range(6))-2
        assert 1 < eta_lo < eta_lo + 10*t**13/(13*(1-t*t)) < Q(10952,10000)
        for N in (60,105,121,210,420,512,2310):
            D = max(n for n in range(1,N) if n**13 <= N**7)
            weights = {}
            for n in range(1,N,2):
                low,tail = Counter(),Counter()
                for d0 in div[n][1:]:
                    (low if d0<=D else tail)[max(fac[d0])] -= mu[d0]
                twisted = Counter(max(fac[d]) for d in div[n][1:] if mu[d])
                assert twisted == Counter({p: 2**j for j,p in enumerate(fac[n])})
                expected = Counter({min(fac[n]):1}) if n>1 else Counter()
                # Signed Counter.update keeps negative entries on both sides.
                full = low.copy()
                full.update(tail)
                assert full == expected
                for p in fac[n]:
                    m = n//p
                    assert tail[p] == sum(mu[z] for z in div[m]
                                          if z*p>D and (z==1 or max(fac[z])<p))
                if rad[n]<=D or (len(div[n])>2 and max(fac[n])>D):
                    assert tail == Counter()
                if len(div[n])==2 and n>D:
                    assert low==Counter() and tail==Counter({n:1})
                elif n>1:
                    assert max(sum(max(v*sgn,0) for v in tail.values()) for sgn in (-1,1)) <= 2**(len(fac[n])-1)-1
                weights[n]=(low,tail)
            if N==60:
                assert weights[15][1]==weights[45][1]==Counter({5:-1})
            # Compare the four low/tail products; then split the double
            # tail into PP, prime-smooth, smooth-prime and smooth-smooth.
            pairs = Counter()
            pieces = Counter()
            tail_terms = Counter()
            split_terms = Counter()
            for a in range(3,N-2,2):
                b0 = N-a
                if b0%2==0:
                    continue
                pairs[min(fac[a]),min(fac[b0])] += 1
                for aa,bb in product(weights[a],weights[b0]):
                    for (p,v1),(q,v2) in product(aa.items(),bb.items()):
                        pieces[p,q] += v1*v2
                high = []
                smooth = []
                for m in (a,b0):
                    is_high = m>D and len(div[m])==2
                    high.append(Counter({m:1}) if is_high else Counter())
                    smooth.append(Counter({p:v for p,v in weights[m][1].items() if p<=D}))
                    all_terms = high[-1].copy()
                    all_terms.update(smooth[-1])
                    assert all_terms == weights[m][1]
                if all(high):
                    assert weights[a][0]==weights[b0][0]==Counter()
                    # Multipliers 2 and 0 erase PP, not the original X tensor.
                    if (a,b0)==(29,31):
                        assert N==60 and high[0][29]*high[1][31]==1
                        assert 2*high[0][29]*(0*high[1][31])==0
                for (p,s),(q,t) in product(weights[a][1].items(), weights[b0][1].items()):
                    tail_terms[p,q] += s*t
                for left,right in product((high[0],smooth[0]),(high[1],smooth[1])):
                    for (p,s),(q,t) in product(left.items(),right.items()):
                        split_terms[p,q] += s*t
            assert pairs==pieces and tail_terms==split_terms
            if N%2:
                assert not pairs
        # N=62 has a genuine nonzero mixed term, N=216 shows why D>=sqrt(N)
        # is needed for the blanket statement about prime powers.
        def tail_at(m, d):
            out = Counter()
            for t in div[m]:
                if t>d:
                    out[max(fac[t])] -= mu[t]
            return out
        assert 7**2 < 62 < 8**2 and gcd(47*15,124)==1
        assert tail_at(47,7)==Counter({47:1}) and tail_at(15,7)==Counter({5:-1})
        assert 216==6**3 and tail_at(49,6)==Counter({7:1})
        print("A1-A4: high-high = PP only. Mixed 47+15 and smooth 15+45 survive. N=216, D=6: 49 survives.", flush=True)

    run_w8_asda()


def energy():
    """429349613. Finite independent tests for the reciprocal estimates and ASDA."""

    from collections import Counter
    from fractions import Fraction as F
    from itertools import combinations
    from math import ceil, comb, gcd, isqrt, lcm, log, pi
    from cmath import exp


    def phase(a, q):
        return exp(2j * pi * (a % q) / q)


    def square_sum(freq):
        return sum(n * n for n in freq.values())


    def pair_counts(data):
        values = Counter(data)
        result = Counter()
        for x, a in values.items():
            for y, b in values.items():
                result[x + y] += a * b
        return result


    def rational_energy():
        for h, d in [(1, 6), (3, 3), (4, 7), (7, 4), (5, 17), (19, 5), (15, 12)]:
            pairs = [(i, j) for i in range(h, 2*h) for j in range(d, 2*d)]
            common = lcm(*range(d, 2*d))
            integer = square_sum(pair_counts(i * (common // j) for i, j in pairs))
            reduced = Counter(F(i, j) for i, j in pairs)
            buckets = Counter()
            for x, wx in reduced.items():
                p, q = x.numerator, x.denominator
                for y, wy in reduced.items():
                    r, s = y.numerator, y.denominator
                    g = gcd(q, s)
                    a, b = q // g, s // g
                    m = p*b + r*a
                    t = gcd(m, g)
                    assert gcd(m, a*b) == 1
                    assert (x+y).denominator == g//t*a*b
                    assert (x+y).numerator == m//t
                    buckets[(m//t, g//t*a*b)] += wx*wy
            assert sum(buckets.values()) == (h*d)**2
            assert square_sum(buckets) == integer
        print("E1  Rational energies agree at 7 scales including H>D.", flush=True)


    def modular_energy():
        # Frequencies need not be units. The numerator of the additive phase must be.
        for q in (9, 15, 25, 27, 35, 49, 63):
            c = 16
            assert gcd(c, q) == 1
            denominators = [j for j in range(12, 24) if gcd(j, q) == 1]
            outside = [m for m in range(18, 36) if gcd(m, q) == 1]
            residues = [i*pow(j, -1, q) % q for i in range(3, 8)
                        for j in denominators]
            p = Counter()
            for z, n in pair_counts(residues).items():
                p[z % q] += n
            exact4 = q*square_sum(p)
            transform = [sum(phase(c*x*z, q) for z in residues) for x in range(q)]
            assert abs(sum(abs(x)**4 for x in transform) - exact4) < 1e-6*exact4
            eta = Counter(pow(m, -1, q) for m in outside)
            inner = sum(phase(c*i*pow(j*m, -1, q), q) for i in range(3, 8)
                        for j in denominators for m in outside)
            assert abs(inner - sum(w*transform[x] for x, w in eta.items())) < 1e-7
            assert abs(inner)**4 <= len(outside)**2*square_sum(eta)*exact4 + 1e-5

            def differences(seq):
                return Counter((z-y) % q for z in seq for y in seq)

            rx = differences([i*pow(m, -1, q) % q for i in range(3, 8)
                              for m in outside])
            ry = differences([pow(j, -1, q) for j in denominators])
            bound8 = (5*len(outside)*len(denominators))**4*q*square_sum(rx)*square_sum(ry)
            assert abs(inner)**8 <= bound8 + 1e-5

            # Finite completion in d. Include an off-diagonal multiple of q.
            for a in (1, 3, q, 2*q+5):
                def kl(k):
                    return sum(phase(a*pow(z, -1, q)+k*z, q) for z in range(1, q)
                               if gcd(z, q) == 1)

                direct = sum(phase(a*pow(j, -1, q), q) for j in denominators)
                completed = sum(kl(k)*sum(phase(-k*j, q) for j in range(12, 24))
                                for k in range(q))/q
                assert abs(direct-completed) < 1e-7
                assert abs(kl(0)) <= gcd(a, q) + 1e-7
        print("E2  7 composite moduli, fourth moments, double energy and 28 completions.", flush=True)


    def intervals(u, v):
        h = u+v-1
        bands = {"2": (h, 4-5*u-2*v)}
        if 4*u+3*v < 4:
            bands["A"] = (max(2*h, 2*h+2*v-1), 3-2*u-3*v)
            bands["E"] = (max(h, h+2*v-1), 4-3*u-4*v)
        if 2*u+v < 2:
            bands["C"] = (min(v, 2*h+v/2), 1-v)
            if v < F(1, 2):
                bands["B"] = (h, 2-u-2*v)
        return bands


    def region():
        # Derive every breakpoint from the two binding inequalities.
        def meet(l, r):
            p, q, c = l
            a, b, f = r
            return (F(b*c-q*f, p*b-q*a), F(p*f-a*c, p*b-q*a))

        diagonal = (1, -1, 0)
        tip = (8, 5, 7)
        left = (11, 4, 8)
        right_old = (3, 8, 6)
        first = (2, 5, 4)
        middle = meet(first, left)
        p, r = meet(left, tip), meet(right_old, tip)
        old = meet(left, right_old)
        top = meet(tip, diagonal)
        q = meet(tip, (19, 0, 10))
        assert middle == (F(24, 47), F(28, 47))
        assert (p, q, r) == ((F(12, 23), F(13, 23)), (F(10, 19), F(53, 95)),
                             (F(26, 49), F(27, 49)))
        assert old == (F(10, 19), F(21, 38)) and top == (F(7, 13),)*2

        def det(a, b, c):
            return ((b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0]))

        assert det(p, q, r) == 0
        extra = abs(det(p, old, r))
        assert extra == F(1,21413)
        half = F(1, 2)
        split = meet((4, 3, 4), (0, 25, 19))
        shoulder = meet((4, 3, 4), (2, 0, 1))
        common = [meet(first, (2, 0, 1)), middle, p, top]
        values = []
        for lo, hi, expected, old_value in [
                (F(6, 25), F(19, 25), F(21120641, 28499484), F(854727577, 1153609548)),
                (half, F(37, 50), F(144875, 2023632), F(1932625, 27304368))]:
            polygon = [(lo, lo)] + ([(lo, hi), split, shoulder] if lo < half else []) + common
            double_area = abs(sum(a*d-b*c for (a, b), (c, d) in zip(polygon, polygon[1:]+polygon[:1])))
            assert double_area/(hi-lo)**2 == expected
            assert (double_area-extra)/(hi-lo)**2 == old_value
            values.append(str(expected))

        cases = 0
        for l, z, route in [((F(6, 25), F(19, 25)), split, "B"),
                             (split, shoulder, "B"),
                             (common[0], middle, "2"), (middle, p, "2"), (p, top, "2EA")]:
            for i in range(1, 25):
                x, bound = [(a*i+b*(25-i))/25 for a, b in zip(l, z)]
                y = bound-F(1, 10**6)
                u, v = (x, y) if route == "2" else (y, x)
                h = u+v-1
                assert 3*h < u and 2*h < 2-3*v and 1-v > F(6, 25)
                bands = intervals(u, v)
                cur = h
                for key in route:
                    a, b = bands[key]
                    assert (a == h if cur == h else a < cur) and a < b
                    cur = max(cur, b)
                assert cur > u/2
                cases += 1
        tip_u = top[0]
        cuts = intervals(tip_u, tip_u)
        assert cuts["2"][1] == cuts["E"][1] == cuts["A"][0] == F(3,13)
        assert cuts["A"][1] == F(4,13)
        assert 1-3*tip_u/2 < F(3,13) < tip_u/2
        for cut in (F(3,13),F(4,13)):
            assert not any(a < cut < b for a,b in cuts.values())
        assert "B" not in intervals(F(2, 3), half)
        assert 2*F(1, 2)+5*F(3, 5) == 4
        assert 3*F(74, 100)+4*F(445, 1000) == 4
        print("E3 ", *values, "collinear repaired, doubled increment", extra,
              "interior probes", cases, "strict cuts 3/13, 4/13 excluded", flush=True)


    def budgets():
        v = u = F(7, 13)
        d, h = F(3, 13), 2*u-1
        m = u-d
        for z, w in ((h+m, d), (m, h+d)):
            n = v+z
            order2 = 2*v+w
            order4 = max(2*v+2*w, v+4*w)
            assert (n+order2)/2 == F(29, 26)
            assert (3*n+order4)/4 == u+v
        n = v+h+m
        assert (5*n+v+6*d)/6-(u+v) == F(1, 78)
        for k in range(1, 13):
            kk = F(k)
            collision = max(v+2*(h+d), v+3*h+d, 4*(h+d))
            dual = (1-1/kk)*(v+2*(h+d)) + collision/(2*kk)
            moment = v+max(v+k*m, (kk+F(1, 2))*v)
            bound = (v+m+dual+moment/(2*kk))/2
            assert bound-u-v == max(0, F(6*k-7, 104*k))
            if k == 2:
                assert bound == F(229, 208)
            if k == 3:
                assert bound-u-v == F(11, 312)
        # Fractional moments, a single extra interval bridging I_2 and I_A.
        for k in [F(7, 4), F(2), F(9, 4), F(5, 2)]:
            x = (6*k-5)/(11*k-9)
            assert (2*k-1)/(k-1)*(2*x-1) == 4-7*x
            assert (x-u)*(k-2) >= 0
        for a in [F(8, 15), F(6, 11)]:
            b = 3*a-1
            assert (b+7*a/8 == 2*a) == (a == F(8, 15))
            assert (3*b/4+9*a/8 == 2*a) == (a == F(6, 11))
        a = F(54, 100)
        escape = [F(n, 1000) for n in [235, 227, 78]]
        assert sum(escape) == a
        for i in (1, 2):
            for sub in combinations(escape, i):
                t = sum(sub)
                assert all(not (lo < t < hi or lo < a-t < hi)
                           for lo, hi in intervals(a, a).values())
        print("E4  Budget checks through k=12, k=3 excess 11/312, six subset sums.", flush=True)


    def factors(n):
        out = []
        for t in range(2, isqrt(n)+1):
            while n % t == 0:
                out.append(t)
                n //= t
        if n > 1:
            out.append(n)
        return out


    def asda():
        # Count actual lattice points via reduction to one progression.
        seen = [0, 0, 0]
        for n in (63, 64, 210, 2310, 30030):
            odd = [d for d in range(3, 84, 2) if len(factors(d)) == len(set(factors(d)))]
            for a in odd:
                for b in odd:
                    direct = sum(1 for x in range(a, n, 2*a) if (n-x) % (2*b) == b)
                    if n % 2 or n % gcd(a, b):
                        assert direct == 0
                        seen[0] += 1
                        continue
                    c, e = gcd(a, n), gcd(b, n)
                    j = lcm(c, e)
                    u, q = a//c, b//e
                    short = n//j
                    assert gcd(u*q, n) == gcd(u, q) == 1 and short % 2 == 0
                    assert F(short, 2*u*q) == F(n*gcd(a, b), 2*a*b)
                    r = (q+2*(short//2)*pow(u, -1, q)) % (2*q)
                    assert r % 2 and direct == len(range(r*u, short, 2*q*u))
                    seen[1+(c*e > 1)] += 1
        assert seen == [1346, 1864, 2235]
        branches = [0, 0, 0]
        for x in range(2745, 14001, 2):
            primes = factors(x)
            if len(primes) != len(set(primes)):
                continue
            w = 14
            z = 2745
            while 2*z <= x:
                z *= 2
            assert w**3 < z <= x < 2*z
            if primes[-1] < w:
                a = 1
                for p in primes:
                    a *= p
                    if a >= w:
                        break
                assert w <= a < w*w and x//a > w
                assert max(factors(a)) < min(factors(x//a))
                branches[0] += 1
            elif w*primes[-1] <= 2*z:
                assert w <= primes[-1] <= F(2*z, w)
                assert 2*(x//primes[-1]) >= w
                if x == 2761:
                    assert (z,primes[-1],x//primes[-1]) == (2745,251,11)
                branches[1] += 1
            else:
                assert primes[-1] > w > x//primes[-1]
                branches[2] += 1
        assert branches == [2, 2239, 2322]
        for j in (0, 1, 4, 12):
            x, y = F(3, 17), F(5, 13)
            assert sum(comb(j, a)*x**a*y**(j-a) for a in range(j+1)) == (x+y)**j <= 1
        # Positive tail on a single central pair. A weight using P^+ instead of
        # log P^+ tests exactly the same prime support and sign.
        assert 9**13 < 60**7 < 10**13
        for x in (15, 45):
            tail = [i for i in range(10, x+1) if x % i == 0 and
                    len(factors(i)) == len(set(factors(i)))]
            assert tail == [15] and factors(tail[0]) == [3, 5]
        print("E5  CRT classes", seen, "fixed-box branches", branches, "positive tail at 15+45.", flush=True)


    def defect():
        n, r = 8192, 11
        assert ceil(5*log(log(n))) == r > log(n)
        primes = {p for p in range(3, n, 2) if factors(p) == [p]}
        d = max(i for i in range(n) if i**13 <= n**7)
        assert d==128 and d**13==n**7 and d+1 not in primes
        weight = {p: (p**128).bit_length()-1 for p in primes if p > d}
        assert set(weight) == {p for p in primes if p>d+1}
        numer = sum((w+1)**(2*r) for p, w in weight.items() if n-p in primes)
        denom = sum(w**(2*r) for w in weight.values())
        assert 0 < 10000*numer < 43**2*denom
        print("E6  N=8192, floor=ceil=128, 129 composite, r=11>log N. Defect < 0.43 (finite only).", flush=True)


    def main():
        rational_energy()
        modular_energy()
        region()
        budgets()
        asda()
        defect()

    main()


if __name__ == "__main__":
    vaughan()
    modular_and_asda()
    energy()
    print("SV-89 finite checks passed.", flush=True)
