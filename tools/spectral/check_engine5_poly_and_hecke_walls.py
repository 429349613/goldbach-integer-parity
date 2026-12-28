"""IP-51: offline finite identities and counterexamples, not asymptotic tests."""
from cmath import exp
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt, log, prod, sqrt, tau
from time import perf_counter


def facts(n):
    factors = []
    d = 2
    while d*d <= n:
        while n % d == 0:
            factors.append(d)
            n //= d
        d += 1
    return factors + ([n] if n > 1 else [])


def prime(n):
    return n > 1 and facts(n) == [n]


def mob(n):
    f = facts(n)
    return (-1)**len(f) if len(set(f)) == len(f) else 0


def liou(n):
    return (-1)**len(facts(n))


def relative(N, P, Q):
    u, v = P
    x, y = Q
    assert gcd(u, v) == gcd(x, y) == gcd(u*v*x*y, N) == 1
    c = -N * pow(v, -1, u) % u
    d, rem = divmod(N + v*c, u)
    assert not rem and u*d-v*c == N
    h, rem = divmod(u*y-v*x, N)
    assert (rem == 0) == (v*pow(u, -1, N) % N == y*pow(x, -1, N) % N)
    assert rem == 0
    j, rem = divmod(x-c*h, u)
    assert not rem and j*v+h*d == y
    assert gcd(j, h) == gcd(j+c*pow(u, -1, N)*h, N) == 1
    return j, h


def marks_and_vaughan():
    N, D, d0, a, b, m, n, r, s = 10000, 31, 16, 41, 37, 89, 99, 79, 113
    assert (N-m*n, N-r*s) == (a*29, b*29)
    P, Q = (D*b*m, s), (D*a*r, n)
    assert d0 <= D < 2*d0 and P[0] % (d0*b) and P[0] // (D*b) == m
    assert relative(N, P, Q) == (115, D*(b-a))
    H, U, V = 512, 12, 5
    ds = [[] for _ in range(H+1)]
    for d in range(1, H+1):
        for k in range(d, H+1, d):
            ds[k].append(d)
    mu = [0] + [mob(i) for i in range(1, H+1)]
    # Integer coefficients of log(prime) in each Vaughan term.
    for t in range(V+1, H+1):
        total = Counter()
        for d in ds[t]:
            if d <= U:
                for p in facts(t//d):
                    total[p] += mu[d]
            for ell in ds[t//d]:
                if len(set(facts(ell))) == 1:
                    if d <= U and ell <= V:
                        total[facts(ell)[0]] -= mu[d]
                    if d > U and ell > V:
                        total[facts(ell)[0]] += mu[d]
        expect = Counter()
        if len(set(facts(t))) == 1:
            expect[facts(t)[0]] = 1
        assert total == expect
    assert 272 == 7*11+15*13 and 1-liou(77)*liou(195) == 2
    assert 194 == 7*11+9*13 and mu[9] == 0 and mu[3]**2 == 1
    assert 15 > U >= max(15//3, 15//5) and log(13) > 1
    dropped = 0
    for pools in [((3,5),), ((3,5),(7,11))]:
        tags = list(map(prod, product(*pools)))
        for r in range(1, H+1):
            choices = [a for a in tags if r % a == 0]
            weight = Fraction()
            for a in choices:
                u = r//a
                h = prod(1+sum(u % p == 0 for p in ps) for ps in pools)
                if gcd(a, u) == 1:
                    assert h == len(choices)
                    weight += Fraction((-1)**len(pools)*mu[u], h)
                else:
                    assert any(r % (p*p) == 0 for p in facts(a))
                    dropped += 1
                s = 13
                N = 77+r*s
                assert (r > U) == (77 <= N-s*(U+1))
            assert weight == (mu[r] if choices else 0)
    assert dropped == 97
    # A nonnegative upper bound on the recombined coefficient by divisor count.
    for q in range(1,H+1):
        terms = []
        for s in ds[q]:
            if s <= V:
                continue
            u = q//s
            h = 1 + (u % 3 == 0) + (u % 5 == 0)
            cv = sum(log(facts(j)[0]) for j in ds[s] if j > V and len(set(facts(j))) == 1)
            terms.append(-mu[u]*cv/h)
        assert abs(sum(terms)) <= len(ds[q])*log(H)
        if q == 13:
            assert abs(sum(terms)) > 1
    assert sum(len(x)**2 for x in ds) <= H*(1+log(H))**3
    # Repeat marks vs fresh marks: new-line product and full list size differ.
    pool = (31,37,41,43,47,53)
    for marks in product(pool, repeat=4):
        fresh = set(marks)-{D,b}
        assert prod(fresh) <= prod(marks) < (4*32)**4
    assert prod(p+1 for p in pool[2:]) > 100*120
    # Sample fixed-list support at different D: no increase of free m.
    for shared in (31,43,47):
        us = [shared*b*x for x in range(81,161)]
        assert [u//(shared*b) for u in us] == list(range(81,161))
    # In the power budget j+2a<=1, even the lowest allowed a excludes j>2.
    assert 1 - 2*Fraction(1,10) < 2
    print("PASS relative coordinates, Vaughan, multiplicity and cutoff", dropped)


def graph(N):
    # Hard box, all marked primes, not the smooth minor-arc operator.
    M = isqrt(N//2)
    ps = [b for b in range(2, isqrt(N)+1) if b**3 > N and N % b and prime(b)]
    ns = [n for n in range(M+1, 2*M+1) if gcd(n, N) == 1]
    ms = [m for m in ns if all(m % a for a in ps)]
    nodes = [(b, m, s) for b in ps for m in ms for s in ns if gcd(b*m, s) == 1]
    classes = defaultdict(list)
    for b, m, s in nodes:
        classes[s*pow(b*m, -1, N) % N].append((b, m, s))
    edges = set()
    for block in classes.values():
        for left, right in combinations(block, 2):
            b, m, s = left
            a, r, n = right
            if a != b and b*m*n-a*r*s == N*(b-a):
                assert relative(N, (b*m, s), (a*r, n))[1] == b-a
                edges.add((left, right))
    # Independent join by the integer quotient, swapping n,s.
    byq = defaultdict(list)
    g = Counter(m*n for m in ms for n in ns)
    for m in ms:
        for n in ns:
            for a in ps:
                q, rem = divmod(N-m*n, a)
                if not rem:
                    byq[q].append((a, m, n))
    join = set()
    for group in byq.values():
        for (a,m,n), (b,r,s) in combinations(group, 2):
            if a != b and gcd(b*m,s) == gcd(a*r,n) == 1:
                join.add(tuple(sorted(((b,m,s), (a,r,n)))))
    assert edges == join
    adj = defaultdict(set)
    for i,j in edges:
        adj[i].add(j)
        adj[j].add(i)
    paths = Counter(pair for js in adj.values() for pair in combinations(sorted(js), 2))
    back = sum(map(len, adj.values()))
    nonback = 2*sum(paths.values())
    assert back == 2*len(edges) and back+nonback == sum(len(v)**2 for v in adj.values())
    tri = sum(paths[e] for e in edges)//3
    square = sum(x*(x-1) for x in paths.values())//4
    valid = sum(v*v*sum((N-k) % a == 0 for a in ps) for k,v in g.items())
    false = len(ps)*sum(v*v for v in g.values()) - valid
    # Fourier zero mode (full torus), with and without a | N-k.
    freq = Counter()
    for k, v in g.items():
        for a in ps:
            freq[a*(N-k)] += v
    assert sum(v*v for v in freq.values()) == false + sum(len(v)**2 for v in byq.values())
    assert false > 0
    return len(nodes), len(edges), nonback, tri, square, valid, false


def check_graph():
    counts = {10000: (6934,63,221,12699), 20000: (20726,328,622,38078),
              10001: (27393,443,2328,112936), 2310: (150,0,10,233)}
    for N, expected in counts.items():
        row = graph(N)
        print("A", N, row)
        assert row[:2]+row[5:] == expected
        assert row[2:5] == (0,0,0)
    for N, m, q, Y, W, tags in [(20000,7,87,32,1142,[47,61,89,103]),
                                (2**18,13,383,256,5000,[353,379,431,457,509])]:
        clique = []
        for b in tags:
            s, rem = divmod(N-b*q, m)
            assert prime(b) and b**3 > N >= b*b and not rem and W < s <= 2*W
            assert gcd(b*m, s) == gcd(b*m*s, N) == 1 and Y < b < 4*Y
            u = b*m
            c = -N*pow(s,-1,u) % u
            for h in range(1,Y):
                if h**5 > Y:
                    break
                assert min(h*c % u, -h*c % u)**10 * Y**7 > u**10, (b,c,h)
            clique.append((u,s))
        for (P,Q), (b,a) in zip(combinations(clique,2), combinations(tags,2), strict=True):
            assert relative(N,P,Q)[1] == b-a
    # A cross-scale edge and one lost to primitivity.
    assert relative(10001,(23*95,98),(97*99,92))[1] == 23-97
    assert 10001 == 95*92+97*13 == 99*98+23*13 and 97 > 4*23
    assert 10000 == 51*61+83*83 == 63*81+59*83 and gcd(59*51,81) == 3
    # Full integral is positive, but pointwise subtraction fails for two phases.
    theta = Fraction(1, 2*(5-3)*2)
    assert abs(sum(exp(1j*tau*float(theta*b*2)) for b in (3,5))) < 1e-12
    print("PASS hard graphs, false diagonal and cliques")


def roots(n):
    return [exp(1j*tau*j/n) for j in range(n)]


def characters(q):
    """Build the dual by extending characters one cyclic quotient at a time."""
    chars = [{1: 1+0j}]
    for a in range(2,q):
        if gcd(a,q) != 1 or a in chars[0]:
            continue
        powers = [1]
        v = a
        while v not in chars[0]:
            powers.append(v)
            v = v*a % q
        r = len(powers)
        chars = [{x*y % q: z*(chi[v]**(1/r)*w)**i
                  for x,z in chi.items() for i,y in enumerate(powers)}
                 for chi in chars for w in roots(r)]
    assert len(chars) == len(chars[0])
    for chi in chars:
        assert all(abs(chi[x*y % q]-u*v) < 1e-9 for x,u in chi.items() for y,v in chi.items())
    return chars


def major():
    # Finite version of the two Parseval transformations (no GRH test).
    for N,k,bs in [(32,3,[5]), (18,4,[5,7]), (50,6,[11,13])]:
        Q = k*N
        assert all(prime(b) and gcd(b,Q) == 1 for b in bs)
        phases = roots(Q)
        psi = characters(k)
        part = defaultdict(list)
        for m,n in product(range(2,21), repeat=2):
            if not mob(m) or gcd(m*n,N) > 1:
                continue
            d = gcd(m,k)
            e = gcd(n,k//d)
            g = d*e
            assert gcd(m*n,k) == g and gcd(m//d,Q) == gcd(n//e,Q//g) == 1
            assert mob(m) == mob(d)*mob(m//d)
            cv = sum(log(p) for p,c in Counter(facts(n)).items()
                     for j in range(1,c+1) if p**j > 2)
            part[d,e].append((m//d,n//e,mob(m)*cv*exp(0.7j*log(m*n))))
        if N == 32:
            assert any((a,b) == (1,3) for a,b,_ in part[3,1])
            assert gcd(3,Q) == 3 and gcd(3,Q//3) == 1
        for (d,e),block in part.items():
            g, q = d*e, Q//(d*e)
            chi = characters(q)
            coeff = {b:exp(1j*(0.35*log(b)-tau*0.7*b/bs[0])) for b in bs}
            # Extend f to the whole modulus with h=f mod k held fixed.
            left = 0
            for h in range(k):
                bins = defaultdict(complex)
                for m,n,z in block:
                    for b in bs:
                        bins[b*m*n % q] += z*coeff[b]*phases[-h*b*N % Q]
                left += sum(abs(sum(v*phases[g*f*u % Q] for u,v in bins.items()))**2
                            for f in range(Q))
            right = 0
            exceptional = 0
            for ch in chi:
                mn = sum(z*ch[m*n % q] for m,n,z in block)
                for ph in psi:
                    val = [ch[b % q]*ph[b % k] for b in bs]
                    if all(abs(ch[i % q]*ph[i % k]-1) < 1e-8
                           for i in range(Q) if gcd(i,Q) == 1):
                        exceptional += 1
                    B = sum(z*coeff[b] for z,b in zip(val,bs))
                    abel = sum(sum(val[:j+1])*(coeff[b]-coeff[bs[j+1]])
                               for j,b in enumerate(bs[:-1])) + sum(val)*coeff[bs[-1]]
                    assert abs(abel-B) < 1e-8
                    right += abs(mn*B)**2
            right *= Q*k/(len(chi)*len(psi))
            assert exceptional <= len(psi) and abs(left-right) < 1e-8*(1+left)
    print("PASS nonunit strata, character exceptions, Parseval and partial summation")


def gauss():
    expected = {199: (0.405044,6.066812,4.366709,3.063048,1.652123),
                509: (1.667541,9.154566,6.024582,2.651589,1.786564),
                1019: (0.359812,13.117254,9.027921,3.043432,1.785461)}
    for p in expected:
        assert prime(p)
        h = p-1
        g = next(a for a in range(2,p) if all(pow(a,h//d,p) != 1 for d in facts(h)))
        xs = [pow(g,j,p) for j in range(h)]
        assert len(set(xs)) == h
        lifts = [x if x%2 else x+p for x in xs]
        assert all(gcd(t,2*p) == 1 for t in lifts)
        samples = {
            "P": [int(prime(t)) for t in lifts],
            "del": [int(prime(t) and (t<p or not prime(2*p-t))) for t in lifts],
            "w-": [1-liou(t)*liou(2*p-t) for t in lifts],
            "lambda": [liou(t) for t in lifts],
        }
        u, v = roots(h), roots(p)
        G = [sum(u[i*j%h]*v[x] for j,x in enumerate(xs))/sqrt(p) for i in range(h)]
        assert abs(G[0] + 1/sqrt(p)) < 1e-9
        for i in range(1,h):
            assert abs(G[i]*G[-i]-(-1)**i) < 1e-9
        second = sum(z*z for z in G[1:])/(h-1)
        kl = sum(v[(x+pow(x,-1,p))%p] for x in xs)
        assert abs(second-(h*kl-1)/(p*(h-1))) < 1e-9 and abs(kl) <= 2*sqrt(p)
        print(f"Gauss {p} sqrt(p)*abs(M2)={sqrt(p)*abs(second):.6f}")
        kurt = []
        for label,f in samples.items():
            ft = [sum(w*u[-i*j%h] for j,w in enumerate(f)) for i in range(h)]
            for i in range(1,h):
                pair = (G[i]*ft[i])*(G[-i]*ft[-i])
                assert abs(pair-(-1)**i*abs(ft[i])**2) < 1e-7*(1+abs(ft[i])**2)
            if label == "w-":
                assert max(map(abs,ft[1::2])) < 1e-8
            amps = [abs(sum(w*v[x*k%p] for x,w in zip(xs,f)))**2 for k in xs]
            assert abs(sum(amps) - (p*sum(w*w for w in f)-sum(f)**2)) < 1e-6
            kurt.append(h*sum(t*t for t in amps)/sum(amps)**2)
            # Independent integer verification by additive convolution energy.
            conv = [0]*p
            support = [(x,w) for x,w in zip(xs,f) if w]
            for x,w in support:
                for y,z in support:
                    conv[(x+y) % p] += w*z
            energy = p*sum(w*w for w in conv)-sum(f)**4
            assert abs(sum(t*t for t in amps)-energy) < 1e-8*energy
        row = (sqrt(p)*abs(second), *kurt)
        assert all(abs(x-y) < 5e-7 for x,y in zip(row,expected[p],strict=True))
        assert abs(kurt[0]-kurt[2]) > 1e-5
        print("kurt_add P/del/w-/lambda", *(f"{a:.6f}" for a in kurt))
    print("PASS Gauss phase cancellation, second moment and additive fourth moments")


def hecke_box(N, lo, hi):
    """Positive g=((m,-s),(r,n)) of determinant N; no weights or gcd filter."""
    rows = [[] for _ in range(N)]
    for m in range(lo, hi + 1):
        for n in range(lo, min(hi, (N - 1) // m) + 1):
            rows[m * n].append((m, n))
    return [(m, n, r, s) for x in range(1, N)
            for m, n in rows[x] for r, s in rows[N - x]]


def hecke_orbits(N, points):
    """Row HNF ((d,c),(0,N/d)) identifies left SL2 orbits."""
    reps = {}
    for g in points:
        m, n, r, s = g
        d = gcd(m, r)
        u = pow(m // d, -1, r // d)
        v = (d - u * m) // r
        c = (v * n - u * s) % (N // d)
        M, H, R, S = reps.setdefault((d, c), g)
        # g adj(rep)/N is integral and unimodular.
        a, b, e, f = m * H + s * R, m * S - s * M, r * H - n * R, r * S + n * M
        assert all(t % N == 0 for t in (a, b, e, f)) and a * f - b * e == N*N
    return len(reps)


def hecke_stats(N, points, liouville, digits=(-1, 0, 1)):
    """Cross term R*L only. Keep the multiplicity of i,j and include loops."""
    assert N % 3 and {a % 3 for a in digits} == {0, 1, 2}
    right = {}
    for h in points:
        m, n, r, s = h
        for j in digits:
            right[m, 3*n - j*r, r, 3*s + j*m] = h  # h B_j
        right[3*m, n, 3*r, s] = h
    assert len(right) == 4 * len(points)
    same = plus = minus = units = 0
    for m, n, r, s in points:
        x = m * n
        for i in (*digits, None):
            key = (m, 3*n, 3*r, s) if i is None else (3*m + i*r, n, r, 3*s - i*n)
            if key not in right:
                continue
            M, H, R, S = right[key]
            y = M * H
            sign = liouville[x] * liouville[r*s] * liouville[y] * liouville[R*S]
            if N % 2 == 0 and gcd(x*y, N) == 1 and digits == (-1, 0, 1):
                assert x == y
                units += 1
            if x == y:
                assert sign == 1
                same += 1
            elif sign == 1:
                plus += 1
            else:
                assert sign == -1
                minus += 1
    return same, plus, minus, units


def check_hecke():
    data = {
        1000: ((290, 274, 3, 6, 8), (17840, 2106, 13203, 10794, 10088)),
        1001: ((112, 100, 2, 4, 4), (8416, 1158, 5931, 4626, 4924)),
        2038: ((300, 284, 2, 8, 8), (22588, 2704, 15114, 11476, 12168)),
    }
    for N, expected in data.items():
        # c_V(x)=log(C[x]) with V=N^(1/5). Keep prime powers exact.
        lam, mu, C = ([1]*(N + 1) for _ in range(3))
        for p in range(2, N + 1):
            if any(p % d == 0 for d in range(2, isqrt(p)+1)):
                continue
            q = p
            while q <= N:
                for x in range(q, N + 1, q):
                    lam[x] *= -1
                    mu[x] *= -1 if q == p else 0
                    if q**5 > N:
                        C[x] *= p
                q *= p
        boxes = ((isqrt(N - 1)//2 + 1, isqrt(4*N)),
                 (next(d for d in range(1, N) if d**5 > N),
                  next(d for d in range(1, N) if d**5 >= N**4) - 1))
        for box, (lo, hi) in enumerate(boxes):
            points = hecke_box(N, lo, hi)
            orbits = hecke_orbits(N, points)
            t, p, m, units = hecke_stats(N, points, lam)
            assert (len(points), orbits, t, p, m) == expected[box]
            if not box:
                assert hecke_stats(N, points, lam, (0, 1, 2))[:3] == (0, 0, 0)
            elif N % 2 == 0:
                assert units == (144 if N == 1000 else 2048)
            print(f'Hecke {N} [{lo},{hi}]: points/orbits={len(points)}/{orbits}, '
                  f'kept={t+p+m}/{4*len(points)}, same/+/-={t}/{p}/{m}, even-units={units}')
        for m, n, r, s in points:
            if m % 3:
                a = (s * pow(m, -1, 3) + 1) % 3 - 1
                S, rem = divmod(s - a*m, 3)
                assert not rem and m*(n+a*r) + 3*r*S == N
                assert mu[3*r] == (-mu[r] if r % 3 else 0)
        if N in (1000, 1001):
            # At a=1 the transformed last coordinate kills c_V.
            g = (14, 28, 19, 32) if N == 1000 else (5, 30, 37, 23)
            m, n, r, s = g
            assert g in points and s * pow(m, -1, 3) % 3 == 1
            assert (m, n+r, 3*r, (s-m)//3) in points
            assert mu[m]*mu[r] == -mu[m]*mu[3*r] != 0
            assert C[n] > 1 and C[s] > 1 and C[(s-m)//3] == 1
        if N == 1000:
            assert (5, 5, 15, 65) in points and (5, 20, 45, 20) in points
            assert mu[5]*mu[15] and mu[45] == 0
    print('PASS SL2 orbits, centered and shifted Hecke representatives, Phi_3.')



if __name__ == "__main__":
    start = perf_counter()
    try:
        if not __debug__:
            raise RuntimeError("assertions disabled")
        marks_and_vaughan()
        major()
        check_graph()
        check_hecke()
        gauss()
    except Exception:
        print("FAIL IP-51")
        raise
    print(f"PASS IP-51 in {perf_counter()-start:.3f}s")
