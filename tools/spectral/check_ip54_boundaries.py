"""IP-54. Finite regression tests, not asymptotic or PSD certificates."""
from cmath import exp as cexp
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import cos, exp, fsum, gcd, log, pi, sqrt
from statistics import median

# Frozen C3, side="upper": only the inserted integers are needed.
INSERT = {
    128: (65, 77, 119,),
    210: (35, 39, 85, 111, 115, 119, 123, 129, 133, 141, 145, 155, 159, 161,
           177, 183, 185, 201, 209,),
    398: (253, 287, 299, 323, 329, 371, 377,),
    2038: (1037, 1079, 1121, 1139, 1169, 1247, 1271, 1313, 1343, 1349, 1403, 1457, 1541, 1631,
           1643, 1651, 1661, 1673, 1703, 1711, 1739, 1751, 1763, 1817, 1819, 1829, 1837, 1853,
           1883, 1919, 1943, 1957, 1961,),
    2310: (1177, 1189, 1195, 1199, 1211, 1243, 1253, 1255, 1267, 1273, 1285, 1315, 1337, 1349,
           1351, 1355, 1379, 1385, 1387, 1393, 1397, 1405, 1411, 1415, 1417, 1441, 1469, 1477,
           1507, 1517, 1529, 1535, 1555, 1561, 1585, 1589, 1603, 1631, 1639, 1643, 1661, 1673,
           1681, 1685, 1687, 1727, 1735, 1745, 1751, 1757, 1765, 1781, 1793, 1795, 1799, 1803,
           1817, 1829, 1835, 1837, 1841, 1857, 1865, 1883, 1895, 1897, 1903, 1915, 1919, 1923,
           1929, 1939, 1941, 1945, 1959, 1967, 1969, 1977, 1981, 1983, 1985, 1991, 2005, 2019,
           2021, 2031, 2045, 2049, 2051, 2073, 2095, 2101, 2103, 2105, 2123, 2127, 2149, 2155,
           2165, 2167, 2177, 2181, 2189, 2191, 2195, 2199, 2215, 2217, 2219, 2229, 2245, 2253,
           2283, 2285,),
    4096: (2159, 2177, 2201, 2279, 2327, 2369, 2453, 2507, 2519, 2567, 2627, 2747, 2759, 2921,
           3017, 3029, 3053, 3071, 3107, 3131, 3173, 3197, 3227, 3263, 3281, 3293, 3317, 3383,
           3401, 3473, 3521, 3551, 3563, 3569, 3599, 3611, 3649, 3679, 3683, 3763, 3791, 3799,
           3809, 3859, 3893, 3941, 3953, 3973, 3977, 4009, 4031, 4061, 4069,),
}


def tables(limit):
    div = [[] for _ in range(limit + 1)]
    mu, liou, phi = [0], [0, 1], [0]
    for d in range(1, limit + 1):
        for n in range(d, limit + 1, d):
            div[n].append(d)
        mu.append(int(d == 1) - sum(mu[t] for t in div[d][:-1]))
        phi.append(d - sum(phi[t] for t in div[d][:-1]))
        if d > 1:
            liou.append(-liou[d // div[d][1]])
    return div, mu, liou, phi


D, MU, LAM, PHI = tables(30000)
PRIMES = {m for m, ds in enumerate(D) if len(ds) == 2}


def ratio(n, points):
    result = []
    for t in range(1, 6):
        s = .5 + 1 / log(n) + 1j * t
        b = {x: log(x) * cexp(-s * log(x)) for x in points if gcd(x, n) == 1}
        principal = abs(sum(b.values())) ** 2 / PHI[n]
        signed = sum(v * b.get(n-x, 0).conjugate() for x, v in b.items())
        result.append(abs(signed - principal) / (sum(abs(v)**2 for v in b.values()) - principal))
    return median(result)


def check_strata(values):
    """Average additive characters over units, retaining all gcd strata."""
    n, Q = 2310, 68

    def bump(t):
        return 16 * (t - .5) * (1 - t) if .5 < t < 1 else 0.

    norm = sum(bump(i / Q) for i in range(Q))
    main = total = diagonal = full_main = full_diag = full_total = 0.
    for q in range(1, Q + 1):
        # c_q(x) = sum_{d|(q,x)} d mu(q/d). Diagonal includes the principal block.
        c = [sum(d * MU[q // d] for d in D[q] if x % d == 0) for x in range(q)]
        h = [0.] * (n + 1)
        for a in range(q, Q + 1, q):
            for r in range(n + 1):
                h[r] += (bump(a / Q) - bump(r / (Q * a))) / (a * norm)
        diag = [c[n % q] * v / PHI[q] for v in c]
        pts = [(x, log(x), c[x % q] / PHI[q], gcd(x, q) == 1) for x in sorted(values)]
        for i, (x, lx, px, ux) in enumerate(pts):
            for y, ly, py, uy in pts[:i+1]:
                s = x + y
                w = (1 if x == y else 2) * lx * ly * h[abs(s - n)]
                mt, dt, tt = w * c[n % q] * px * py, w * diag[s % q], w * c[(s-n) % q]
                full_main += mt
                full_diag += dt
                full_total += tt
                if ux and uy:
                    main += mt
                    diagonal += dt
                    total += tt
    assert abs(full_total) < 1e-7
    assert abs((diagonal - total) / main - .520357695) < 1e-8
    assert abs((full_diag - full_total) / full_main - .898008475) < 1e-8


def check_frozen():
    for n, expected in zip(INSERT, (4.44513, 1.71458, 2.08940, 3.45487, 4.25309, 4.41407), strict=True):
        p = {x for x in PRIMES if x < n}
        model = {x for x in p if 2*x < n or n-x not in p} | set(INSERT[n])
        assert len(model) == len(p) and not any(n-x in model for x in model)
        assert abs(ratio(n, p) / ratio(n, model) - expected) < 1e-5
        if n == 2310:
            check_strata(model)


def check_vaughan():
    # Dirichlet identity, followed by a signed partial sum, not absolute mass.
    assert all(sum(MU[d]**2 * LAM[x//d] for d in D[x]) == (x == 1) for x in range(1, 30001))
    a = [sum(MU[d] for d in ds if d <= 30) for ds in D]
    assert abs(-fsum(a[x] * LAM[x] / x for x in range(31, 30001)) - .97413430097) < 1e-10
    assert F(39, 40) + F(33, 2000) < F(992, 1000) < 1 - F(1, 400)

    n, u, y = 4096, 7, 70

    def local(r):
        return sum(F(MU[d] * PHI[r], PHI[d*r]) for d in range(1, u+1) if gcd(n, r*d) == 1)

    assert [local(r) for r in (73, 81, 72)] == [F(1, 12), F(1, 4), 0]
    a = [sum(MU[d] for d in ds if d <= u) for ds in D[:n]]
    von = [0.] * n
    for p in PRIMES:
        k = p
        while k < n:
            von[k] = log(p)
            k *= p
    tail = [0.] * n
    band = range(y+1, (n-1)//(u+1)+1)
    for r in band:
        for m in range(u+1, (n-1)//r+1):
            tail[m*r] -= a[m] * von[r]
    ctrl = [b-t for b, t in zip(von, tail)]
    g = [b+c for b, c in zip(von, ctrl)]
    deleted = [0 if x in PRIMES and n-x in PRIMES else v for x, v in enumerate(g)]

    def inner(r, f):
        return fsum(a[m]*f[n-m*r] for m in range(u+1, (n-1)//r+1))

    # W=1. Evaluate the two terms after centering, including the exact CS cost.
    bias = residual = variance = cost = 0.
    for r in band:
        v = inner(r, g)
        assert v == inner(r, deleted)
        center = 2*n*float(local(r))/PHI[r]
        bias -= von[r]*center
        residual -= von[r]*(v-center)
        variance += r*(v-center)**2
        cost += von[r]**2/r
    diff = fsum(von[x]*von[n-x] - ctrl[x]*ctrl[n-x] for x in range(1, n))
    assert abs(bias + residual - diff) < 1e-8 and residual**2 <= variance*cost


def check_weil():
    # Five-dimensional zeta block, first 20 ordinates only. Decimal Gram matrix
    # and shifted LDL pivots avoid subtracting eigenvalues in binary64.
    zeros = (14.134725141735, 21.022039638772, 25.010857580146, 30.424876125860,
             32.935061587739, 37.586178158826, 40.918719012147, 43.327073280915,
             48.005150881167, 49.773832477672, 52.970321477714, 56.446247697063,
             59.347044002602, 60.831778524610, 65.112544048082, 67.079810529494,
             69.546401711174, 72.067157674482, 75.704690699084, 77.144840068875)
    with localcontext() as ctx:
        ctx.prec = 50
        k = range(5)
        w = [Decimal((2*i+1)*pi/log(2038)) for i in k]
        gram = [[Decimal(0) for _ in k] for _ in k]
        for g in zeros:
            c = Decimal(sqrt(8/log(2038))*cos(g*log(2038)/2))
            v = [(-1)**i*c*w[i]/(w[i]**2-Decimal(g)**2) for i in k]
            for i in k:
                for j in k:
                    gram[i][j] += 2*v[i]*v[j]

        def positive(shift):
            a = [row[:] for row in gram]
            for i in k:
                a[i][i] -= Decimal(shift)
                if a[i][i] <= 0:
                    return False
                for j in range(i+1, 5):
                    for h in range(i+1, 5):
                        a[j][h] -= a[j][i]*a[i][h]/a[i][i]
            return True

        assert positive('1.328e-26') and not positive('1.330e-26')
        # tr(G^2)/tr(G) <= largest eigenvalue <= tr(G).
        tr = sum(gram[i][i] for i in k)
        lower = sum(v*v for row in gram for v in row)/tr
        assert 1.14e23 < float(lower)/1.330e-26 <= float(tr)/1.328e-26 < 1.15e23


def check_divisor_rows():
    # B4. Exact binary witness, checked against true complement rows.
    source = {2038-p for p in PRIMES if 12 < p < 1019}
    drop = {1127, 1131, 1209, 1311, 1377, 1419, 1421, 1425, 1445, 1539, 1547, 1581,
            1595, 1665, 1767, 1845, 1859, 1881, 1887, 1955, 1995, 2001, 2015}
    add = {1053, 1089, 1125, 1349, 1363, 1387, 1457, 1485, 1501, 1513, 1521, 1537,
           1541, 1633, 1643, 1681, 1695, 1703, 1711, 1717, 1739, 1751, 1779, 1803,
           1807, 1817, 1819, 1821, 1829, 1843, 1849, 1851, 1853, 1855, 1869, 1891,
           1893, 1903, 1905, 1909, 1915, 1919, 1921, 1923, 1939, 1943, 1945, 1957,
           1961, 1963, 1969, 1981, 1983, 2005}
    zero = (source - PRIMES - drop) | add
    assert len(source & PRIMES) == 31 and zero.isdisjoint(PRIMES)
    assert all(1019 < m < 2038-12 and m % 2 for m in zero)

    def rows(points):
        counts = [sum(m % d == 0 for m in points) for d in range(1, 46)]
        return counts, sum(len(D[m]) for m in points), sum(D[m][1] > 12 for m in points)

    assert rows(source) == rows(zero)

    # UFD test: replace the middle primes by even numbers above sqrt(N)/2.
    n = 16384
    mid = {p for p in PRIMES if 25 < p <= 128}
    high = {p for p in PRIMES if n//2 <= p < n and n-p in PRIMES}
    pool = {p for p in PRIMES if p < n} - {2, 3, 5} - mid - high
    pool.update(range(66, 66 + 2*len(mid), 2))
    spare = [m for m in range(n//2+1, n) if D[m][1] > 25
             and m//D[m][1] in PRIMES and n-m not in pool]
    assert len(spare) >= len(high) == 151 and 64+2*len(mid) <= 128
    pool.update(spare[:len(high)])
    assert len(pool) == sum(p < n for p in PRIMES) - 3
    generated = set()
    for x in range(2, n+1):
        if any(d in pool and x//d in generated for d in D[x][1:-1]):
            assert x not in pool
            generated.add(x)
        if x in pool:
            assert n-x not in pool
            generated.add(x)


def check_rough():
    # On [3,4], integrate the delay equation by composite midpoint quadrature.
    def buchstab(u):
        h = (u-3) / 4096
        return 1 + log(u-1) + h * fsum(log(1+(i+.5)*h)/(2+(i+.5)*h) for i in range(4096))

    assert buchstab(1/.28043832) < 2 < buchstab(1/.28043830)
    n = 16384
    for z, x12, x13, x22 in [(25, 536, 0, 52), (11, F(2152, 3), F(134, 3), 196)]:
        # Ordered products of 1, 2, 3 non-unit rough factors (repetitions allowed).
        a = [int(x > 1 and ds[1] > z) for x, ds in enumerate(D[:n])]
        b = [sum(a[d] * a[x//d] for d in ds) for x, ds in enumerate(D[:n])]
        c = [sum(a[d] * b[x//d] for d in ds) for x, ds in enumerate(D[:n])]
        moments = [sum(s[m]*t[n-m] for m in range(1, n)) for s, t in ((a, a), (b, b), (a, c), (c, c))]
        assert moments == [x12+x13+x22, 4*x22, 3*x13, 0]  # x11=x23=x33=0
    pairs = [(p, n-p) for p in PRIMES if n-p in PRIMES]
    assert pairs and all(1-MU[p]*MU[q] == 0 for p, q in pairs)
    assert all(MU[x] == 0 for k in range(2, 129) for x in range(k*k, n+1, k*k))
    for k in range(1, 8):
        hits = [m for m in range(1, 2**k) if 4**k - m*m in PRIMES]
        assert hits == ([2**k-1] if 2**(k+1)-1 in PRIMES else [])


def check_bridges():
    # M1: twisting either pair of m-weights at N=2p preserves the singular values.
    p = 101

    def chi(x):
        return -1 if pow(x, (p-1)//2, p) == p-1 else 1

    for x in range(1, 2*p):
        if x == p:
            continue
        for m in D[x]:
            for k in D[2*p-x]:
                assert chi(m)*chi(k) == chi(-1)*chi(x//m)*chi((2*p-x)//k)

    # M2: tail smoothing keeps the K=2 identity exact (test the convolution remainder).
    z = 12

    def coeff(d):
        t = F(max(0, min(z, 2*z-d)), z)
        return MU[d] * (10*t**3 - 15*t**4 + 6*t**5)

    b = [coeff(d) for d in range(z*z+1)]
    err = [int(m == 1) - sum(b[d] for d in ds) for m, ds in enumerate(D[:z*z+1])]
    assert all(sum(err[d]*err[m//d] for d in D[m]) == 0 for m in range(1, z*z+1))

    # M3: prime-power factors in the conductor sum, with t=p^(-w).
    for p, t in [(2, F(3, 5)), (3, F(1, 4)), (5, F(2, 3))]:
        den = 1 + (t-2)/p
        lhs = den
        for j in range(1, 6):
            lhs += (PHI[p**j]-PHI[p**(j-1)])*t**j*(1-1/(p*t))
            assert lhs == (p*t)**j*(1-F(1, p))**2

    # M4: use log m, not log N. Restrict Cauchy-Schwarz to true prime complements.
    def collar(t):
        u = 2 - abs(t-.5)/.08
        if u <= 0:
            return 0.
        if u >= 1:
            return .5-t
        return (.5-t) * exp(-1/u) / (exp(-1/u) + exp(-1/(1-u)))

    n = 16384
    hs = [fsum(MU[d]*collar(log(d)/log(m)) for d in D[m])
          for m in range(2, n-1) if n-m in PRIMES]
    scale = 2 * .66016181584687 * n / log(n)**2
    assert abs(2*sqrt(len(hs)*fsum(h*h for h in hs))/scale - 1.27393159) < 1e-7
    assert 32.49 < 1/log(1+1/32) < 32.5  # M6, sieve constant 8


if __name__ == "__main__":
    check_frozen()
    check_vaughan()
    check_weil()
    check_divisor_rows()
    check_rough()
    check_bridges()
    print("IP-54 OK: C3 x6, 2310 strata, Vaughan, Weil zeta block, B4/B5 witnesses, B6, M1-M6")
