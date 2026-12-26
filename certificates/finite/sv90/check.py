"""Finite certificates for SV-90, G1/G2 and B1/B4/B7/B8.

All comparisons use integers and rational bounds. The examples do not
certify the moment hypotheses for all sufficiently large even targets.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import gcd, isqrt
from pathlib import Path
import runpy


SCALE = 10**14
LIMIT = 246868


def budgets():
    """The finite inequalities used by SV90.Sieve, rounded outwards."""
    sieve, volume, high, loss = map(Q, ("4.15403", "3.29517", ".69315", ".00001"))
    d4, d2, dm, dh = map(Q, ("1.260613", "1.260635", "1.11804", "1.78886"))
    assert Q("2.498") * Q("1.010960") < d4**4
    assert Q("1.5892") < d2**2
    assert Q("1.25") < dm**2 and Q("3.20") < dh**2 and dm < dh
    costs = d4*volume, d2*volume, dm*volume + (dh-dm)*high
    net = tuple(sieve - x - loss for x in costs)
    assert net == tuple(map(Q, (".000085860790", ".000013367050", ".004909250200")))
    assert all(a > Q(b) for a, b in zip(net, (".00008", ".00001", ".0049")))
    pool = ((volume-high)*Q("1.25") + high*Q("3.2")) / volume
    assert pool == Q(121569, 73226) > Q("1.5892")
    print("Finite net bounds (fourth, direct, split)", *net)
    print("Linear pooling at rational caps", pool)


def matrix_checks():
    """Signed rectangular matrices with both repeated and distinct indices."""
    stats = []
    for r, c in [(1, 1), (1, 2), (2, 2), (2, 3), (3, 2)]:
        for flat in product((-1, 0, 1), repeat=r*c):
            rows = [flat[i*c:(i+1)*c] for i in range(r)]
            q = sum(sum(u*v for u, v in zip(x, y))**2 for x in rows for y in rows)
            value, area = sum(flat), r*c
            energy = Q(sum(sum(x)**2 for x in rows), c)
            assert value**4 <= area**2 * q
            assert value**2 <= area * energy
            stats.append((area, abs(value), Q(q, area), energy))
    assert len(stats) == 1551
    for family in (stats, stats[1::2], stats[5::17], stats[::89], []):
        area, total, fourth, second = (sum(x[j] for x in family) for j in range(4))
        assert total**4 <= area**3 * fourth
        assert total**2 <= area * second
    print("Signed matrices", len(stats), "mixed-area families", 5)


def sieve(limit):
    least = list(range(limit+1))
    largest = [0]*(limit+1)
    base = [0]*(limit+1)
    primes = []
    for p in range(2, limit+1):
        if least[p] != p:
            continue
        primes.append(p)
        for n in range(p, limit+1, p):
            if least[n] == n:
                least[n] = p
            largest[n] = p
        n = p
        while n <= limit:
            base[n] = p
            n *= p
    return least, largest, base, primes


def first_allowed(n):
    k = 2
    while k**153 < n**20:
        k += 1
    assert (k-1)**153 < n**20 <= k**153
    return k


def support_checks(least, largest, base, primes):
    """Check every eligible cell, prime power, cycle and projection for each sample."""
    samples = [*range(4, 501), 1000, 1508, 2310, 17590, 30030]
    prime_set = set(primes)
    ncells = nhigh = nvertices = nlong = 0
    for n in samples:
        z = first_allowed(n)
        rough = {b for b in range(2, n) if least[b] >= z}
        prime_complements = rough & prime_set
        cells = [(p, m) for p in range(z, isqrt(n-1)+1) if p in prime_set
                 for m in range(2, (n-1)//p+1) if least[m] >= p]
        assert Counter(p*m for p, m in cells) == Counter(rough-prime_complements)
        assert all(p == least[p*m] and m == p*m//least[p*m] for p, m in cells)
        high = [(p, m) for p, m in cells if p**3 >= n]
        assert all(m in prime_set and p <= m and p*p < n for p, m in high)
        ncells += len(cells)
        nhigh += len(high)
        genuine = {q for q in prime_complements if n-q in prime_set}

        # Coefficients in formal log-prime coordinates, with no real rounding.
        def mass(values):
            return Counter(base[n-b] for b in values if base[n-b])

        good = [p*m for p, m in cells if gcd(n-p*m, 30) == 1]
        bad = [p*m for p, m in cells if gcd(n-p*m, 30) != 1]
        assert mass(rough) == mass(genuine) + mass(prime_complements-genuine) + mass(good) + mass(bad)
        assert all(p in (2, 3, 5) and p**j < n for p, j in mass(bad).items())
        vertices = {p for p in range(isqrt(n)+1, n) if p in prime_set and 2*n % p}
        nvertices += len(vertices)
        edges = {p: largest[n-p] for p in vertices if largest[n-p] in vertices}
        assert all(p != q for p, q in edges.items())
        two = {(p, q) for p, q in edges.items() if edges.get(q) == p}
        assert two == {(p, n-p) for p in vertices if n-p in vertices}
        assert len(two) == 2*sum(2*q > n for q in edges.values())
        if n == 1000:
            assert sum(2*q > n for q in edges.values()) == 24
            assert sum(2*p > n for p in edges) == 44
        cycles, seen = [], set()
        for start in sorted(vertices):
            if start in seen:
                continue
            t, trail, idx = start, [], {}
            while t not in seen and t in edges and t not in idx:
                idx[t] = len(trail)
                trail.append(t)
                t = edges[t]
            if t in idx:
                cycles.append(set(trail[idx[t]:]))
            seen.update(trail)
        assert sum(map(len, cycles)) == len(set().union(*cycles))
        assert sum(len(c) == 2 for c in cycles) * 2 == len(two)
        if n == 17590:
            assert {149, 163, 157} in cycles
        long = [c for c in cycles if len(c) >= 3]
        nlong += len(long)
        if n % 2 == 0:
            assert all(3*max(c) < n for c in long)
            assert sum(map(len, long)) <= sum(3*p < n for p in vertices)
    assert (len(samples), ncells, nhigh, nvertices, nlong) == (502, 58501, 8902, 28634, 29)
    print("Targets, LPF cells, high cells, vertices, long cycles", len(samples), ncells, nhigh, nvertices, nlong)
    print("N=1000 projections right=24 left=44. N=17590 cycle 149,163,157.")


@cache
def atanh_bounds(num, den):
    """Bounds for SCALE * 2*atanh(num/den), using floors and a geometric tail."""
    assert 0 <= 3*num <= den and den > 0
    if not num:
        return 0, 0
    terms = 16
    # 2*SCALE*(1/3)^(2t+1) / ((2t+1)*(1-1/9)) < 1.
    assert 18*SCALE < 8*(2*terms+1)*3**(2*terms+1)
    lo = sum(2*SCALE*num**j//(j*den**j) for j in range(1, 2*terms, 2))
    return lo, lo + terms + 1


@cache
def log_interval(p):
    assert p >= 2
    k = p.bit_length()-1
    lo2, hi2 = atanh_bounds(1, 3)
    lo, hi = atanh_bounds(p-2**k, p+2**k)
    return k*lo2+lo, k*hi2+hi


def delay_values(sign):
    """Enclose A(t)=t F_sign(t) with a posteriori polynomial residuals.

    Write t=(n+x)/20, 0<=x<=1. In integer units P approximates A on
    each cell. The differential equation is (n-20+x)A'_n=sign*A_{n-20}.
    We bound the exact residual on [0,1] by its coefficient l1 norm.
    """
    scale, degree = 10**64, 34
    polynomials = {n: [scale*sign]+[0]*degree for n in range(20, 40)}
    errors = defaultdict(int)
    bounds = {}
    for n in range(40, 250):
        back = n-20
        prev = polynomials[back]
        poly = [sum(polynomials[n-1])]
        for i in range(degree):
            poly.append((sign*prev[i]-i*poly[i])//(back*(i+1)))
        derivative = [(i+1)*poly[i+1] for i in range(degree)]+[0]
        residual = sum(abs(back*derivative[i]+(derivative[i-1] if i else 0)-sign*prev[i])
                       for i in range(degree+1))
        errors[n] = errors[n-1]+(errors[back]+residual+back-1)//back
        polynomials[n] = poly
        if n+1 in (60, 133, 153, 250):
            val, err = Q(sum(poly), scale), Q(errors[n], scale)
            assert err < Q(1, 10**32)
            bounds[n+1] = val-err, val+err
    return bounds


def analytic_constants():
    """Constant certificates only. No distribution estimates are proved here."""
    plus, minus = delay_values(1), delay_values(-1)
    w0, w1 = (x*Q(2, 25) for x in plus[250])
    s0, s1 = (x*Q(2, 25) for x in minus[250])
    assert Q("0.56145948356688") < w0 <= w1 < Q("0.56145948356689")
    assert Q("-7.87812e-15") < s0 <= s1 < Q("-7.87811e-15")
    assert Q("1.96882e-28") < (s1/w1)**2 <= (s0/w0)**2 < Q("1.96883e-28")
    h0, h1 = (x-1 for x in plus[60])  # B(3)-1 = log(2)
    a, b = atanh_bounds(33, 193)  # log(113/80)
    l0, l1 = 4*(h0+Q(a, SCALE)), 4*(h1+Q(b, SCALE))
    d0, d1 = (x-1 for x in plus[153])
    assert Q("4.15403345") < l0 < l1 < Q("4.15403347")
    assert Q("3.29516504") < d0 < d1 < Q("3.29516506")
    assert Q("0.21035") < h0/d1 < h1/d0 < Q("0.21036")
    assert Q("2.5256389") < (l0/d1)**4 < (l1/d0)**4 < Q("2.5256391")
    u = Q(153, 20)
    b0, b1 = plus[133]
    assert 4*d0/(u-2)-l1*b1/(u-1) > Q("0.00053")
    assert 4*d1/(u-2)-l0*b0/(u-1) < Q("0.00055")
    # Verify the three strict margins by integer powers, avoiding rounded roots.
    c0, c1 = Q("1.24488903811"), Q("1.24488903812")
    assert l0 > c1 > c0 > h1 > 0 and d0 > h1
    assert (l0-c0)**2 > (d1-h0)**2 * Q("1.25")
    assert (l1-c1)**2 < (d0-h1)**2 * Q("1.25")
    assert (l0-Q("0.00010727"))**4 > d1**4 * Q("2.498") * Q("1.010960")
    assert (l0-Q("0.00003385"))**2 > d1**2 * Q("1.5892")
    assert (c0-Q("0.00494966"))**2 > h1**2 * Q("3.20")
    assert Q("1.25")+Q("1.95")*h0/d1 > Q("1.66") > (l1/d0)**2
    print("Signed and unsigned delay constants at 12.5, volume at 7.65 and three strict margins verified")


def weight(a, base):
    return log_interval(base[a]) if base[a] else (0, 0)


def sums(weights):
    return tuple(Q(sum(w[i] for w in weights), SCALE) for i in (0, 1))


def enumerate_cells(n, least, base):
    """Separate prime-complement higher powers (loss) from all composite cells."""
    sieve_weights, genuine, extra, cells = [], [], [], {}
    z = first_allowed(n)
    for b in range(2, n):
        p = least[b]
        if p < z:
            continue
        w = weight(n-b, base)
        sieve_weights.append(w)
        if b == p:
            if n-b >= 2 and least[n-b] == n-b:
                genuine.append(w)
            else:
                extra.append(w)
        else:
            m = b//p
            assert 1 < m and p <= least[m] and p*m < n and (p, m) not in cells
            cells[p, m] = w
    sieve_sum, pair, loss = map(sums, (sieve_weights, genuine, extra))
    comp = sums(cells.values())
    assert all(sieve_sum[i] == pair[i] + loss[i] + comp[i] for i in (0, 1))
    return sieve_sum, pair, loss, cells


def partition(n, cells):
    rows, omitted = defaultdict(list), []
    for (p, m), w in cells.items():
        if gcd(n-p*m, 30) == 1:
            rows[p].append(w)
        else:
            omitted.append(w)
    return rows, sums(omitted)


def band(rows, keys, mu):
    assert 0 < mu[0] <= mu[1]
    t = sum(len(rows[p]) for p in keys)
    if not t:
        return 0, (Q(0), Q(0))
    energy = tuple(sum(sums(rows[p])[i]**2 / len(rows[p]) for p in keys if rows[p])
                   for i in (0, 1))
    for i in (0, 1):
        assert sum(sums(rows[p])[i] for p in keys)**2 <= t*energy[i]
    return t, tuple(energy[i]/(t*mu[1-i]**2) for i in (0, 1))


def bands(n, rows, mu):
    m, km = band(rows, [p for p in rows if p**3 < n], mu)
    h, kh = band(rows, [p for p in rows if p**3 >= n], mu)
    t, k = band(rows, list(rows), mu)
    assert t == m+h
    assert all(t*k[i] == m*km[i]+h*kh[i] for i in (0, 1))
    return m, h, km, kh, k


def micros(interval):
    return interval[0]*10**6//1, -((-interval[1])*10**6//1)


def independent_small_cells(n, least, base):
    """Trial division cross-check, independent of the sieve and its arrays."""
    def trial(x):
        return next((p for p in range(2, isqrt(x)+1) if x % p == 0), x)

    for x in range(2, n):
        p = trial(x)
        assert p == least[x]
        q = x
        while q % p == 0:
            q //= p
        assert base[x] == (p if q == 1 else 0)

    return enumerate_cells(n, least, base)


def finite_parameters(least, base):
    """These finite hypotheses use freely chosen positive H, mu and C."""
    S, G, E, cells = independent_small_cells(8, least, base)
    assert cells == {(2, 2): log_interval(2), (2, 3): log_interval(2)}
    H, mu, C, area = Q(4, 5), 1, 1, 2
    assert S[0] >= Q("4.15403")*H and E[1] <= Q(".00001")*H and mu*area <= Q("3.29517")*H
    upper = sum(Q(w[1], SCALE)**2 for w in cells.values())**2
    fourth = upper/(C*mu**4*area**2)
    assert 0 < fourth < Q("2.498") and G[0] > Q(".00008")*H
    assert fourth < Q(".230836") and micros((fourth, fourth))[1] == 230836
    print("N=8 fourth with H=4/5 mu=C=1, area 2, fourth < 0.230836")
    S, G, E, cells = independent_small_cells(4, least, base)
    H = Q(1, 10)
    assert not cells and E[1] == 0 and S[0] >= Q("4.15403")*H and G[0] > Q(".0049")*H
    assert bands(4, {}, (1, 1)) == (0, 0, (0, 0), (0, 0), (0, 0))
    print("N=4 direct and split with H=1/10 and mu=1, empty rows and bands")
    # An empty admissible row does not erase the mass of its omitted cells.
    _, _, _, cells = independent_small_cells(6, least, base)
    rows, omitted = partition(6, cells)
    assert cells == {(2, 2): log_interval(2)} and not rows and omitted[0] > 0
    assert band({2: []}, [2], (1, 1)) == (0, (0, 0))
    n, H, mu = 4200, 1000, Q(291, 100)
    S, G, E, cells = independent_small_cells(n, least, base)
    rows, omitted = partition(n, cells)
    m, h, km, kh, k = bands(n, rows, (mu, mu))
    assert m == 312 and h == 236 and len(rows) == 15
    assert km[1] <= Q("1.25") and kh[1] <= Q("3.20") and k[0] > Q("1.5892")
    assert k[0] > Q("1.658703")
    assert list(map(micros, (km, kh, k))) == [
        (1242297, 1242298), (2209206, 2209207), (1658703, 1658704)]
    assert S[0] >= Q("4.15403")*H and mu*(m+h) <= Q("3.29517")*H and mu*h <= Q(".69315")*H
    loss = E[0]+omitted[0]
    assert loss > Q(".00001")*H and loss*10**6//1 == 41985935
    print("N=4200 split caps hold, global cap fails, micro intervals", *(micros(x) for x in (km, kh, k)))
    print("N=4200 loss >= 41.985935 > 0.01. The finite implication cannot be applied here.")


def natural_mu(n, least, primes):
    """C2 partial product with directed rounding and an explicit positive tail."""
    scale = 10**24
    lo = hi = scale
    for p in primes:
        if p == 2:
            continue
        d = (p-1)**2
        lo -= (lo+d-1)//d
        hi -= hi//d
    # Omitted prime sum <= sum_{j>=LIMIT} 1/j^2 <= 1/(LIMIT-1).
    lo = Q(lo, scale)*(1-Q(1, LIMIT-1))
    hi = Q(hi, scale)
    assert 0 < lo < hi < 1
    fac = Q(16, 3)
    x = n
    while x > 1:
        p = least[x]
        if p > 5:
            fac *= Q(p-1, p-2)
        while x % p == 0:
            x //= p
    return lo*fac, hi*fac


def natural_examples(least, base, primes):
    # One high-band cell with a genuine even power, above the z>5 boundary.
    n0, p0, m0, q0 = 223856, 73, 79, 467
    assert all(least[j] == j for j in (p0, m0, q0))
    assert 5**153 < n0**20 <= p0**153 and p0 <= m0 and p0**3 >= n0
    assert n0 == p0*m0 + q0**2 and gcd(q0, 30) == 1
    assert weight(n0-p0*m0, base)[0] > 0 and 1-(-1)**(2+2) == 0
    cases = {
        241828: ((12207, 3936), ((1304070, 1304081), (1175616, 1175627),
                                (1272750, 1272761), (1205430, 1205441))),
        246868: ((12465, 4031), ((1321834, 1321846), (1032108, 1032118),
                                (1251036, 1251047), (1230705, 1230715))),
    }
    for n, (sizes, expected) in cases.items():
        assert n % 2 == 0 and 5**153 < n**20 <= 7**153 and n % 7
        mu = natural_mu(n, least, primes)
        S, G, E, cells = enumerate_cells(n, least, base)
        rows, omitted = partition(n, cells)
        all_weight = sums([w for row in rows.values() for w in row])
        assert all(S[i] == G[i] + E[i] + omitted[i] + all_weight[i] for i in (0, 1))
        m, h, km, kh, k = bands(n, rows, mu)
        assert (m, h) == sizes and min(rows) == 7
        assert km[0] > Q("1.25") and kh[1] < Q("3.20") and k[1] < Q("1.5892")
        # An independent reconstruction of J_7 uses (m,30)=1, m>1.
        assert rows[7] == [weight(n-7*j, base) for j in range(2, (n-1)//7+1)
                           if gcd(j, 30) == gcd(n-7*j, 30) == 1]
        tm, without = band(rows, [p for p in rows if p**3 < n and p != 7], mu)
        assert tm == m-len(rows[7]) and tm > 0
        for i in (0, 1):
            assert tm*without[i] == m*km[i] - sums(rows[7])[i]**2/(mu[1-i]**2*len(rows[7]))
        if n == 246868:
            assert Q("1.3218") < km[0] <= km[1] < Q("1.3219")
            assert Q("1.2306") < without[0] <= without[1] < Q("1.2308")
        # A gated prime row doubles on H. With all prime powers retained,
        # even exponents contribute zero after parity reweighting.
        has_even_power = has_proper_power = False
        for p in rows:
            if p**3 < n:
                continue
            multipliers = [j for j in range(p, (n-1)//p+1)
                           if least[j] >= p and gcd(n-p*j, 30) == 1]
            assert all(least[j] == j for j in multipliers)
            assert rows[p] == [weight(n-p*j, base) for j in multipliers]
            for j in multipliers:
                x = n-p*j
                if not base[x]:
                    continue
                count = 0
                q = x
                while q > 1:
                    q //= base[x]
                    count += 1
                multiplier = 1-(-1)**(count+2)
                assert multiplier == 2*(count % 2)
                has_even_power |= count % 2 == 0
                has_proper_power |= count > 1
                if least[x] == x and x**153 >= n**20:
                    assert multiplier**2 == 4
        if n == 241828:
            assert has_proper_power and not has_even_power
        got = tuple(micros(x) for x in (km, kh, k, without))
        assert got == expected
        print("Natural N", n, "T_M T_H", m, h, "micro intervals (M, H, all, M without row 7)", *got)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run the verifier with assertions enabled.")
    budgets()
    matrix_checks()
    analytic_constants()
    data = sieve(LIMIT)
    support_checks(*data)
    least, largest, base, primes = data
    finite_parameters(least, base)
    natural_examples(least, base, primes)
    runpy.run_path(str(Path(__file__).with_name("nonempty_rows.py")), run_name="__main__")
    print("PASS: finite SV-90 certificates. No uniform moment hypothesis was assumed true.")
