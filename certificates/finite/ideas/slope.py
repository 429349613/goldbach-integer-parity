"""Exact finite review of g-rough-fifth-central-slope (stdlib only).

Run with py -3.14 -I -B slope.py. All comparisons that affect the
certificate are integer or Fraction comparisons. No use of a log oracle.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import comb, gcd, isqrt, lcm, prod


if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


# x, y factors, then F (five), L/M/U (three), E (four), S (two).
# U denotes the high triple T_h here only. Indices '-' and '+' bracket
# log x on the odd part and log y on the even part.
DATA = {
 (2000000014, 1, 6): (
    1099999907, (4099, 268493),
    ((37, 53, 67, 73, 103), (37, 43, 83, 97, 103)),
    ((853, 857, 1471), (853, 857, 1663)),
    ((419, 421, 6229), (419, 421, 6247)),
    ((73, 79, 190709), (73, 79, 190763)),
    ((73, 79, 83, 2251), (73, 79, 83, 2341)),
    ((73, 15075791), (73, 15076067))),
 (10000000000, 18, 100): (
    5500000109, (7793, 705787),
    ((67, 71, 73, 79, 151), (67, 71, 73, 79, 211)),
    ((1427, 1429, 2689), (1427, 1429, 2707)),
    ((673, 677, 11923), (673, 677, 12163)),
    ((101, 103, 528487), (101, 103, 529051)),
    ((101, 103, 107, 4583), (101, 103, 107, 5009)),
    ((101, 54457147), (101, 54457789))),
 (100000000000, 19, 100): (
    55000000799, (19609, 2804939),
    ((127, 131, 137, 139, 149), (127, 131, 137, 149, 163)),
    ((3037, 3041, 5857), (3037, 3041, 6007)),
    ((1307, 1319, 31727), (1307, 1319, 31907)),
    ((163, 167, 2020321), (163, 167, 2020561)),
    ((163, 167, 173, 11597), (163, 167, 173, 11789)),
    ((163, 337435871), (163, 337436123))),
 (1000000000006, 19, 100): (
    550000000019, (49307, 11155051),
    ((191, 193, 197, 199, 263), (191, 193, 197, 223, 401)),
    ((6421, 6427, 13151), (6421, 6427, 13421)),
    ((2579, 2591, 82067), (2579, 2591, 82463)),
    ((257, 263, 8136857), (257, 263, 8137247)),
    ((257, 263, 269, 29803), (257, 263, 269, 30427)),
    ((257, 2140163197), (257, 2140164547))),
}


@cache
def prime(n):
    if n <= 2:
        return n == 2
    return n % 2 and all(n % j for j in range(3, isqrt(n)+1, 2))


def divs(qs):
    """Squarefree divisors and mu, including for a repeated input."""
    ds = [(1, 1)]
    for q in sorted(set(qs)):
        ds += [(d*q, -s) for d, s in ds]
    return ds


def central(N, qs, a=9, b=11, r=20):
    """Read off H_D = slope*log D + log C and prove no band divisor."""
    m = prod(qs)
    assert N < 3*m < 2*N and all(prime(q) for q in qs) and prime(N-m)
    slope, C = 0, Q(1)
    for d, mu in divs(qs):
        if d**r < N**a:
            slope += mu
            C *= Q(d)**(-mu)
        else:
            assert d**r > N**b, (m, d)
    return slope, C


def layer(m, qs):
    return {1: "P", 2: "S" if qs[0]**5 < m*m else "H",
            3: "L" if qs[-1]**5 < m*m else ("M" if qs[-1]**2 < m else "U"),
            4: "E", 5: "F"}[len(qs)]


def solve_square(A, b):
    n = len(b)
    B = [list(map(Q, row)) + [Q(t)] for row, t in zip(A, b, strict=True)]
    for i in range(n):
        k = next((k for k in range(i, n) if B[k][i]), None)
        if k is None:
            return None
        B[i], B[k] = B[k], B[i]
        B[i] = [x / B[i][i] for x in B[i]]
        for j in range(n):
            if i != j:
                B[j] = [x - B[j][i]*y for x, y in zip(B[j], B[i])]
    return [row[-1] for row in B]


def optimize(extra):
    """Enumerate *all* bases of the relaxed odd-mass LP, in order P,L,M,U.

    Full-support primal witnesses below include the even variables,
    all log moments, all affine cutoffs and unit caps ignored by this LP.
    Relaxation + exact attainment certifies the unrestricted maximum.
    """
    A = [[1]*4 + [0]*4, [0]*4 + [1]*4]
    b = [1, 1]
    for v in [[1, -2, -2, 0], *extra]:
        A.append(v + [-x for x in v])
        b.append(0)
    extremes = set()
    for idx in combinations(range(8), len(b)):
        z = solve_square([[row[j] for j in idx] for row in A], b)
        if z is None or min(z) < 0:
            continue
        x = [Q(0)]*8
        for j, t in zip(idx, z):
            x[j] = t
        assert all(sum(s*t for s,t in zip(row,x)) == y for row,y in zip(A,b))
        extremes.add(tuple(x))
    best = max(x[0]-x[4] for x in extremes)
    print(f"projection LP extra={extra} vertices={len(extremes)} max_gap={best}")
    return best


# H_D coefficient of log D, exponent of m in its intercept on odd points.
AFFINE = {"P": (1,0), "F": (6,-3), "L": (-2,1), "M": (-2,1), "U": (0,0)}
G2 = {"P": 2, "L": -1, "M": 0, "U": 0}
# odd A, odd B, even baseline Z, k such that the intercept deficit is log x/k.
CERTS = (
    ({"P": Q(1)}, {"F": Q(1,6), "U": Q(5,6)}, "E", 2),
    ({"P": Q(2,3), "L": Q(1,3)}, {"U": Q(1)}, "E", 3),
    ({"P": Q(1,3), "L": Q(2,3)}, {"M": Q(1,2), "U": Q(1,2)}, "S", 6),
)


def check_case(params, points, maxima):
    N, num, den = params
    x, Y, *blocks = points
    q, y = Y[0], prod(Y)
    pairs = dict(zip("FLMUES", blocks, strict=True))
    sets = {"P": ((x,),), "Y": (Y,), **pairs}
    # N^(1/10)>3 places every sqrt(m) strictly inside the common band.
    assert 3**10 < N and 3**16 < N  # also N^.45 < (N/3)^.48
    assert len(set(prod(f) for g in sets.values() for f in g)) == 14
    intercepts = {}
    cnt = 0
    print(f"N={N} low_theta={Q(num,den)} high_theta=1/5 band=[9/20,11/20]")
    for key, group in sets.items():
        if len(group) == 2:
            target = x if key in AFFINE else y
            assert prod(group[0]) < target < prod(group[1])
        intercepts[key] = []
        for qs in group:
            assert tuple(sorted(set(qs))) == qs
            assert qs[0]**den > N**num
            assert (qs[0]**5 > N) == (key != "F")
            m = prod(qs)
            assert layer(m, qs) == ("S" if key == "Y" else key)
            s, C = central(N, qs)
            assert s == sum(mu for d,mu in divs(qs) if d*d < m)
            if key in AFFINE:
                a, e = AFFINE[key]
                assert (s, C) == (a, Q(m)**e)
            elif key == "E":
                assert qs[1]*qs[2] < qs[0]*qs[3]
                assert s == 0 and C == Q(qs[3]**2, m) < 1
            else:
                assert s == 0 and C == qs[0]
                assert sum(p**5 <= m*m for p in qs) == 1
            cnt += len(divs(qs))
            intercepts[key].append(C)
            print(f"  {key} factors={qs} m={m} N-m={N-m} slope={s} C={C}")
    for (A, B, key, k), upper in zip(CERTS, maxima, strict=True):
        # M_Z(t) has mass 1 and log moment log t by exact interpolation.
        # The two measures have odd moment log x and even moment log y.
        for w in (A, B):
            assert min(w.values()) >= 0 and sum(w.values()) == 1
        assert A["P"]-B.get("P",0) == upper
        delta = {z: A.get(z,0)-B.get(z,0) for z in AFFINE}
        assert sum(delta[z]*AFFINE[z][0] for z in delta) == 0
        assert sum(delta[z]*AFFINE[z][1] for z in delta) == Q(1,k)
        # B_even = (1-a)A_even + a*delta_y. With J=E_A(log C),
        # a=log(x)/(k*(log q-J)). Each endpoint q^k > x C^k
        # implies 0<a<1. This cancels the intercept for all cutoffs.
        assert all(Q(q)**k > x*C**k for C in intercepts[key])
        if k == 6:
            assert delta["F"] == 0
            assert sum(delta[z]*G2[z] for z in G2) == 0
            # The odd mark counts b are 0,3,2,2; each even point has b=1.
            assert sum(delta[z]*v for z,v in zip("PLMU", (0,3,2,2))) == 0
        print(f"  optimal gap={upper} odd_A={A} odd_B={B} "
              f"even={key} k={k} mixing=certified(0,1) short_rows=all")
    print(f"  checked 14 atoms, {cnt} squarefree divisors, "
          f"min_prime={min(f[0] for g in sets.values() for f in g)}")


def nine_factor_example():
    """The first possible positive squarefree layer need not be the only one."""
    factors = (17509, 17519, 17539, 17551, 17569, 17573, 17579, 17581, 17597)
    assert list(factors) == sorted(set(factors)) and all(prime(q) for q in factors)
    # Lucas-Lehmer for the prime exponent 127, exactly 125 iterations.
    assert prime(127)
    p = 2**127 - 1
    s = 4
    for _ in range(125):
        s = (s*s - 2) % p
    assert s == 0
    m = prod(factors)
    n = m + p
    assert n % 2 == 0 and n < 3*m < 2*n and factors[0]**10 > n
    assert prod(factors[-4:])**20 < n**9 and prod(factors[:5])**20 > n**11
    assert sum((-1)**k * comb(9, k) for k in range(5)) == 70
    print("PASS: squarefree nine-factor example at theta=1/10, slope=70")


def checks_outside():
    nine_factor_example()
    N = 10**12+6
    for qs, expected in [((191,191,191,199,271),1), ((191,191,193,199,239),3)]:
        m = prod(qs)
        assert min(qs)**100 > N**19
        assert central(N,qs)[0] == expected == sum(s for d,s in divs(qs) if d*d < m)
        print(f"repeat warning N={N} factors={qs} omega={len(set(qs))} "
              f"Omega={len(qs)} m={m} p={N-m} s={expected}")
    N = 10**7
    for qs, expected in [((4000067,),1), ((1259,2659),-1),
                         ((61,229,239),-2), ((31,41,43,61),3)]:
        m = prod(qs)
        assert len(qs) == len(set(qs)) and min(qs)**5 > N
        assert central(N, qs, 49, 51, 100)[0] == expected
        print(f"narrow band N={N} m={m} p={N-m} factors={qs} "
              f"layer={layer(m,qs)} all_S={expected}")
    assert N*1 < 3**50  # this band does NOT necessarily contain sqrt(m)


def spf_table(N):
    a = list(range(N+1))
    for p in range(2, isqrt(N)+1):
        if a[p] == p:
            for k in range(p*p, N+1, p):
                if a[k] == k:
                    a[k] = p
    return a


def factor(n, a):
    f = []
    while n > 1:
        f.append(a[n])
        n //= a[n]
    return tuple(f)


def census(N, expected=None):
    a = spf_table(N)
    counts = Counter()
    raw = 0
    ms = gm = blind = 0
    ranges = [(45,50),(45,55),(49,50),(49,51)]
    leaks = {j:Counter() for j in ranges}
    powers = {e:N**e for e in {45,49,50,51,55}}
    for m in range(N//3+1, (2*N-1)//3+1):
        if a[N-m] != N-m or a[m]**5 <= N:
            continue
        raw += 1
        qs = factor(m,a)
        if len(set(qs)) != len(qs):
            continue
        assert len(qs) <= 4
        cls = layer(m, qs)
        counts[cls] += 1
        mu_m = (-1)**len(qs)
        b = sum(q**5 <= m*m for q in qs)
        G4 = (1-mu_m)*(2-b)
        assert G4 == 4*(cls == "P") - 2*(cls == "L")
        gm += G4
        ds = divs(qs)
        s = sum(mu for d,mu in ds if d*d < m)
        assert s == (cls=="P") - 2*(cls in ("L","M"))
        ms += s
        blind += (1+mu_m)*s
        # Exact G_b recovery with the left derivative at b=1/2.
        derivative = 3*(cls=="P") + (cls=="U")
        assert 2*derivative-s-(1-mu_m) == 3*(cls=="P")
        # Encode S as log(A/B)/log(N^(right-left)), no floating logs.
        col = [(d**100,mu) for d,mu in ds]
        for interval in ranges:
            l, r = interval
            L, R = powers[l], powers[r]
            A, B = 1, 1
            for v, mu in col:
                if v < R:
                    if mu == 1:
                        A *= R
                        B *= max(v,L)
                    else:
                        A *= max(v,L)
                        B *= R
            # All triples exceed N^.6. Rebuild 1 - singles + pairs.
            C, D = R, L
            for q in qs:
                C *= min(R,max(L,q**100))
                D *= R
            for q,t in combinations(qs,2):
                C *= R
                D *= min(R,max(L,(q*t)**100))
            assert A*D == B*C
            if cls == "P":
                assert A*L == B*R
            if A > B and cls != "P":
                leaks[interval][cls] += 1
    row = tuple(counts[k] for k in "PHSLMUE")
    if expected is not None:
        assert (raw, row) == expected
    assert ms == row[0]-2*(row[3]+row[4]) and gm == 4*row[0]-2*row[3]
    assert blind == 0
    print(f"census N={N} raw={raw} sqfree={sum(row)} P,H,S,L,M,T_h,D={row} "
          f"sum_s={ms} 4sumG={gm} wminus_sum_s={blind}")
    print("  positive composite S (exponents in hundredths):",
          {j:dict(k) for j,k in leaks.items()})


def radical_check():
    # Compare T_K and mu(rad)*H_(K/q_sq)(rad) by exponentiating both.
    a = spf_table(5000)
    tests = 0
    for m in range(2,5001):
        qs = factor(m,a)
        R = prod(set(qs))
        u = m//R
        ds = divs(qs)
        for K in (1, isqrt(m), isqrt(m)+1, m+1):
            direct = prod((Q(K,m//d)**mu for d,mu in ds if m//d < K), start=Q(1))
            reduced = prod((Q(K,u*d)**mu for d,mu in ds if u*d < K), start=Q(1))
            assert direct == reduced**((-1)**len(set(qs)))
            tests += 1
    print(f"radical identity exact trials={tests}")


def small_sieve_check():
    # Exact finite check of the Selberg quadratic identity in the report.
    ps = (2,3,5,7,11,13)
    all_ds = divs(ps)
    ds = [d for d,_ in all_ds if d <= 64]
    mu = dict(all_ds)
    for N, d0 in [(0,1),(210,1),(1006,17)]:
        rho = {p:1 if N % p == 0 else 2 for p in ps}
        g = {d:prod((Q(rho[p],p) for p in ps if d%p == 0),start=Q(1)) for d in mu}
        h = {d:prod((Q(rho[p],p-rho[p]) for p in ps if d%p == 0),start=Q(1)) for d in mu}
        G = sum(h[d] for d in ds)
        y = {r:mu[r]*h[r]/G for r in ds}
        w = {d:sum(mu[r//d]*y[r] for r in ds if r%d == 0)/g[d] for d in ds}
        assert w[1] == 1 and all(abs(w[d]) <= d for d in ds)
        assert all(sum(w[d]*g[d] for d in ds if d%r == 0) == y[r] for r in ds)
        assert sum(w[d]*w[e]*g[lcm(d,e)] for d in ds for e in ds) == 1/G
        assert all(sum(n*(N-d0*n)%p == 0 for n in range(p)) == rho[p] for p in ps)
    print("upper sieve: 3 exact local-root and quadratic-form checks")


def main():
    s_only = optimize([])
    hard = optimize([[2,-1,0,0]])
    cont = optimize([[3,0,0,1]])
    assert (s_only,hard,cont) == (Q(2,3),Q(1,3),Q(0))
    for params, points in DATA.items():
        check_case(params, points, (Q(1), s_only, hard))
    checks_outside()
    census(200002, (1814,(714,296,600,47,90,17,1)))
    census(1000000, (8737,(3386,1284,2989,230,545,151,7)))
    census(1200000)
    radical_check()
    small_sieve_check()
    assert 2*(Q("0.316486")+Q("0.768935")) == Q("2.170842")
    print("PASS finite certificates only; no positive signed estimate is assumed.")


if __name__ == "__main__":
    main()
