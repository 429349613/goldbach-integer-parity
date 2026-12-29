"""Rational capacities for orienting two- and three-prime reflected sources.

All labels on the m side use 1/8 < x < 197/400. Added sources have all
prime factors above the fifth root. This does not verify analytic error terms.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm, prod

A, B, C = Q(1, 8), Q(197, 400), Q(1, 5)
THETA = Q(507, 1000)
SWITCH = 1-A-B
LOG_ERROR = 2*Q(3,4)**257/(257*(1-Q(3,4)**2))
LI_ERROR = 3*Q(2,3)**201
ERROR = Q(1,10**24)


@lru_cache(None)
def log_value(z):
    u = (z-1)/(z+1)
    assert isinstance(u,Q) and abs(u) <= Q(3,4)
    return 2*sum(u**k/k for k in range(1,256,2))


@lru_cache(None)
def li(z):
    if z < 0:
        return -li(-z/(1-z))-log_value(1-z)**2/2
    assert 0 <= z <= Q(2,3)
    return sum(z**k/k**2 for k in range(1,201))


def odds(z):
    return z/(1-z)


def load_integral(lower):
    """Integral from lower to B of g(x)/(x(1-x)). A stays fixed."""
    lo, mid, hi = map(odds, (lower,SWITCH,B))
    a = odds(A)
    rising = (log_value(hi)*log_value(mid/lo)+li(hi*mid)-li(hi*lo)
              -li(-mid)+li(-lo))
    falling = (-log_value(a)*log_value(hi/mid)-li(a*hi)+li(a*mid)
               +li(-hi)-li(-mid))
    return rising+falling


def triples():
    left, right = odds(C), odds(1-2*C)
    return (-log_value(left)*log_value(right/left)-li(left*right)
            +li(left*left)+li(-right)-li(-left))/3


def enclose(name, z):
    print(name, 'on scale 10^16', ((z-ERROR)*10**16)//1,
          -((-(z+ERROR))*10**16//1))


def price():
    """Bounds for 10 times the ordinary-row price of every rough composite."""
    assert 8*A == 1 and 4*A+THETA > 1 and 2*THETA > 1
    tested = 0
    extrema = []
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for bits in range(1 << len(pairs)):
            long = {e for j,e in enumerate(pairs) if bits >> j & 1}
            if any(len(set(e+f)) == 4 for e,f in combinations(long, 2)):
                continue
            edges = set(pairs)-long
            triangles = sum(all(e in edges for e in combinations(t, 2))
                            for t in combinations(range(n), 3))
            lower = 10*n-4*len(edges)
            assert 10 <= lower <= lower+triangles <= 30
            extrema.extend((lower, lower+triangles))
            tested += 1
    # For 6 or 7 distinct short primes, every pair has at least four
    # other factors in its complement, and thus has product <= D.
    for n, n_pairs, faces_min, faces_max in ((6,15,10,20), (7,21,35,35)):
        # In n=6 each complementary split of the six labels contributes
        # at least one short triple. For n=7 every triple is short.
        for triples in range(faces_min,faces_max+1):
            v = 10*n-4*n_pairs+triples
            assert 10 <= v <= 30
            extrema.append(v)
    assert min(extrema) == 10 and max(extrema) == 30
    print('Intersecting patterns on 1 to 5 short labels', tested)
    print('Price times 10 between', min(extrema), 'and', max(extrema))


def semiprime_only():
    """Only for G + 2P -> 3S and a negligible auxiliary path."""
    c = Q(19,100)
    b = 1-THETA
    assert A < c < 1-A-b
    # All G labels lie below b. For x<=c the other two have lower
    # endpoint 1-b-x>A. Bound their density by its value at x=c.
    low = log_value(b/(1-b-c))*log_value(odds(c)/odds(A))
    capacity = log_value((1-c)/c)**2/2
    assert low+ERROR < Q(22,100)
    assert capacity+ERROR < Q(1052,1000)
    assert low+capacity+ERROR < Q(3,2)
    enclose('Low G label upper bound',low)
    enclose('High S semiprime-pair upper bound',capacity)


def residue_model():
    """Compare the local coefficient to a direct sum on the common period."""
    primes = (2, 3, 5, 7, 11)

    def factors(k):
        return tuple(p for p in primes if k % p == 0)

    def ramanujan(k, t):
        assert prod(factors(k)) == k  # only squarefree arguments below
        return prod(p-1 if t % p == 0 else -1 for p in factors(k))

    def totient(k):
        return prod((Q(p-1, p) for p in factors(k)), start=Q(k))

    for n in (194, 2978, 16622, 30030):
        for w in (1, 2, 3, 4, 6, 8, 9, 12, 25, 30, 36, 210):
            allowed = {r for r in range(w) if gcd(r*(n-r), w) == 1}
            local = Q(1, totient(w))
            for p in factors(w):
                local *= Q(p, p-1)/(1+Q(ramanujan(p, n), (p-1)**2))
            assert local*len(allowed) == 1
            for q in (1, 2, 3, 5, 6, 10, 15, 30, 35, 42, 66):
                d = gcd(w, q)
                h = q//d
                period = lcm(w, q)
                sums = dict.fromkeys(allowed, 0)
                for v in range(period):
                    r = 101*v % w
                    if r in allowed and gcd(v, period) == 1:
                        sums[r] += ramanujan(q, n-101*v)
                expected = (-1)**len(factors(q))*ramanujan(h, n)
                assert all(y*totient(w)*totient(h) == expected*totient(period)
                           for y in sums.values())
    print("Local coefficient on 4 centers, 12 auxiliary moduli, 11 frequencies verified.")


def check():
    if not __debug__:
        raise SystemExit('Run without -O so assertions remain enabled.')
    assert 0 < A < C < SWITCH < B < 1-THETA < Q(1,2)
    assert A > 1-2*B
    # All log values and approximants have magnitude < 4.
    # Products of two logs cost at most 8*LOG_ERROR. Negative
    # dilogarithms add at most 4*LOG_ERROR to the positive series tail.
    assert 1000*(LOG_ERROR+LI_ERROR) < ERROR
    jg = load_integral(A)/3
    j2, j3 = -log_value(odds(C)), triples()
    width = log_value(odds(B)/odds(C))
    weighted = load_integral(C)
    peak = log_value(B/A)
    left = log_value(B/(1-B-C))
    right = log_value((1-B-A)/A)
    oscillation = peak-min(left,right)
    all_margin = j2+j3-peak
    contested_margin = j2+j3-(width+weighted)/2-(1-width/2)*peak
    assert jg-ERROR > Q(5028,10000)
    assert width+ERROR < 2
    assert oscillation+ERROR < Q(901,1000)
    residue_model()
    price()
    semiprime_only()
    assert all_margin-ERROR > Q(42,100)
    assert contested_margin-ERROR > Q(16,1000)
    for name,z in (('G mass',jg),('J2',j2),('J3',j3),('width',width),
                   ('weighted integral',weighted),('max g',peak),
                   ('oscillation',oscillation),('uncontested margin',all_margin),
                   ('contested margin',contested_margin)):
        enclose(name,z)


if __name__=='__main__':
    check()
