"""Incidence algebra and the continuous cost of the truncated Moebius sum.

This does not certify arithmetic attainability. Only integers and fractions are used.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial

ORDER = 104
SCALE = 10**40
EPS = F(12, 2**ORDER) + F(ORDER, SCALE)
POLY_ERROR = 3*17**2*EPS
LOG_ERROR = 2*F(3,4)**257/(257*(1-F(3,4)**2))
DILOG_ERROR = F(3,5)**121/(1-F(3,5))
G_ERROR = (8*DILOG_ERROR+12*LOG_ERROR)/3


@lru_cache(None)
def logarithm(v):
    u = (v-1)/(v+1)
    assert isinstance(u,F) and abs(u)<=F(3,4)
    return 2*sum(u**k/k for k in range(1,256,2))


def dilog(v):
    assert abs(v)<=F(3,5)
    return sum(v**k/k**2 for k in range(1,121))


def g_value(a):
    p = a/(1-a)
    q = (1-2*a)/(1+2*a)
    return (dilog(q)-2*dilog(-q)+dilog(-p)-2*dilog(p)+dilog(p*q)
            -logarithm(p)*logarithm(1/q)-dilog(F(1,2))-logarithm(F(2))**2/2)/3


def multiply(p, q):
    z = [0]*(len(p)+len(q)-1)
    for j,x in enumerate(p):
        for k,y in enumerate(q):
            z[j+k]+=x*y
    return z


@lru_cache(None)
def simplex(j):
    """Coefficients of the integral of prod (1+r*u_i)^(-1) on sum u_i = 1."""
    v = [factorial(k) for k in range(ORDER)]
    poly = [1]
    for _ in range(j):
        poly = multiply(poly, v)[:ORDER]
    c = [F(poly[k],factorial(k+j-1)) for k in range(ORDER)]
    assert all(0 <= v <= F(1,factorial(j-1)) for v in c)
    return c


def scaled(seq):
    p = [(v*SCALE)//1 for v in seq]
    assert len(p)==ORDER and all(type(z) is int for z in p)
    assert sum(map(abs,p)) <= 16*SCALE
    return p


def integrate(power, *polys):
    """Exact integral on [0,1] of y^power times all the given scaled polynomials."""
    c = [1]
    for p in polys:
        c = multiply(c,p)
    return sum(F(v,k+power+1) for k,v in enumerate(c))/SCALE**len(polys)


def long_and_star(a):
    lam = 1/a
    r = lam/2-3
    assert 6 < lam < 7 and 0 < r < F(1,2)
    s3, s4 = (scaled(c*(-r)**k for k,c in enumerate(simplex(j))) for j in (3,4))
    p = lam-3
    q = lam-4
    reciprocal = scaled((r/p)**k/p for k in range(ORDER))
    log_poly = scaled([logarithm(q)]+[-(r/q)**k/k for k in range(1,ORDER)])
    star_factor = scaled(lam*(r/q)**k/q+(-r/2)**k for k in range(ORDER))
    assert lam*r**3/6 < 1 and r**4/24 < 1
    long_edges = lam*r**3/6*integrate(2,s3,reciprocal,log_poly)
    stars = r**4/24*integrate(3,s4,star_factor)
    return long_edges,stars


def five_lower(a, m=64):
    """Even geometric truncation. Relative error on the simplex is <=5/2^m."""
    lam = 1/a
    rho = lam-5
    assert 0<rho<2 and m>0 and m%2==0
    u,v = rho.numerator,rho.denominator
    w = 2*v+u
    assert 2*u<w
    # Truncated factor times w^m. Its product by 1+rho*z is w^m-u^m(1-2*z)^m.
    coeff = [w**m-u**m]
    for k in range(1,m):
        assert (coeff[-1]*u)%v==0
        coeff.append(-u**m*comb(m,k)*(-2)**k-coeff[-1]*u//v)
    assert coeff[-1]*u == -v*u**m*(-2)**m
    moment = [c*factorial(k) for k,c in enumerate(coeff)]
    square = multiply(moment,moment)
    fifth = multiply(multiply(square,square),moment)
    num = 0
    for k,c in enumerate(fifth):
        num = num*(k+4)+c
    val = lam*rho**4/120 * F(num, factorial(len(fifth)+3)*w**(5*m))
    error = lam*rho**4/120 * F(5,24*2**m)
    assert 0<val<1
    return val,error


def costs(a):
    g = g_value(a)
    j5,err = five_lower(a)
    edge,star = long_and_star(a)
    five = 6*j5-2*edge+4*star
    total = 2*g+five
    error = 2*G_ERROR+6*err+6*POLY_ERROR
    return g, j5, edge, star, five, total, error


def incidence():
    """All intersecting long-edge graphs, including unrealizable ones."""
    from collections import Counter
    from itertools import combinations

    vertices = frozenset(range(5))
    edges = [frozenset(e) for e in combinations(vertices, 2)]
    counts = Counter()
    excluded = 0
    for mask in range(1 << len(edges)):
        long = [e for i, e in enumerate(edges) if mask >> i & 1]
        if any(not (e & f) for e, f in combinations(long, 2)):
            continue
        k = len(long)
        assert k <= 4
        counts[k] += 1
        short = [e for e in edges if e not in long]
        triples = [vertices-e for e in long]
        assert all(not (e <= t) for t in triples for e in long)
        price = 1-len(vertices)+len(short)-len(triples)
        assert price == 6-2*k and abs(price) == price+4*int(k == 4)
        sign = 1 if k == 4 else -1
        # A long partner of a visible set also hits each nonempty subset.
        partners = {t: -sign for t in triples}
        max_other = 0
        for e in short:
            need = -sign-sum(y for t, y in partners.items() if e <= t)
            n = sum(not (e & f) for f in long)
            assert n <= 3 and need == sign*(n-1)
            max_other = max(max_other, n)
            assert need == 1-n+2*int(k == 4)
            partners[e] = need
        if max_other == 3:
            # Three pairwise long edges among the remaining three vertices
            # require their product > N^(3/4), incompatible with two > N^(1/7).
            assert k == 3 and len(set().union(*long)) == 3
            assert F(3, 4)+F(2, 7) > 1
            excluded += 1
        for p in vertices:
            single = frozenset([p])
            value = sign+sum(y for t, y in partners.items() if p in t)
            assert value == abs(k-3)
            partners[single] = -value
        for subset in partners:
            assert sign+sum(y for t, y in partners.items() if subset <= t) == 0
        assert sign+sum(partners.values()) == -abs(price)
    assert counts == {0: 1, 1: 10, 2: 30, 3: 30, 4: 5}
    assert excluded == 10
    print("All 76 intersecting patterns checked, 10 triangles excluded by size.")


def check():
    if not __debug__:
        raise SystemExit('Run without -O so assertions remain enabled.')
    incidence()
    lo = F('0.145031901029018030')
    hi = F('0.145031901029018031')
    assert F(1,7) < lo < hi < F(1,6)
    assert LOG_ERROR < F(1,2**ORDER)
    for a in (lo,hi):
        g,j5,edge,star,five,total,error = costs(a)
        assert error < F(1,10**19)
        if a == lo:
            assert total-error > 1
        else:
            assert total+error < 1
        print('a times 10^18', a*10**18)
        print('G, J5, long, star and five-factor costs on scale 10^16')
        for v in (g,j5,edge,star,five):
            print(((v-error)*10**16)//1, -((-(v+error)*10**16)//1))
        print('Total minus 1 on scale 10^20',
              ((total-1-error)*10**20)//1, -((-(total-1+error)*10**20)//1))
    print('Root strictly between 0.145031901029018030 and 0.145031901029018031')


if __name__ == '__main__':
    check()
