"""Exact rational checks for the sixth-root sharpness construction.

No filesystem input, floating-point quadrature, optimizer or third-party imports.
This checks the continuous inequalities, not the arithmetic density-one transfer.
"""
from fractions import Fraction as Q
from math import comb, factorial


def log_bounds(x, terms=12):
    """Two rational bounds from the atanh expansion on [1,5]."""
    assert 1 <= x <= 5
    v = (x-1)/(x+1)
    assert type(v) is Q
    lower = 2*sum(v**j/j for j in range(1, 2*terms, 2))
    tail = 2*v**(2*terms+1)/((2*terms+1)*(1-v*v))
    return lower, lower+tail


def check_tags(n=512):
    """Left and right of 1/3, each in coordinates 0 <= r <= 1."""
    left, right, positive, negative = [], [], [], []
    for i in range(n):
        a, b = Q(i, n), Q(i+1, n)
        # The area increases on [0,1], while (4+r)/(2+r) decreases.
        area = b*b-max(0, 2*b-1)**2*Q(1, 2)
        low = (4+a)*area/(2*(2+a))
        five = (4+b)*b**3/(48*(1+b))   # includes the factor 3
        positive.append(five+Q(3, 4)*low)
        top_l = Q(9, 4)*(max(0, 1-2*b)/(4+b))**2
        top_r = Q(9, 4)*((1-b)/(4-b))**2
        left.append(log_bounds(3/(1+a))[1]+positive[-1]-Q(3, 4)*top_l)
        right.append(log_bounds(3-a)[1]-Q(3, 4)*top_r)
        # For either top the remaining triple has scaled sum <= 4.
        negative.append(Q(3, 4)*Q(1, 6))
    assert max(left+right) < Q(995, 1000)
    assert max(positive) < Q(43, 100)
    assert max(negative) <= Q(1, 8)
    assert Q(3, 4)*log_bounds(Q(3))[1]+Q(1, 6) < Q(991, 1000)
    print('tag bounds: signed < .995; 3F + low Q < .43; top Q <= .125')
    print('edge bound: F + Q < .991')


def convolution(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def j5_bounds(terms=44):
    """Integrate prod 1/(1+u_i), sum u_i=1, on a 4-simplex."""
    assert terms % 2 == 0 and terms > 0
    # Polynomial numerator for 2/3 sum_{i=0}^{terms-1} ((1-2u)/3)^i
    # with common denominator 3**terms. Include j! for the simplex moment.
    coeff = [2*(-2)**j*factorial(j)*sum(
        comb(i,j)*3**(terms-i-1) for i in range(j,terms))
        for j in range(terms)]
    poly = [1]
    for _ in range(5):
        poly = convolution(poly, coeff)
    lower = sum(Q(c, factorial(j+4)) for j, c in enumerate(poly))/(20*3**(5*terms))
    # Truncated factor = exact factor times (1-((1-2u)/3)^terms).
    # Bound by 5 / 3^terms, multiplied by simplex volume 1/24 and 1/20.
    return lower, lower+Q(1, 96*3**terms)


def g_bounds():
    def d(v):
        assert abs(v) <= Q(1, 2)
        return sum(v**i/(i*i) for i in range(1, 97))
    l2, u2 = log_bounds(Q(2), 96)
    l5, u5 = log_bounds(Q(5), 96)
    approx = -2*d(-Q(1,2))-2*d(Q(1,5))+d(-Q(1,5))+d(Q(1,10))
    error = Q(6, 2**96)
    return ((approx-error-u2*u2/2+l5*l2)/3, (approx+error-l2*l2/2+u5*u2)/3)


def check_constants():
    g, g1 = g_bounds()
    f, f1 = j5_bounds()
    assert Q('0.420663120206872') < g < g1 < Q('0.420663120206873')
    assert Q('0.000874477749586') < f < f1 < Q('0.000874477749587')
    assert Q('0.846573106911262') < 2*g+6*f < 2*g1+6*f1 < Q('0.846573106911263')
    print('0.420663120206872 < J_G < 0.420663120206873')
    print('0.000874477749586 < J_5 < 0.000874477749587')
    print('0.846573106911262 < 2 J_G + 6 J_5 < 0.846573106911263')


def selberg_model():
    """Finite CRT and independent quadratic forms; toy sieve levels only."""
    from collections import Counter
    from itertools import combinations
    from math import gcd, lcm, prod

    def weights(rates, level):
        factors = {prod(s): s for k in range(len(rates)+1) for s in combinations(rates, k)
                   if prod(s) <= level}
        h = {d: prod((rates[p]/(1-rates[p]) for p in s), start=Q(1))
             for d, s in factors.items()}
        G = sum(h.values())
        coef = {}
        for d, s in factors.items():
            tail = sum(w for j, w in h.items() if d*j <= level and gcd(j, d) == 1)
            coef[d] = (-1)**len(s)*tail/G/prod(1-rates[p] for p in s)
        assert coef[1] == 1 and all(abs(v) <= 1 for v in coef.values())
        mean = sum(a*b*prod(rates[p] for p in rates if lcm(d, f) % p == 0)
                   for d, a in coef.items() for f, b in coef.items())
        assert mean*G == 1
        return coef, mean

    primes = (2, 3, 5, 7, 11, 13)
    period = prod(primes)
    for center in (68, 866, 4058, 15658):
        reflection = {p: Q(1, p-1 if center % p else p) for p in primes}
        labels = {p: v for p, v in reflection.items() if center % p and p <= 7}
        markers = {p: v for p, v in reflection.items() if center % p and p > 7}
        mu, var = sum(markers.values()), sum(v*(1-v) for v in markers.values())
        f, f2 = weights(labels, 17)
        g, g2 = weights(reflection, 47)
        ratio = prod(Q((p-1)**2, p*(p-2)) for p in primes if center % p)
        counts = Counter((gcd(v, period), gcd(center-17*v, period)) for v in range(period))
        main = moment = Q(0)
        for (i, j), count in counts.items():
            w = sum(v for d, v in f.items() if i % d == 0)
            z = sum(v for d, v in g.items() if j % d == 0)
            cost = w*w*z*z*Q(count, period)
            main += cost
            moment += cost*(sum(i % p == 0 for p in markers)-mu)**2
        assert 0 <= main <= ratio*f2*g2 and 0 <= moment <= ratio*f2*g2*var
    print("Four CRT models, period 30030: square and marked variance verified.")


def check():
    if not __debug__:
        raise SystemExit('Run without -O; rational comparisons use assertions.')
    selberg_model()
    check_tags()
    check_constants()


if __name__ == "__main__":
    check()
