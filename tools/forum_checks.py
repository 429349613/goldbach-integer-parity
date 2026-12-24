"""Finite checks for Discussions 11283, 8448, 5493 and the local 12979 tail note."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt, gcd, lcm, prod


def prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x) + 1))


def six_cycle():
    n = 7**16 + 1
    rows = [(3831,25781,4994407499,546889393),
            (2789,25503,6914883607,546889393),
            (2807,25581,6914883607,540356213),
            (3413,25571,5688684983,540356213),
            (3977,16573,5688684983,640139407),
            (3465,24881,4994407499,640139407)]
    # log(n) < 32 and exp(4/3) < 4 by 2.7 < e < 2.8.
    assert F(27,10)**32 > n and 33**3 < F(4,3)**50 and F(28,10)**4 < 4**3
    mu = [0,1,-1,-1,0,-1,1,-1]
    c = lambda x: -sum(mu[d] for d in range(1,8) if x%d == 0)
    scores = []
    balance = Counter()
    for i,(a,b,p,q) in enumerate(rows):
        assert a**4 > n and b**3 <= n and b > 4*a
        assert a*p+b*q == n and prime(p) and prime(q) and min(p,q)**2 > n
        balance['left',p] += (-1)**i
        balance['right',q] += (-1)**i
        scores.append(c(a)*c(b))
    assert not any(balance.values()) and sum(scores[::2])-sum(scores[1::2]) == 3
    print("11283: preserved marginals, scores", scores)


def moments():
    for a,b,c,d in product(range(10),repeat=4):
        m = a+b+c+d
        u,v = 8*a+4*b+2*c+d, 64*a+16*b+4*c+d
        assert v-6*u+8*m == 24*a+3*d
        assert (5*(v-4*u) >= 32*m) == (128*a >= 32*b+52*c+47*d)
    print("8448: 10000 layer vectors")


def resonance():
    # The squared derivative, apart from a common constant, is A^2/(Q(4x+d^2 Q)).
    for d in (1,3):
        for x,y in ((1,2),(3,17)):
            seen = {}
            for q,a in product(range(1,51),repeat=2):
                k = tuple(F(a*a,q*(4*t+d*d*q)) for t in (x,y))
                assert seen.setdefault(k,(q,a)) == (q,a)
    print("5493: 10000 two-center tests")


def selberg():
    checks = 0
    for n in (100,210,2310,32768):
        for excluded in (1,2,15,77):
            primes = [p for p in range(2,18) if prime(p) and excluded%p]
            factors = {1: []}
            for p in primes:
                factors.update({p*r: f+[p] for r,f in list(factors.items())})
            for p in range(2,18):
                if prime(p):
                    assert len({0,n%p}) == 1+int(n%p != 0) < p
            g = {r:prod((F(1+int(n%p != 0),p) for p in f),start=F(1))
                 for r,f in factors.items()}
            h = {r:prod((g[p]/(1-g[p]) for p in f),start=F(1))
                 for r,f in factors.items()}
            for R in (1,4,17,49):
                base = [r for r in factors if r <= R]
                G = sum(h[r] for r in base)
                rho = {a:(-1)**len(factors[a])*h[a]/g[a]/G *
                       sum(h[s] for s in base if s*a <= R and gcd(a,s)==1) for a in base}
                assert rho[1]==1 and max(map(abs,rho.values()))<=1
                assert sum(rho[a]*rho[b]*g[lcm(a,b)] for a,b in product(base,repeat=2))==1/G
                checks+=1
    print("12979: exact Selberg forms",checks)


def divisor_differences():
    # exp(sum mu(d) |log(m/d^2)|); compare products of rationals.
    primes = [2,3,5,7,11,13,17,19,23,29]
    for flags in product((0,1),repeat=len(primes)):
        f=[p for p,y in zip(primes,flags) if y]
        if not f or len(f)%2:
            continue
        m=prod(f)
        def term(d):
            return max(F(m,d*d),F(d*d,m))
        value = F(1)
        for sub in product((0,1),repeat=len(f)-1):
            d=prod(p for p,y in zip(f[1:],sub) if y)
            delta = term(d)/term(d*f[0])
            assert max(delta,1/delta) <= f[0]**2
            value *= delta**((-1)**sum(sub))
        assert max(value,1/value) <= f[0]**(2**len(f))
        if len(f)==2:
            assert value==f[0]**4
    print("12979: 511 nonempty even squarefree factor sets")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    six_cycle()
    moments()
    resonance()
    selberg()
    divisor_differences()
