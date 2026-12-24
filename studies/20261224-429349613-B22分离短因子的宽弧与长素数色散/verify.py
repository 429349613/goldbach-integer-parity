"""Offline finite tests for the B22 notes. No asymptotic claim is tested here."""
from fractions import Fraction as F
from math import gcd, lcm
from functools import lru_cache
from pathlib import Path
import runpy


@lru_cache(None)
def divisors(n):
    return tuple(d for d in range(1, n+1) if not n % d)


@lru_cache(None)
def mu(n):
    return 1 if n == 1 else -sum(mu(d) for d in divisors(n) if d < n)


@lru_cache(None)
def units(n):
    return tuple(i for i in range(n) if gcd(i,n) == 1)


def phi(n):
    return len(units(n))


def ram(k, a):
    return sum(d*mu(k//d) for d in divisors(gcd(k,a)))


def test_arcs():
    count = 0
    for k in range(1, 42):
        for a in range(1, 34):
            assert F(sum(ram(k, a*j) for j in range(k)), k*phi(k)) == int(a%k == 0)
            for n in (2, 12, 19, 72, 210):
                total = F()
                for d in divisors(k):
                    g = gcd(d,a)
                    m = d//g
                    if n%g == 0 and gcd(n//g,m) == 1:
                        total += F(mu(k//d)*d,phi(m))
                brute = F(sum(ram(k,a*u-n) for u in units(k)), phi(k))
                assert total == brute == F(ram(k,n)*ram(k,a), phi(k))
                count += 1
    print("Ramanujan projections and progression densities", count)


def test_long_variable():
    count = 0
    for n in (90, 175, 210):
        for a in range(1, 9):
            for d in range(1, 7):
                for r in range(d):
                    h = gcd(n-a*r, a*d)
                    m = a*d//h
                    for b in range(1, 13):
                        for q in (53, 59, 61):
                            lhs = (n-b*q) % (a*d) == a*r
                            rhs = (b % h == 0 and gcd(b//h,m)==1 and
                                   (q - (n-a*r)//h * pow(b//h,-1,m)) % m == 0)
                            assert lhs == rhs
                            count += 1
    assert 3*F(1,256)+3*F(1,96)-F(1,16) == -F(5,256)
    print("Long-variable residue tests including non-units", count)


def test_sieve():
    for n in (2, 6, 35, 210, 1001):
        for z in (1, 4, 9, 18, 33):
            idx = [j for j in range(1,z+1) if mu(j) and gcd(n,j) == 1]
            G = sum(F(1,phi(j)) for j in idx)
            lam = {d: F(mu(d)*d,phi(d))*sum(
                F(1,phi(j)) for j in idx if j*d <= z and gcd(j,d)==1)/G for d in idx}
            for r in idx:
                assert sum(lam[e]/e for e in idx if e%r == 0) == F(mu(r),phi(r))/G
            xi = {}
            for e in idx:
                for f in idx:
                    d = lcm(e,f)
                    xi[d] = xi.get(d,F()) + lam[e]*lam[f]
            assert sum(v/d for d,v in xi.items()) == 1/G
            for q in range(-40,41):
                assert sum(v for d,v in xi.items() if q%d == 0) == sum(
                    lam[e] for e in idx if q%e == 0)**2
    print("Selberg identities, including zero and negative quotients", 25*81)


def test_periods():
    # Compare coefficients after summation over all primitive numerators.
    # Also verify the uncombined DFT identity as exact vectors in Z[X]/(X^r-1).
    total = 0
    for m in range(1,42):
        for M in (1,2,7,25):
            if gcd(m,M) != 1:
                continue
            for start,stop in [(0,3),(4,16),(11,95)]:
                xs = [x for x in range(start+1,stop+1) if gcd(x,m) == 1]
                counts = [sum((p*x-M)%m == 0 for x in xs) for p in range(m)]
                for r in divisors(m):
                    direct = [F() for _ in range(r)]
                    target = [F() for _ in range(r)]
                    for p,hits in enumerate(counts):
                        direct[-p%r] += hits - F(len(xs)*int(gcd(p,m)==1), phi(m))
                    for x in xs:
                        target[(-M*pow(x,-1,r))%r] += 1
                    for u in units(r):
                        target[-u%r] -= F(len(xs),phi(r))
                    assert direct == target and not sum(target)
                    total += 1
    print("Reduced-frequency coefficient vectors",total)


if __name__ == "__main__":
    runpy.run_path(str(Path(__file__).with_name("check_cycle.py")))["run"]()
    test_arcs()
    test_long_variable()
    test_sieve()
    test_periods()
