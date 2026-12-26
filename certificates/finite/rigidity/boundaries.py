"""Adversarial tests of the domains used in IP-34, IP-35 and IP-38."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial, gcd, isqrt, log


if not __debug__:
    raise RuntimeError("Assertions must be enabled")

LIMIT = 200004
spf = list(range(LIMIT + 1))
for p in range(2, isqrt(LIMIT) + 1):
    if spf[p] == p:
        for x in range(p*p, LIMIT + 1, p):
            spf[x] = min(p, spf[x])
primes = {p for p in range(2, LIMIT + 1) if spf[p] == p}


def factors(m):
    out = []
    while m > 1:
        out.append(spf[m])
        m //= spf[m]
    return out


def pairs(n):
    return [(p, n-p) for p in primes if p <= n-p and n-p in primes]


def sidon():
    for n, y, diff in [(40014, 10, 930), (60666, 11, 1161), (200004, 12, 3429)]:
        assert y == int(log(n))
        q = min(p for p in primes if p > y)
        true = {p for p in primes if p < n}
        replaced = {p for p in true if p*p > n and p*q < n}
        composite = {p*q for p in replaced}
        A = {p for p in true-replaced if p > y} | composite
        # Each large prime occurs only in its designated generator. Recover
        # these exponents first, then those of the retained prime generators.
        assert all(factors(p*q) == [q, p] and p not in A for p in replaced)
        assert all(spf[x] > y for x in A)
        assert len(true)-len(A) == sum(p <= y for p in true)
        assert len(A ^ true) == diff
        print(f"A_ext({n}, {y}) first prime={q}, symmetric difference={diff}")
    for n, interval in [(65536, (-435, -435)), (131072, (749, 749)), (200002, (-1171, -1170))]:
        chi = (0, 1, -1)
        values = [(chi[p % 3], chi[q % 3]) for p, q in pairs(n)]
        assert (sum(map(min, values)), sum(map(max, values))) == interval
        a, b = interval
        assert a*b > 0 and min(abs(a), abs(b)) >= len(values)-2
        print(f"A_del({n}) mod 3, all orientations in [{a},{b}]")
    n = 40014
    q = isqrt(n-1)
    z = q-1
    assert z**4 > n and not any(z < p <= q for p in primes)
    band = {p for p in primes if q < p <= n//z}
    assert any(a not in band and b not in band for a, b in pairs(n))
    assert (1009, 1009) in pairs(2018)
    n, z = 65536, 84
    pre = {p for p in primes if p <= n//z}
    assert 2*max(pre) < n and sum(p < n for p in primes)-len(pre) == 6405
    print("Empty S_UF pool, missed midpoint and prefix-only deletion verified.")


def reflected():
    for n, net, count in [(40014, 338, 164), (60666, 236, 324), (200004, 750, 813)]:
        assert 3**50 > n * 2**50
        A = {n-p for p in primes if n < 3*p < 2*n and gcd(n, p) == 1}
        W = {x for x in A if spf[x]**5 > n}
        score = {x: 1-sum(3*p*p <= 2*n for p in set(factors(x))) for x in W}
        assert all(score[x] <= 0 for x in W-primes)
        assert sum(score.values()) == net
        smooth = {m for m in A if 3*max(factors(m))**2 <= n}
        assert len(smooth) == count and all(spf[m]**3 <= m for m in smooth)
        if n == 60666:
            assert 40369 in smooth and factors(40369) == [7, 73, 79]
        if n == 40014:
            m = 26675
            assert m in A and factors(m) == [5, 5, 11, 97]
            # At x=1 the right side of the squarefree reflection would
            # exclude m from the divisor sum. Here mu(m) already vanishes.
            ds = [1]
            for p in set(factors(m)):
                ds += [-p*d for d in ds]
            assert (-1)**len(factors(m)) == 1
            assert -sum(1 if d > 0 else -1 for d in ds if abs(d) < m) == 0
        print(f"N={n} beta=.49 separator={net}, full smooth fiber={count}")
    for m in range(1, 16):
        for a in (-1, 1):
            loss = F(sum(max(0, -a*(-1)**k) for k in range(1, m+1)), m)
            assert loss == F((m+int(a > 0))//2, m)


def domain():
    for n in (211, 729, 2401):
        support = [(m, n-m) for m in range(n//3+1, (2*n-1)//3+1)
                   if gcd(m, n) == 1 and len(set(factors(m))) == len(set(factors(n-m))) == 1]
        assert support == ([(83, 128), (128, 83)] if n == 211 else [])
    for n, target in [(210, F(8, 35)), (1001, F(720, 1001)), (1002, F(166, 501))]:
        assert F(sum(gcd(n, x) == 1 for x in range(n)), n) == target > 0
    # Lower bound for the W=1, Y=1, B=0 example. e<2.72 by the
    # exponential series and a geometric majorant starting at degree 6.
    assert sum(F(1, factorial(k)) for k in range(6))+F(7, 6*factorial(6)) < F(272, 100)
    assert F(272, 100)**8 < 3334
    assert (64-F(8, 3))*F(3333, 10000) == F(25553, 1250) > F(1, 10000)
    for n in range(2, 20001):
        fs = factors(n)
        assert 3-(-1)**len(fs)-2*sum(p*p <= n for p in fs) <= 4*int(n in primes)
    print("Odd Lambda support, J(0), fixed PeelTransfer example and Phi3 verified.")


def patterns(rem, last=1):
    if rem == 1:
        yield ()
    for d in range(2, rem+1):
        if rem % d == 0 and d % last == 0:
            for rest in patterns(rem//d, d):
                yield (d,)+rest


def legendre_4096():
    # Legendre sieve, numerical step of Thm 13.1 at revision 72e7a75.
    # All arithmetic here is exact, using ceiling at each step to bound log.
    a,z=F(87,100),F(26,100)
    debit=4*z*(a-2*z)**2/(a*a*(2-a)**2)
    assert debit==F(12740000,96648561) and 2*a+z==2
    scale=10**30
    def up(x):
        return -((-x.numerator)//x.denominator)
    def log_upper(b):
        s=1-1/b
        assert 0<=s<1
        p,q=s.numerator,s.denominator
        y=scale
        total=0
        for j in range(1,121):
            y=(y*p+q-1)//q
            total+=(y+j-1)//j
        y=(y*p+q-1)//q
        total+=(y*q+121*(q-p)-1)//(121*(q-p))
        return F(total,scale)
    assert log_upper(F(100,57))<F(57,100)  # maximum of 1+log(s-1)-.57s on [2,3]
    T,Q=0,0
    k=4096
    for i in range(k):
        x=z+(a-z)*i/k
        u=2*z+(a-2*z)*i/k
        T+=up(scale*log_upper(a/(2-a-x-(a-z)/k))/(x*(2-x)))
        Q+=up(scale*log_upper((u+(a-2*z)/k-z)/z)/u)
    T=F(T,scale)*F(4,3)*(a-z)/k
    Q=F(Q,scale)*(2/z)*F(57,100)*(a-2*z)/k
    lower=1-T-F(3,5)*(Q-debit)
    print(f"Legendre 4096-cell upper T={float(T):.13f} Q={float(Q):.13f}, "
          f"exact lower={lower}={float(lower):.15f}")
    assert lower>F(14018301,10**9)


def groups():
    counts = Counter()
    for size in range(1, 33):
        for mods in patterns(size):
            colors = list(product(*(range(d) for d in mods)))
            ok = True
            for a in colors:
                exists = any(all(any((u-j*v) % d for u, v, d in zip(a, g, mods))
                                 for j in (2, 3, 4)) for g in colors)
                assert exists == bool(any(a) or (mods and mods[-1] >= 5))
                ok &= exists
            counts[ok] += 1
    assert counts == {False: 15, True: 40}
    print("One-step color criterion through order 32: 15 fail and 40 pass.")


if __name__ == "__main__":
    sidon()
    reflected()
    domain()
    legendre_4096()
    groups()
