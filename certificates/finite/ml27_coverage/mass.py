"""Additional generators, ordered prime pairs and the three-form local correction."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
from runpy import run_path


def layers(n, prime, deleted):
    # Generate all products of at least two deleted odd primes, with repetition.
    factors = sorted(deleted)
    two, higher = set(), set()

    def visit(value, start, depth):
        for i in range(start, len(factors)):
            u = value*factors[i]
            if 2*u >= n:
                break
            if depth == 1:
                two.add(u)
            elif depth >= 2:
                if all(prime[n-d] and prime[n-u//d] for d in range(3, isqrt(u)+1, 2) if u % d == 0):
                    higher.add(u)
            visit(u, i, depth+1)

    visit(1, 0, 0)
    return two, higher


def exhaustive(n, p, holes, h, cost):
    options = [(None, n-1)]
    for x in range(2, n//2):
        options.append((None, *(y for y in (x, n-x) if not p[n-y])))
    low = {x for x in range(2, n//2) if p[x] and not p[n-x]}
    high = {x for x in range(n//2+1, n) if p[x] and not p[n-x]}
    best = (n, n)
    for choice in product(*options):
        A = set(choice)-{None}
        missed = len(holes(n, A, p))
        added = sum(not p[x] for x in A)
        best = min(best, (missed, added))
        if missed == h:
            assert 2 in A and added >= cost+len(low-A)
            if len(A) == sum(p[:n]):
                assert len(high-A) >= cost-(sum(p[:n])-len(low)-len(high))
    assert best == (h, cost)


def ramanujan():
    # All divisors of one squarefree wheel, with both unit-class averages.
    wheel = 210
    data = []
    for d in range(1, wheel+1):
        if wheel % d:
            continue
        factors = [ell for ell in (2, 3, 5, 7) if d % ell == 0]
        mu = (-1)**len(factors)
        units = [a for a in range(d) if gcd(a, d) == 1]
        c = [prod(ell-1 if t % ell == 0 else -1 for ell in factors) for t in range(d)]
        assert c[0] == len(units)
        for t in range(d):
            for sign in (1, -1):
                assert sum(c[(t+sign*a) % d] for a in units) == mu*c[t]
        data.append((d, mu, len(units), c))
    for p in (2, 3, 5, 7, 11):
        good = sum(gcd(q*(n-p)*(n-q), wheel) == 1 for n in range(wheel) for q in range(wheel))
        series = sum(Q(mu*c[p % d], phi**3) for d, mu, phi, c in data)
        assert Q(good*wheel, 48**3) == series


def local(prime):
    small = [x for x in range(2, 32) if prime[x]]
    base = prod(1+Q(1, (ell-1)**3) for ell in small)
    weighted = Q(0)
    for p in small:
        value = Q(1)
        for ell in small:
            good = sum(q*(n-p)*(n-q) % ell != 0 for n in range(ell) for q in range(ell))
            c = ell-1 if p % ell == 0 else -1
            factor = Q(ell*good, (ell-1)**3)
            assert factor == 1-Q(c, (ell-1)**3)
            if ell == 2 and p != 2:
                assert factor == 2 and 2*factor == 4
            value *= factor
        assert value == base*(1-Q(1, p*p-3*p+3))
        weighted += value/p
    correction = sum(Q(1, p*(p*p-3*p+3)) for p in small if p > 2)
    assert weighted/base == sum(Q(1, p) for p in small)-Q(1, 2)-correction
    tail_start = 10000
    partial = sum(Q(1, p*(p*p-3*p+3)) for p in range(3, tail_start+1) if prime[p])
    # p^2-3p+3 >= p^2/2 for p>=5. Bound by 2 times the full cubic tail.
    assert Q(13337705, 10**8) < partial < partial+Q(1, tail_start**2) < Q(13337707, 10**8)
    initial = prod(1+Q(1, (p-1)**3) for p in range(2, tail_start+1) if prime[p])
    # The remaining sum of increments is <= s, their product <= 1/(1-s).
    s = Q(1, 2*(tail_start-1)**2)
    assert Q(230096154, 10**8) < initial < initial/(1-s) < Q(230096156, 10**8)
    print("Local product in (2.30096154, 2.30096156), odd correction in (0.13337705, 0.13337707).")


def check():
    reflection = run_path(str(Path(__file__).with_name("reflection.py")))
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    prime = reflection["sieve"](510510)
    holes = reflection["holes"]
    ramanujan()
    local(prime)
    first, totals = {}, [0]*7
    samples = {470, 604, 664, 866, 3934, 4058, 30030, 390394, 510510}
    for n in [*range(6, 4097, 2), 30030, 390394, 510510]:
        B, G, pairs, A = reflection["optimum"](n, prime)
        h = len(pairs)
        r = sum(prime[x] and prime[n-x] for x in range(2, n))
        D = {x for x in range(2, n//2) if prime[x] and prime[n-x]}
        assert r == 2*len(D)+prime[n//2]
        two, higher = layers(n, prime, D)
        Z = {x for x in B | G if x != 1 and not prime[x]}
        assert two.isdisjoint(higher) and two | higher == Z
        c = sum(not prime[x] for x in A)
        assert 2*c-r == 2*(len(Z)-h)-prime[n//2]
        if n <= 24:
            exhaustive(n, prime, holes, h, c)
        if n <= 4096:
            squares = sum(x*x*2 < n for x in D)
            for label, yes in (("higher", higher), ("over", c > r),
                               ("two", c-len(higher) > r),
                               ("distinct", c-len(higher)-squares > r),
                               ("holes", c > r and h), ("twice prime", c > r and prime[n//2])):
                if yes:
                    first.setdefault(label, n)
            row = (len(two), len(higher), h, c, r, c > r, c == r)
            totals = [a+b for a, b in zip(totals, row)]
        if n == 470:
            assert higher == {27, 63, 81, 117, 147}
        if c > r or n in samples:
            allowed = {x for x in range(2, n) if prime[x] and not prime[n-x]}
            high = sorted(x for x in allowed if 2*x > n)
            assert A & allowed == allowed-set(high)
            assert len(high) == sum(prime[:n])-r+c-len(A)
            if c > r:
                # Predelete exactly the excess before adjoining remaining primes.
                removed = set(high[-(c-r):])
                filled = A | (allowed-removed)
                assert len(removed) == c-r and len(filled) == sum(prime[:n])
                assert sum(not prime[x] for x in filled) == c
                assert holes(n, filled, prime) == {2*v for _, v in pairs}
                if n == 470:
                    assert removed == {461}
            if n in samples:
                print(n, "ordered, two, higher, holes, cost:", r, len(two), len(higher), h, c)
    assert first == {"higher": 56, "over": 470, "two": 604, "holes": 664,
                     "twice prime": 866, "distinct": 3934}
    assert totals == [30542, 1366, 2799, 119267, 180624, 9, 1]
    print("First cases:", first)
    print("Totals for 6..4096, two, higher, holes, cost, ordered, over, equal:", totals)


if __name__ == "__main__":
    check()
