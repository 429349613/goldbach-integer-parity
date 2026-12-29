"""Three observed primes and an exhaustive fiber of actual even centers."""
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import factorial, prod

SOURCES = (22741489, 22741519, 22741531)
RADIUS = 42
ZERO, DIAGONAL, PAIR = 45483002, 45483038, 45483050


@lru_cache(None)
def factors(n):
    assert n >= 2
    d, out = 2, []
    while d*d <= n:
        while n % d == 0:
            out.append(d)
            n //= d
        d = 3 if d == 2 else d+2
    if n > 1:
        out.append(n)
    return tuple(out)


def prime(n):
    return n > 1 and factors(n) == (n,)


def support(n):
    return tuple(p for p in range(n//2-RADIUS, n//2+RADIUS+1) if prime(p))


def count(n):
    return sum(prime(n-p) for p in support(n))


def observation(n, cutoff):
    columns = []
    for p in support(n):
        m = n-p
        fac = factors(m)
        sign = (-1)**len(fac)
        mu = sign if len(fac) == len(set(fac)) else 0
        columns.append((p, sign, mu, tuple(d for d in range(1, cutoff+1) if m % d == 0)))
    # Deliberately hide n itself and the values n-p, not their true source labels.
    return n % 12, tuple(columns)


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    a, b, c = SOURCES
    assert c-a == RADIUS
    assert [x for x in range(22741409, 22741578) if prime(x)] == [22741409, a, b, c, 22741577]
    # For a radius-42 window to contain a and c, its midpoint must lie in [a,c].
    centers = range(2*a, 2*c+1, 2)
    assert len(centers) == 43 and all(support(n) == SOURCES for n in centers)
    # Here 42 is also floor((12/5)*log n); the candidate set uses fixed radius 42.
    base = sum(Q(1, factorial(j)) for j in range(7))
    assert Q(271, 100) < base < base+Q(1, factorial(7))*Q(8, 7) < Q(272, 100)
    assert Q(272, 100)**210 < (2*a)**12 and (2*c)**12 < Q(271, 100)**215
    sums = {p+q: (p, q) for p, q in combinations_with_replacement(SOURCES, 2)}
    assert len(sums) == 6
    assert {n for n in centers if count(n)} == set(sums)
    for n, (p, q) in sorted(sums.items()):
        assert count(n) == (1 if p == q else 2)
        for t in SOURCES:
            fac = factors(n-t)
            assert len(fac) == len(set(fac)) and min(fac)**8 > n
            assert (len(fac) == 1) == (t in (p, q))
        print(n, "ordered", count(n), "Liouville", tuple((-1)**len(factors(n-t)) for t in SOURCES))
    rows = {
        ZERO: ((71, 320303), (197, 241, 479), (61, 73, 5107)),
        DIAGONAL: ((23, 988763), (b,), (31, 271, 2707)),
        PAIR: ((47, 483863), (c,), (b,)),
    }
    assert DIAGONAL == 2*b and PAIR == b+c and ZERO not in sums
    for n, line in rows.items():
        assert all(prod(f) == n-p and f == factors(n-p) and all(prime(x) for x in f)
                   and min(f)**6 > n for p, f in zip(SOURCES, line))
        assert observation(n, 22) == (2, ((a, 1, 1, (1,)), (b, -1, -1, (1,)), (c, -1, -1, (1,))))
    assert [count(n) for n in rows] == [0, 1, 2]
    # Exhaust actual even centers, with no free flipping of a reflected label.
    for d in range(1, 48):
        classes = {}
        for n in centers:
            classes.setdefault(observation(n, d), set()).add(n)
        spread = max(max(map(count, group))-min(map(count, group)) for group in classes.values())
        assert spread == (2 if d < 47 else 0)
        fiber = classes[observation(ZERO, d)]
        expected = {ZERO}
        if d < 47:
            expected.add(PAIR)
        if d < 23:
            expected.add(DIAGONAL)
        if d < 13:
            expected.add(45482990)
        assert fiber == expected
        if d in (12, 22, 23, 47):
            print("cutoff", d, "fiber", sorted(fiber), "ordered counts", sorted({count(n) for n in fiber}))
        if d == 22:
            assert {count(n) for n in fiber} == {0, 1, 2}
            assert max(abs(count(n)-1) for n in fiber) == 1


if __name__ == "__main__":
    check()
