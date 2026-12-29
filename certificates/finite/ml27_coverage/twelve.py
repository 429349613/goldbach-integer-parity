"""Exact lower certificates and direct closure checks for the center N=12."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod

N = 12
D = {5, 7}
BASE = {20, 14, 25, 49, 35}
C = Q(4, 5)*Q(6, 7)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def local_cost(flags, j, k, F):
    # Six indicators: 20,14,25,49,35 and some pure odd power of 5 >=125.
    a, b, c, d, e, f = flags
    only5 = Q(1, 10)+Q(1-a, 10)+Q(1-c, 50)+Q(1-f, 240)
    only7 = Q(1-b, 7)+Q(1-d, 98)
    both = Q(1-e, 70)
    return C*(F[j]*only5+F[k]*only7+F[j+k]*both)


def lower(F):
    assert C == Q(24, 35)
    assert Q(1, 2*5**3)/(1-Q(1, 25)) == Q(1, 240)
    for K in range(6, 13):
        values = []
        for flags in product((0, 1), repeat=6):
            free = K-sum(flags)
            for j in range(free+1):
                values.append(local_cost(flags, j, free-j, F))
        target = F[K-5]/14 if K < 12 else Q(12, 175)*F[K-6]
        assert min(values) == target
    # Uniform estimate for K>=12. Each missing flag adds at least 1/250.
    for flags in product((0, 1), repeat=6):
        d = 6-sum(flags)
        assert local_cost(flags, 0, 0, F)/C >= Q(1, 10)+Q(d, 250)
        assert (Q(1)+Q(d, 25))*Q(28, 29)**d >= 1


def direct(free, F, K):
    m = K-5 if K < 12 else K-6
    auxiliary = free[:m]
    added = BASE | {5*r for r in auxiliary}
    if K >= 12:
        added.add(125)
    assert len(added) == K and all(x >= N and not prime(x) for x in added)
    limit = 30000
    A = {2} | {p for p in free if p <= limit} | added
    ok = bytearray(limit+1)
    ok[1] = 1
    for a in A:
        assert a >= N or (N-a not in A and not prime(N-a))
        for t in range(1, limit//a+1):
            if ok[t]:
                ok[a*t] = 1
    for n in range(1, limit//2+1):
        t, e = n, 0
        while t % 5 == 0:
            t //= 5
            e += 1
        expected = (e == 1 if K >= 12 else e % 2 == 1)
        expected &= all(t % r for r in [2, 7, *auxiliary])
        assert (not ok[2*n]) == expected
    exponent_mass = Q(1, 5) if K >= 12 else Q(1, 5)/(1-Q(1, 25))
    density = C*exponent_mass*F[m]/2
    assert density == (F[m]/14 if K < 12 else Q(12, 175)*F[m])
    if K in (6, 11, 12, 13):
        print("K", K, "density", density)


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    assert {x for x in range(2, N) if prime(x) and prime(N-x)} == D
    free = [p for p in range(3, 30001, 2) if p not in D and prime(p)]
    assert free[:7] == [3, 11, 13, 17, 19, 23, 29]
    F = [prod(Q(r-1, r) for r in free[:i]) for i in range(16)]
    lower(F)
    for K in range(6, 19):
        direct(free, F, K)
    print("Lower-bound arithmetic checked. Direct closures through 30000 for K=6..18.")


if __name__ == "__main__":
    check()
