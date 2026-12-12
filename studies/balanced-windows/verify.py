"""Exact finite checks for balanced windows."""
from bisect import bisect_right
from fractions import Fraction as F
from itertools import combinations, pairwise
from math import isqrt, prod


def sieve(n):
    b = bytearray([1]) * (n + 1)
    b[:2] = bytes(2)
    for p in range(2, isqrt(n) + 1):
        if b[p]:
            b[p*p::p] = bytes((n-p*p)//p + 1)
    return [i for i, v in enumerate(b) if v]


def factors(n):
    while n % 2 == 0:
        n //= 2
    d = 3
    while d*d <= n:
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
        d += 2
    if n > 1:
        yield n


def s(n):
    return prod((F(p-1, p-2) for p in factors(n)), start=F(1))


def verify_factor(n):
    ff = list(factors(n))
    a = {p: F(2*p - 3, (p-2)**2) for p in ff}
    val = sum(prod((a[p] for p in c), start=F(1))
              for k in range(len(ff)+1) for c in combinations(ff,k))
    assert s(n)**2 == val


def window(P, N, H):
    arr = sorted(P)
    J = [p for p in arr if N <= 4*p and 3*p <= N]
    rr = [sum(m-p in P for p in J) for m in range(N+1, N+H+1)]
    for m,r in zip(range(N+1, N+H+1), rr):
        assert m % 2 == 0 or r == 0
    mirror = sum(bisect_right(arr,N+H-p)-bisect_right(arr,N-p) for p in J)
    assert mirror == sum(rr)
    even = [(r, r/s(m)) for m,r in zip(range(N+1,N+H+1),rr) if m%2==0]
    u = [v for _,v in even]
    E = sum((b-a)**2 for a,b in pairwise(u))
    assert (max(u)-min(u))**2 <= (len(u)-1)*E
    assert sum(rr)**2 <= sum(r>0 for r in rr) * sum(r*r for r in rr)
    return mirror, sum(r>0 for r in rr), min(r for r,_ in even)


def main():
    maximum = 66000
    primes = set(sieve(maximum))
    targets = []
    j = 2
    while (n := 2**(2**j)) <= maximum:
        targets.append(n)
        j += 1
    assert targets == [16, 256, 65536]
    deleted = set()
    for n in targets:
        d = {p for p in primes if 2*p >= n and n-p in primes}
        assert all(n//2 <= p < n for p in d)
        deleted |= d
        print("target", n, "removed larger endpoints", len(d))
    A = primes - deleted
    for n in targets:
        assert sum(n-p in A for p in A) == 0
    for n in range(2,1200,2):
        verify_factor(n)
    totals = []
    for n,h in ((10004,128),(40001,256),(65472,128)):
        res = (window(primes,n,h),window(A,n,h))
        print("N,H", n,h,"(mass, support, min even count):",res)
        totals.append(res)
    assert totals[-1][0][2] > 0 and totals[-1][1][2] == 0
    print("PASS: mirror count, parity, exact singular factor and energy, three targeted holes")


if __name__ == "__main__":
    main()
