"""Exact finite optimization of multiplicative coverage with two forbidden sums."""
from itertools import product
from math import isqrt


def sieve(limit):
    p = bytearray(b"\x01")*(limit+1)
    p[:2] = b"\x00\x00"
    for d in range(2, isqrt(limit)+1):
        if p[d]:
            p[d*d::d] = bytes((limit-d*d)//d+1)
    return p


def optimum(n, p):
    q = n//2
    marked = bytearray(q)
    B, M = {1}, set()
    # Mark odd multiples of an allowed minimal odd generator.
    for x in range(3, q, 2):
        if marked[x]:
            continue
        if p[n-x]:
            B.add(x)
        else:
            M.add(x)
            for z in range(3*x, q, 2*x):
                marked[z] = 1
    pairs = sorted((u, q-u) for u in B if 2*u <= q and q-u in B)
    A = M | {2*x for x in B-{v for u, v in pairs}}
    assert len(A) == len(M)+len(B)-len(pairs)
    return B, M, pairs, A


def holes(n, A, p):
    # Directly compute the multiplicative closure, allowing repetition.
    ok = bytearray(n)
    ok[1] = 1
    for a in A:
        assert 2 <= a < n and not p[n-a] and n-a not in A
        for b in range(1, (n-1)//a+1):
            if ok[b]:
                ok[a*b] = 1
    return {2*i for i in range(1, n//2) if not ok[2*i]}


def brute(n, p):
    choices = [(None, n-1)]
    for x in range(2, n//2):
        choices.append((None, *(y for y in (x, n-x) if not p[n-y])))
    count, best = 0, (n, n)
    frontier = {}
    for row in product(*choices):
        A = set(row)-{None}
        h = len(holes(n, A, p))
        k = len(A)
        best = min(best, (h, k))
        entry = (h, -sum(p[a] for a in A))
        frontier[k] = min(frontier.get(k, entry), entry)
        count += 1
    if n >= 6:
        B, G, pairs, _ = optimum(n, p)
        forced = sum(p[x] and p[n-x] for x in range(2, n))
        cost = len(B)-1-len(pairs)+sum(not p[x] for x in G)
        last = n//2-1-(forced-p[n//2])//2
        first = len(B)+len(G)-len(pairs)
        assert set(k for k in frontier if frontier[k][0] == len(pairs)) == set(range(first, last+1))
        for k in range(first, last+1):
            assert -frontier[k][1] == min(sum(p[:n])-forced, k-cost)
    return count, best


def verify_witness(n, p, extend):
    B, M, pairs, A = optimum(n, p)
    misses = {2*v for u, v in pairs}
    assert holes(n, A, p) == misses
    assert (2 in A) == (n >= 6)
    assert (3 in A) == (n >= 8 and not p[n-3])
    if extend:
        # Fill unused reflection pairs to exactly pi(n). No new hole is created.
        target = sum(p[:n])
        assert len(A) <= target
        padded = A.copy()
        for y in range(2, n):
            if len(padded) == target:
                break
            if 2*y != n and not p[n-y] and n-y not in padded:
                padded.add(y)
        assert len(padded) == target and holes(n, padded, p) == misses
        # At this same size retain the greatest possible number of true primes.
        primes = {x for x in range(2, n) if p[x] and not p[n-x]}
        filled = A.copy()
        for x in sorted(primes):
            if len(filled) < target:
                filled.add(x)
        for x in sorted(padded-A):
            if len(filled) < target:
                filled.add(x)
        cost = len(B)-1-len(pairs)+sum(not p[x] for x in M)
        assert len(filled) == target and holes(n, filled, p) == misses
        assert sum(p[x] for x in filled) == min(len(primes), target-cost)
    return len(B), len(M), len(pairs), len(A)


def small_classes(n, p):
    # Use the defining divisor predicates, independent of the marking algorithm.
    B, M = {1}, set()
    for u in range(3, n//2, 2):
        if all(p[n-d] for d in range(3, u, 2) if u % d == 0):
            (B if p[n-u] else M).add(u)
    assert optimum(n, p)[:2] == (B, M)


def survey(p):
    # Bucket by n mod 12 and by whether one endpoint equals 1,
    # then by the number of composite endpoints among nonunits.
    bins = {r: [0]*5 for r in (0, 4, 8)}
    first = {}
    for n in range(8, 4097, 2):
        B, _, pairs, _ = optimum(n, p)
        if n <= 116:
            small_classes(n, p)
        assert not pairs or n % 4 == 0
        if n % 12:
            assert not pairs or p[n-3]
            assert all((u % 3 == 0) != (v % 3 == 0) for u, v in pairs)
        if n % 12 == 4:
            for u in B:
                t = u
                while t % 3 == 0:
                    t //= 3
                assert t == 1 or (p[t] and t % 3 == 2)
            assert all(p[v if u % 3 == 0 else u] for u, v in pairs)
        if p[n//2] and not p[n-3]:
            first.setdefault("2q retains 3", n)
        if n % 4 == 0 and n % 3 and p[n-3] and not pairs:
            first.setdefault("converse fails", n)
        if pairs:
            row = bins[n % 12]
            row[0] += 1
            types = [1 if u == 1 else 4-p[u]-p[v] for u, v in pairs]
            for i in types:
                row[i] += 1
            if 1 in types:
                first.setdefault("unit", n)
            if max(types) >= 3:
                first.setdefault("composite", n)
            if min(types) >= 3:
                first.setdefault("composites only", n)
            if 4 in types:
                first.setdefault("both composite", n)
    assert first == {"unit": 8, "composite": 40, "composites only": 76,
                     "both composite": 116, "2q retains 3": 38, "converse fails": 64}
    assert bins == {0: [336, 73, 1440, 830, 69], 4: [91, 0, 21, 173, 0],
                    8: [98, 11, 24, 144, 14]}
    print("Even centers from 8 to 4096. First examples:", first)
    print("Positive centers, then unit, two primes, one composite, two composites:", bins)


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    p = sieve(510510)
    count = 0
    for n in range(4, 31, 2):
        _, _, h, k = verify_witness(n, p, False)
        total, best = brute(n, p)
        count += total
        assert best == (h, k)
    assert count == 62398
    print("Admissible subsets for even centers 4 to 30:", count)
    for n, wanted in [(8, [(1, 3)]), (40, [(3, 17), (9, 11)]),
                      (76, [(9, 29), (15, 23)]), (116, [(1, 57), (9, 49)])]:
        assert optimum(n, p)[2] == wanted
        print(n, wanted, verify_witness(n, p, n > 8))
    survey(p)
    twice_primes = {194: (8, 19), 554: (13, 49), 4058: (48, 270), 390394: (1922, 17038)}
    primorials = {30: (4, 2), 210: (20, 7), 2310: (131, 86),
                  30030: (1018, 947), 510510: (10816, 14679)}
    assert all(p[n//2] for n in twice_primes)
    x = 6
    for n, factor in zip(primorials, [5, 7, 11, 13, 17]):
        x *= factor
        assert n == x
    for n, (b, m) in (twice_primes | primorials).items():
        assert verify_witness(n, p, True) == (b, m, 0, b+m)
        print(n, "no holes at both sizes", b+m, sum(p[:n]))


if __name__ == "__main__":
    check()
