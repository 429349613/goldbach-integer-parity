"""Exhaustive fixed-center exchanges. All offsets are relative to N/2."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import prod


@lru_cache(None)
def factors(n):
    d, out = 2, []
    while d*d <= n:
        while n % d == 0:
            out.append(d)
            n //= d
        d = 3 if d == 2 else d+2
    if n > 1:
        out.append(n)
    return tuple(out)


def squarefree(n):
    f = factors(n)
    return len(set(f)) == len(f)


def rows(offsets, modulus, degree):
    groups = defaultdict(list)
    for x in offsets:
        groups[x % modulus].append(x)
    return {a: tuple(sum(x**j for x in xs) for j in range(degree+1))
            for a, xs in groups.items()}


def tags(m, offsets, s, t, degree):
    return tuple(sum(x**j for x in offsets if (m+x) % s == 0 and (m-x) % t == 0)
                 for j in range(degree+1))


def case(m, radius, P, T, degree, expected):
    window = range(-radius, radius+1)
    assert tuple(x for x in window if len(factors(m+x)) == 1) == P
    assert sum(-x in P for x in P) == expected[0] > 0
    # All squarefree composites, even ones included. Exclude mixed sums
    # and the midpoint before enumeration, and opposite pairs afterwards.
    pool = [x for x in window if x and x not in P and -x not in P and squarefree(m+x)]
    size = len(P)
    goal = tuple(sum(x**j for x in P) for j in range(1, degree+2))
    counts = [0]*(degree+2)
    possible = []
    for A in combinations(pool, size):
        if any(-x in A for x in A):
            continue
        counts[0] += 1
        for j, target in enumerate(goal, 1):
            if sum(x**j for x in A) != target:
                break
            counts[j] += 1
            if j == degree:
                possible.append(A)
    assert (len(pool), counts) == expected[2:4]
    print("N", 2*m, "pool", len(pool), "through the next moment", counts)
    assert T in possible and counts[-1] == 0
    signed = [A for A in possible if all(squarefree(m+x) and len(factors(m+x)) % 2
                                          for y in A for x in (y, -y))]
    assert T in signed and len(signed) == (2 if 0 in P else 1)
    for x in P+T:
        for n in (m-x, m+x):
            f = factors(n)
            assert squarefree(n) and len(f) % 2 and prod(f) == n
            assert all(factors(p) == (p,) for p in f)
            if x in T:
                assert len(f) >= 3
    assert all(x+y for x in T for y in P+T)
    for j in range(degree+1):
        for i in range(j+1):
            assert sum((m+x)**i*(m-x)**(j-i) for x in P) == sum(
                (m+x)**i*(m-x)**(j-i) for x in T)
    # Independent congruence histograms, then moments in every single class.
    mods = [d for d in range(1, 2*radius+1) if rows(P, d, 0) == rows(T, d, 0)]
    detailed = [d for d in mods if rows(P, d, degree) == rows(T, d, degree)]
    # The moduli beyond the window length are injective here.
    def cutoff(a, b, k):
        return next(d-1 for d in range(2, 200)
                    if tags(m, P, d if a else 1, d if b else 1, k)
                    != tags(m, T, d if a else 1, d if b else 1, k))
    source, reflected = cutoff(True, False, 0), cutoff(False, True, 0)
    raw = min(source, reflected)
    weighted = min(cutoff(True, False, degree), cutoff(False, True, degree))
    for d, order in ((raw, 0), (weighted, degree)):
        assert all(tags(m, P, s, t, order) == tags(m, T, s, t, order)
                   for s in range(1, d+1) for t in range(1, d+1))
    # For the fully combined test all nonunit divisor rows vanish pointwise.
    assert all(min(factors(m+x)) > weighted and min(factors(m-x)) > weighted for x in P+T)
    assert (max(mods), max(detailed), source, reflected, raw, weighted) == expected[4:]
    print("moduli", mods, "class moments", detailed, "D source/reflected/raw joint/weighted",
          source, reflected, raw, weighted, "signed matches", signed)
    if expected[1]:
        sums = [x+y for x, y in combinations_with_replacement(P+T, 2)]
        assert len(sums) == len(set(sums)) == 21
    return possible


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    case(104128416, 25, (-23, 5, 23), (-25, 13, 17), 2,
         (2, True, 28, [2938, 48, 1, 0], 12, 2, 22, 30, 22, 22))
    A = case(73590281, 48, (-42, 0, 42), (-30, -18, 48), 2,
             (3, False, 56, [26856, 221, 2, 0], 30, 6, 6, 30, 6, 6))
    assert len(A) == 2 and set(A[0]) == {-x for x in A[1]}
    case(189198958, 75, (-51, -45, 51), (-75, -9, 39), 2,
         (2, True, 88, [106640, 483, 1, 0], 42, 6, 12, 12, 12, 6))
    case(559200669, 52, (-50, -32, 14, 32), (-52, -28, 10, 34), 3,
         (2, False, 57, [374311, 2051, 2, 2, 0], 42, 2, 16, 12, 12, 4))


if __name__ == "__main__":
    check()
