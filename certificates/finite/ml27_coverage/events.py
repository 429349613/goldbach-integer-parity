"""Boolean inversion of reciprocal events. Finite examples do not estimate the tail."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt


LO, HI, TOP = Q(5, 21), Q(4, 15), Q(11, 40)


def prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x)+1))


def parts(S):
    for k in range(len(S)+1):
        for U in combinations(S, k):
            yield frozenset(U)


def admissible(S):
    return all(len({p % ell for p in S}) < ell for ell in S if ell <= len(S))


def weight(S):
    return sum((Q(1, 2*p) for p in S), Q(0))


def coefficient(S, level):
    return sum((-1)**(len(S)-len(U)) for U in parts(S) if weight(U) >= level)


def support(level, order):
    # Enumerate all inclusion-minimal admissible triggers of size <=order.
    minimal = []

    def visit(S, start, total):
        if total >= level:
            minimal.append(S)
            return
        limit = (order-len(S))//(2*(level-total))
        for p in range(start, limit+1, 2):
            if prime(p) and admissible(S | {p}):
                visit(S | {p}, p+2, total+Q(1, 2*p))

    visit(frozenset(), 3, Q(0))
    # Union of events via f <- f + g - fg. Supersets of discarded terms
    # cannot have lower degree or recover admissibility.
    C = Counter()
    for S in minimal:
        change = Counter({S: 1})
        for T, v in C.items():
            if len(S | T) <= order and admissible(S | T):
                change[S | T] -= v
        C.update(change)
    assert all(v == coefficient(S, level) for S, v in C.items())
    return {S: v for S, v in C.items() if v}


def finite_tables():
    labels = tuple(p for p in range(3, 24) if prime(p))
    families = list(parts(labels))
    truth = {S: weight(S) for S in families}
    samples = Counter(frozenset(p for p in labels if prime(n-p)) for n in range(4096, 8192, 2))
    assert all(admissible(S) for S in samples)
    counts = {LO: [135, 156, 169, 166], HI: [71, 99, 99, 102], TOP: [0, 96, 75, 77]}
    shape = {LO: ({(2, 1): 2, (3, 1): 1, (4, 1): 25, (4, -1): 1}, 113),
             HI: ({(2, 1): 1, (3, 1): 1, (4, 1): 20}, 211),
             TOP: ({(3, 1): 9, (4, 1): 58, (4, -1): 28}, 383)}
    assert len(labels) == 8 and len(families) == 256
    tables = []
    for level in (LO, HI, TOP):
        small = support(level, 4)
        assert (Counter((len(S), v) for S, v in small.items()), max(map(max, small))) == shape[level]
        if level == LO:
            assert small[frozenset((3, 5, 11, 17))] == -1
        C = {S: coefficient(S, level) for S in families}
        for S in families:
            assert sum(C[T] for T in parts(S)) == (truth[S] >= level)
            if len(S) <= 4 and admissible(S):
                assert C[S] == small.get(S, 0)
        actual = sum(c for S, c in samples.items() if truth[S] >= level)
        sums = [sum(v*c for S, v in C.items() if v and len(S) <= r
                    for F, c in samples.items() if S <= F) for r in (2, 3, 4, 8)]
        assert sums[-1] == actual and sums == counts[level]
        print(level, "finite triggers", actual, "degree 2, 3, 4, 8", sums)
        tables.append({S: v for S, v in small.items() if len(S) <= 2})
    for a, b, p in zip(tables, tables[1:], (7, 5)):
        diff = {S: a.get(S, 0)-b.get(S, 0) for S in a.keys() | b.keys()}
        assert {S: v for S, v in diff.items() if v} == {frozenset((3, p)): 1}
        low, high = (LO, HI) if p == 7 else (HI, TOP)
        band = {S for S in samples if low <= truth[S] < high}
        shifted = {S for S in samples if {3, p} <= S}
        row = tuple(sum(samples[S] for S in part) for part in (band, shifted, band & shifted))
        assert row == ((64, 64, 36) if p == 7 else (25, 71, 24))
        print("Shift pair", 3, p, "band, shift, intersection", row)
    assert not tables[-1]


def examples():
    # Special integer centers with exact E = J-H-1_{M prime}/2.
    for n, expected, e in [(16, {3, 5}, -1), (20, {3, 7}, -1),
                           (166, {3, 17, 29, 53, 59}, Q(7, 2))]:
        m = n//2
        candidates = {x for x in range(3, m, 2)
                      if all(prime(n-d) for d in range(3, x, 2) if x % d == 0)}
        B = {1} | {x for x in candidates if prime(n-x)}
        D = {x for x in B if prime(x)}
        h = sum(x <= m-x and m-x in B for x in B)
        assert D == expected
        assert sum(not prime(x) for x in candidates)-h-Q(int(prime(m)), 2) == e
        if n < 166:
            assert e < 0 and weight(D) == (HI if n == 16 else LO)
        else:
            # S(166) <= (3/2)(82/81), log 166 > 7 log 2 > 14/3.
            assert prime(83) and 2*83 == n > 2**7
            assert weight(D) == Q(2138785, 9249666) < LO
            assert e*Q(14, 3)**2/(n*Q(41, 27)) == Q(1029, 3403) > HI
    print("Reciprocal and normalized events differ at N=16, 20 and 166.")


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    finite_tables()
    examples()


if __name__ == "__main__":
    check()
