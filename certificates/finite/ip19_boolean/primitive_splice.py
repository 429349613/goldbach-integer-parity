"""Finite primitive replacements from pairs of deleted primes. No external data."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import isqrt

TARGETS = 194, 554, 4058
FIRST = TARGETS[0]
MODULI = 1, 2, 3, 4, 6, 12
PRIMES = {n for n in range(2, TARGETS[-1]) if all(n % d for d in range(2, isqrt(n)+1))}


def endpoints(n):
    return {p for p in PRIMES if n-p in PRIMES}


def products(D, n):
    return {p*q for p, q in combinations(D, 2) if p*q < n}


def prefix(D, C, q):
    """Maximum absolute discrepancy over every class and every integer prefix."""
    seen = Counter()
    best = 0
    for t in sorted(D | C):
        seen[t % q] += 1 if t in D else -1
        best = max(best, abs(seen[t % q]))
    return best


def verify(targets, D, C, mixed=True):
    n = targets[-1]
    P = {p for p in PRIMES if p < n}
    assert D <= P and C <= products(D, n)
    A = (P-D) | C
    assert len(A) == len(P) and not any(y % x == 0 for x in A for y in A if x < y)
    for t in targets:
        assert sum(a < t for a in A) == sum(p < t for p in P)
        assert all(t-a not in A for a in A)
        if mixed:
            assert all(t-a not in PRIMES for a in A)
    return A


def old_masks(targets, expect_caps):
    """All first-block deletion choices that can generate an old product."""
    must = {p for t in targets for p in endpoints(t) if p < FIRST}
    # Any extra prime p>=97 has 2*p>=194. Dropping such a deletion
    # leaves every old product available and only reduces the old demand.
    opt = sorted(p for p in PRIMES-must if 2*p < FIRST)
    bit = {p: 1 << i for i, p in enumerate(opt)}
    edges = []
    for p, q in combinations(must | set(opt), 2):
        c = p*q
        if c < FIRST and 2*c != FIRST and all(t-c not in PRIMES for t in targets):
            edges.append((bit.get(p, 0) | bit.get(q, 0), min(c, FIRST-c), c))
    caps = [0]*len(expect_caps)
    mandatory = (1 << len(opt))-1
    best, best_masks, feasible, parity = FIRST, [], 0, FIRST
    for mask in range(1 << len(opt)):
        k = mask.bit_count()
        orbits = {r for need, r, _ in edges if need & mask == need}
        if k < len(caps):
            caps[k] = max(caps[k], len(orbits))
        budget = k+len(must)
        if len(orbits) < budget:
            continue
        feasible += 1
        mandatory &= mask
        odd_deleted = budget-int(bool(mask & bit[2]))
        parity = min(parity, odd_deleted-sum(r % 2 for r in orbits))
        if budget < best:
            best, best_masks = budget, []
        if budget == best:
            best_masks.append(mask)
    assert caps == expect_caps and all(v < len(must)+i for i, v in enumerate(caps[:-1]))
    assert best == len(must)+len(caps)-1
    print(f"targets={targets}, forced old PP={len(must)}, capacities={caps}, minimum={best}")
    def unpack(mask):
        return must | {p for p in opt if mask & bit[p]}
    return [unpack(m) for m in best_masks], unpack(mandatory), feasible, parity


def fillings(D, n, targets, lo=1, previous=()):
    """Actual candidate products in a new block, grouped by reflection orbit."""
    by = defaultdict(list)
    for c in sorted(products(D, n)):
        if lo < c and 2*c != n and all(t-c not in PRIMES and t-c not in previous
                                       for t in targets):
            by[min(c, n-c)].append(c)
    return list(by.values())


def first_block():
    # With A+A only, seven deletions must come from the original PP pairs.
    n = FIRST
    pp = endpoints(n)
    assert len(pp) == 13 and n//2 in pp
    assert all(len(products(set(d), n)) < 7 for d in combinations(pp, 7))
    cheap = {2} | {p for p in pp if 2*p <= n}
    cheap_c = {6, 26, 39, 62, 74, 86, 129, 134}
    A = verify((n,), cheap, cheap_c, mixed=False)
    assert len(cheap) == 8 and any(n-a in PRIMES for a in A)

    opts, _, count, parity = old_masks((n,), [2, 8, 11, 13, 16, 18])
    assert len(opts) == 5 and count == 29184 and parity == 9
    solutions = []
    for D in opts:
        for groups in combinations(fillings(D, n, (n,)), len(D)):
            for selection in product(*groups):
                C = set(selection)
                A = verify((n,), D, C)
                assert 139 in A and n not in A
                solutions.append((D, C, A))
    assert len(solutions) == 28
    errors = [tuple(prefix(d, c, q) for q in MODULI) for d, c, _ in solutions]
    best = tuple(map(min, zip(*errors)))
    assert best == (4, 9, 8, 9, 11, 7) and best in errors
    assert min(sum(t % 2 for t in d)-sum(t % 2 for t in c) for d, c, _ in solutions) == 9
    print(f"Old optimum: {len(opts)} deletion sets, {len(solutions)} tables, prefix minima {best}")
    return solutions


def extend(targets, D, C):
    for left, n in zip(targets, targets[1:]):
        extra = {p for p in endpoints(n) if p >= left}
        by = fillings(D | extra, n, targets, left, C)
        assert len(by) >= len(extra)
        D = D | extra
        C = C | {slot[0] for slot in by[:len(extra)]}
    verify(targets, D, C)
    return len(D)


def joint(solutions):
    compatible = []
    for n in range(FIRST+2, 555, 2):
        if n//2 not in PRIMES:
            continue
        compatible = [(D, C) for D, C, A in solutions
                      if all(n-s not in PRIMES and n-s not in A for s in A)]
        if compatible:
            break
    assert n == 554 and len(compatible) == 4
    assert len({p for p in endpoints(554) if p >= 194}) == 14
    assert all(extend((194, 554), D, C) == 32 for D, C in compatible)
    assert 4058-139 in PRIMES
    D = endpoints(FIRST) | {2, 5, 7, 11, 17, 19, 139}
    choices, _, _, _ = old_masks((194, 4058), [0, 7, 12, 16, 18, 20])
    assert D in choices
    C = {slot[0] for slot in fillings(D, FIRST, (194, 4058))[:len(D)]}
    assert len({p for p in endpoints(4058) if p >= 194}) == 80
    assert extend((194, 4058), D, C) == 100

    choices, forced, count, _ = old_masks(TARGETS, [0, 7, 12, 15, 17, 19, 21])
    assert len(choices) == 1 and count == 2048
    assert {p for p in PRIMES if p <= 23} <= forced
    early = products({p for p in PRIMES if p < 24}, 24)
    assert early == {6, 10, 14, 15, 21, 22}
    low = {c for c in early if all(t-c not in PRIMES for t in TARGETS)}
    assert low == {6, 10, 14, 22}
    must = set().union(*(endpoints(n) for n in TARGETS))
    assert [sum(p < t for p in must) for t in TARGETS] == [15, 34, 105]
    D = must | {2, 5, 11, 17, 19, 23}
    assert {p for p in D if p < FIRST} == choices[0]
    C = {
        6, 10, 14, 22, 26, 34, 35, 38, 46, 62, 65, 74, 77, 86, 95, 119, 134, 143, 155, 161, 185,
        209, 215, 221, 254, 259, 278, 299, 301, 302, 314, 335, 362, 382, 407, 422, 437, 469, 527, 542,
        566, 573, 626, 629, 633, 731, 746, 755, 785, 794, 831, 905, 955, 993, 998, 1046, 1055, 1082,
        1094, 1191, 1202, 1333, 1337, 1385, 1415, 1649, 1727, 1754, 1793, 1803, 1963, 2119, 2217,
        2285, 2321, 2342, 2435, 2443, 2669, 2705, 2735, 2771, 2869, 2899, 2991, 3047, 3063, 3077,
        3097, 3113, 3133, 3197, 3242, 3338, 3409, 3443, 3473, 3493, 3494, 3513, 3523, 3578, 3587,
        3641, 3695, 3749, 3755, 3935, 3937, 4009, 4037,
    }
    A = verify(TARGETS, D, C)
    assert [sum(p < n for p in D) for n in TARGETS] == [21, 40, 111]
    assert [sum(p < n for p in A) for n in TARGETS] == [44, 101, 560]
    assert prefix(D, C, 1) == 5 == 9-len(low)
    print("Joint minima at 194,554,4058: 21,40,111 deletions, maximum prefix error 5.")


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    assert all(n//2 in PRIMES for n in TARGETS)
    assert [len(endpoints(n)) for n in TARGETS] == [13, 21, 87]
    joint(first_block())


if __name__ == "__main__":
    check()
