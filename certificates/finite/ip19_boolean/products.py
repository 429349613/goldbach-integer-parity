"""Multiplicative coverage under finite changes of the primes. No external data."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import gcd, isqrt, lcm, prod


def retained(limit, deleted):
    return {p for p in range(2, limit+1) if p not in deleted
            and all(p % d for d in range(2, isqrt(p)+1))}


def closure(limit, generators):
    # Increasing n permits any multiplicity of the current generator.
    reachable = bytearray(limit+1)
    reachable[1] = 1
    for g in sorted(generators):
        for n in range(1, limit//g+1):
            if reachable[n]:
                reachable[g*n] = 1
    return reachable


def subsets(items):
    for k in range(len(items)+1):
        yield from combinations(items, k)


def holes():
    p = 7
    base = retained(2*p*210, {p})
    for selected in subsets((6, 10, 15)):
        edits = {p**2, p**3} | {2*p*h for h in selected}
        moduli = {g//gcd(2*p, g) for g in edits}
        minimal = {d for d in moduli if not any(d != e and d % e == 0 for e in moduli)}
        assert minimal == {p, *selected}
        period = lcm(*minimal)
        reachable = closure(2*p*period, base | edits)
        direct = 0
        for t in range(1, period+1):
            missed = not reachable[2*p*t]
            assert missed == all(t % d for d in minimal)
            direct += missed
        exact = sum((-1)**len(J)*Q(1, lcm(*J)) for J in subsets(sorted(minimal)))
        lower = prod(Q(h-1, h) for h in minimal)
        assert 0 < lower <= exact == Q(direct, period)
        if len(selected) == 3:
            assert (direct, period, exact, lower) == (132, 210, Q(22, 35), Q(3, 5))
    # The product bound need not hold for a truncated first period.
    reachable = closure(8*p, base | {p**2, p**3, 4*p, 6*p})
    missed = [t for t in range(1, 5) if not reachable[2*p*t]]
    assert missed == [1] and Q(1, 4) < prod(Q(h-1, h) for h in (2, 3, 7)) == Q(2, 7)
    print("8 period checks. For 6,7,10,15 the hole density in t is 132/210 > 3/5.")


def powers():
    p = 3
    limit = 2*p**6
    base = retained(limit, {p}) | {2*p}
    for exponents in subsets(range(2, 7)):
        accessible = closure(limit, base | {p**k for k in exponents})
        assert all(accessible[2::2]) == (2 in exponents)
        assert bool(accessible[2*p*p]) == (2 in exponents)
    print("32 choices of pure powers, deletion of 3 with 6 added. Powers alone suffice iff 9 is included.")


def pairs():
    D = (3, 5, 7, 11)
    limit = 2*max(D)**3
    base = retained(limit, D) | {2*r for r in D}
    counts = Counter()
    pairs = list(combinations_with_replacement(D, 2))
    for doubled in subsets(pairs):
        G = set(doubled)
        edits = {(2 if (r, s) in G else 1)*r*s for r, s in pairs}
        assert len(edits) == 10 and edits.isdisjoint(base)
        ok = closure(limit, base | edits)
        assert all(ok[2*r*s] for r, s in pairs)
        loops = any((r, r) in G for r in D)
        triangles = any(set(combinations(T, 2)) <= G for T in combinations(D, 3))
        passes = all(ok[2*prod(T)] for T in combinations_with_replacement(D, 3))
        assert passes == (not loops and not triangles) == all(ok[2::2])
        if passes:
            counts[len(G)] += 1
    assert counts == {0: 1, 1: 6, 2: 15, 3: 16, 4: 3}
    print("1024 minimal pair choices, 41 pass through 2662. Minimum odd additions: 6.")


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    holes()
    powers()
    pairs()


if __name__ == "__main__":
    check()
