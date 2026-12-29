"""Exact D-part probabilities through degree two for a single ordinary witness."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import gcd, lcm, prod
from pathlib import Path
from runpy import run_path


def series(x):
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    lo = 2*sum(z**j/j for j in range(1, 24, 2))
    return lo, lo+2*z**25/(25*(1-z*z))


def logs(x):
    j = 0
    while x >= 2:
        j += 1
        x /= 2
    return [j*a+b for a, b in zip(series(Q(2)), series(x))]


def avoid(moduli):
    # Inclusion-exclusion with equal least common multiples combined.
    terms = {1: 1}
    for d in moduli:
        for x, c in tuple(terms.items()):
            y = lcm(d, x)
            terms[y] = terms.get(y, 0)-c
    return sum(Q(c, x) for x, c in terms.items())


def check():
    source = run_path(str(Path(__file__).with_name("reflection.py")))
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    n, budget, limit = 144, 1728, 100000
    assert budget**2 == n**3
    prime = source["sieve"](limit)
    _, _, pairs, initial = source["optimum"](n, prime)
    V = {v for _, v in pairs}
    D = [p for p in range(2, n) if prime[p] and prime[n-p]]
    assert len(D) == 22 and all(n-p in D for p in D)
    assert V == {37, 41, 65, 71}
    # Add all allowed primes, all allowed odd numbers below M, then the
    # entire interval [N,K/2]. Only composite generators count toward K.
    small = initial | {u for u in range(3, n//2, 2) if not prime[n-u]}
    A = small | {u for u in range(2, limit+1) if prime[u] and u not in D}
    A.update(range(n, budget//2+1))
    assert all(a >= n or (n-a not in A and not prime[n-a]) for a in A)
    C = {a for a in A if not prime[a]}
    assert len(C) == 627 < budget
    reach = bytearray(limit+1)
    reach[1] = 1
    for a in A:
        for x in range(1, limit//a+1):
            if reach[x]:
                reach[a*x] = 1
    assert {t for t in range(1, n//2) if not reach[2*t]} == V

    def split(x):
        d = 1
        for p in D:
            while x % p == 0:
                x //= p
                d *= p
        return d, x

    parts = {p: (p,) for p in D}
    parts.update({p*q: (p, q) for p, q in combinations_with_replacement(D, 2)})
    extension = {d: set() for d in parts}
    for a in C:
        d, t = split(a)
        if d in parts:
            extension[d].add(t)
    rules = {}
    for d, labels in parts.items():
        extra = extension[d].copy()
        if len(labels) == 2:
            p, q = labels
            extra |= {x*y for x in extension[p] for y in extension[q]}
        raw = {z//gcd(z, 2) for z in extra}
        rules[d] = {x for x in raw if not any(y < x and x % y == 0 for y in raw)}
    for t in range(1, limit//2+1):
        d, u = split(t)
        if d in rules:
            assert bool(reach[2*t]) == any(u % x == 0 for x in rules[d])
    scale = prod(Q(p-1, p) for p in D)
    missed = {d: scale*avoid(rules[d])/d for d in parts}
    assert {p for p in D if missed[p]} == V.intersection(D)
    tail = [(p, q) for p, q in combinations(D, 2) if p*q > budget]
    assert len(tail) == 156
    for p, q in tail:
        if p not in V and q not in V:
            assert 2 in rules[p*q]
            usable = {r for r in range(2, budget//(2*p)+1)
                      if prime[r] and r not in D and p*r in A}
            assert 2 in usable
            assert missed[p*q] <= scale*prod(Q(r-1, r) for r in usable)/(p*q)
    raw = sum(Q(1, p*q) for p, q in tail)
    L = {p: logs(Q(budget, p)) for p in D}
    sums = [sum(Q(1, p*q)/L[p][i] for p, q in tail) for i in (1, 0)]
    left = sum(missed[v] for v in V)
    right = sum(missed[p*q] for p, q in tail)
    combined = sum(missed.values())
    remaining = 1-scale*(1+sum(Q(1, d) for d in parts))
    values = [sum(Q(1, v) for v in V), raw, *sums, left, right, combined, combined+remaining]
    bounds = [80886393, 32179456, 8781603, 8781603, 10202411, 5442096, 19902031, 81530284]
    assert all(b < x*10**9 < b+1 for b, x in zip(bounds, values))
    assert len(missed) == 275 and sum(v > 0 for v in missed.values()) == 204
    assert rules[37*71] == {6, 8, 9, 22, 33, 38, 46, 57, 69, 121, 209, 253}
    print("144: 22 deleted primes, 156 distinct pairs above 1728, 627 composites in the witness.")
    print("Numerators of strict lower bounds in billionths", bounds)
    print("Direct closure verified through 100000. The witness is not assumed budget-optimal.")


if __name__ == "__main__":
    check()
