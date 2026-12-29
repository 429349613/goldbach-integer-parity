"""Scan actual prime shifts, then verify the suffix rule and finite purchases."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import isqrt, prod


def sieve(limit):
    p = bytearray(b"\x01")*(limit+1)
    p[:2] = bytes(2)
    for d in range(2, isqrt(limit)+1):
        if p[d]:
            p[d*d::d] = bytes((limit-d*d)//d+1)
    return p


def small(n, M, Y, prime):
    J = {d for d in range(3, M+1, 2) if prime[n-d]}
    allowed = {d for d in range(3, Y+1, 2) if not prime[n-d]}
    ok = bytearray(Y+1)
    ok[1] = 1
    for g in allowed:
        for t in range(1, Y//g+1):
            if ok[t]:
                ok[g*t] = 1
    U = {d for d in range(3, Y+1, 2) if not ok[d]}
    return J, U, allowed


def purchases(n, Y, U, allowed, P, prime):
    # Cost counts extra purchases beyond the same fixed low stock and 2*p.
    m = len(U)
    assert len(P) == m and all(2*p > n and prime[p] and prime[n-p] for p in P)
    targets = sorted(p*b for p in P for b in U)
    assert len(set(targets)) == m*m and all(t > n for t in targets)
    stock = allowed | {2*d for d in range(1, Y+1)} | {2*p for p in P}
    assert all(g >= n or (n-g not in stock and not prime[n-g]) for g in stock)
    # The m x m products are all distinct. No target can be served
    # without buying its own p*b or 2*p*b since p and b are forbidden.
    scale = prod(P)*prod(U)
    residual = [sum(scale//t for t in targets)]
    for t in targets:
        residual.append(residual[-1]-scale//t)
    labels = sorted(U)
    w = [sum((Q(1, b) for b in labels[j:]), Q(0)) for j in range(m+1)]
    # Independent row allocations: every distribution, no prescribed order.
    best = [None]*(m*m+1)
    for counts in product(range(m+1), repeat=m):
        k = sum(counts)
        cost = sum((w[j]/p for p, j in zip(P, counts)), Q(0))
        best[k] = cost if best[k] is None else min(best[k], cost)
    assert all(Q(a, scale) == b for a, b in zip(residual, best))
    # All rows are so close that a complete block isolates exactly one label.
    row_sum = sum((Q(1, p) for p in P), Q(0))
    for j, b in enumerate(labels):
        assert best[j*m]-best[(j+1)*m] == row_sum/b

    for k in range(m*m+1):
        A = stock | set(targets[:k])

        @lru_cache(None)
        def covered(t):
            return t == 1 or any(t % g == 0 and covered(t//g) for g in A)

        for i, t in enumerate(targets):
            assert covered(2*t) == (i < k)
    return m*m+1


def scan(prime, a, d, k, M, Y, residue, expected):
    assert 0 < a < d and a+(k-1)*d == Y <= M and d <= M
    assert all(prime[a+i*d] for i in range(k))
    for ell in range(2, k+1):
        if prime[ell]:
            assert d % ell == 0 and len({i*d % ell for i in range(k)}) < ell
    # Every prime in the union of all reflection windows, including offset 1,
    # must be one of the base shifts. Record the first base for each mask.
    first = {}
    for n in range(2*M+k*d+1, max(expected)+1, 2):
        if n % d != residue:
            continue
        mask = sum(prime[n-i*d] << i for i in range(k))
        if sum(prime[n+a-k*d-M:n+a]) == mask.bit_count():
            first.setdefault(mask, n)
    assert len(first) == 2**k
    assert tuple(first[m] for m in range(2**k)) == expected
    checked, budgets = set(), 0
    for mask, n in first.items():
        levels = []
        for j in range(k+1):
            center = n+a-j*d
            assert center % 2 == 0 and 2*M < center and not prime[center-1]
            P = [n-i*d for i in range(j, k) if mask >> i & 1]
            predicted = {a+(i-j)*d for i in range(j, k) if mask >> i & 1}
            J, U, allowed = small(center, M, Y, prime)
            assert J == U == predicted == {center-p for p in P}
            assert all(p > M for p in P)
            budgets += purchases(center, Y, U, allowed, P, prime)
            levels.append(len(U))
            checked.add(center)
        assert set(levels) == set(range(mask.bit_count()+1))
    full = first[(1 << k)-1]
    print("a,d,k,M,Y", (a, d, k, M, Y), "masks", len(first),
          "distinct centers", len(checked), "row budgets", budgets)
    print("All hits:", full, "centers", [full+a-j*d for j in range(k+1)])


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    prime = sieve(156020)
    scan(prime, 5, 6, 4, 23, 23, 5,
         (19655, 19661, 19667, 44357, 18851, 8513, 22355, 1373,
          24299, 16319, 18965, 24677, 5999, 66809, 48035, 5399))
    scan(prime, 3, 4, 2, 49, 7, 3, (31455, 34123, 25527, 156011))


if __name__ == "__main__":
    check()
