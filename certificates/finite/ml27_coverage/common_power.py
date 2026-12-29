"""Exact purchases for 2*b**j*q at one fixed deleted prime b."""
from functools import lru_cache
from fractions import Fraction as Q
from math import isqrt, prod


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))


def deleted(n):
    return {p for p in range(3, n, 2) if prime(p) and prime(n-p)}


def first(n, b, q=1):
    j = 2 if q == 1 else 1
    while prime(n-q*b**j):
        j += 1
    return j


def subset_cost(n, b, labels, low):
    # All legal shared even powers are compatible for n == 2 mod 4.
    assert n % 4 == 2 and labels
    k = first(n, b)
    top = k-1+low
    target = (1 << k)-1
    best = None
    for mask in range(1 << (top-1)):
        shared = [0]+[i for i in range(1, top) if mask & (1 << (i-1))]
        cost = len(shared)  # 0 is the free 2, but charge one pure b**k.
        for q in labels:
            # Even generators 2*b**i*q each serve one level. In particular
            # 2*q may also serve j=k via the shared b**k.
            options = {1 << i for i in range(k)}
            for j in range(1, top+1):
                if not prime(n-b**j*q):
                    options.add(sum(1 << (j+i-low) for i in shared if j+i <= top))
            dp = [k+1]*(target+1)
            dp[0] = 0
            for x in options:
                for y in range(target, -1, -1):
                    dp[y | x] = min(dp[y | x], dp[y]+1)
            cost += dp[target]
        if best is None or cost < best:
            best = cost
    return best


def verify(n, b, labels, low, k, added):
    D = deleted(n)
    assert b in D and labels <= D-{b}
    assert all(g > 1 and not prime(g) for g in added)
    assert all(n-g not in added and not prime(n-g) for g in added | {2})
    assert b**k in added and len(added) <= n

    @lru_cache(None)
    def covered(u):
        # The only available true prime dividing a target is 2.
        return u == 1 or (u % 2 == 0 and covered(u//2)) or any(
            u % g == 0 and covered(u//g) for g in added)

    for q in labels:
        for j in range(low, low+4*k):
            assert covered(2*b**j*q)


def witness(n, b, labels, low):
    k = first(n, b)
    top = k-1+low
    h = {q: first(n, b, q) for q in labels}
    assert sum(j == 1 for j in h.values()) >= top-1
    added = {b**k} | {2*b**i for i in range(1, top)}
    for q in labels:
        if low == 0:
            added.add(2*q)
        for j in range(1, min(h[q], top+1)):
            added.add(2*q*b**j)
        if h[q] <= top:
            added.add(q*b**h[q])
    assert len(added) == top+sum(1-low+min(j, top) for j in h.values())
    assert len(added) == subset_cost(n, b, labels, low)
    verify(n, b, labels, low, k, added)
    return added


def preserve(n, b, D):
    # Preserve the complete optimal prefix in these centers, where N/2
    # is odd. The shared block is deliberately taken at or above N.
    factors = sorted(D-{b})
    def products(x, start):
        yield x
        for i in range(start, len(factors)):
            y = x*factors[i]
            if y >= n:
                break
            yield from products(y, i)

    smooth = set(products(1, 0))
    k = 1
    while b**k < n:
        k += 1
    prefix, minimal = set(), set()
    for u in range(3, n//2, 2):
        if not any(u % g == 0 for g in minimal):
            if prime(n-u):
                prefix.add(2*u)
            else:
                minimal.add(u)
    prefix |= {u for u in minimal if not prime(u)}
    high = {2*u*b**j for u in smooth for j in range(k) if 2*u*b**j >= n}
    helper = {p*r for p in factors for r in range(3, (n//2-1)//p+1, 2)
              if prime(r) and not prime(n-p*r)}
    added = prefix | high | helper | {b**k}
    assert len(added) <= n and all(not prime(g) for g in added)
    assert all(n-g not in added and not prime(n-g) for g in added)
    allowed = {p for p in range(2, n) if prime(p) and p not in D}
    ok = bytearray(n)
    ok[1] = 1
    for g in prefix | allowed:
        for t in range(1, (n-1)//g+1):
            if ok[t]:
                ok[g*t] = 1
    assert all(ok[2::2])

    def covered(u, j):
        blocks, rem = divmod(j, k)
        target = 2*u*b**rem
        assert target*(b**k)**blocks == 2*u*b**j
        return (target in high) if target >= n else ok[target]

    assert all(covered(u, j) for u in smooth for j in range(3*k))
    row = (k, len(smooth), len(prefix), len(high), len(helper), len(helper-prefix), len(added))
    assert row == {34: (4, 8, 5, 26, 0, 0, 32), 470: (6, 38, 31, 195, 14, 10, 237),
                   3934: (8, 211, 125, 1488, 157, 98, 1712)}[n]
    if n == 3934:
        p, q = 11, 3929
        assert {p, q} <= D-{b} and p*q > n and b*p in helper
        for j in range(1, 3*k):
            assert covered(q, j-1) and b*p*(2*q*b**(j-1)) == 2*p*q*b**j
            assert covered(p, 0) and covered(q, j) and (2*p)*(2*q*b**j) == 2*p*q*(2*b**j)
    print(n, "prefix-preserving cost", len(added), "period", k, "small products", len(smooth))


def counterexamples():
    # No single placement is possible.
    assert {3, 7} <= deleted(44) and prime(44-21) and prime(44-42)
    # A level-one target conflicts with a level-zero target of another q.
    D = deleted(76)
    assert {3, 5, 23} <= D and prime(76-15) and 30+46 == 76
    added = {3**4} | {2*3**j*q for q in D-{3} for j in range(1, 5)}
    assert len(added) == 37
    verify(76, 3, D-{3}, 1, 4, added)
    # The common helper 2*b itself can conflict with 2*q. Rechoose it.
    D = deleted(16)
    assert {3, 5} <= D and 2*3+2*5 == 16
    added = {3**3} | {2*3**j*q for q in D-{3} for j in range(3)}
    assert len(added) == 10
    verify(16, 3, D-{3}, 0, 3, added)


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    b = 3
    for n, expected in [(34, (7, 2, 9, 13, 4, 56347537, 34471306)),
                        (470, (30, 6, 43, 71, 20, 23148973, 15185207)),
                        (3934, (114, 2, 130, 227, 73, 9637675, 5328982))]:
        D = deleted(n)
        labels = D-{b}
        preserve(n, b, D)
        positive = witness(n, b, labels, 1)
        including_zero = witness(n, b, labels, 0)
        tail = {q for q in labels if b*q > n}
        raw = sum(Q(1, b*q) for q in tail)
        mass = prod(Q(p-1, p) for p in D)*sum(Q(1, (b-1)*q) for q in tail)
        row = (len(D), first(n, b), len(positive), len(including_zero), len(tail),
               int(raw*10**9), int(mass*10**9))
        assert row == expected
        if n == 3934:
            assert len(witness(n, b, tail, 1)) == 75
            assert 16*len(including_zero) < n
        print(n, "D, period, cost j>=1, cost j>=0, tail size, floors at 1e9:", row)
    counterexamples()
    print("Common helper and cross-label reflection checks passed.")


if __name__ == "__main__":
    check()
