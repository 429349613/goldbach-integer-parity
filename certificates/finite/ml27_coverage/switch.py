"""Nine real centers with the same three reflected prime sources."""
from functools import lru_cache
from itertools import combinations
from math import isqrt, lcm, prod

P = (542164163, 542164127, 542164109)
H = (0, 36, 54)
Y = 145
ODD = range(1, Y+1, 2)
SCALE = prod(P)*lcm(*ODD)


@lru_cache(None)
def prime(n):
    return n >= 2 and (n == 2 or (n % 2 == 1 and all(n % d for d in range(3, isqrt(n)+1, 2))))


def subsets(S):
    for j in range(len(S)+1):
        yield from combinations(S, j)


def low_table(n):
    J = {u for u in ODD if prime(n-u)}
    allowed = {u for u in ODD if u > 1 and u not in J}
    stock = allowed | {2*d for d in range(1, Y+1)}
    assert all(n-g not in stock and not prime(n-g) for g in stock)
    ok = bytearray(2*Y+1)
    ok[1] = 1
    for g in stock:
        for x in range(1, 2*Y//g+1):
            if ok[x]:
                ok[g*x] = 1
    assert all(ok[2::2])
    return J, {u for u in ODD if not ok[u]}, stock, ok


def physical(n, stock, ok, high):
    A = stock | high
    assert all(g >= n or (n-g not in A and not prime(n-g)) for g in high)
    # Every target has exactly one factor p. The other factors are small.
    total = 0
    for p in P:
        generators = [g for g in high if g % p == 0]
        for u in ODD:
            x = 2*p*u
            if not any(x % g == 0 and ok[x//g] for g in generators):
                total += SCALE//(p*u)
    return total


def optimize(n, U, stock, ok, star):
    banned = {p for p in P if prime(n-p)}
    free = set(P)-banned
    assert min(P) > n//2 and min(P) > 2*Y
    active = sorted({r for r in ODD if prime(r) and any(u % r == 0 for u in U)})
    # While a direct 2*p is absent its target u=1 alone is more valuable
    # than the maximum possible gain of any one nondirect purchase.
    gain = max(sum(SCALE//(min(P)*u) for u in ODD if u % r == 0)
               for r in ODD if prime(r))
    assert gain < SCALE//max(P)
    for p in banned:
        direct = {u for u in ODD if ok[u]}
        for h in range(3, 2*Y+1):
            hit = {u for u in ODD if 2*u % h == 0 and ok[2*u//h]}
            assert sum(SCALE//(p*u) for u in hit) <= gain
            extra = hit-direct
            assert not extra or any(all(u % r == 0 for u in extra) for r in active)
    # Test all direct slots before the auxiliary purchases.
    high = free.copy()
    row_loss = {p: sum(SCALE//(p*u) for u in ODD) for p in banned}
    assert physical(n, stock, ok, high) == sum(row_loss.values())
    for p in sorted(banned):
        high.add(2*p)
        row_loss[p] = sum(SCALE//(p*u) for u in U)
        assert physical(n, stock, ok, high) == sum(row_loss.values())
    # All useful auxiliary edges are legal p*r. Compare exact closure to
    # divisor support, including the star where one label covers three u.
    edges = [(p, r) for p in sorted(banned) for r in active]
    best = [None]*(len(edges)+1)
    for selection in subsets(edges):
        purchased = {p*r for p, r in selection}
        assert len(purchased) == len(selection) and all(g > n for g in purchased)
        cost = physical(n, stock, ok, high | purchased)
        predicted = sum(SCALE//(p*u) for p in banned for u in U
                        if not any(p == q and u % r == 0 for q, r in selection))
        assert cost == predicted
        k = len(selection)
        if best[k] is None or cost < best[k]:
            best[k] = cost
    if star:
        assert banned == {P[0]} and active == [3, 13, 19]
        assert best[0] > 0 and best[1:] == [0, 0, 0]
        assert physical(n, stock, ok, high | {3*P[0]}) == 0
    else:
        assert len(banned) == len(U) and set(active) == U
        ordered = sorted(p*b for p in banned for b in U)
        assert best == [sum(SCALE//x for x in ordered[k:]) for k in range(len(ordered)+1)]
    return len(banned), best.index(0), 2**len(edges)


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    assert tuple(P[0]-h for h in H) == P
    assert all(h % 9 == 0 and h % 6 == 0 for h in H)
    assert all(prime(1+(j-i)//3) for i, j in combinations(H, 2))
    assert [p for p in range(P[0]+3-Y, P[0]+91) if prime(p)] == list(reversed(P))
    # Rescan low shifts in a single class, recording the first for each mask.
    factors = {p*q: (p, q) for p, q in combinations([r for r in ODD if prime(r)], 2)}
    first = {}
    for z in range(3, 92, 4):
        slots = [z+h for h in H]
        if all(prime(u) or (u in factors and max(factors[u]) < z) for u in slots):
            first.setdefault(sum(int(prime(u)) << i for i, u in enumerate(slots)), z)
    assert tuple(first[i] for i in range(8)) == (87, 79, 91, 23, 55, 19, 35, 7)
    cases = 0
    for mask in range(9):
        star = mask == 8
        z = 3 if star else first[mask]
        n = P[0]+z
        assert n % 4 == 2
        J, U, stock, ok = low_table(n)
        assert J == {z+h for h in H} == {n-p for p in P}
        if star:
            assert J == U == {3, 39, 57}
        else:
            assert U == {z+h for i, h in enumerate(H) if mask >> i & 1}
            for u in J-U:
                p, q = factors[u]
                assert p < q < z and p in stock and q in stock and ok[u]
        rows, extra, samples = optimize(n, U, stock, ok, star)
        assert (rows, extra) == ((1, 1) if star else (mask.bit_count(), mask.bit_count()**2))
        cases += samples
        print("star" if star else mask, n, sorted(J), sorted(U), "first and additional", rows, extra)
    assert cases == 575
    print("Same 3 sources, 8 ordinary masks and 1 star, 575 auxiliary subsets.")


if __name__ == "__main__":
    check()
