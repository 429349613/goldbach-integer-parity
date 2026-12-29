"""Exact direct-purchase tails for products of distinct forced primes."""
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt, prod


def prime(x):
    return x >= 2 and all(x % a for a in range(2, isqrt(x)+1))


def costs(n):
    m = n//2
    D = {p for p in range(3, n, 2) if prime(p) and prime(n-p)}
    items = sorted(p*q for p, q in combinations(D, 2))
    compulsory = {u for u in items if u < m and prime(n-u)}
    blocked = {u for u in compulsory if u == m-1 or (m-u in compulsory and u > m-u)}
    extra = {u for u in compulsory if m-u in D}
    single = {4*p if p == m-1 or (m-p in D and p > m-p) else 2*p for p in D}
    return D, items, compulsory, blocked, extra, single


def large_ends(n):
    B = {x for x in range(1, n//2, 2)
         if all(prime(n-j) for j in range(3, x+1, 2) if x % j == 0)}
    return {v for v in B if 4*v > n and n//2-v in B}


def legal(n, g, taken):
    return n != 2*g and (g >= n or (not prime(n-g) and n-g not in taken))


def formula(n, items, compulsory, blocked, taken, scale):
    # Realize all prefixes simultaneously, with only the chosen pair labels.
    purchased = set(taken)
    current = sum(scale//u for u in items)
    tails = [current]
    for u in items:
        if u in blocked:
            continue
        g = 2*u if 2*u >= n or u in compulsory else u
        assert g not in purchased and legal(n, g, purchased)
        purchased.add(g)
        current -= scale//u
        tails.append(current)
    tails.extend([current]*len(blocked))
    return tails


def direct(n, items, taken, scale):
    # Independent optimization. Items are adjacent if their possible
    # placements conflict. Enumerate all placements in each component.
    options = {x: [g for g in (x, 2*x) if legal(n, g, taken)] for x in items}
    owner = {g: x for x, places in options.items() for g in places}
    rest = set(items)
    isolated, groups = [], []
    while rest:
        start = rest.pop()
        group = [start]
        for x in group:
            for g in options[x]:
                y = owner.get(n-g)
                if y in rest:
                    group.append(y)
                    rest.remove(y)
        if len(group) == 1:
            if options[start]:
                isolated.append(start)
            continue
        best = {0: 0}
        for row in product(*[[0]+options[x] for x in group]):
            selected = {g for g in row if g}
            if all(n-g not in selected for g in selected):
                value = sum(scale//owner[g] for g in selected)
                best[len(selected)] = max(best.get(len(selected), 0), value)
        groups.append(best)
    gains = [0]
    for x in sorted(isolated):
        gains.append(gains[-1]+scale//x)
    for choices in groups:
        gains = [max(gains[k-j]+v for j, v in choices.items() if 0 <= k-j < len(gains))
                 for k in range(len(gains)+max(choices))]
    total = sum(scale//u for u in items)
    return [total-gains[min(i, len(gains)-1)] for i in range(len(items)+1)]


def log_interval(x):
    assert x >= 1
    def series(t):
        z = (t-1)/(t+1)
        lo = 2*sum(z**j/j for j in range(1, 34, 2))
        return lo, lo+2*z**35/(35*(1-z*z))
    shift = 0
    while x > 2:
        x /= 2
        shift += 1
    return [a+shift*b for a, b in zip(series(x), series(F(2)))]


def area(n, d, k, lower):
    # Isolate h via the strictly increasing h-log((1+h)/tau) on h>=0.
    tau = min(F(1), F(2*k, d*d))
    if tau == 1:
        assert lower == 0
        return F(0), F(0)
    a, b = F(lower, 10**10), F(lower+1, 10**10)
    assert a < log_interval((1+a)/tau)[0]
    assert b > log_interval((1+b)/tau)[1]
    return (F(d, 2*n)*a)**2, (F(d, 2*n)*b)**2


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    first = {}
    for n in range(6, 625, 2):
        D, items, compulsory, blocked, extra, single = costs(n)
        assert len(single) == len(D) and all(legal(n, g, single) for g in single)
        for key, yes in (("blocked", blocked), ("blocked at first", items and items[0] in blocked),
                         ("pair conflict", blocked-{n//2-1}), ("protected", extra)):
            if yes:
                first.setdefault(key, n)
                if n % 12 == 0:
                    first.setdefault("12: "+key, n)
    assert first == {"blocked": 44, "blocked at first": 44, "protected": 76,
                     "12: protected": 108, "12: blocked": 312, "12: blocked at first": 420,
                     "pair conflict": 624, "12: pair conflict": 624}
    for n in (44, 76, 104, 108, 144, 194, 312, 408, 420, 624):
        D, items, compulsory, blocked, extra, single = costs(n)
        scale = prod(D)
        raw = [sum(scale//u for u in items)]
        for u in items:
            raw.append(raw[-1]-scale//u)
        plain = formula(n, items, compulsory, blocked, set(), scale)
        fixed = formula(n, items, compulsory, blocked | extra, single, scale)
        assert plain == direct(n, items, set(), scale)
        assert fixed == direct(n, items, single, scale)
        assert all(x <= y <= z for x, y, z in zip(raw, plain, fixed))
        for row in (plain, fixed):
            gap = [y-x for x, y in zip(raw, row)]
            assert gap == sorted(gap)
        V = large_ends(n)
        assert blocked <= V
        if n == 44:
            assert items[:2] == [21, 39] and blocked == {21}
        if n == 104:
            assert V == {31} and not blocked and extra == {21} and fixed[-1]*21 == scale
        if n == 408:
            assert V == {127, 197} and extra == {77}
            assert F(fixed[-1], scale) > sum(F(1, v) for v in V)
        if n == 624:
            assert len(D) == 62 and len(items) == 1891
            assert blocked == {235} and extra == {55, 265}
            assert items[11:13] == [235, 253] and 77 in compulsory
            rows = [(12, 71776155503, (127149481, 198121760, 198424510, 212745324)),
                    (961, 16783469900, (6952127, 6528839, 10770261, 32697880)),
                    (1891, 1913352984, (90353, 0, 4255319, 26210722)),
                    (1922, 0, (0, 0, 4255319, 26210722))]
            for k, lower, expected in rows:
                lo, hi = area(n, len(D), k, lower)
                assert int(lo*10**9) == int(hi*10**9) == expected[0]
                pos = min(k, len(items))
                assert tuple(row[pos]*10**9//scale for row in (raw, plain, fixed)) == expected[1:]
                print("N=624 K", k, "floors at 1e9, area, raw, legal, protected", expected)
    print("All direct-purchase budgets checked at 10 centers, separately with and without single labels.")


if __name__ == "__main__":
    check()
