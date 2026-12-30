"""Exact full-interval supports, two-moment certificates and finite differences."""
from collections import Counter
from itertools import product
import json
from math import comb, gcd, isqrt
from pathlib import Path


def tables(limit):
    prime = bytearray(b"\x01")*(limit+1)
    prime[:2] = bytes(2)
    squarefree = bytearray(b"\x01")*(limit+1)
    squarefree[0] = 0
    for p in range(2, isqrt(limit)+1):
        if prime[p]:
            length = (limit-p*p)//p+1
            prime[p*p::p] = bytes(length)
            squarefree[p*p::p*p] = bytes(limit//(p*p))
    return prime, squarefree


def valid(n, prime, squarefree, x):
    return all(2 <= y < n and not prime[y] and squarefree[y] for y in (x, n-x))


def signature(n, D, M, x):
    # Matching this histogram is stronger than matching each joint row.
    return (x % M, tuple(d for d in range(1, D+1) if x % d == 0),
            tuple(d for d in range(1, D+1) if (n-x) % d == 0))


def moments(X):
    return len(X), sum(X), sum(x*x for x in X)


def exchanges(n, prime, squarefree, added):
    # All vertices are in class 1 mod 4. The step ratio is 2 or 3.
    squares = [(737, 2, 2), (28885, 2, -2), (29545, 3, -3), (3265, 3, 3)]
    linear = [(1385, 1), (28633, -1)]
    all_vertices = set()
    swaps = []
    for x, r, coefficient in squares:
        points = {x, x+4, x+4*r, x+4*(r+1)}
        assert len(points) == 4 and not all_vertices & points
        all_vertices |= points
        swaps.append((points, coefficient))
    for x, _ in linear:
        points = {x, x+4}
        assert not all_vertices & points
        all_vertices |= points
    assert all(x % 4 == 1 and valid(n, prime, squarefree, x)
               and n-x not in added | all_vertices for x in all_vertices)

    def difference(points, degree):
        return sum((1-2*int(x in added))*comb((x-1)//4, degree) for x in points)

    for x, coefficient in linear:
        assert difference({x, x+4}, 0) == 0
        assert difference({x, x+4}, 1) == coefficient
    for points, c in swaps:
        assert [difference(points, d) for d in range(3)] == [0, 0, c]
    base = moments(added)
    corrections = Counter()
    for mask in product((0, 1), repeat=4):
        X = added.copy()
        delta = 0
        for use, (points, c) in zip(mask, swaps):
            if use:
                X ^= points
                delta += c
        assert moments(X) == (base[0], base[1], base[2]+32*delta)
        corrections[delta] += 1
    assert corrections[0] == 4 and corrections[-1] and corrections[1]
    print("Six disjoint difference cubes; four exact second-moment configurations.")


def obstruction(n, prime, squarefree, P, removed):
    m = n//2
    if n == 30030:
        # Since 6|N, nonunit sources or mirrors require a source divisible by
        # 2 or 3. At most two such entries are available even with extra deletions.
        pairs = [x for x in range(2, m) if valid(n, prime, squarefree, x) and gcd(x, 6) == 1]
        maximum = sum((x-m)**2 for x in pairs)
        needed = sum((x-m)**2 for x in removed)
        assert (len(pairs), maximum, needed) == (1875, 134698954080, 146614533544)
        assert maximum+2*m*m < needed
        print("30030: D=3 impossible even with extra prime removals.")
    else:
        # For D=7, count the four prime rows on both sides separately.
        pairs = [x for x in range(2, m) if valid(n, prime, squarefree, x)
                 and gcd(x*(n-x), 210) == 1]

        def load(x):
            return sum((x % p == 0)+((n-x) % p == 0) for p in (2, 3, 5, 7))

        assert len(pairs) == 702 and sum(map(load, removed)) == 4
        assert max(map(load, P-removed)) == 3
        assert len(removed)+97 > len(pairs)+4+3*97
        print("69742: ignoring residue classes, D=7 requires at least 98 extra removals.")


def upper_sums(values, length):
    """Upper bound for any at most j distinct entries, 0 <= j <= length."""
    result = [0]
    for v in sorted(values, reverse=True)[:length]:
        result.append(result[-1] + v)
    result.extend([result[-1]] * (length + 1 - len(result)))
    return result


def square_price(n, prime, sf):
    """Freeze the prices before scoring primality and the admissible orbits."""
    def weight(x):
        return (2*x - n)**2

    base = [max(weight(x) for x in range(p, n, p)) for p in (2, 3)]
    extra = []
    count = target = true_pairs = 0
    for x in range(2, n):
        if prime[x]:
            count += 1
            target += weight(x)
            true_pairs += prime[n-x]
            if gcd(x, 6) == 1:
                (extra if prime[n-x] else base).append(weight(x))
        if x <= n-x and valid(n, prime, sf, x):
            clean = [y for y in {x, n-x} if gcd(y, 6) == 1]
            if clean:
                base.append(weight(x))
            if len(clean) == 2:
                extra.append(weight(x))

    b, e = upper_sums(base, count), upper_sums(extra, count)
    gaps = [target - b[count-j] - e[j] for j in range(count+1)]
    first = next(i for i, gap in enumerate(gaps) if gap <= 0)
    assert 0 <= first <= true_pairs
    if n == 30030:
        assert first == 54 and gaps[53:55] == [727852704, -145677072]
        print("30030 full-cardinality price gaps", first, gaps[0], gaps[first-1:first+1])
    return true_pairs, int(n % 2 == 0 and prime[n//2]), first


def residue_price(n, prime, sf):
    assert n == 69742
    total = 0
    for c, expected in [(5, (1077, 76, 627, 355)), (11, (1090, 69, 643, 347))]:
        assert (n-c) % 12 == c

        def score(x):
            return 1-sum(y % p == 0 for y in (x, n-x) for p in (5, 7))

        points = range(c, n, 12)
        positive = [x for x in points if prime[x] and score(x) == 1]
        negative = [x for x in points if prime[x] and score(x) < 0]
        assert all(score(x) >= -1 for x in points)
        allowed = sum(not prime[n-x] for x in positive)
        orbits = sum(valid(n, prime, sf, x) and score(x) == 1
                     for x in points if x < n-x)
        assert (len(positive), len(negative), allowed, orbits) == expected
        deficit = sum(score(x) for x in points if prime[x]) - allowed - orbits
        assert deficit > 0
        total += deficit
        print("69742 class", c, "gap", deficit)
    assert total == 50


def baseline_totals(n, prime):
    # Both members of the pair are at least 2. The deletion set instead
    # uses [2,n), so n-1 is retained if it is a prime.
    signs = [1]*n
    for p in range(2, n):
        if prime[p]:
            power = p
            while power < n:
                for i in range(power, n, power):
                    signs[i] *= -1
                power *= p
    wm = we = 0
    for x in range(2, n-1):
        y = n-x
        minus = 1-signs[x]*signs[y]
        evil = (1+prime[x]*signs[y])*(1+prime[y]*signs[x])
        if prime[x] and prime[y]:
            assert minus == evil == 0
        if not (prime[x] or prime[y]):
            assert evil == 1
        wm += minus
        we += evil
    kept = {p for p in range(2, n) if prime[p] and not prime[n-p]}
    assert all(n-p not in kept and not prime[n-p] for p in kept)
    return wm, we, len(kept)


def controls(prime, sf):
    expected = {
        2038: (65, 1, 0), 128: (6, 0, 3), 16384: (302, 0, 0), 2310: (228, 0, 66),
        30030: (1810, 0, 54), 69742: (901, 1, 0),
        95: (0, 0, 0), 121: (0, 0, 0), 1001: (0, 0, 0), 1019: (0, 0, 0), 105: (2, 0, 0),
    }
    totals = {
        2038: (2080, 2092, 243), 128: (124, 139, 25), 16384: (16672, 16559, 1598),
        2310: (2228, 2291, 115), 30030: (29808, 30735, 1438), 69742: (69412, 70612, 6013),
        95: (80, 100, 24), 121: (104, 106, 30), 1001: (1028, 1034, 168),
        1019: (1076, 1024, 170), 105: (112, 114, 25),
    }
    for n, result in expected.items():
        assert baseline_totals(n, prime) == totals[n]
        ordered, diagonal, lower = square_price(n, prime, sf)
        assert (ordered, diagonal, lower) == result
        assert ordered == sum(prime[p] and prime[n-p] for p in range(2, n))
        assert ordered % 2 == diagonal
        if n % 2:
            assert ordered == (2 if n == 105 else 0)
        print("control", n, "ordered", ordered, "middle", diagonal, "price", lower)


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    prime, sf = tables(69742)
    controls(prime, sf)
    residue_price(69742, prime, sf)
    data = json.loads(Path(__file__).with_name("whole.json").read_text(encoding="utf-8"))
    assert set(data) == {"30030", "69742"} and prime[34871] and 2*34871 == 69742
    assert 2*3*5*7*11*13 == 30030
    cases = [(30030, 2, 4, (1810, 27177150, 554679440794), 74),
             (69742, 6, 12, (901, 31418771, 1477375327077), 43)]
    for n, D, M, target, bound in cases:
        P = {x for x in range(2, n) if prime[x]}
        removed = {x for x in P if n-x in P}
        added = set(data[str(n)])
        assert sorted(added) == data[str(n)] and all(type(x) is int and 2 <= x < n for x in added)
        assert all(valid(n, prime, sf, x) for x in added)
        A = (P-removed) | added
        assert A-P == added and P-A == removed
        assert all(n-x not in A and n-x not in P for x in A)
        assert moments(removed) == moments(added) == target and moments(A) == moments(P)
        assert Counter(signature(n, D, M, x) for x in A) == Counter(signature(n, D, M, x) for x in P)
        running, worst = 0, 0
        for x in range(2, n):
            running += (x in A)-(x in P)
            worst = max(worst, abs(running))
        assert running == 0 and worst == bound
        if n == 69742:
            small = {x for x in added if gcd(x*(n-x), 30) != 1}
            exceptions = {3: 39, n-3: n-111, 5: 365, n-5: n-905}
            assert set(exceptions) <= removed and small == set(exceptions.values())
            assert all(x % 36 == y % 36 and signature(n, D, M, x) == signature(n, D, M, y)
                       for x, y in exceptions.items())
            assert n//2 in removed
        else:
            exchanges(n, prime, sf, added)
        print(n, "exchanges", len(added), "joint divisor cutoff", D, "modulus", M,
              "max prefix discrepancy", worst)
        obstruction(n, prime, sf, P, removed)


if __name__ == "__main__":
    check()
