"""Two finite, induced graphs of reflected three-prime products. No asymptotic test."""
from itertools import combinations, product
from math import isqrt, prod

LEFT = (67, 79, 61, 73, 97, 103)
RIGHT = {
    9699690: ((149, 463), (151, 379), (109, 383), (157, 401), (163, 317), (251, 257)),
    9699722: ((89, 761), (107, 647), (151, 337), (233, 281), (173, 317), (71, 773)),
}
GOOD = (2, -1, 0, 0, 1, -2)
BAD = (1, 1, 0, 0, -1, -1)


def prime(m):
    return m >= 2 and all(m % d for d in range(2, isqrt(m)+1))


def graph(n):
    """Use the full 6 by 6 rectangle, filtering only by primality of n-m."""
    D = isqrt(n)
    assert len(set(LEFT).union(*RIGHT[n])) == 18
    seen, columns = set(), []
    for b, c in RIGHT[n]:
        column = []
        for i, p in enumerate(LEFT):
            fs = p, b, c
            m = prod(fs)
            assert m not in seen and n < 4*m < 3*n
            seen.add(m)
            assert len(set(fs)) == 3 and all(prime(r) and r**5 > n and 2*r <= D for r in fs)
            assert all(x*y > D for x, y in combinations(fs, 2))
            if prime(n-m):
                column.append(i)
        columns.append(tuple(column))
    assert columns == [(0, 1, 2)]*2 + [(3, 4, 5)]*2 + [(2, 3)]*2
    return columns


def enumerate_flows(columns):
    """Independently enumerate all right-balanced edge signs and all left cuts."""
    I = range(len(LEFT))
    choices = [[s for s in product((-1, 0, 1), repeat=len(col)) if sum(s) == 0]
               for col in columns]
    count = prod(map(len, choices))
    flows = {}
    for scheme in product(*choices):
        y = [0]*len(LEFT)
        for col, signs in zip(columns, scheme, strict=True):
            for i, z in zip(col, signs, strict=True):
                y[i] += z
        flows[tuple(y)] = scheme

    # For each S place each right vertex on its cheaper side of the cut.
    cuts = {}
    for k in range(1, len(LEFT)):
        for S in combinations(I, k):
            cuts[S] = sum(min(len(set(col) & set(S)), len(set(col) - set(S))) for col in columns)
    assert len(cuts) == 2**len(LEFT)-2
    degrees = [sum(i in col for col in columns) for i in I]
    assert all(degrees[i] == cuts[i,] for i in I)
    box = [range(-d, d+1) for d in degrees]
    balanced = [y for y in product(*box) if sum(y) == 0]
    allowed = {y for y in balanced
               if all(abs(sum(y[i] for i in S)) <= cap for S, cap in cuts.items())}
    expected = {5: (7203, 2961, 1083), 6: (21609, 4209, 1805)}
    assert (count, len(balanced), len(allowed)) == expected[len(columns)]
    assert set(flows) == allowed and GOOD in flows
    assert sum(BAD) == 0 and all(abs(BAD[i]) < degrees[i] for i in I)
    assert sum(BAD[:3]) == 2 and cuts[0, 1, 2] == len(columns)-4
    assert (BAD in flows) == (len(columns) == 6)
    print(f"{count} sign assignments, {len(balanced)} balanced demands, {len(allowed)} feasible")
    return flows


def replay(n, columns, scheme, demand):
    D = isqrt(n)
    weights = {}
    for (b, c), col, signs in zip(RIGHT[n][:len(columns)], columns, scheme, strict=True):
        assert sum(signs) == 0
        for i, z in zip(col, signs, strict=True):
            m = LEFT[i]*b*c
            assert m not in weights and z in (-1, 0, 1)
            weights[m] = z
    assert len(weights) == sum(map(len, columns)) and sum(weights.values()) == 0
    assert sum(map(abs, weights.values())) == 2*len(columns)
    # Recompute every raw row. Each m has exactly three distinct prime factors.
    target = dict(zip(LEFT, demand, strict=True))
    primes = [p for p in range(2, D+1) if prime(p)]
    mu = {m: (-1)**sum(m % p == 0 for p in primes) for m in weights}
    assert set(mu.values()) == {-1}
    for d in range(1, D+1):
        hits = [m for m in weights if m % d == 0]
        assert all(m//d > D for m in hits)
        C = sum(weights[m] for m in hits)
        H = sum(mu[m]*weights[m] for m in hits)
        assert (C, H) == (target.get(d, 0), -target.get(d, 0))
    print(f"N={n}: {len(weights)} edges, {len(columns)} per sign, {D} row pairs checked")


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    assert prod(p for p in range(2, 20) if prime(p)) == 9699690 and prime(9699722//2)
    first, second = RIGHT
    columns = graph(first)
    assert graph(second) == columns
    for k, demand in ((5, GOOD), (6, BAD)):
        scheme = enumerate_flows(columns[:k])[demand]
        for n in RIGHT:
            replay(n, columns[:k], scheme, demand)


if __name__ == "__main__":
    check()
