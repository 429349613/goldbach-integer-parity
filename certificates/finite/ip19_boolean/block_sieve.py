"""Finite Bonferroni block checks, including the prime 2 and all primes dividing N."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, gcd, isqrt, prod


def blocks(z):
    ps = [p for p in range(2, z+1) if all(p % d for d in range(2, isqrt(p)+1))]
    bands = []
    hi = z
    while hi >= 2:
        lo = isqrt(hi)
        bands.append([p for p in ps if lo < p <= hi])
        hi = lo
    assert sorted(p for b in bands for p in b) == ps
    return bands


def local(r, k):
    # Truncations through orders k and k+1 for even k.
    u = sum((-1)**i*comb(r, i) for i in range(k+1))
    v = u-comb(r, k+1)
    assert v <= int(r == 0) <= u
    return u, v


def join(terms):
    top = prod(x for x, _ in terms)
    correction = sum((u-v)*prod(x for i, (x, _) in enumerate(terms) if i != j)
                     for j, (u, v) in enumerate(terms))
    return top-correction, top


def distribution(n, band, k):
    # Integer numerators of prod(1-g+g*t) and prod(1+g*t).
    dist, sym = [1], [1]
    for p in band:
        a = int(n % p != 0)  # g(p)=a/(p-1), even at p=2 and p|N.
        for poly, c in ((dist, p-1-a), (sym, p-1)):
            poly.append(0)
            for i in range(len(poly)-1, 0, -1):
                poly[i] = c*poly[i]+a*poly[i-1]
            poly[0] *= c
    den = prod(p-1 for p in band)
    assert sum(dist) == den and dist[0] == prod(p-1-int(n % p != 0) for p in band)
    upper = sum((-1)**i*v for i, v in enumerate(sym[:k+1]))
    loss = sym[k+1] if k+1 < len(sym) else 0
    assert F(loss, den) <= sum(F(1, p-1) for p in band if n % p)**(k+1)/factorial(k+1)
    return dist, (upper, upper-loss)


def verify(n, z, K):
    bands = blocks(z)
    orders = [2*(K+j) for j in range(len(bands))]
    dist, terms = zip(*(distribution(n, b, k) for b, k in zip(bands, orders, strict=True)))
    local_table = [[local(r, k) for r in range(len(b)+1)] for b, k in zip(bands, orders)]
    lower = upper = cases = 0
    for counts in product(*(range(len(b)+1) for b in bands)):
        parts = [row[r] for r, row in zip(counts, local_table)]
        lo, hi = join(parts)
        assert lo <= int(not any(counts)) <= hi
        prob = prod(d[r] for d, r in zip(dist, counts))
        lower += prob*lo
        upper += prob*hi
        cases += 1
        if z == 625 and K == 1 and counts == (4, 6, 0, 0):
            # Multiplying the lower truncations would give a false lower bound.
            assert prob > 0 and prod(v for _, v in parts) == 1 and (lo, hi) == (-23, 15)
    exact = prod(d[0] for d in dist)
    assert (lower, upper) == join(terms) and lower <= exact <= upper

    # Squarefree supports in the upper product and each correction are disjoint.
    for j in range(-1, len(bands)):
        sizes = [k+(i == j) for i, k in enumerate(orders)]
        if j >= 0 and sizes[j] > len(bands[j]):
            continue
        largest = prod(prod(b[-r:]) for b, r in zip(bands, sizes))
        assert largest <= z**(4*K+4+(j >= 0))

    if z == 13:
        # Actual uniform unit residues t on the full period, looking at N-t.
        W = prod(prod(b) for b in bands)
        sums = [0, 0, 0]
        for t in range(W):
            if gcd(t, W) != 1:
                continue
            parts = [local(sum((n-t) % p == 0 for p in b), k) for b, k in zip(bands, orders)]
            lo, hi = join(parts)
            sums[0] += lo
            sums[1] += int(gcd(n-t, W) == 1)
            sums[2] += hi
        assert sums == [lower, exact, upper]
    print(f"N={n} z={z} K={K}, patterns={cases}, expectation ratios (millionths) "
          f"{10**6*lower//exact} .. {-((-10**6*upper)//exact)}")


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    verify(14, 13, 1)
    verify(194, 625, 1)
    verify(194, 625, 2)


if __name__ == "__main__":
    check()
