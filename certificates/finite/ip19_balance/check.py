"""Check the finite proper-label trades and one exact exponent-grid construction."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
base = runpy.run_path(str(HERE.parent / "ip19_intervals/check.py"))


def actual(case):
    n, A, B = case["n"], case["A"], case["B"]
    D = isqrt(n)
    primes = base["primes_to"](D)
    assert len(A) == len(B) == 17 and set(A).isdisjoint(B)
    ra, ca, _, _ = base["measure"](n, D, primes, A)
    rb, cb, _, _ = base["measure"](n, D, primes, B)
    # Direct second count, including zero rows and unobserved signed rows.
    for points, observed in ((A, ra), (B, rb)):
        signs = [(-1)**len(base["factor"](m, primes)) for m in points]
        for d in range(1, D+1):
            hits = [s for s, m in zip(signs, points, strict=True) if m % d == 0]
            assert len(hits) == observed[0][d] and sum(hits) == observed[1][d]
        assert not any(observed[0][D//2+1:])
        assert not any(sum(row) for row in observed[2:])
    assert ra[0] == rb[0] and all(ra[1][p] == rb[1][p] for p in primes)
    missing = {d: ra[1][d]-rb[1][d] for d in range(1, D+1) if ra[1][d] != rb[1][d]}
    assert missing == {1: -6, 899: 2, 1073: 2, 1147: 2}
    assert [ca[j] for j in range(1, 5)] == [4, 0, 12, 1]
    assert [cb[j] for j in range(1, 5)] == [0, 4, 13, 0]
    even = sum((ra[0][p]+ra[1][p])//2 for p in primes)
    odd = sum((ra[0][p]-ra[1][p])//2 for p in primes)
    pairs = sum(ra[0][p*q] for p, q in combinations(primes, 2) if p*q <= D)
    assert (even, odd, pairs) == (4, 36, 3)
    assert 3*(len(A)-even) == odd+pairs
    print(f"N={n}: size 17 vs 17, proper labels equal, P=4 vs 0; omitted differences {missing}")


def solve(matrix, rhs):
    """Exact elimination; require every pivot of the bordered matrix."""
    a = [list(map(F, row))+[F(b)] for row, b in zip(matrix, rhs, strict=True)]
    n = len(a)
    for j in range(n):
        k = next(i for i in range(j, n) if a[i][j])
        a[j], a[k] = a[k], a[j]
        pivot = a[j][j]
        a[j][j:] = [v/pivot for v in a[j][j:]]
        for i in range(n):
            c = a[i][j]
            if i != j and c:
                a[i][j:] = [v-c*w for v, w in zip(a[i][j:], a[j][j:], strict=True)]
    x = [row[-1] for row in a]
    for row, b in zip(matrix, rhs, strict=True):
        assert sum(v*w for v, w in zip(row, x, strict=True)) == b
    return x


def grid():
    n = 240
    # eta=1/240. Endpoints are included.
    I = list(range(49, 106))
    X, Y = (58, 59), (49, 50)
    mean = lambda a: F(sum(a), len(a)*n)
    theta = (1-3*mean(X))/(1-3*mean(Y))
    assert theta == F(43, 61)
    demand, signed = Counter(), Counter()
    for indices, sign in ((X, F(1)), (Y, -theta)):
        w = sign/len(indices)**3
        for abc in product(indices, repeat=3):
            quad = abc+(n-sum(abc),)
            assert set(quad) <= set(I) and max(abc) < quad[3]
            assert all(2*(x+quad[3]) > n for x in abc)
            signed[quad] += w
            for i in quad:
                signed[i, n-i] -= w
            for i, j in combinations(abc, 2):
                assert 2*(i+j) < n
                signed[i, j, n-i-j] -= w
            for i in abc:
                demand[i] += 2*w
    phi = [3*i-n for i in I]
    assert sum(demand[i]*(3*i-n) for i in I) == 0
    by_i = {i: [j for j in I if n-i-j in I] for i in I}
    mat = [[(len(by_i[i]) if i == j else 0)+2*int(j in by_i[i])
            for j in I]+[3*i-n] for i in I]+[phi+[0]]
    rhs = [n*n*demand[i]/3 if i in demand else F(0) for i in I]+[F(0)]
    x = solve(mat, rhs)
    assert x[-1] == 0
    u = dict(zip(I, x[:-1], strict=True))
    for i in I:
        for j in by_i[i]:
            k = n-i-j
            w = (u[i]+u[j]+u[k])/(n*n)
            signed[i, j, k] += w
    rho = 1-theta
    signed[n,] = 4*rho
    E, O, V, masses = Counter(), Counter(), Counter(), Counter()
    for slots, w in signed.items():
        assert sum(slots) == n and min(slots)*5 > n
        kind = {1: "P", 2: "S", 3: "H" if 2*max(slots) > n else "G", 4: "Q"}[len(slots)]
        masses[kind] += w
        for i in slots:
            assert 2*i != n
            if 2*i < n:
                (O if len(slots) % 2 else E)[i] += w
        for i, j in combinations(slots, 2):
            assert 2*(i+j) != n
            if 2*(i+j) < n:
                V[tuple(sorted((i, j)))] += w
    assert [masses[t] for t in "QSHGP"] == [rho, -4*rho, -3*rho, 2*rho, 4*rho]
    assert sum(masses.values()) == 0
    assert not any(E.values()) and not any(O.values()) and not any(V.values())
    print(f"grid n={n}: theta={theta}, P difference={4*rho}, {len(I)} prime-factor bins")


def balance_slots(r):
    """Test simultaneous linear correction on a non-product support with holes."""
    size = 4
    support = [u for u in product(range(size), repeat=r) if sum(u) % size < 2]
    weights = [F(2, size**r)*(1+F(sum((i+1)*a for i, a in enumerate(u)) % 11, 1000))
               for u in support]
    # Coordinates are the common mean and r sets of zero-mean deviations.
    functions = [[1]*len(support)]
    for i in range(r):
        for a in range(size-1):
            functions.append([int(u[i] == a)-int(u[i] == size-1) for u in support])
    mat = [[sum(w*x*y for w, x, y in zip(weights, f, g, strict=True))
            for f in functions] for g in functions]
    c = solve(mat, [1]+[0]*(len(functions)-1))
    corrected = [w*sum(t*f[j] for t, f in zip(c, functions, strict=True))
                 for j, w in enumerate(weights)]
    assert all(0 < y < 2*x for x, y in zip(weights, corrected, strict=True))
    for i, a in product(range(r), range(size)):
        assert sum(w for u, w in zip(support, corrected, strict=True) if u[i] == a) == F(1, size)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    cases = json.loads((HERE / "witnesses.json").read_text(encoding="utf-8"))
    assert [case["n"] for case in cases] == [9699690, 9699722]
    for item in cases:
        actual(item)
    grid()
    balance_slots(3)
    balance_slots(4)
    runpy.run_path(str(HERE / "transport.py"))["check"]()
    print("PASS: finite Boolean witnesses, rational grid, marginal tests and integer flows only.")
