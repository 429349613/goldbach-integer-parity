"""Exact 8 by 8 counterexample to a finite parity detection claim.

Rebuild the arithmetic support, then count closed walks in the adjacency
and directed nonbacktracking matrices. Newton's identities give the two
integer characteristic polynomials without numerical eigenvectors.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod


def factors(n):
    d = 2
    while d * d <= n:
        while n % d == 0:
            yield d
            n //= d
        d += 1
    if n > 1:
        yield n


def sign(x):
    return (-1) ** sum(1 for _ in factors(x))


def prime(x):
    return x > 1 and all(x % i for i in range(2, isqrt(x) + 1))


def axis(n, lo, hi):
    xs = [x for x in range(lo, hi + 1) if gcd(n, x) == 1]
    assert Counter(map(sign, xs)) == {1: 4, -1: 4}
    return sorted(xs, key=sign, reverse=True)


def nonbacktracking(graph):
    edges = [(u, v) for u, row in enumerate(graph) for v in row]
    index = {e: i for i, e in enumerate(edges)}
    return [[index[v, w] for w in graph[v] if w != u] for u, v in edges]


def characteristic(graph):
    n = len(graph)
    traces = [0] * (n + 1)
    for i in range(n):
        v = [int(i == j) for j in range(n)]
        for k in range(1, n + 1):
            v = [sum(v[j] for j in row) for row in graph]
            traces[k] += v[i]
    # c[0] x^n + ... + c[n]. Check the exact divisions in Newton's recurrence.
    c = [1]
    for k in range(1, n + 1):
        value = -sum(c[k - j] * traces[j] for j in range(1, k + 1))
        assert value % k == 0
        c.append(value // k)
    return c, traces


def evaluate(c, x):
    result = 0
    for a in c:
        result = result * x + a
    return result


def check():
    n = prod(p for p in range(2, 30) if prime(p))
    assert n == 6469693230
    left, right = axis(n, 64213, 64247), axis(n, 64529, 64579)
    cells = {x * y for x, y in product(left, right)}
    assert len(cells) == 64
    assert all(n < 3 * m < 2 * n and gcd(n - m, n) == 1 for m in cells)
    true_edges = sum(prime(n - m) for m in cells)
    assert true_edges == 32
    graph = [[] for _ in range(16)]
    bad = 0
    for i, j in product(range(8), repeat=2):
        cross = sign(left[i]) != sign(right[j])
        changed = (i % 4 == j % 4 < 3)
        if cross == changed:
            graph[i].append(j + 8)
            graph[j + 8].append(i)
            bad += cross
    assert sum(map(len, graph)) == 2 * true_edges
    assert bad == 6 and all(len(row) == 4 for row in graph)
    eta = Fraction(true_edges - 2 * bad, true_edges)
    assert eta == Fraction(5, 8)
    assert [(1 + s * eta) / 2 for s in (1, -1)] == [Fraction(13, 16), Fraction(3, 16)]

    b = nonbacktracking(graph)
    assert len(b) == 64 and all(len(row) == 3 for row in b)
    assert 3 * eta**2 == Fraction(75, 64) > 1
    a_coeffs, _ = characteristic(graph)
    b_coeffs, tr = characteristic(b)
    # Degree + 1 integer evaluations determine each polynomial uniquely.
    for x in range(17):
        z = x * x
        assert evaluate(a_coeffs, x) == (z - 16) * z**3 * (z - 4)**2 * (z*z - 8*z + 4)
    for x in range(65):
        z = x * x
        h = z + 3
        expected = ((z - 1)**17 * (z - 9) * h**6 * (h*h - 4*z)**2
                    * ((h*h - 4*z)**2 - 12*z*z))
        assert evaluate(b_coeffs, x) == expected
    # For z=x^2>=0, h^2-4z=(z-3)^2+8z.
    # In particular (h^2-4z)^2 - 12z^2 > 0. Above 1 only x=3 remains.
    # The whitened norm squared is 4+2*sqrt(3), strictly below 8.
    assert (8 - 4)**2 > 4 * 3
    assert tr[8] == 14400
    _, cycle_traces = characteristic(nonbacktracking([[2, 3], [2, 3], [0, 1], [0, 1]]))
    assert cycle_traces[8] == 8  # A repeated square, with no simple 8-cycle.
    print("PASS 32/64, eta=5/8, eta^2*rho=75/64, one real root above 1, norm^2<8")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    check()
