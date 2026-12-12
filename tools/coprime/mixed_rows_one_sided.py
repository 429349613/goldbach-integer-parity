"""Upper certificates from unsigned reflection and edge products, never from lamSum."""
from collections import Counter, defaultdict
from math import gcd
from sympy import factorint, integer_nthroot, primerange


def extrema(vertices, anchors, degrees, relations):
    graph = defaultdict(list)
    for t, s, product_sign in relations:
        graph[t].append((s, product_sign))
        graph[s].append((t, product_sign))

    visited = set()
    lower = [0, 0]
    upper = [0, 0]
    for root in sorted(vertices):
        if root in visited:
            continue
        relative = {root: 1}
        pending = [root]
        while pending:
            t = pending.pop()
            for s, sign in graph[t]:
                expected = relative[t] * sign
                if s in relative:
                    assert relative[s] == expected
                else:
                    relative[s] = expected
                    pending.append(s)
        visited.update(relative)
        orientations = {-relative[t] for t in relative if t in anchors}
        assert len(orientations) <= 1
        possible = orientations or {-1, 1}
        coefficients = (sum(relative.values()),
                        sum(degrees[t] * sign for t, sign in relative.items()))
        for j, coefficient in enumerate(coefficients):
            values = [orientation * coefficient for orientation in possible]
            lower[j] += min(values)
            upper[j] += max(values)
    return lower, upper


def verify():
    n, a, b = 100004, 5, 7  # Fixed in the fixed example.
    cutoff = int(integer_nthroot(n, 5)[0])
    small_primes = tuple(primerange(2, cutoff + 1))
    vertices = {n - int(p) for p in primerange(n//3 + 1, (2*n + 2)//3)
                if all((n-p) % q for q in small_primes)}
    assert all(gcd(t, n) == 1 for t in vertices)
    anchors = {t for t in vertices if n - t in vertices}
    edges = []
    inverse = pow(a, -1, n)
    for t in sorted(vertices):
        s = b*t*inverse % n
        if s in vertices:
            assert b*t - a*s == n
            edges.append((t, s))
    degrees = Counter(t for edge in edges for t in edge)
    relations = [(t, s, (-1)**sum(factorint(t*s).values())) for t, s in edges]
    opposite = [edge for edge in relations if edge[2] == -1]
    extra = [(t, s) for t, s, _ in opposite if t not in anchors and s not in anchors]
    assert len(set(t for edge in extra for t in edge)) == 2*len(extra)

    assert (len(vertices), len(anchors), len(edges), len(opposite)) == (961, 396, 61, 25)
    baseline = extrema(vertices, anchors, degrees, [])
    opposition = extrema(vertices, anchors, degrees, opposite)
    complete = extrema(vertices, anchors, degrees, relations)
    assert baseline[1] == [169, -8] and opposition[1] == [163, -14]
    assert complete == ([-911, -72], [151, -28])
    assert extrema(vertices, set(), degrees, relations)[1] == [911, 72]
    print("candidate, anchor, edge, opposite:", len(vertices), len(anchors), len(edges), len(opposite))
    print("disjoint composite opposite edges:", extra)
    print("upper bounds [uniform, mixed]:", baseline[1], opposition[1], complete[1])
    print("sharp intervals, all edge products:", complete)


if __name__ == "__main__":
    verify()
