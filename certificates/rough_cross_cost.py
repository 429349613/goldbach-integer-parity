"""Positive polygon integrals for the rough three-factor switching bound."""

from fractions import Fraction as Q
from itertools import combinations
from math import ceil, floor


THRESHOLD = Q(13, 20)
UNIT = 10**12
THIRD = Q(1, 3)
DOMAIN = [(Q(1, 5), Q(1, 5), Q(3, 5)),
          (Q(1, 5), Q(2, 5), Q(2, 5)), (THIRD, THIRD, THIRD)]


def clip(polygon, axis, level, sign):
    result = []
    for first, last in zip(polygon, polygon[1:] + polygon[:1]):
        u, v = sign*(first[axis]-level), sign*(last[axis]-level)
        if u >= 0:
            result.append(first)
        if u*v < 0:
            result.append(tuple((u*y-v*x)/(u-v) for x, y in zip(first, last)))
    return result


def cells():
    polygons = [DOMAIN]
    for axis, level in [(2, Q(1, 2)), (1, 1-THRESHOLD), (2, 1-THRESHOLD)]:
        polygons = [cut for poly in polygons for side in (-1, 1)
                    if len(cut := clip(poly, axis, level, side)) >= 3]
    for poly in polygons:
        for i in range(1, len(poly)-1):
            triangle = (poly[0], poly[i], poly[i+1])
            if area(triangle):
                yield triangle


def area(triangle):
    p, q, r = triangle
    return abs((q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0]))/2


def subdivide(triangle, depth):
    if depth == 0:
        yield triangle
        return
    a, b, c = triangle
    ab, bc, ca = [tuple((x+y)/2 for x, y in zip(p, q))
                  for p, q in [(a, b), (b, c), (c, a)]]
    for child in [(a, ab, ca), (ab, b, bc), (ca, bc, c), (ab, bc, ca)]:
        yield from subdivide(child, depth-1)


def bounds(depth=4):
    # For each class accumulate the density integral, the full cross cost and
    # just the part whose least common multiple exceeds m^(13/20).
    totals = {}
    for parent in cells():
        center = [sum(p[i] for p in parent)/3 for i in range(3)]
        balanced = center[2] < Q(1, 2)
        marked = [k for k in range(3) if center[k] < 1-THRESHOLD]
        label = len(marked) if balanced else 0
        accum = totals.setdefault(label, [[0, 0] for _ in range(3)])
        for tri in subdivide(parent, depth):
            small = min(a*b*c for a, b, c in tri)
            large = min(Q(1, 27), max(p[0] for p in tri) * max(p[1] for p in tri)
                        * max(p[2] for p in tri))
            means = [Q(1), Q(0), Q(0)]
            if balanced:
                z = [[1-2*p[i] for p in tri] for i in range(3)]
                for i, j in combinations(range(3), 2):
                    avg = 20*(sum(z[i])*sum(z[j])+sum(x*y for x, y in zip(z[i], z[j])))/12
                    means[1] += avg
                    if 3-i-j in marked:
                        means[2] += avg
            mass = area(tri)*UNIT
            for pair, avg in zip(accum, means):
                pair[0] += floor(mass*avg/large)
                pair[1] += ceil(mass*avg/small)
    return {key: [(Q(lo, UNIT), Q(hi, UNIT)) for lo, hi in value]
            for key, value in sorted(totals.items())}


if __name__ == "__main__":
    data = bounds()
    classical = 1/(2*(Q(1, 5)+Q(1, 375)))
    refined = Q(6877, 1000)/(3*Q(148035, 100000))
    for label, measures in data.items():
        print(label, "integral bounds", [(str(lo), str(hi)) for lo, hi in measures],
              "per M (paper switching)", [ceil(10000*refined*hi)/10000 for _, hi in measures])
    far = sum(row[2][1] for row in data.values())
    for label, cap in enumerate((0, 1212, 7949, 581)):
        if label and refined*data[label][2][1] >= Q(cap, 10000):
            raise ValueError("cross term exceeded its asserted bound")
    if (refined*far >= Q(9741, 10000) or classical*far >= Q(15519, 10000)
            or sum(refined*data[k][0][1] for k in (0, 1, 3)) >= Q(2596, 10000)):
        raise ValueError("combined switching certificate failed")
    # In the pure odd model the cost below the cutoff is 10*I3 minus the far cost.
    # The displayed lower bound is sufficient to test paying the separate far cap.
    from even_endpoint_packing import triple_volume_upper
    i3_high = triple_volume_upper()
    i3_low = i3_high-Q(1, 2**32)
    if (10*i3_low-far)/(1+i3_high) <= Q(243, 100):
        raise ValueError("odd-model obstruction to separate payment failed")
    print("total far / M: classical <=", ceil(10000*classical*far)/10000,
          "refined <=", ceil(10000*refined*far)/10000)
