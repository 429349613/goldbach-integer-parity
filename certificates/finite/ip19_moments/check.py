"""Vandermonde witnesses for polynomial moments of the reflected prime source."""
from collections import Counter
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
import json
import runpy

ROOT = Path(__file__).resolve().parents[1]
height = runpy.run_path(str(ROOT / "ip19_height/check.py"))
intervals = height["base"]


def odd_nodes(case, x, y, changes, factors):
    n, D = case["N"], case["D"]
    K = (n-1).bit_length()
    nodes = set()
    for line in (ROOT / f"ip19_height/switches_{n}.txt").read_text().splitlines():
        a, b, *values = map(int, line.split())
        if (a, b) != (x, y):
            continue
        for u in values:
            if u <= D:
                continue
            diff = tuple(height["height"](n, x*u, k) - height["height"](n, y*u, k)
                         for k in (2, K))
            if diff == changes:
                nodes.add(u)
    assert 1 < x < y <= D
    assert len({v*u for u in nodes for v in (x, y)}) == 2*len(nodes)
    for u in nodes:
        for v in (x, y):
            fs = factors[v*u]  # Membership and reflection were verified in measure().
            assert len(fs) == 3 and v in fs and fs[0]*fs[1] > D and fs[-1] <= D
    return sorted(nodes)


def even_nodes(n, D, r, count, primes, used):
    """One new semiprime per subinterval, all with the same short divisor r."""
    assert 1 < r <= D and r**5 > n and r in primes
    prime = intervals["is_prime"]
    nodes = []
    for j in range(count):
        left = n//4 + n*j//(2*count)
        right = n//4 + n*(j+1)//(2*count)
        for t in range(max(D+1, left//r+1), right//r+1):
            m = r*t
            if m not in used and prime(t, primes) and prime(n-m, primes):
                assert n < 4*m < 3*n and t > D and t**5 > n
                nodes.append(m)
                break
    assert len(nodes) == len(set(nodes)) == count
    return nodes


def lagrange(nodes, rhs):
    """Apply the functional X^j -> rhs[j] to each Lagrange basis polynomial."""
    coeffs = []
    for x in nodes:
        poly = [1]
        for y in nodes:
            if x != y:
                poly = [a-y*b for a, b in zip([0]+poly, poly+[0], strict=True)]
        denom = prod(x-y for y in nodes if x != y)
        coeffs.append(sum(c*t for c, t in zip(poly, rhs, strict=True))/denom)
    for j, value in enumerate(rhs):
        assert sum(w*x**j for w, x in zip(coeffs, nodes, strict=True)) == value
    return coeffs


def check_boolean_first_moment(case, ref, zero, primes, fs):
    """Match both layer means without scaling. Recompute every expanded row."""
    n, D = case["N"], case["D"]
    before = [0, 0]
    for sign, points in ((1, ref), (-1, zero)):
        for m in points:
            before[len(fs[m]) % 2] += sign*m
    adj = Counter()
    additions = [0, 0]
    ref, zero = ref.copy(), zero.copy()
    for line in (Path(__file__).parent / f"first_{n}.txt").read_text().splitlines():
        u, a, b = map(int, line.split())
        assert 1 < u <= D < min(a, b) and a != b
        assert len(intervals["factor"](u, primes)) in (1, 2)
        assert len(intervals["factor"](a, primes)) == len(intervals["factor"](b, primes)) == 1
        parity = len(intervals["factor"](u*a, primes)) % 2
        ref.append(u*a)
        zero.append(u*b)
        adj[parity] += u*(a-b)
        additions[parity] += 1
    assert set(ref).isdisjoint(zero)
    assert all(before[j]+adj[j] == 0 for j in (0, 1))
    assert before[1] % 4 == 2
    expected = {223092870: ([1653938742, -5481658282], [16, 53], 4837),
                455206966: ([4654550958, -15892901550], [22, 88], 6929)}
    assert (before, additions, len(ref)) == expected[n] and len(ref) == len(zero)
    rows, p, _, _ = intervals["measure"](n, D, primes, ref)
    alt, q, _, _ = intervals["measure"](n, D, primes, zero)
    assert rows == alt and p[1] == 2*len(case["cycle"]) and q[1] == 0
    assert height["readings"](ref, n, D, primes) == height["readings"](zero, n, D, primes)
    moments = Counter()
    for sign, points in ((1, ref), (-1, zero)):
        for m in points:
            parity = len(intervals["factor"](m, primes)) % 2
            for j in range(3):
                moments[parity, j] += sign*(n-m)**j
    assert all(moments[r, j] == 0 for r in (0, 1) for j in (0, 1))
    assert any(moments[r, 2] != 0 for r in (0, 1))
    print(f"N={n} Boolean original gaps={before} additions={additions} "
          f"size={len(ref)} first moments match, second gaps={moments[0, 2]},{moments[1, 2]}")


def check(case, params):
    x, y, changes, r, count, cap_bits = params
    n, D = case["N"], case["D"]
    assert D == isqrt(n)
    primes = intervals["primes_to"](D)
    ref, zero = height["extend"](case)
    used = set(ref) | set(zero)
    assert len(used) == len(ref)+len(zero)
    A, layer, _, _ = intervals["measure"](n, D, primes, ref)
    B, other, _, _ = intervals["measure"](n, D, primes, zero)
    assert A == B and layer[1] == 2*len(case["cycle"]) and other[1] == 0
    assert height["readings"](ref, n, D, primes) == height["readings"](zero, n, D, primes)
    fs = {m: intervals["factor"](m, primes) for m in used}
    check_boolean_first_moment(case, ref, zero, primes, fs)
    odd = odd_nodes(case, x, y, changes, fs)
    even = even_nodes(n, D, r, count, primes, used)
    assert len(set(odd)) == len(set(even)) == count
    # Distinct integer nodes certify full rank in both layers. The extra
    # factors x^j-y^j in nonconstant odd rows are nonzero.
    for nodes in (odd, even):
        assert prod(b-a for i, a in enumerate(nodes) for b in nodes[i+1:]) > 0
    assert all(x**j != y**j for j in range(1, count))

    degree = 8
    delta = Counter(ref)
    delta.subtract(zero)
    layers = [Counter(), Counter()]
    for m, w in delta.items():
        layers[len(fs[m]) % 2][m] = w
    for parity, nodes in enumerate((even, odd)):
        support = [nodes[j*(count-1)//degree] for j in range(degree+1)]
        part = layers[parity]
        assert sum(part.values()) == 0
        rhs = [Fraction(0)]
        for j in range(1, degree+1):
            gap = sum(w*m**j for m, w in part.items())
            rhs.append(Fraction(-gap, x**j-y**j if parity else 1))
        coeffs = lagrange(support, rhs)
        for u, w in zip(support, coeffs, strict=True):
            if parity:
                part[x*u] += w
                part[y*u] -= w
            else:
                part[u] += w
        # Recompute from the reflected prime p, not from monomials in m.
        for j in range(degree+1):
            assert sum(w*(n-m)**j for m, w in part.items()) == 0
    maximum = max(abs(w) for part in layers for w in part.values())
    assert 2**(cap_bits-1) < maximum <= 2**cap_bits
    assert all(layers[1][m] == 1 for m in used if len(fs[m]) == 1)
    print(f"N={n}: ranks={count},{count}; all degrees through {count-1}. "
          f"Degree 8 unit-box positive prime mass={layer[1]}/2^{cap_bits}, zero on other side.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    cases = json.loads((ROOT / "ip19_intervals/witnesses.json").read_text(encoding="utf-8"))
    expected = {223092870: (443, 509, (0, 6), 47, 228, 27),
                455206966: (283, 373, (1, 12), 59, 64, 28)}
    assert [c["N"] for c in cases] == list(expected)
    for item in cases:
        check(item, expected[item["N"]])
    print("PASS: Boolean first moments and rational higher moments on finite supports.")
