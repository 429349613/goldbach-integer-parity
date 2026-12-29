"""Two Boolean IP-19 interval trades. Exact, offline, no search or solver."""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from math import isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent


def primes_to(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit - p*p)//p + 1)
    return [p for p in range(2, limit + 1) if sieve[p]]


def factor(m, primes):
    out = []
    for p in primes:
        if p*p > m:
            break
        while m % p == 0:
            out.append(p)
            m //= p
    if m > 1:
        out.append(m)
    return tuple(out)


def is_prime(x, primes):
    if x < 2:
        return False
    for p in primes:
        if p*p > x:
            return True
        if x % p == 0:
            return False
    return True


def full_shape(n):
    D = isqrt(n)
    primes = primes_to(D)
    pool = [p for p in primes if p**5 > n]
    top = (3*n-1)//4
    counts = Counter()
    for i, a in enumerate(pool):
        if a**4 > top:
            break
        for j in range(i+1, len(pool)):
            b = pool[j]
            if a*b**3 > top:
                break
            for index in range(j+1, len(pool)):
                c = pool[index]
                abc = a*b*c
                if abc*c > top:
                    break
                # Each fourth prime is < n^(2/5), hence included in pool.
                left = bisect_right(pool, n//(4*abc), lo=index+1)
                right = bisect_right(pool, top//abc, lo=left)
                for d in pool[left:right]:
                    if not is_prime(n-abc*d, primes):
                        continue
                    splits = [(a*b, c*d), (a*c, b*d), (a*d, b*c)]
                    s = sum(4*D*min(u, v) <= n for u, v in splits)
                    z = sum(max(u, v) <= D for u, v in splits)
                    assert s+z <= 3
                    assert s >= 1 or d < 12*a
                    assert s >= 2 or (b < 12*a and d < 12*c)
                    assert s == 3 or (4*D*b*c > n and b*c < 3*D)
                    for k in range(1, 4):
                        assert 3*(3-z-s) <= (3-k)*(3+z) + 3*max(k-s, 0) - (6-k)*z
                    counts[s, z] += 1
    return counts


def check_scale(n, expected, k):
    """Enumerate every admissible four-prime product, with no chosen-subset filter."""
    hist = full_shape(n)
    Q = sum(hist.values())
    h = sum(s*w for (s, z), w in hist.items())
    Z = sum(z*w for (s, z), w in hist.items())
    U = 3*Q-h-Z
    costs = tuple(sum(max(j-s, 0)*w for (s, z), w in hist.items()) for j in (1, 2, 3))
    assert (Q, h, Z, U, *costs, hist[0, 0]) == expected
    assert costs[2] == U+Z
    assert hist[0, 0] >= 2*k and hist[0, 3] >= k
    print(f"N={n} full four-factor layer Q={Q} h={h} Z={Z} U={U} costs={costs} s=z=0 count={hist[0, 0]}")


def measure(n, D, primes, points):
    assert len(points) == len(set(points))
    # Two full rows and four ordinary subrows per d. Index 0 is unused.
    rows = [[0]*(D+1) for _ in range(6)]
    counts = Counter()
    prime_points, four = set(), set()
    for m in points:
        assert type(m) is int and n < 4*m < 3*n
        assert len(factor(n-m, primes)) == 1
        fs = factor(m, primes)
        assert fs[0]**5 > n and len(fs) == len(set(fs))
        r = len(fs)
        assert 1 <= r <= 4
        if r == 1:
            prime_points.add(m)
        if r == 4:
            four.add(fs)
        counts[r] += 1
        for size in range(r+1):
            for sub in combinations(fs, size):
                d = prod(sub)
                if d > D:
                    continue
                rows[0][d] += 1
                rows[1][d] += (-1)**r
                v = m//d
                if v <= D:
                    assert v != d
                    rows[2 + 2*(2*v <= D) + (v < d)][d] += 1
                    if size == 2:
                        counts["B"] += (-1)**r
                        counts["J"] += (r == 3)
                        counts["2Z"] += (r == 4)
                        counts["F0" if 2*min(d, v) <= D else "F1"] += 1 if d > v else -1
    assert {n-m for m in prime_points} == prime_points and n//2 not in prime_points
    # Read the invariants back from the rows, not the layer counts.
    C, H = rows[:2]
    O = [(c-h)//2 for c, h in zip(C, H)]
    S = sum(O[p] for p in primes if p <= D)
    pairs = []
    for d in range(2, D+1):
        if C[d] and len(factor(d, primes)) == 2:
            pairs.append(d)
    V = sum(O[d] for d in pairs)
    E = sum(C[d]-O[d] for d in pairs)
    G = sum(row[d] for row in rows[2:] for d in pairs)
    I = S + V - 3*O[1]
    assert counts["J"] == I + 3*counts[1]
    assert 2*E == 6*counts[4] + counts["2Z"]
    assert G == counts["J"] + counts["2Z"]
    h = sum(C[d]-O[d] for d in pairs if 4*D*d <= n)
    U = 3*counts[4]-counts["2Z"]//2-h
    assert counts["2Z"] % 2 == 0 and U >= 0
    assert G-I-E+h+U == 3*counts[1]
    counts["U"] = U
    assert G-I-2*E == 3*counts[1] - 6*counts[4]
    assert G-counts["B"]-2*I == 6*counts[1]
    assert G-I-E <= 3*counts[1] <= G-I
    return rows, counts, four, (I, E, G)


def check_cycle(cycle, ref_four, zero_four, D):
    """The negative side uses four primes. Each directed edge supplies two triples
    extended by a fourth prime on the positive side, hiding its three pair products.
    """
    vertices = [tuple(pair) for pair in cycle]
    assert all(len(pair) == 2 for pair in vertices)
    assert len(set().union(*vertices)) == 2*len(vertices)
    expected = set()
    triangles = Counter()
    for ab, cd in zip(vertices, vertices[1:] + vertices[:1]):
        expected.add(tuple(sorted(ab+cd)))
        for c in cd:
            triangles[tuple(sorted(ab+(c,)))] += 1
    assert zero_four == expected
    assert all(q[2]*q[3] <= D for q in zero_four)
    assert all(q[0]*q[3] > D and q[1]*q[2] <= D for q in ref_four)
    assert Counter(q[:3] for q in ref_four) == triangles


def check(case, expected):
    n, D = case["N"], case["D"]
    size, k, factorization = expected
    assert D == isqrt(n) and D*D >= (3*n-1)//4
    primes = primes_to(D)
    assert factor(n, primes) == factorization
    ref, zero = case["reference"], case["zero"]
    assert len(ref) == len(zero) == size and set(ref).isdisjoint(zero)
    left, a, aq, invariants = measure(n, D, primes, ref)
    right, b, bq, other = measure(n, D, primes, zero)
    for i in range(6):
        assert left[i] == right[i], (n, "row family", i)
    assert invariants == other == (0, 6*k, 6*k)
    assert a[1] == 2*k and b[1] == 0
    assert (a[4], b[4]) == (2*k, k)
    assert (a["U"], b["U"]) == (6*k, 0)
    assert (a["B"], b["B"]) == (-6*k, 6*k)
    assert all(c["F0"] == c["F1"] == 0 for c in (a, b))
    assert k == len(case["cycle"])
    check_cycle(case["cycle"], aq, bq, D)
    # Interpolation between the Boolean endpoints attains the signed-row bound.
    for e in (0, Fraction(1, 3), 6*k, 12*k, 12*k+1):
        t = min(Fraction(e, 12*k), 1)
        B = (1-t)*a["B"] + t*b["B"]
        P = (1-t)*a[1] + t*b[1]
        assert abs(B-a["B"]) <= e and P == max(0, 2*k-Fraction(e, 6))
    print(f"N={n} D={D} size={size} identical entries={6*D} "
          f"P=[0,{2*k}] B=+/-{6*k} zero threshold={12*k}")


def check_old_witnesses():
    old = HERE.parent / "ip19_orientation" / "witnesses.json"
    cases = json.loads(old.read_text(encoding="utf-8"))["cases"]
    for case, expected in zip(cases, ((6, 0), (7, 1)), strict=True):
        n, D = case["N"], case["D"]
        primes = primes_to(D)
        ref, _, _, a = measure(n, D, primes, case["reference"])
        zero, _, _, b = measure(n, D, primes, case["zero"])
        assert ref[:2] == zero[:2] and ref[2:] != zero[2:]
        assert (a[2], b[2]) == expected
        print(f"N={n} old subsets separated by G={a[2]} vs {b[2]}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    check_old_witnesses()
    cases = json.loads((HERE / "witnesses.json").read_text(encoding="utf-8"))
    expected = [(130, 3, (2, 3, 5, 7, 11, 13, 17, 19, 23)), (185, 4, (2, 227603483))]
    for case, params in zip(cases, expected, strict=True):
        check(case, params)
    check_scale(223092870, (12397, 5628, 11886, 19677, 7687, 19354, 31563, 2312), 3)
    check_scale(455206966, (4723, 2281, 4484, 7404, 2784, 7266, 11888, 771), 4)
    print("PASS: finite subsets and two full four-factor layers only.")
