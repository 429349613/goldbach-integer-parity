"""Exact 1/21 LP certificate and a 1/43 feasible table. No prime existence is tested."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations


def partitions(left, minimum=3):
    if not left:
        yield ()
    for x in range(minimum, left+1):
        for rest in partitions(left-x, x):
            yield (x,)+rest


def column(shape):
    # Each choice of slots counts separately, even for repeated exponent bins.
    return Counter(part for k in range(1, len(shape)+1) for part in combinations(shape, k)
                   if sum(part) <= 10)


def price(tag):
    if len(tag) == 1:
        return 264
    if len(tag) == 2:
        return {(3, 3): -127, (3, 4): -110}.get(tag, -100)
    return {(3, 3, 3): 45, (3, 3, 4): 34}[tag]


def one_copy():
    """Finite arithmetic in the no-repetition obstruction, proved in the note."""
    # Multiplicities at one pair of distinct 3-labels in a unit lift.
    # h counts 7-tuples, a and b the negative 6-tuples, c the positive 5-tuples.
    possibilities = []
    for h in range(11):
        for a in range(43):
            for b in range(36):
                c = 3*b  # 334 faces through this pair
                if c+h == a+b and c+5*h == 3*a+b:
                    possibilities.append((h, a, b, c))
    assert possibilities == [(2*j, 4*j, j, 3*j) for j in range(6)]
    # Summing h=2b around one vertex gives 6*h_v = 4*b_v.
    assert all(h % 2 == 0 for h in range(11) if 6*h % 4 == 0)
    # Ten distinct columns would imply rank 5 of the self-orthogonal row code.
    assert [r for r in range(1, 11) if 2*r <= 10 and 2**(r-1) >= 10] == [5]
    # The weight/2 mod 2 map is linear on this code (even intersections).
    for i in range(0, 11, 2):
        for j in range(0, 11, 2):
            for a in range(0, min(i, j)+1, 2):
                assert ((i+j-2*a)//2) % 2 == (i//2+j//2) % 2
    # All ones has weight 10. No word of weight 2, nor its complement.
    assert [w for w in range(1, 11) if w % 4 == 0 and w not in (2, 8)] == [4]
    assert (2**4-1)*4 % 2**3 != 0
    print("One-copy incidence equations and the binary weight contradiction checked.")


def grid43():
    """Counterexample to transferring the 21-grid lower bound to arbitrary exponents."""
    primary = {
        (6, 11, 13, 13): 2160, (6, 12, 12, 13): 8760, (7, 9, 9, 18): 4240,
        (7, 12, 12, 12): 1460, (8, 8, 8, 19): 4665, (8, 8, 11, 16): 270,
        (8, 8, 13, 14): 540, (6, 6, 6, 8, 17): 1080, (6, 6, 6, 9, 16): 8480,
        (6, 6, 7, 8, 16): 13725, (6, 8, 8, 8, 13): -360,
        (6, 6, 6, 6, 6, 13): -2544, (6, 6, 6, 6, 7, 12): -4380,
        (6, 6, 6, 6, 8, 11): -540, (6, 6, 6, 7, 9, 9): -4240,
        (6, 6, 7, 8, 8, 8): -4575, (6, 6, 6, 6, 6, 6, 7): 1990,
    }
    singles = {6: 24360, 7: 8220, 8: 15075, 9: 8480, 11: 1890, 12: 17520,
               13: 10716, 14: 540, 16: 22475, 17: 1080, 18: 4240, 19: 4665}
    signed = {(43,): 88530, **primary}
    signed.update({(x, 43-x): -w for x, w in singles.items()})
    assert (len(primary), len(singles), len(signed)) == (17, 12, 30)
    rows = Counter()
    eps = Q(1, 10000)
    for shape, w in signed.items():
        assert sum(shape) == 43 and len(shape) <= 7 and tuple(sorted(shape)) == shape
        assert Q(min(shape), 43)-eps > Q(1, 8)
        if shape in primary:
            assert max(shape) <= 19 and len(shape) >= 4
        for k in range(len(shape)+1):
            for tag in combinations(shape, k):
                x = Q(sum(tag), 43)
                if sum(tag) <= 21:
                    assert k <= 3 and x+k*eps < Q(49, 100)
                    rows[tag] += w
                else:
                    assert x-k*eps > Q(51, 100)
    assert not any(rows.values())
    cost = sum(max(0, w) for w in signed.values())
    assert cost == 135900 and sum(max(0, w) for w in primary.values()) == 47370
    assert Q(2*cost-3*88530, 88530) == Q(207, 2951) < Q(3, 41)
    print("43-grid: 17 main shapes, 12 singleton repairs, P=88530, K=135900, excess ratio 207/2951.")


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    eps = Q(1, 10000)
    assert Q(3, 21)-eps > Q(1, 8)
    assert Q(10, 21)+7*eps < Q(1, 2) and Q(11, 21)-7*eps > Q(52, 100)
    assert 7*eps+Q(1, 1000) < Q(1, 21)
    one_copy()
    grid43()
    shapes = list(partitions(21))
    rows = {s: column(s) for s in shapes}
    tags = set().union(*rows.values())
    assert len(shapes) == 60 and Counter(map(len, tags)) == {1: 8, 2: 9, 3: 2}
    prices = {s: sum(price(k)*v for k, v in A.items()) for s, A in rows.items()}
    P = (21,)
    G = {s for s in shapes if len(s) == 3 and max(s) <= 10}
    other = set(shapes)-G-{P}
    assert len(G) == 10 and len(other) == 49
    assert prices[P] == 0 and all(prices[s] == 792 for s in G)
    assert all(264 <= prices[s] <= 756 for s in other)

    signed = {P: 410, (3, 6, 6, 6): 70, (4, 4, 4, 9): 35,
              (3, 3, 3, 4, 8): 105, (3,)*7: 10,
              (3, 3, 3, 3, 3, 6): -42, (3, 3, 3, 4, 4, 4): -35}
    net = Counter()
    for s, t in signed.items():
        net.update({k: v*t for k, v in rows[s].items()})
    assert {k: v for k, v in net.items() if v} == {
        (3,): 140, (4,): 105, (6,): 168, (8,): 105, (9,): 35}
    for i, in sorted(k for k in net if len(k) == 1 and net[k]):
        signed[i, 21-i] = -net[i,]

    totals = Counter()
    for s, t in signed.items():
        assert prices[s] == (0 if s == P else 756 if t > 0 else 264)
        for tag, count in rows[s].items():
            totals[tag, 1 if t > 0 else -1] += abs(t)*count
    assert all(totals[k, 1] == totals[k, -1] for k in tags)
    assert [totals[k, 1] for k in ((3, 3), (3, 4), (3, 6), (4, 4), (3, 3, 3), (3, 3, 4))] == [
        525, 315, 210, 105, 455, 315]
    assert sum(signed.values()) == 0 and not G.intersection(signed)
    K = sum(v for v in signed.values() if v > 0)
    assert K == 630 and 41*K == 63*signed[P] and 2*K-3*signed[P] == 30
    # Independent directions: a G and two P against three short-long pairs.
    for s in G:
        assert rows[s] == sum((rows[i, 21-i] for i in s), Counter())
    print("60 shapes, 19 rows, 10 G shapes. Other prices between 264 and 756, G=792.")
    print("P=410, K=630, excess 15 for 205 missing G. Exact on the aggregate grid only.")


if __name__ == "__main__":
    check()
