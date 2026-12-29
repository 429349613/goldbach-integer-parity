"""Endpoint patterns for short rows and a rational bracket for J(1/8,1-theta)."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
THETA = Q(5082, 10000)


def subsets(items):
    for mask in range(1 << len(items)):
        yield {a for i, a in enumerate(items) if mask >> i & 1}


def small():
    graphs = 0
    counts, hits = Counter(), Counter()
    for n in range(1, 6):
        vertices = range(n)
        pairs = list(combinations(vertices, 2))
        for long in subsets(pairs):
            if any(len(set(x+y)) == 4 for x, y in combinations(long, 2)):
                continue
            graphs += 1
            edges = set(pairs)-long
            triangles = [t for t in combinations(vertices, 3) if set(combinations(t, 2)) <= edges]
            for faces in subsets(triangles):
                counts[n] += 1
                F = 10*n-4*len(edges)+len(faces)  # ten times the price
                c = tuple(sorted(sum(i in e for e in edges)-sum(i in t for t in faces)
                                 for i in vertices))
                assert 10 <= F <= 30
                if F in (10, 30):
                    hits[n, F, len(edges), len(faces), c] += 1
                    if n == 5 and F == 30:
                        used = set().union(*edges)
                        assert len(used) == 4 and edges == set(combinations(used, 2))
                        assert faces == set(combinations(used, 3))
                else:
                    # With sum x_i <= 1, use min/max coefficient for W=sum c_i*x_i.
                    assert 21 <= 2*F+min(0, *c) and 2*F+max(0, *c) <= 59
    assert graphs == 114 and counts == {1: 1, 2: 2, 3: 9, 4: 76, 5: 3744}
    assert hits == {(1, 10, 0, 0, (0,)): 1, (3, 30, 0, 0, (0,)*3): 1,
                    (5, 10, 10, 0, (4,)*5): 1, (5, 30, 6, 4, (0,)*5): 5}
    print("n<=5: 114 graphs,", sum(counts.values()), "edge/face patterns")


def six():
    # All pairs short. Each of ten complementary face splits admits
    # either side alone, or both. Use signs -1 on the short side, +1 opposite.
    vertices = range(6)
    cuts = [(t, tuple(i for i in vertices if i not in t))
            for t in combinations(vertices, 3) if 0 in t]
    assert len(cuts) == 10
    equal = defaultdict(list)
    count = 0
    for mask in product(range(3), repeat=10):
        count += 1
        both = mask.count(2)
        deg = [0]*6
        twice = [0]*6
        for (left, right), choice in zip(cuts, mask, strict=True):
            for i in left:
                deg[i] += choice != 1
                twice[i] += 1 if choice == 1 else -1
            for i in right:
                deg[i] += choice != 0
                twice[i] += 1 if choice == 0 else -1
        c = tuple(5-z for z in deg)
        assert list(2*x for x in c) == twice and sum(deg) == 3*(10+both)
        F = 60-4*15+10+both
        assert 10 <= F <= 20
        # -both/2 <= W <= (10-both)/2. In the case both=0, W is
        # strictly positive because each chosen face has smaller product.
        assert 40 <= 4*F-both and 4*F+10-both <= 80
        if F == 10:
            equal[c].append(mask)
    assert count == 3**10 and sum(map(len, equal.values())) == 2**10

    # Two different selections with identical incidence vectors cannot
    # include a realizable one: it uniquely minimizes the sum of face logs.
    assert Counter(map(len, equal.values())) == {1: 332, 2: 90, 3: 60, 6: 30, 7: 20, 12: 1}
    feasible = Counter()
    for c, choices in equal.items():
        if len(choices) != 1:
            continue
        form = tuple(sorted(c))
        feasible[form] += 1
        # Strict exponent realizations only. They do not test prime reflections.
        v = c
        if form == (-4, 0, 0, 0, 2, 2):
            v = tuple({-4: -5, 0: -1, 2: 4}[x] for x in c)
        if form == (-2, -2, 0, 0, 0, 4):
            v = tuple({-2: -4, 0: 1, 4: 5}[x] for x in c)
        x = [Q(1, 6)+Q(t, 121) for t in v]
        assert min(x) > Q(1, 8) and sum(x) == 1
        assert all(a+b < Q(1, 2) for a, b in combinations(x, 2))
        for cut, bit in zip(cuts, choices[0], strict=True):
            assert sum(x[i] for i in cut[bit]) < 1-THETA
            assert sum(x[i] for i in cut[1-bit]) > THETA
        assert sum(a*b for a, b in zip(x, c, strict=True)) > 5*(2*THETA-1)
    assert feasible == {(-5, 1, 1, 1, 1, 1): 6, (-4, 0, 0, 0, 2, 2): 60,
                        (-3, -1, -1, 1, 1, 3): 180, (-2, -2, -2, 2, 2, 2): 20,
                        (-2, -2, 0, 0, 0, 4): 60, (-1, -1, -1, -1, -1, 5): 6}
    print("n=6: 59049 patterns, 1024 price-one selections, 332 strict exponent patterns")


def seven():
    vertices = range(7)
    pairs, triples = list(combinations(vertices, 2)), list(combinations(vertices, 3))
    assert 70-4*len(pairs)+len(triples) == 21
    assert all(sum(i in v for v in pairs)-sum(i in v for v in triples) == -9 for i in vertices)
    print("n=7: price 21/10, second coefficients all -9")


def separate():
    """F sharp = F + W/20 - (2 theta-1)*|E|/120 for 1/2 < theta <= THETA.

    Each comparison of bounds is affine in delta, so check both endpoints.
    n=1 and n=3 with no edges have W=0 and no edge penalty.
    """
    for delta in (Q(0), 2*THETA-1):
        fee, gap = delta/120, delta/20
        # n<=5, nonextremal cases from small().
        assert Q(21, 20)-10*fee >= 1+gap and Q(59, 20) <= 3-gap
        # n=5: complete graph with no faces has W=4*sum x_i > 5/2.
        assert 1+Q(1, 8)-10*fee >= 1+gap and 1+Q(1, 5) <= 3-gap
        # n=5: complete four-set with an isolated vertex has W=0.
        assert 1+gap <= 3-6*fee == 3-gap
        # n=6: if no double-short split, 2W > 10*delta, else use h>=1.
        assert delta/4-15*fee >= gap and Q(3, 40)-15*fee >= gap
        assert 2 <= 3-gap
        # n=7: W=-9*sum x_i and sum x_i <= 1.
        assert Q(21, 10)-Q(9, 20)-21*fee >= 1+gap and Q(21, 10) <= 3-gap
    print("F sharp: only n=1 at 1, only n=3 without edges at 3. Gap >= (2 theta-1)/20.")


def root():
    base = runpy.run_path(str(HERE / "orientation.py"))
    log, li, odds = base["log_value"], base["li"], base["odds"]
    err = Q(1, 10**30)
    assert 1000*(base["LOG_ERROR"]+base["LI_ERROR"]) < err
    left = Q("0.5081344619364213018633296650")
    right = left+Q(1, 10**28)
    assert Q(1, 2) < left < right < THETA < Q(9, 16)
    for theta, low, high in ((left, 189, 192), (right, -259, -256)):
        a, b = Q(1, 8), 1-theta
        assert 0 < 1-2*b < a < 1-a-b < b < Q(1, 2)
        x, y, z = map(odds, (a, 1-a-b, b))
        rising = log(z)*log(y/x)+li(z*y)-li(z*x)-li(-y)+li(-x)
        falling = -log(x)*log(z/y)-li(x*z)+li(x*y)+li(-z)-li(-y)
        gap = (rising+falling)/3-Q(1, 2)
        assert low*err < gap-err < gap+err < high*err
        print(f"theta numerator over 10^28: {int(theta*10**28)}, "
              f"10^30*(J-1/2) in ({low},{high})")


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    small()
    six()
    seven()
    separate()
    root()


if __name__ == "__main__":
    check()
