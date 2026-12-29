"""Full ordinary rows, cap 2, all composite positions. Finite exact tests only."""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
import json
from math import comb, factorial, isqrt
from pathlib import Path

END = 3**8
HERE = Path(__file__).resolve().parent


def prime(v):
    return v >= 2 and all(v % d for d in range(2, isqrt(v)+1))


def window(n, primes, divisors):
    """Group by the complete list of nontrivial short divisors, including powers."""
    D = isqrt(n)
    P, counts = 0, Counter()
    for m in range(n//4+1, (3*n-1)//4+1):
        if not primes[n-m]:
            continue
        assert m > D
        if primes[m]:
            P += 1
        else:
            full = divisors[m]
            sig = full[:bisect_right(full, D)]
            assert sig
            counts[sig] += 1
    return P, counts


def labels(counts):
    return sorted(set().union(*counts))


def bound(counts, den, values):
    """Upper bound on prime loss via all preserved nontrivial ordinary rows."""
    assert type(den) is int and den > 0 and all(type(v) is int for v in values)
    price = dict(zip(labels(counts), values, strict=True))
    return Q(sum(c*abs(den-sum(price[d] for d in sig)) for sig, c in counts.items()), den)


def feasible(counts, P, den, values):
    """z is the class sum of w'-1. Unlisted frozen positions retain unit weight."""
    assert type(den) is int and den > 0
    row = Counter()
    for sig, v in zip(sorted(counts), values, strict=True):
        assert type(v) is int and abs(v) <= counts[sig]*den
        for d in sig:
            row[d] += v
    assert not any(row.values())
    loss = Q(sum(values), den)
    assert 0 <= loss <= P  # Retain P-loss at prime positions to match C_1.
    return loss


def scan(data, primes, divisors):
    """Check the 1/6 rule for every center, and all 2q before freezing."""
    plain = {n: (k, v) for n, k, v in data["plain"]}
    frozen = {n: (k, v) for n, k, v in data["frozen"]}
    zeros = dict(data["zero"])
    semis = {p*q for p in range(2, 82) for q in range(p, 82)
             if primes[p] and primes[q]}
    initial, sixth, twice = [], [], []

    def blocked(n, P, counts, extra):
        D = isqrt(n)
        ds = labels(counts)
        for z in (D, 3*n//(4*D), 2*D//3, D//2):
            price = [int(d <= z) if primes[d] else -int(d in semis) for d in ds]
            if bound(counts, 1, price) < P:
                return
        assert bound(counts, *extra.pop(n)) < P

    for n in range(64, END, 2):
        P, counts = window(n, primes, divisors)
        assert P > 0 and n < 5**6 and 2 not in labels(counts)
        if primes[n//2]:
            twice.append(n)
        # For these two subfamilies we also classify the original linear system.
        if n < 3**6 or primes[n//2]:
            if n in zeros:
                assert feasible(counts, P, 1, zeros.pop(n)) == P
                initial.append(n)
                if n < 3**6:
                    sixth.append(n)
            else:
                blocked(n, P, counts, plain)
        # A zero quadratic surplus at p=3 fixes every multiple to 1.
        rest = {k: c for k, c in counts.items() if 3 not in k}
        blocked(n, P, rest, frozen)
    assert not plain and not frozen and not zeros
    assert sixth == [68, 86, 158, 188, 194, 314, 428, 446]
    before = [n for n in initial if n in twice]
    assert len(twice) == 451 and len(before) == 21
    print("3249 centers, zero feasible after 1/6 freezing:", sixth)
    print("2q centers feasible before freezing:", before)
    print("Fixing all multiples of 3 blocks every center in the scan.")


def single(case, P, counts, primes):
    """Exact minima upon freezing each nonempty short prime row separately."""
    tested = []
    for p, d, price, den, real, integer in case["rows"]:
        tested.append(p)
        rest = {k: c for k, c in counts.items() if p not in k}
        achieved = feasible(rest, P, 1, integer)
        if d:
            top = bound(rest, d, price)
            assert top < P and top == feasible(rest, P, den, real)
            assert achieved == int(top)
        else:
            assert achieved == P
            top = Q(P)
        if top < P:
            print(f"N={case['n']} p={p}: prime minimum real={P-top} integer={P-achieved}")
    assert tested == [p for p in labels(counts) if primes[p]]


def quadratic(case, P, counts):
    """Exact least sum (w'-1)^2 on the p=3 row subject to P(w')=0."""
    n = case["n"]
    assert 3**6 < n < 5**6
    keys = sorted(counts)
    paid = [int(3 in s) for s in keys]
    c = [counts[s] for s in keys]

    def prices(pair):
        den, vector = pair
        assert type(den) is int and den > 0 and all(type(x) is int for x in vector)
        y = dict(zip([1]+labels(counts), (Q(v, den) for v in vector), strict=True))
        return y[1], [y[1]+sum(y[d] for d in sig) for sig in keys]

    den, real = case["real"]
    assert feasible(counts, P, den, real) == P
    z = [Q(v, den) for v in real]
    # Class-wise uniform distribution attains the Cauchy lower bound.
    E = sum(a*t*t/b for a, t, b in zip(paid, z, c, strict=True))
    _, dual = prices(case["gradient"])
    for a, t, b, y in zip(paid, z, c, dual, strict=True):
        r = 2*a*t/b-y
        assert r == 0 or (t == -b and r > 0) or (t == b and r < 0)
    # Integer changes 0,+1,-1 give class cost at least |z| on a paid row.
    ix = case["integer"]
    assert feasible(counts, P, 1, ix) == P
    value = sum(a*abs(t) for a, t in zip(paid, ix, strict=True))
    lam, dual = prices(case["tangent"])
    lower = P*lam-sum(b*max(0, abs(y)-a) for b, y, a in zip(c, dual, paid, strict=True))
    assert value == lower and E > 0
    assert (E, value) == {866: (Q(2220120, 428857), 10),
                          4058: (Q(596934064194883, 150918744921000), 12)}[n]
    degree = sum(a*b for a, b in zip(paid, c, strict=True))
    print(f"N={n} P={P} C3={degree}: zero requires surplus real={E} integer={value}")


def elementary():
    """Direct rows at N=68 and the rational coarse-volume gap."""
    n = 68
    positions = [m for m in range(n//4+1, 3*n//4) if prime(n-m)]
    assert positions == [21, 25, 27, 31, 37, 39, 45, 49]
    x = [1, -1, -1, 1, 1, -1, 1, -1]
    assert all(a == 1 for m, a in zip(positions, x, strict=True) if prime(m))
    for d in range(1, isqrt(n)+1):
        assert not sum(a for m, a in zip(positions, x, strict=True) if m % d == 0)
    g = Q(1, 12)*(36+36+27)/3/factorial(3)
    f = Q(6**5, 6**4*factorial(4)*factorial(5))
    assert 2*g+6*f == Q(223, 240) < 1


def alternating_orders():
    """Exhaust one three-block Bonferroni product with nonempty error terms."""
    from itertools import product
    orders = (2, 4, 6)
    for hits in product(range(10), repeat=len(orders)):
        whole = 1
        upper = 0
        for n, k in zip(hits, orders, strict=True):
            block = sum((-1)**i*comb(n, i) for i in range(k+1))
            miss = comb(n, k+1)
            assert 0 <= block-int(n == 0) <= miss
            upper = upper*block+whole*miss
            whole *= block
        assert 0 <= whole-int(not any(hits)) <= upper


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    elementary()
    alternating_orders()
    data = json.loads((HERE / "idempotent.json").read_text(encoding="utf-8"))
    primes = [prime(v) for v in range(END)]
    divisors = [tuple(d for d in range(2, isqrt(END)+1) if m % d == 0) for m in range(END)]
    scan(data, primes, divisors)
    assert [case["n"] for case in data["single"]] == [68, 866, 4058]
    assert [case["n"] for case in data["quadratic"]] == [866, 4058]
    for case in data["single"]:
        single(case, *window(case["n"], primes, divisors), primes)
    for case in data["quadratic"]:
        quadratic(case, *window(case["n"], primes, divisors))
    print("PASS: finite windows only. No additional symmetry of prime weights imposed.")


if __name__ == "__main__":
    check()
