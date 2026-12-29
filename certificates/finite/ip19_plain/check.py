"""Full ordinary short rows. Exact primal and dual certificates, no solver."""
from array import array
from collections import Counter
from fractions import Fraction
from itertools import accumulate
import json
import runpy
from math import isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
N1, N2 = 9699690, 9699722


def table(n):
    # Each composite gets a prime divisor, not necessarily the smallest.
    factor = array("H", [0])*(n+1)
    for p in range(2, isqrt(n)+1):
        if not factor[p]:
            factor[p*p::p] = array("H", [p])*(n//p-p+1)
    return factor


def window(n, factor):
    D = isqrt(n)
    classes, kinds, counts = Counter(), {}, Counter()
    primes = 0
    # N-m is an odd prime in the same strict central window.
    for m in range((n//4+1) | 1, (3*n-1)//4+1, 2):
        if factor[n-m]:
            continue
        if not factor[m]:
            primes += 1
            continue
        fs = []
        t = m
        while factor[t]:
            p = factor[t]
            fs.append(p)
            t //= p
        fs.append(t)
        if len(set(fs)) != len(fs) or min(fs)**5 <= n:
            continue
        assert 2 <= len(fs) <= 4 and prod(fs) == m
        short = [1]
        for p in fs:
            short += [d*p for d in short if d*p <= D]
        sig = tuple(sorted(short[1:]))
        singles = sum(not factor[d] for d in sig)
        edges = len(sig)-singles
        if len(fs) == 2:
            assert singles in (1, 2) and not edges
            kind = f"S{singles}"
        elif len(fs) == 3:
            kind = {(3, 0): "G", (2, 1): "H", (3, 1): "K"}[singles, edges]
        else:
            assert singles == 4 and 3 <= edges <= 6
            kind = f"Q{edges-3}"
        assert kinds.setdefault(sig, kind) == kind
        classes[sig] += 1
        counts[kind] += 1
    assert (primes, sum(classes.values()), len(classes)) == (
        (118980, 180061, 41647) if n == N1 else (27081, 41081, 9780))
    assert [counts[k] for k in ("S1", "S2", "H", "K", "G", "Q0", "Q1", "Q2", "Q3")] == (
        [136760, 11129, 2022, 5142, 24651, 96, 115, 107, 39] if n == N1 else
        [31169, 2544, 495, 1173, 5609, 24, 33, 25, 9])
    return primes, classes, kinds


def rows(masses, D):
    out = [0]*(D+1)
    for sig, z in masses.items():
        for d in sig:
            out[d] += z
    return out


def decode(record, keys, den):
    # "twos" stores gaps between one-based class ranks with total mass 2.
    assert all(type(v) is int and v > 0 for v in record["twos"])
    entries = [(i, 2*den) for i in accumulate(record["twos"])] + record["other"]
    mass = {}
    for i, z in entries:
        assert type(i) is int and 1 <= i <= len(keys) and type(z) is int and z > 0
        sig = keys[i-1]
        assert sig not in mass
        mass[sig] = z
    return mass


def constant():
    """Integrate lambda after t=x/(1-x) via geometric series with rational remainders."""
    def log(x):
        u = (x-1)/(x+1)
        assert 0 <= u <= Fraction(1, 2)
        return 2*sum(u**k/k for k in range(1, 193, 2))

    def dilog(x):
        assert abs(x) <= Fraction(1, 2)
        return sum(x**k/k**2 for k in range(1, 97))

    a, b = Fraction(1, 4), Fraction(3, 7)
    log2 = log(Fraction(2))
    # Li_2(-1) = -Li_2(1/2) - log(2)^2/2.
    integral = (dilog(b)-2*dilog(-b)-2*dilog(a)+dilog(-a)-dilog(Fraction(1, 2))
                -log2**2/2+2*log2*log(1/b)+dilog(b/4))
    value = 2*integral/3
    # Each Li_2 remainder <= 2^-96, each log remainder < 2^-190.
    error = Fraction(1, 2**88)
    assert Fraction("0.63782819331023431") < value-error < value+error < Fraction("0.63782819331023432")
    k = Fraction(101, 100)
    assert (3*k*k-1)/(3-k*k)*(log(Fraction(5, 2))+error) < Fraction(24, 25)
    print("0.63782819331023431 < 2 J_G < 0.63782819331023432")


def overlap(n, factor):
    """A four-prime product with all six short edges. Directly recount every divisor."""
    points = {
        N1: ((2445367, 2425531, 2425589, 2425609, 2426719, 2425931, 2427049, 2425121, 2425439),
             (3346687, 3889393, 4796977, 5038697, 6151657, 7112759, 2424971, 2424973, 2424991)),
        N2: ((3457243, 2424943, 2431159, 2430193, 2432653, 2425243, 2427049, 2428831, 2429149),
             (4868053, 5032333, 6257551, 5678623, 6912313, 7108201, 2425069, 2425261, 2425453)),
    }
    D = isqrt(n)
    A, B = points[n]
    assert len(A) == len(B) == 9 and len(set(A+B)) == 18
    for m in A+B:
        assert n < 4*m < 3*n and not factor[n-m]
        assert all(m % p or (p**5 > n and m % (p*p)) for p in range(2, D+1) if not factor[p])
    assert sum(not factor[m] for m in A) == 0
    assert sum(not factor[m] for m in B) == 3
    singles, edges = {}, {}
    for d in range(2, D+1):
        v = sum(m % d == 0 for m in A)
        assert v == sum(m % d == 0 for m in B)
        if v:
            (edges if factor[d] else singles)[d] = v
    assert len(singles) == 4 and prod(singles) == A[0]
    assert len(edges) == 6 and all(4*D*d > n for d in edges)
    assert (sum(singles.values()), sum(edges.values())) == (12, 6)
    assert all(p*q <= D and p*q in edges for p in singles for q in singles if p < q)
    assert all(p > 4 and p*q < n//4 for p in singles for q in singles)


def two_tails(n, counts, factor):
    """Exact extrema at the cut points, including equality in the upper window test."""
    D = isqrt(n)
    U = {p: v for p, v in enumerate(counts) if v and not factor[p]}
    V = {d: v for d, v in enumerate(counts) if v and factor[d]}
    u = max(sum(w*((p >= r)+(4*p*r >= 3*n)) for p, w in U.items())
            for r in set(U) | {D} if 4*r*r >= 3*n)
    v = min([2*sum(w for d, w in V.items() if 4*d*d > n)] +
            [sum(w*((d > s)+(4*d*s > n)) for d, w in V.items())
             for s in V if 4*s*s >= n])
    return sum(U.values()), sum(V.values()), Fraction(u, 2), Fraction(v, 2)


def first_cutoff(n, P, classes, target):
    """Direct integer witnesses on both sides of the first forcing cutoff."""
    M = P+sum(classes.values())
    for D in (78, 79):
        sizes = Counter()
        for sig, count in classes.items():
            sizes[tuple(d for d in sig if d <= D)] += count
        used = 0
        for p in range(2, D+1):
            assert target[p] <= 2*sizes[p,]
            used += target[p]
        assert used <= M
        raw = M-used-2*sizes[()]
        assert max(0, raw) <= P
        assert (used, sizes[()], raw) == {
            (N1, 78): (77006, 111220, -405), (N1, 79): (80823, 108287, 1644),
            (N2, 78): (17623, 25377, -215), (N2, 79): (18490, 24718, 236),
        }[n, D]
        print(f"  D={D}: raw score {raw}, exact minimum {max(0, raw)}")


def verify(case, factor):
    n = case["n"]
    D = isqrt(n)
    P, classes, kinds = window(n, factor)
    keys = sorted(classes)
    target = rows(classes, D)
    labels = [d for d, v in enumerate(target) if v]
    assert len(labels) == 494
    print(f"N={n}: P={P}, composites={sum(classes.values())}, classes={len(keys)}")
    first_cutoff(n, P, classes, target)
    runpy.run_path(str(HERE / "cutoff.py"))["audit"](n, P, classes)
    overlap(n, factor)
    singles, edges, bonus, cost = two_tails(n, target, factor)
    phi = P+sum(classes.values())-singles+edges
    print(f"  Phi={phi}, tail bonus={bonus}, cost={cost}, lower bound={phi+bonus-cost}")
    for name, cap in (("free", None), ("box", 2)):
        data = case[name]
        den, scale = data["denominator"], data["price_denominator"]
        assert all(type(i) is int and i > 0 for i in (den, scale))
        mass = decode(data, keys, den)
        assert all(type(i) is int for i in data["prices"])
        prices = dict(zip(labels, data["prices"], strict=True))
        upper = sum(target[d]*v for d, v in prices.items())
        for sig in keys:
            fee = sum(prices[d] for d in sig)
            if cap is None:
                assert fee >= scale
            else:
                assert mass.get(sig, 0) <= cap*classes[sig]*den
                upper += cap*classes[sig]*max(0, scale-fee)
            # Strict dual inequalities force the indicated classes at any optimum.
            if kinds[sig] == "G":
                assert 2*fee >= 5*scale and sig not in mass
            if cap and kinds[sig] in ("Q1", "Q2", "Q3"):
                assert 2*fee <= -scale and mass[sig] == cap*classes[sig]*den
            if not cap and n == N1 and kinds[sig] in ("H", "Q0"):
                assert fee > scale and sig not in mass
        expected = [den*v for v in target]
        assert rows(mass, D) == expected
        value = Fraction(sum(mass.values()), den)
        assert value == Fraction(upper, scale)
        loss = value-sum(classes.values())
        # Assign the remaining C_1 mass to prime sites, all invisible at d>1.
        assert 0 <= P-loss <= P and P-loss >= phi+bonus-cost
        assert loss == {N1: {"free": Fraction(5128937, 81), "box": Fraction(108703, 2)},
                        N2: {"free": Fraction(254875, 18), "box": 12371}}[n][name]
        print(f"  {name}: loss={loss}, minimum={P-loss}, denominators={den},{scale}")
        if cap:
            if n == N1:
                assert den == 2
                for sig, delta in (((43, 67, 1361, 2881), 1), ((43, 67, 2473, 2881), -1),
                                   ((1361, 2473), 1), ((1361,), -2)):
                    mass[sig] += delta
            assert all(0 <= z <= 2*den*classes[k] and z % den == 0 for k, z in mass.items())
            assert rows(mass, D) == expected
            whole_loss = sum(mass.values())//den-sum(classes.values())
            assert 0 <= whole_loss == int(loss) <= P
            print(f"  integer box: loss={whole_loss}, minimum={P-whole_loss}")


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    constant()
    runpy.run_path(str(HERE / "threshold.py"))["check"]()
    runpy.run_path(str(HERE / "shift.py"))["check"]()
    cases = json.loads((HERE / "ordinary.json").read_text(encoding="utf-8"))
    assert [case["n"] for case in cases] == [N1, N2]
    factor = table(N2)
    assert prod(p for p in range(2, 20) if not factor[p]) == N1 and not factor[N2//2]
    for case in cases:
        verify(case, factor)
    print("PASS: ordinary rows only, two finite centers.")


if __name__ == "__main__":
    check()
