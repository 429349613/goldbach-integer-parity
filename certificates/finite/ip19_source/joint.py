"""One finite center. Simultaneous quadratic errors on the two active small rows."""
from collections import Counter
from fractions import Fraction as Q
import json
from math import isqrt
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
N, SMALL = 15658, (3, 5)


def prices(pair, classes, labels):
    den, vector = pair
    assert type(den) is int and den > 0 and all(type(a) is int for a in vector)
    y = dict(zip([1]+labels, (Q(u, den) for u in vector), strict=True))
    return y[1], [y[1]+sum(y[d] for d in sig) for sig in classes]


def lower(pair, P, classes, labels, sizes, cost):
    """Dual for the integer objective sum cost_s |z_s|."""
    lam, fees = prices(pair, classes, labels)
    return P*lam-sum(c*max(0, abs(g)-a) for c, g, a in zip(sizes, fees, cost, strict=True))


def expand(primes, counts, z, real):
    """Read all raw C_d and both squared errors independently from site weights."""
    by = dict(zip(sorted(counts), z, strict=True))
    pending = by.copy()
    rows = Counter()
    E = Counter()
    for m in range(N//4+1, (3*N-1)//4+1):
        if not primes[N-m]:
            continue
        sig = tuple(d for d in range(2, isqrt(N)+1) if m % d == 0)
        if primes[m]:
            change = -1
        elif real:
            change = by[sig]/counts[sig]
        else:
            change = (pending[sig] > 0)-(pending[sig] < 0)
            pending[sig] -= change
        assert -1 <= change <= 1
        for d in (1,)+sig:
            rows[d] += change
            if d in SMALL:
                E[d] += change**2
    assert not any(rows.values()) and (real or not any(pending.values()))
    return E[3], E[5]


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    base = runpy.run_path(str(HERE / "idempotent.py"))
    data = json.loads((HERE / "joint.json").read_text(encoding="utf-8"))
    assert data["n"] == N and 5**6 < N < 7**6 and base["prime"](N//2)
    primes = [base["prime"](j) for j in range(N)]
    divisors = [tuple(d for d in range(2, isqrt(N)+1) if m % d == 0) for m in range(N)]
    P, counts = base["window"](N, primes, divisors)
    classes = sorted(counts)
    labels = base["labels"](counts)
    assert tuple(p for p in labels if primes[p] and p**6 <= N) == SMALL
    sizes = [counts[k] for k in classes]
    C3, C5 = [sum(counts[k] for k in classes if p in k) for p in SMALL]
    assert (P, sum(sizes), len(classes), C3, C5) == (119, 749, 308, 432, 219)
    print(f"N={N} P={P} C3={C3} C5={C5}")
    for p, expected in ((3, 60), (5, 44)):
        rec = data["freeze"][str(p)]
        rest = {k: v for k, v in counts.items() if p not in k}
        top = base["bound"](rest, *rec["price"])
        assert top == base["feasible"](rest, P, 1, rec["integer"]) == P-expected
        print(f"Frozen p={p}: minimum P={expected} for both models")

    reals, integers = {}, {}
    for tag in ("sum", "max"):
        rec = data[tag]
        # For "max", certify the minimum of E5 alone, then check E3/C3 <= E5/C5.
        cost = [int(5 in k)+int(tag == "sum" and 3 in k) for k in classes]
        den, values = rec["real"]
        assert base["feasible"](counts, P, den, values) == P
        z = [Q(v, den) for v in values]
        _, fees = prices(rec["kkt"], classes, labels)
        for x, c, a, fee in zip(z, sizes, cost, fees, strict=True):
            grad = 2*a*x/c-fee
            assert grad == 0 or (x == -c and grad > 0) or (x == c and grad < 0)
        reals[tag] = expand(primes, counts, z, True)
        assert (sum(reals[tag]) if tag == "sum" else reals[tag][1]) == sum(
            a*x*x/c for a, x, c in zip(cost, z, sizes, strict=True))

        ix = rec["integer"]
        assert base["feasible"](counts, P, 1, ix) == P
        integers[tag] = expand(primes, counts, ix, False)
        assert (sum(integers[tag]) if tag == "sum" else integers[tag][1]) == lower(
            rec["dual"], P, classes, labels, sizes, cost)
    for pairs in (reals, integers):
        a, b = pairs["max"]
        assert C5*a < C3*b and b < pairs["sum"][1]
        assert a+b > sum(pairs["sum"])
    assert integers == {"sum": (142, 128), "max": (146, 126)}
    cost = [int(3 in k)+2*int(5 in k) for k in classes]
    assert lower(data["cross"], P, classes, labels, sizes, cost) == 398
    assert reals["max"][1]/C5 == Q(10347892556332033, 26072610343462050)
    print("Real minimum sum", sum(reals["sum"]))
    print("Real minimum maximum relative error", reals["max"][1]/C5)
    print("Integer minimum sum 270, minimum maximum relative error 42/73, E3+2*E5 >= 398")


if __name__ == "__main__":
    check()
