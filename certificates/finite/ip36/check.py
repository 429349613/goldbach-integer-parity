"""Exact, read-only IP-36 verification. Run with Python 3.12+ and no dependencies.

Each pair (a, b) denotes a + b sqrt(N). Floating point is only for displayed
percentages. The LP dual eliminates the disjoint two-point covering constraints
by minimizing an affine function on each triangle and each leftover interval.
"""
from fractions import Fraction as Q
from math import gcd, isqrt, lcm, sqrt
from pathlib import Path
import json


DATA = Path(__file__).with_name("table_lp.json")
CENTRES = (1000, 2310, 5000, 10000)
SCALES = (0, 15, 50, 100)
ZERO = (Q(0), Q(0))


def unique_fields(items):
    row = dict(items)
    assert len(items) == len(row), "duplicate key in certificate"
    return row


def is_prime(n):
    return n >= 2 and all(n % q for q in range(2, isqrt(n) + 1))


def nonnegative(a, b, n):
    """Sign of a + b sqrt(n). Compare squares only when signs differ."""
    if a == 0 or b == 0 or (a > 0) == (b > 0):
        return a >= 0 and b >= 0
    return a * a >= n * b * b if a > 0 else n * b * b >= a * a


def pair(value):
    assert isinstance(value, list) and len(value) == 2
    assert all(isinstance(s, str) for s in value)
    return tuple(map(Q, value))


def validate(record):
    """Check primal and dual feasibility and the Boolean witness, if present."""
    n, scale, rounded = (record[k] for k in ("N", "scale", "rounded"))
    assert type(n) is int and n in CENTRES
    assert type(scale) is int and scale in SCALES
    assert type(rounded) is bool and (not rounded or scale > 0)
    fields = {"N", "scale", "rounded", "moduli", "x", "y", "objective"}
    assert set(record) == fields | ({"integer"} if rounded else set())

    primes = {p for p in range(2, n) if is_prime(p)}
    assert n // 2 not in primes  # No self-loop in these four instances.
    edges = [(p, n - p) for p in primes if 2 * p < n and n - p in primes]
    moduli = []
    for d in range(2, isqrt(n) + 1):
        if gcd(d, n) != 1:
            continue
        squarefree = all(d % (q * q) for q in range(2, isqrt(d) + 1))
        if (is_prime(d) if scale else squarefree):
            moduli.append(d)
    assert all(type(d) is int for d in record["moduli"])
    assert moduli == record["moduli"] and len(moduli) == len(record["y"])
    phi = {d: sum(gcd(d, i) == 1 for i in range(d)) for d in moduli}

    def bound(d):
        # Integer rows B = phi(d) A. For Boolean points only, the right
        # side may be rounded down. This gives a second LP for each scale > 0.
        z = scale * phi[d]
        if rounded:
            return Q(isqrt(n * z * z) // 100), Q(0)
        if isqrt(n) ** 2 == n:
            return Q(z * isqrt(n), 100), Q(0)
        return Q(0), Q(z, 100)

    def coefficient(p, d):
        return phi[d] * int((n - p) % d == 0) - int(gcd(d, p) == 1)

    def primal(x):
        assert set(x) <= primes
        for a, b in x.values():
            assert nonnegative(a, b, n) and nonnegative(1 - a, -b, n)
        for p, q in edges:
            a, b = x.get(p, ZERO)
            c, e = x.get(q, ZERO)
            assert nonnegative(a + c - 1, b + e, n), (n, p, q)
        for d in moduli:
            u, v = bound(d)
            a = b = Q(0)
            for p, (c, e) in x.items():
                w = coefficient(p, d)
                a += w * c
                b += w * e
            assert nonnegative(u - a, v - b, n) and nonnegative(u + a, v + b, n), (n, d)
        return tuple(sum(value[k] for value in x.values()) for k in (0, 1))

    def dual(y):
        w = {p: 1 - sum(t * coefficient(p, d) for d, t in y.items() if t)
             for p in primes}
        base = sum(min(w[p], 0) for p in primes if n - p not in primes)
        base += sum(min(w[p], w[q], w[p] + w[q]) for p, q in edges)
        return (base - sum(abs(t) * bound(d)[0] for d, t in y.items()),
                -sum(abs(t) * bound(d)[1] for d, t in y.items()))

    assert all(str(int(p)) == p for p in record["x"])
    assert isinstance(record["y"], list) and all(isinstance(t, str) for t in record["y"])
    a, b = primal({int(p): pair(v) for p, v in record["x"].items()})
    assert (a, b) == dual(dict(zip(moduli, map(Q, record["y"])))) == pair(record["objective"])
    if rounded:
        assert all(type(p) is int for p in record["integer"])
        deleted = {p: (Q(1), Q(0)) for p in record["integer"]}
        count = len(deleted)
        assert count == len(record["integer"])
        assert primal(deleted) == (count, 0)
        assert b == 0 and count - 1 < a <= count
    elif scale == 0:
        # A deletion of size t must satisfy t == [q deleted] (mod q-1)
        # for every prime q in the modulus list. All such q are odd.
        qs = [q for q in moduli if is_prime(q)]
        assert lcm(*(q - 1 for q in qs)) > len(primes)
        remaining = [t for t in range(len(primes) + 1) if all(t % (q - 1) <= 1 for q in qs)]
        assert remaining == [0, 1] and len(edges) > 1
        count = "infeasible"
    else:
        count = None
    return a, b, len(primes), len(moduli), count


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions (do not use -O).")
    records = json.loads(DATA.read_text(encoding="utf-8"), object_pairs_hook=unique_fields)
    items = {(r["N"], r["scale"], r["rounded"]): validate(r) for r in records}
    assert len(records) == len(items) == 28
    results = {}
    for n in CENTRES:
        for scale in SCALES:
            a, b, size, nd, count = items[n, scale, False]
            if scale:
                count = items[n, scale, True][-1]
                # In these data the original (unrounded) LP already gives
                # the exact Boolean answer on rounding the optimum upwards.
                assert nonnegative(count - a, -b, n) and not nonnegative(count - 1 - a, -b, n)
            assert count is not None
            results[n, scale] = (a, b, count)
            percent = 100 * (float(a) + float(b) * sqrt(n)) / size
            print(f"N={n:5d}  {nd:2d} {'prime' if scale else 'sqf  '} rows  "
                  f"eps={scale}/100*sqrt(N)  LP={a}+({b})*sqrt(N)  "
                  f"share={percent:.7f}%  Boolean={count}")
    assert len(results) == 16
    assert [results[n, 15][2] for n in CENTRES] == [45, 116, 131, 224]
    assert results[10000, 0] == (Q(3912608, 10897), 0, "infeasible")
    assert results[10000, 15] == (224, 0, 224)
    print("PASS 16 exact LP optima, 12 exact Boolean optima, 4 Boolean infeasibilities.")
    return results


if __name__ == "__main__":
    verify()
