"""Exact finite ordinary-row tests. Only squarefree eighth-root-rough composites may move."""
from array import array
from collections import Counter
from fractions import Fraction as Q
from itertools import accumulate
import json
from math import isqrt, prod
from pathlib import Path

N1, N2 = 9699690, 9699722
HERE = Path(__file__).resolve().parent


def table(n):
    factor = array("H", [0])*(n+1)
    for p in range(2, isqrt(n)+1):
        if not factor[p]:
            factor[p*p::p] = array("H", [p])*(n//p-p+1)
    return factor


def window(n, factor):
    """Enumerate the whole window. Keep every visible divisor of movable composites."""
    D = isqrt(n)
    M = P = 0
    counts, low = Counter(), Counter()
    for m in range((n//4+1) | 1, (3*n-1)//4+1, 2):
        if factor[n-m]:
            continue
        M += 1
        if not factor[m]:
            assert m > D
            P += 1
            continue
        t, fs = m, []
        while factor[t]:
            p = factor[t]
            fs.append(p)
            t //= p
        fs.append(t)
        if min(fs)**8 <= n or len(fs) != len(set(fs)):
            continue
        short = [1]
        for p in fs:
            short += [d*p for d in short if d*p <= D]
        sig = tuple(sorted(short[1:]))
        assert sig and prod(fs) == m
        counts[sig] += 1
        if len(fs) <= 3:
            low[sig] += 1
    return M, P, counts, low


def bound(counts, prices, den, cap):
    """For fee f per class, loss <= sum count*(f-1 + cap*max(0,1-f))."""
    assert type(den) is int and den > 0 and all(type(x) is int for x in prices.values())
    fixed = slope = 0
    for sig, size in counts.items():
        extra = sum(prices[d] for d in sig)-den
        fixed += size*extra
        slope += size*max(-extra, 0)
    return (fixed+cap*slope)/Q(den), slope


def simple(counts, factor, z):
    # Price 1 on primes through z, -1 on all short semiprimes, 0 otherwise.
    prices = {}
    for d in set().union(*counts):
        p = factor[d]
        prices[d] = int(d <= z) if not p else -int(not factor[d//p])
    return bound(counts, prices, 1, 3)[0]


def primal(counts, P, masses, den, cap):
    """Class totals in units of 1/den. Outside the classes keep weight 1."""
    assert type(den) is int and den > 0 and masses.keys() <= counts.keys()
    delta = Counter()
    for sig, size in counts.items():
        z = masses.get(sig, 0)
        assert type(z) is int and 0 <= z <= den*size*cap
        for d in sig:
            delta[d] += z-den*size
    assert not any(delta.values())
    loss = Q(sum(masses.values()), den)-sum(counts.values())
    assert 0 <= loss <= P  # Keep mass P-loss at prime sites, restoring C1.
    return loss


def replay(n, mass):
    """Independent trial division, expand the five integer witnesses, read all raw rows."""
    def prime(m):
        return m >= 2 and all(m % d for d in range(2, isqrt(m)+1))

    D = isqrt(n)
    unused = mass.copy()
    diff = [0]*(D+1)
    changed = 0
    for m in range(n//4+1, (3*n-1)//4+1):
        if not prime(n-m):
            continue
        sig = tuple(d for d in range(2, D+1) if m % d == 0)
        if prime(m):
            w = 0
        elif any(d**8 <= n or m % (d*d) == 0 for d in sig):
            w = 1
        else:
            w = min(3, unused[sig])
            unused[sig] -= w
            changed += w != 1
        for d in (1,)+sig:
            diff[d] += w-1
    assert changed and not any(unused.values()) and not any(diff)


def small(n, P, counts, low, data):
    keys = sorted(counts)
    labels = sorted(set().union(*keys))
    cap = Q(*data["cap"])
    prices = dict(zip(labels, data["dual"], strict=True))
    upper, slope = bound(counts, prices, data["dual_den"], cap)
    real = dict(zip(keys, data["real"], strict=True))
    assert 2 < cap <= 3 and slope > 0
    assert upper == P == primal(counts, P, real, data["real_den"], cap)
    integer = dict(zip(keys, data["integer"], strict=True))
    assert primal(counts, P, integer, 1, 3) == P
    replay(n, integer)
    # Five different odd primes already exceed the top of this window.
    assert 4*3*5*7*11*13 > 3*n
    prices = dict(zip(labels, data["restricted"], strict=True))
    restricted, _ = bound(low, prices, data["restricted_den"], 3)
    assert restricted < P
    print(f"N={n}: P={P}, least real cap={cap}, integer cap=3, frozen Q bound={restricted}")


def large(n, P, counts, data):
    keys = sorted(counts)
    labels = sorted(set().union(*keys))
    prices = dict(zip(labels, data["dual"], strict=True))
    upper, _ = bound(counts, prices, 2, 3)
    assert upper == (Q(128037, 2) if n == N1 else Q(47167, 2))
    mass = Counter()
    assert all(type(g) is int and g > 0 for g in data["threes"])
    for i in accumulate(data["threes"]):
        assert i <= len(keys)
        mass[keys[i-1]] = 6
    for i, z in data["other"]:
        assert 1 <= i <= len(keys) and keys[i-1] not in mass
        mass[keys[i-1]] = z
    assert primal(counts, P, mass, 2, 3) == upper
    for i, z in data["patch"]:
        assert 1 <= i <= len(keys)
        mass[keys[i-1]] += z
    assert all(z % 2 == 0 for z in mass.values())
    assert primal(counts, P, mass, 2, 3) == int(upper)
    print(f"N={n}: real minimum P={P-upper}, integer minimum P={P-int(upper)}")


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    data = json.loads((HERE / "eighth.json").read_text(encoding="utf-8"))
    factor = table(N2)
    other = {n: (den, vals) for n, den, vals in data["other"]}
    zero = {case["n"]: case for case in data["zero"]}
    assert sorted(zero) == [3142, 4058, 4478, 5942, 6458]
    direct = checked = 0
    for q in range(32, (3**8+1)//2):
        if factor[q]:
            continue
        n = 2*q
        D = isqrt(n)
        M, P, counts, low = window(n, factor)
        assert M > P > 0
        checked += 1
        if any(simple(counts, factor, z) < P for z in (D, 3*n//(4*D), 2*D//3, D//2)):
            direct += 1
        elif n in other:
            den, vals = other.pop(n)
            labels = sorted(set().union(*counts))
            prices = dict(zip(labels, vals, strict=True))
            assert bound(counts, prices, den, 3)[0] < P
        else:
            small(n, P, counts, low, zero.pop(n))
    assert not zero and not other and (checked, direct) == (451, 397)
    print(f"2q below 3^8, N>=64: {checked} centers, 5 feasible, 446 impossible")
    primes = [p for p in range(2, 20) if not factor[p]]
    assert prod(primes) == N1 and not factor[N2//2]
    for i in range(4, len(primes)):
        n = prod(primes[:i])
        M, P, counts, _ = window(n, factor)
        cap = simple(counts, factor, 3*n//(4*isqrt(n)))
        assert counts and cap < P
        print(f"N={n}: M={M}, P={P}, loss <= {cap}")
    assert [case["n"] for case in data["large"]] == [N1, N2]
    for case in data["large"]:
        n = case["n"]
        M, P, counts, low = window(n, factor)
        cap = simple(counts, factor, 3*n//(4*isqrt(n)))
        print(f"N={n}: M={M}, P={P}, movable composites={sum(counts.values())}, loss <= {cap}")
        large(n, P, counts, case)
    print("PASS: finite full windows, ordinary short rows, restricted composite changes.")


if __name__ == "__main__":
    check()
