"""Exact finite capacities for all C_d,H_d rows, including d=1. Offline, no solver."""
from collections import Counter
from fractions import Fraction
from itertools import accumulate
import json
import runpy
from math import isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
N1, N2 = 9699690, 9699722
CUT_EDGES = {899, 1073, 1147, 1189, 1247, 1271, 1333, 1363, 1457, 1517, 1537, 1591, 1711, 1769}
CUT_TOPS = {2297, 2383, 2671, 2687, 2713, 2729, 2767, 2833, 2999, 3001, 3019, 3037,
            3049, 3079, 3083, 3089}


def sieve(n):
    prime = bytearray([1])*(n+1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if prime[p]:
            prime[p*p::p] = bytes(1+(n-p*p)//p)
    return prime


def odd_layer(n, prime):
    """Every allowed odd point is prime or a product of three distinct primes."""
    D, top = isqrt(n), (3*n-1)//4
    prime_count = sum(prime[m] and prime[n-m] for m in range(n//4+1, top+1))
    small = [p for p in range(2, D+1) if prime[p] and p**5 > n]
    ps = [p for p in range(small[0], top//(small[0]*small[1])+1) if prime[p]]
    triples = {}
    for i, a in enumerate(ps):
        if a**3 > top:
            break
        for j, b in enumerate(ps[i+1:], i+1):
            u = a*b
            if u*b > top:
                break
            for c in ps[j+1:]:
                m = u*c
                if m > top:
                    break
                if n >= 4*m or not prime[n-m]:
                    continue
                assert a*c > D and b <= D and min(u, c) <= D
                kind = "G" if u > D else "H" if c > D else "K"
                assert m not in triples
                triples[m] = kind, a, b, c
    return prime_count, triples


def bounds(n, triples):
    """A dual cut for K, then the mod-3 obstruction for integral signs."""
    K, H = Counter(), Counter()
    for kind, a, b, c in triples.values():
        if kind == "K":
            K[a*b] += 1
        if kind == "H":
            H[a*b] += 1
    simple = sum((K & H).values())
    F = {u for u in H if K[u] < H[u]} if n == N1 else CUT_EDGES
    T = set() if n == N1 else CUT_TOPS
    h_out = sum(H[u] for u in H if u not in F)
    g_in = sum(p in T for kind, *fs in triples.values() if kind == "G" for p in fs)
    assert g_in == 0
    crossings = Counter()
    residues = Counter()
    for kind, a, b, c in triples.values():
        u = a*b
        if kind == "K":
            crossings[u in F, c in T] += 1
        if n == N2:
            assert n % 3 == 2 and a*b*c % 3 == 1
            assert c % 3 == u % 3 and sum(p % 3 == 2 for p in (a, b, c)) % 2 == 0
            if (kind == "H" and u not in F) or (kind == "K" and ((u in F) != (c in T))):
                residues[u % 3] += 1
    parts = h_out, crossings[True, False], crossings[False, True], g_in
    assert parts == ((621, 619, 0, 0) if n == N1 else (88, 168, 14, 0))
    cut = sum(parts)
    integral = cut
    if n == N2:
        assert residues == {1: 117, 2: 153}
        # The net K count with c = 2 mod 3 is even by the G prime-label rows.
        integral = residues[1]+2*(residues[2]//2)
    assert simple == (1240 if n == N1 else 289)
    print(f"N={n}: pair bound {simple}, cut {parts}, integral K bound {integral}")
    return Fraction(cut, 3), integral//3, 2*(integral//6)


def patched(base, scale, changes):
    assert type(scale) is int and scale > 0
    out = {m: scale*x for m, x in base.items()}
    assert [m for m, z in changes] == sorted({m for m, z in changes})
    for m, z in changes:
        assert type(m) is int and type(z) is int and z
        out[m] = out.get(m, 0)+z
    return {m: x for m, x in out.items() if x}


def verify(case, prime):
    n = case["n"]
    D = isqrt(n)
    total, triples = odd_layer(n, prime)
    counts = Counter(t[0] for t in triples.values())
    assert (total, counts["K"], counts["H"], counts["G"]) == (
        (118980, 5142, 2022, 24651) if n == N1 else (27081, 1173, 495, 5609))
    real, integer, paired = bounds(n, triples)
    A, B = (list(accumulate(case[tag])) for tag in ("A_gaps", "B_gaps"))
    assert all(type(m) is int for m in A+B)
    assert len(A) == len(B) == (5069 if n == N1 else 1088)
    assert len(set(A+B)) == len(A+B)
    base = {m: 1 for m in A} | {m: -1 for m in B}
    denom = case["denominator"]
    raw = patched(base, 1, case["integer_delta"])
    box = patched(base, denom, case["box_delta"])
    # Independent direct divisibility passes, shared by the three witnesses.
    primes = [p for p in range(2, D+1) if prime[p]]
    rows = {}
    for m in base.keys() | raw.keys() | box.keys():
        assert n < 4*m < 3*n and prime[n-m]
        assert all((n-m) % p for p in primes)
        fs = [p for p in primes if m % p == 0]
        if prime[m]:
            assert not fs and m**5 > n
        else:
            assert tuple(fs) == tuple(p for p in triples[m][1:] if p <= D)
            assert prod(triples[m][1:]) == m
        rows[m] = [d for d in range(1, D+1) if m % d == 0]
    for label, signs, scale, loss in (("paired", base, 1, paired), ("integer", raw, 1, integer),
                                     ("box", box, denom, real)):
        C, H = [0]*(D+1), [0]*(D+1)
        masses = Counter()
        for m, x in signs.items():
            assert 0 < abs(x) <= scale
            kind = "P" if prime[m] else triples[m][0]
            masses[kind, 1 if x > 0 else -1] += abs(x)
            if kind == "P":
                assert x > 0
                if label != "integer":
                    assert m != n//2 and signs.get(n-m) == x
            mu = -1 if kind == "P" else (-1)**len(triples[m][1:])
            for d in rows[m]:
                C[d] += x
                H[d] += mu*x
        assert not any(C) and not any(H)
        pos, neg = ([masses[k, s] for k in "PKHG"] for s in (1, -1))
        assert [x-y for x, y in zip(pos, neg, strict=True)] == [
            scale*loss*j for j in (1, 3, -3, -1)]
        if label == "integer":
            assert (signs.get(n//2) == 1) == (n == N2)
            assert sum(prime[m] and n-m not in signs for m in signs) == (n == N1)
        print(f"  {label}: PKHG +{pos} -{neg} / {scale}, loss {loss}, full minimum {total-loss}")


def transfer_grid():
    """A finite index example for the net transfer in section 3, before arithmetic."""
    n = 12000
    s, top, large = n//2-19, n//2-52, n//2+31
    lo = 22*n//100
    grid = range(lo, top+1)
    starts = range(225*n//1000, 235*n//1000+1)
    for i in starts:
        j = s-i
        assert i < j < top < n//2 < large and j in grid and 2*(i+j) < n
    demand = Counter()
    sinks = set()
    for r in range(315*n//1000, 319*n//1000+1):
        for t in range(330*n//1000, 334*n//1000+1):
            v = n-r-t
            assert lo <= r < t < v <= top
            sinks.add((r, t, v))
            demand.update((r, t, v))
    q = len(sinks)
    assert sum(demand.values()) == 3*q
    assert 3*n <= 600*len(starts) and n <= 600*q
    moved = Counter({top: 3*q})
    moved.subtract(demand)
    flow = 0
    for i in range(lo+1, top+1):
        flow += demand[i-1]
        assert 0 <= flow <= 3*q
        a, b = (5, 6) if 30*n <= 100*i <= 37*n else (1, 2)
        total = n+1-i
        pairs = 0
        for j in range((total-2*b*(n//100)+1)//2, (total-2*a*(n//100))//2+1):
            k = total-j
            if j in (i, i-1) or k in (i, i-1):
                continue
            assert lo <= j < k <= top and 2*a*n <= 100*(k-j) <= 2*b*n
            assert tuple(sorted((i-1, j, k))) not in sinks
            pairs += 1
        assert 200*pairs >= n and flow*n <= 600*q*pairs
        # In each pair of boxes j and k cancel. Only the two anchors remain.
        moved[i] -= flow
        moved[i-1] += flow
        reserve = n+3-(i-1)
        assert any(reserve-j in grid and len({i, i-1, j, reserve-j}) == 4
                   for j in range(max(lo, reserve-top), reserve//2+1))
    assert not any(moved.values())
    print(f"grid n={n}: {len(grid)} bins, {q} terminal boxes, all anchor rows zero")


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    cases = json.loads((HERE / "witnesses.json").read_text(encoding="utf-8"))
    assert [case["n"] for case in cases] == [N1, N2]
    prime = sieve(N2)
    assert prod(p for p in range(2, 20) if prime[p]) == N1 and prime[N2//2]
    for case in cases:
        verify(case, prime)
    transfer_grid()
    runpy.run_path(str(HERE / "mesh.py"))["check"]()
    print("PASS: bounded trades in two windows and finite grids.")
    runpy.run_path(str(HERE / "rigidity.py"))["check"](sieve, odd_layer)
    runpy.run_path(str(HERE / "unbounded.py"))["check"](prime, odd_layer)


if __name__ == "__main__":
    check()
