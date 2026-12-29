"""Boolean source changes grouped by m mod W. Six full windows and two local paths."""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from itertools import accumulate, combinations
import json
from math import ceil, isqrt
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent


def power_floor(n, D):
    return D**1000 <= n**507 < (D+1)**1000


def rough(m, factor):
    """Distinct prime factors or the empty tuple for a forbidden position."""
    fs = []
    t = m
    while factor[t]:
        p = factor[t]
        if p in fs:
            return ()
        fs.append(p)
        t //= p
    if t in fs:
        return ()
    fs.append(t)
    return tuple(fs)


def full_pool(n, upper):
    # A prime divisor table is sufficient through n, even when D > sqrt(n).
    factor = [0]*(n+1)
    for p in range(2, isqrt(n)+1):
        if not factor[p]:
            factor[p*p::p] = [p]*(n//p-p+1)
    pp, fixed, eligible = set(), set(), {}
    for m in range(n//4+1, (3*n-1)//4+1):
        s = n-m
        if not factor[m]:
            if not factor[s]:
                pp.add(s)
            continue
        fs = rough(m, factor)
        if not fs or min(fs)**8 <= n:
            if not factor[s]:
                fixed.add(s)
            continue
        divs = [1]
        for p in fs:
            divs += [d*p for d in divs if d*p <= upper]
        eligible[s] = tuple(sorted(divs[1:]))
    assert n//2 in pp and {n-s for s in pp} == pp
    return factor, pp, fixed, eligible


def unpack(gaps):
    assert all(type(t) is int and t > 0 for t in gaps)
    return set(accumulate(gaps))


def verify(data, pool):
    n, W, D = data["n"], data["W"], data["D"]
    factor, pp, fixed, eligible = pool
    assert D >= isqrt(n) and n//4 > D
    old, new = {}, {}
    for s, divs in eligible.items():
        sig = divs[:bisect_right(divs, D)]
        assert sig
        (new if factor[s] else old)[s] = ((n-s) % W, sig)
    rows = sorted({(r, d) for r, sig in old.values() for d in sig})
    labels = [(r, 1) for r in range(W)] + rows
    allowed = set(rows)
    new = {s: (r, sig) for s, (r, sig) in new.items() if s != n-s
           and all((r, d) in allowed for d in sig)}

    # Direct reading of the m rows for every source whose bit changes.
    gone, add = unpack(data["removed"]), unpack(data["added"])
    assert gone <= old.keys() and add <= new.keys()
    changed = fixed | (set(old)-gone) | add
    assert not (pp & changed) and not any(n-s in changed for s in changed)
    assert len(add) == len(gone)+len(pp)
    delta = Counter()
    for sites, sign in ((pp | gone, 1), (add, -1)):
        for s in sites:
            m = n-s
            for d in range(1, D+1):
                if m % d == 0:
                    delta[m % W, d] += sign
    assert not any(delta.values())

    # A lower certificate, one price per (residue, divisor) including mass rows.
    den, coeffs = data["den"], data["price"]
    assert type(den) is int and den > 0 and all(type(t) is int for t in coeffs)
    y = dict(zip(labels, coeffs, strict=True))
    def fee(r, sig):
        return y[r, 1]+sum(y[r, d] for d in sig)
    lower = sum(y[(n-s) % W, 1] for s in pp)
    lower -= sum(max(0, -fee(r, sig)) for r, sig in old.values())
    reward = Counter()
    for s, (r, sig) in new.items():
        key = min(s, n-s)
        reward[key] = max(reward[key], fee(r, sig)-den)
    lower = Q(lower-sum(reward.values()), den)
    assert ceil(lower) == len(add)
    counts = Counter((n-s) % W for s in pp)
    assert sum(v % 2 for v in counts.values()) == 1
    print(f"N={n} W={W} D={D} PP={dict(counts)} lower={lower} minimum={len(add)}")


def local(n, W, factors, prime):
    """Use just three original sources. Exhaust all alternatives at each endpoint."""
    a, b, c, d, u, v, y = factors
    q = n//2
    ref = {q, a*b, c*d}  # m positions
    assert all(prime[p] and p**8 > n for p in factors)
    assert all(prime[n-m] for m in ref) and q % W == a*b % W == c*d % W
    assert all(n < 4*m < 3*n for m in ref)
    D0 = isqrt(n)
    D1 = next(j for j in range(D0, y+12) if power_floor(n, j))
    assert D0 < y <= D1 < min(u, v)
    candidates = []
    for m in range(n//4+1, (3*n-1)//4+1):
        if prime[m] or prime[n-m] or m == n-m or m % W != q % W:
            continue
        if any(m % p == 0 and (p**8 <= n or m % (p*p) == 0)
               for p in range(2, isqrt(m)+1) if prime[p]):
            continue
        candidates.append(m)
    def solutions(D):
        def sig(m):
            return tuple(i for i in range(2, D+1) if m % i == 0)
        for cost in (1, 2, 3):
            for remove in combinations(ref, cost):
                if q not in remove:
                    continue
                demand = Counter(i for m in remove for i in sig(m))
                pool = {m: sig(m) for m in candidates}
                pool = {m: s for m, s in pool.items() if s and set(s) <= demand.keys()}
                for add in combinations(pool, cost):
                    if Counter(i for m in add for i in pool[m]) != demand:
                        continue
                    result = (ref-set(remove)) | set(add)
                    if not any(n-m in result for m in result):
                        yield cost, set(remove), set(add)
    short = (2, {q, a*b}, {a*u, b*y})
    long = (3, ref, {a*u, b*c, d*v})
    end = min(u, v)
    # Monotonicity fills the intervals between consecutive endpoint checks.
    assert next(solutions(D0))[0] == 2 and short in list(solutions(y-1))
    assert next(solutions(y))[0] == 3 and long in list(solutions(end-1))
    assert not list(solutions(end))
    print(f"Local N={n} W={W} D507={D1}: cost 2 on {D0}..{y-1}, "
          f"3 on {y}..{end-1}, impossible at {end} and above")


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    data = json.loads((HERE / "odd.json").read_text(encoding="utf-8"))
    assert len(data) == 6
    for j, (n, W, top) in enumerate(((4058, 1, 72), (390394, 3, 713))):
        group = data[3*j:3*j+3]
        assert all((x["n"], x["W"]) == (n, W) for x in group)
        assert group[0]["D"] == isqrt(n) and power_floor(n, group[1]["D"])
        assert isqrt(n) < group[1]["D"] < group[2]["D"] == top
        pool = full_pool(n, top)
        for item in group:
            verify(item, pool)
    prime = runpy.run_path(str(HERE / "source.py"))["sieve"](10000)
    local(5266, 3, (31, 53, 61, 23, 113, 127, 73), prime)
    local(9818, 4, (47, 71, 79, 43, 151, 151, 103), prime)


if __name__ == "__main__":
    check()
