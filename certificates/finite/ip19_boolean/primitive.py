"""Finite primitive-set tests, including reoptimization of the central source."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd, isqrt
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent


def primitive(points):
    return all(y % x for x, y in combinations(sorted(points), 2))


def central_tables(prime):
    """All additions come from composite/composite pairs. C_2 rules out even sites."""
    n, D = 194, 14
    window = range(49, 146)
    original = {s for s in window if prime[s]}
    pp = {s for s in original if prime[n-s]}
    pairs = [(s, n-s) for s in range(49, n//2, 2) if not prime[s] and not prime[n-s]]
    assert len(pairs) == 7 and pp == {67, 97, 127}

    def rows(sites):
        return tuple(sum((n-s) % d == 0 for s in sites) for d in range(1, D+1))

    # At most seven additions, so at most four optional deletions.
    deletions = defaultdict(list)
    for k in range(len(pairs)-len(pp)+1):
        for extra in combinations(original-pp, k):
            gone = pp | set(extra)
            deletions[rows(gone)].append(gone)
    tables = []
    for choices in product(*[(0, a, b) for a, b in pairs]):
        added = set(choices)-{0}
        for gone in deletions[rows(added)]:
            result = (original-gone) | added
            assert rows(result) == rows(original) and primitive(result)
            assert all(n-s not in result and not prime[n-s] for s in result)
            tables.append((added, result))
    assert Counter(len(a) for a, _ in tables) == {6: 3, 7: 6}
    return tables


def widths(H, prime, added):
    """Exact prefix maxima for each choice of retained primes K."""
    old = {s for s in range(2, H+1) if prime[s]}
    forced = {p for p in old if any(s % p == 0 for s in added)}
    assert len(forced) == (6 if H == 24 else 7)
    for k in range(len(old-forced)+1):
        for kept in combinations(old-forced, k):
            p = min(old-set(kept))
            available = {u for u in range(2, H+1) if not prime[u]
                         and all(u % q for q in kept) and all(s % u for s in added)}
            # Each chain under multiplication by p ends in (H/p,H].
            assert all(u*p in available for u in available if u*p <= H)
            top = {u for u in available if u*p > H}
            assert primitive(top | set(kept))
            yield len(old)-k, k+len(top), 2 in kept


def small(prime, installed):
    tables = central_tables(prime)
    for H, expected in ((24, (9, 7, 4)), (48, (21, 8, 13))):
        old_count = sum(prime[:H+1])
        options = [z for added, _ in tables for z in widths(H, prime, added)]
        maximum = max(t for d, t, two in options)
        budget = min(d for d, t, two in options if t >= old_count)
        kept_two = max(t for d, t, two in options if two)
        assert (maximum, budget, kept_two) == expected
        print(f"H={H}: maximum={maximum}, least prime deletions for count {old_count}="
              f"{budget}, maximum if 2 retained={kept_two}")
    assert max(t for d, t, two in widths(24, prime, installed)) == 8

    # Direct check of all ways of attaining the short prefix maximum 9.
    nine = []
    for added, center in tables:
        low = [u for u in range(2, 25) if all(s % u for s in center)]
        nine += [v for v in combinations(low, 9) if primitive(v)]
    assert len(nine) == 48 and all(21 in v for v in nine) and prime[194-21]
    print("N=194: 9 central tables, 48 central/prefix pairs of size 9, all contain 21")

    # Outside the central interval every positive site may be chosen anew.
    # Each witness keeps both prefix counts at 48 and 193.
    for mixed, low, high in (
        (False, [8, 10, 12, 14, 17, 18, 19, 21, 22, 26, 31, 37, 41, 43, 47],
         [149, 161, 165, 167, 169, 174, 178, 179, 181, 191]),
        (True, [8, 12, 14, 17, 18, 19, 20, 22, 26, 30, 35, 39, 41, 46, 47],
         [149, 161, 166, 167, 169, 173, 178, 179, 185, 193]),
    ):
        center = {s for s in range(49, 146) if prime[s]}-{59, 67, 89, 97, 103, 127}
        center.update((65, 69, 75, 77, 99, 145))
        if mixed:
            center.remove(83)
            center.add(143)
        assert any(center == c for _, c in tables)
        A = center | set(low) | set(high)
        assert primitive(A) and min(A) >= 1 and max(A) < 194
        assert len(A) == sum(prime[:194]) == 44
        assert sum(s <= 48 for s in A) == sum(prime[:49]) == 15
        assert not any(194-s in A for s in A)
        assert (not any(prime[194-s] for s in A)) == mixed
        assert sum(s <= 24 for s in A) == 9-int(mixed)


def splice_test(prime, stages, edits):
    bits = bytearray([0])
    factor = [0]*len(prime)
    for p in range(2, isqrt(len(prime)-1)+1):
        if prime[p]:
            factor[p*p::p] = [p]*len(factor[p*p::p])

    def factors(s):
        out = set()
        while factor[s]:
            p = factor[s]
            out.add(p)
            s //= p
        out.add(s)
        return out

    for j, (n, D) in enumerate(stages):
        previous, H = len(bits)-1, n//n.bit_length()
        bits.extend(prime[previous+1:n+1])
        center = range(n//4+1, (3*n-1)//4+1)
        pp = {s for s in center if prime[s] and prime[n-s]}
        remove, add = edits(n, D)
        wings = {s for s in range(H+1, n-H) if s not in center and prime[s] and prime[n-s]}
        for s in pp | remove | wings:
            bits[s] = 0
        for s in add:
            bits[s] = 1
        bits[n-H:n+1] = bytes(H+1)
        # Each new site is odd, so all its proper divisors lie below n/4.
        assert all(s % 2 and not prime[s] for s in add)
        hits = [{p for p in factors(s) if bits[p]} for s in sorted(add)]
        short_hits = [{p for p in found if p*p <= s} for s, found in zip(sorted(add), hits, strict=True)]
        short = sum(map(bool, short_hits)), len(set().union(*short_hits))
        assert short == ((6, 2), (54, 10), (2799, 72))[j]
        live = {u for s in add for t in range(2, isqrt(s)+1) if s % t == 0
                for u in (t, s//t) if bits[u]}
        detected = sum(any(s % u == 0 for u in live) for s in add)
        stats = len(add), sum(map(bool, hits)), detected, len(set().union(*hits))
        assert stats == ((6, 6, 6, 7), (56, 55, 55, 31), (3105, 3059, 3060, 1248))[j]
        print(f"N={n}: added, hit by a live prime, hit by any divisor, distinct prime hits={stats}")

        # Reoptimize with no roughness or residue restrictions. Even additions
        # are still excluded by C_2=0. Test just the surviving older primes.
        pool = {s: factors(s) for s in center if s % 2 and not prime[s] and not prime[n-s]}
        end = previous or H
        assert end*end >= max(pool)
        survivors = [s for s, fs in pool.items() if not any(p*p <= s and bits[p] for p in fs)]
        assert len(survivors) == (0, 25, 4438)[j]
        print(f"  sqrt(s) test: detected, distinct prime hits={short}, candidates={len(survivors)}")
        if j < 2:
            assert len(survivors) < len(pp)
        else:
            # The row C_1 - C_3 - C_5 + C_15 counts m coprime to 15.
            assert D >= 15 and all(gcd(n-s, 15) == 1 for s in pp)
            assert sum((n-s) % 3 != 0 for s in survivors) == 1910
            useful = [s for s in survivors if gcd(n-s, 15) == 1]
            assert len(useful) == 1295 < len(pp)
            assert len({min(s, n-s) for s in useful}) == 1223
            print("  coprime-to-15 candidates=1295, reflection orbits=1223")

        def remaining(end):
            return sum(not any(p <= end and bits[p] for p in fs) for fs in pool.values())
        early, full = remaining(previous or H), remaining(H)
        assert (early, full) == ((0, 0), (6, 6), (2111, 885))[j]
        assert full < len(pp)
        if early >= len(pp):
            # Each addition consumes >=1 short prime incidence. At most
            # early-P extra deletions can be made while preserving C_1.
            gains = sorted((sum(p <= D for p in factors(n-s))-1 for s in center
                            if prime[s] and not prime[n-s]), reverse=True)
            assert min(gains) >= 0
            assert early-len(pp) == 404 and sum(gains[:404]) == 1406 < len(pp)
        print(f"  candidates with earlier prefix locked={early}, through H={full}, PP={len(pp)}")


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    base = runpy.run_path(str(HERE / "splice.py"))
    stages = base["STAGES"]
    prime = runpy.run_path(str(HERE / "source.py"))["sieve"](stages[-1][0])
    small(prime, base["central_edits"](*stages[0])[1])
    splice_test(prime, stages, base["central_edits"])
    print("PASS: finite primitive-set constraints, not an asymptotic bound.")


if __name__ == "__main__":
    check()
