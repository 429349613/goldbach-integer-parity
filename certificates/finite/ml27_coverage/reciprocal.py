"""Exact reciprocal threshold and a finite description of all 90-prime triggers."""
from bisect import bisect_left
from fractions import Fraction as Q
from itertools import accumulate, combinations
from math import isqrt, prod


FIXED = ((3, 0), (5, 4), (7, 1), (11, 10), (13, 3), (17, 9), (23, 10))
# Omitted class mod 31: forced prefix, max replacements, integer cutoff,
# largest possible prime, remaining moduli that need checking.
ROWS = {15: (54, 8, 37325, 37321, {37, 41, 47}),
        19: (69, 5, 1845, 1831, {41}),
        20: (57, 7, 5779, 5743, {37, 41}),
        24: (64, 5, 2272, 2267, {37, 41, 47})}


def score(S):
    return sum((Q(1, p) for p in S), Q(0))


def conflicts(S):
    # Zero is missing at every prime not in S.
    return [ell for ell in S if ell <= len(S) and len({x % ell for x in S}) == ell]


def missing(S, ell):
    return set(range(ell))-{x % ell for x in S}


def search(primes, k, cutoff):
    """Cover ALL admissible sets of size <=k and score >cutoff by output paths."""
    leaves, stats = {}, []

    def visit(available, path):
        # Larger primes are still allowed. Each branch already has k smaller ones.
        assert len(available) >= k
        greedy = available[:k]
        stats.append((len(available), greedy[-1]))
        if score(greedy) <= cutoff:
            return
        bad = conflicts(greedy)
        if not bad:
            leaves[path] = greedy
            return
        ell = bad[0]
        # Any admissible subset omits at least one of these classes. A branch
        # for zero discards ell itself. Overlapping branches are not summed.
        for a in range(ell):
            visit(tuple(p for p in available if p % ell != a), path+((ell, a),))

    visit(tuple(p for p in primes if p <= 6000), ())
    assert len(stats) == {89: 161, 90: 184}[k] and min(x for x, _ in stats) == 296
    print(k, "search nodes", len(stats), "minimum pool size", min(x for x, _ in stats),
          "largest greedy prime", max(y for _, y in stats))
    return leaves


def residual(pool):
    """Which additional moduli can be full with 90 terms and score >1?"""
    possible = set()
    for ell in pool:
        if ell > 90:
            break
        first = {}
        for p in pool:
            first.setdefault(p % ell, p)
        if len(first) < ell:
            continue
        # Maximize the score subject to full coverage of this modulus.
        must = set(first.values())
        rest = [p for p in pool if p not in must][:90-ell]
        candidate = sorted(must.union(rest))
        assert len(candidate) == 90 and not missing(candidate, ell)
        if score(candidate) > 1:
            assert conflicts(candidate) == [ell]
            possible.add(ell)
    return possible


def branch(pool, row):
    m, d, cap, largest, tests = row
    T = pool[:90]
    assert T[-1] == 1117 and not conflicts(T) and score(T) > 1
    upper = 1/(1-score(T[:89]))
    assert cap < upper < cap+1
    pool = tuple(p for p in pool if p <= cap)
    assert pool[-1] == largest
    endpoint = T[:89]+(largest,)
    assert score(endpoint) > 1 and not conflicts(endpoint)
    # If even the best 90 terms avoiding p have score <=1, p is forced.
    extended = pool[:91]
    assert not conflicts(extended)
    v = score(extended)
    core = {p for p in T if v-Q(1, p) <= 1}
    assert core == set(T[:m])
    # Best score with exactly j replacements from outside the initial segment.
    def exchanged(j):
        return T[:90-j]+pool[90:90+j]
    assert score(exchanged(d)) > 1 >= score(exchanged(d+1))
    assert not conflicts(exchanged(d))
    assert residual(pool) == tests
    return core


def selections(values, size, limit):
    """All size-element subsequences of a sorted list with sum at most limit."""
    prefix = [0, *accumulate(values)]

    def visit(start, k, total, chosen):
        if not k:
            yield total, chosen
            return
        for i in range(start, len(values)-k+1):
            if total+prefix[i+k]-prefix[i] > limit:
                break
            yield from visit(i+1, k-1, total+values[i], chosen+(i,))

    yield from visit(0, size, 0, ())


def count_branch(pool, a, row):
    # Outside branch 15, omit sets also covered by it.
    _, max_exchanges, cap, _, tests = row
    head = tuple(reversed(pool[:90]))
    tail = tuple(p for p in pool[90:] if p <= cap)
    scale = 10**18
    losses = [scale//p for p in head]
    gains = [-(scale//p) for p in tail]
    slack = sum(losses)-scale
    assert slack > 0 and len(tail) >= max_exchanges
    checks = sorted(tests) + ([31] if a != 15 else [])
    residue = {q: [p % q for p in tail] for q in checks}
    initial = {q: [sum(1 << i for i, p in enumerate(head) if p % q == r)
                   for r in range(q)] for q in checks}
    raw = total = 0
    for k in range(max_exchanges+1):
        moves = sorted(selections(gains, k, slack+90-sum(losses[:k])))
        values = [v for v, _ in moves]
        hit = {}
        for q in checks:
            bits = [bytearray((len(moves)+7)//8) for _ in range(q)]
            for i, (_, add) in enumerate(moves):
                index, mask = i//8, 1 << (i % 8)
                for j in add:
                    bits[residue[q][j]][index] |= mask
            hit[q] = [int.from_bytes(b, 'little') for b in bits]
        for loss, remove in selections(losses, k, slack+90-sum(gains[:k])):
            # Independent truncation of the 90 terms costs strictly less than 90.
            size = bisect_left(values, slack-loss)
            assert size == bisect_left(values, slack+90-loss)
            raw += size
            eligible = (1 << size)-1
            keep = ~sum(1 << j for j in remove)
            for q in checks:
                if q == 31:
                    if not keep & initial[q][15]:
                        eligible &= hit[q][15]
                else:
                    full = eligible
                    for r, mask in enumerate(initial[q]):
                        if not keep & mask:
                            full &= hit[q][r]
                            if not full:
                                break
                    eligible ^= full
            total += eligible.bit_count()
    print("Omitted residue, raw count, unique valid count:", a, raw, total)
    return raw, total


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    primes = tuple(p for p in range(3, 37326, 2)
                   if all(p % d for d in range(3, isqrt(p)+1, 2)))
    common = tuple(p for p in primes if all(p % ell != a for ell, a in FIXED))
    pools = {a: tuple(p for p in common if p % 31 != a) for a in ROWS}
    witness = pools[15][:90]
    assert not conflicts(witness) and witness[88:] == (1103, 1117)
    low, high = score(witness[:89]), score(witness)
    assert Q(999973208519, 10**12) < low < Q(999973208520, 10**12) < 1
    assert 1 < Q(1000868463666, 10**12) < high < Q(1000868463667, 10**12)
    assert not search(primes, 89, low)
    assert 37325 < 1/(1-low) < 37326
    leaves = search(primes, 90, Q(1))
    assert leaves == {FIXED+((31, a),): pools[a][:90] for a in ROWS}
    assert max(map(score, leaves.values())) == high
    assert all(missing(pools[a][:90], 31) == {a} for a in ROWS)
    cores = [branch(pools[a], row) for a, row in ROWS.items()]
    common_core = set.intersection(*cores)
    assert common_core == set(witness[:54]) and max(common_core) == 563
    assert all(missing(common_core, ell) == {a} for ell, a in FIXED)
    assert missing(common_core, 31) == set(ROWS)
    # Exact overlaps of the four covers, with witnesses for all allowed pairs.
    for a, b in combinations(ROWS, 2):
        pair = tuple(p for p in common if p % 31 not in (a, b))[:90]
        assert (score(pair) > 1) == (a == 15)
        assert not conflicts(pair) and missing(pair, 31) == {a, b}
    assert {5, 7, 11, 13} <= common_core
    modulus = 2*prod(q for q, _ in FIXED)
    assert modulus == 11741730 and 0 <= 6870984 < modulus and 6870984 % 2 == 0
    assert all(6870984 % q == a for q, a in FIXED)
    counts = {a: count_branch(pools[a], a, ROWS[a]) for a in ROWS}
    assert counts == {15: (37271528, 36705712), 19: (28378, 28367),
                      20: (6786776, 6678712), 24: (115226, 114912)}
    assert sum(good for _, good in counts.values()) == 43527703
    print("Distinct admissible triggers at the minimum size: 43527703")
    print("Exact minimum 90. Four covers, common prefix of 54, minimum and maximum last prime 1117 and 37321.")
    print("Maximum scores in (0.999973208519, 0.999973208520) and (1.000868463666, 1.000868463667).")


if __name__ == "__main__":
    check()
