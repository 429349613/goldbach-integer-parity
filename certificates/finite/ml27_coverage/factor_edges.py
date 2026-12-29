"""Exact finite checks for the extra (small prime, large prime) assignments."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt, lcm, prod


def sieve(limit):
    p = bytearray(b"\x01")*(limit+1)
    p[:2] = bytes(2)
    for d in range(2, isqrt(limit)+1):
        if p[d]:
            p[d*d::d] = bytes((limit-d*d)//d+1)
    return p


def graph(n, prime):
    def factors(v):
        return {x for d in range(1, isqrt(v)+1, 2) if v % d == 0 for x in (d, v//d) if x > 1}

    B = {u for u in range(1, n//2, 2) if (u == 1 or prime[n-u])
         and all(prime[n-d] for d in factors(u))}
    V = {v for v in B if n//2-v in B and 4*v > n}
    E = defaultdict(set)
    for v in V:
        for d in factors(v):
            if prime[d]:
                E[d].add(v)
    return B, V, dict(E)


def weight(V):
    return sum((Q(1, v) for v in V), Q(0))


def residual(V, actions):
    # Omit the common positive factor product_{ell<=N}(1-1/ell).
    return sum(Q(1, v)*prod(Q(q-1, q) for q in {q for p, q in actions if v % p == 0})
               for v in V)


def actual(prime):
    n = 108
    B, V, E = graph(n, prime)
    assert V == {29, 35, 47, 49} and E[7] == {35, 49}
    assert graph(680, prime)[1] == {201, 237}
    assert graph(680, prime)[2][3] == {201, 237}
    bound = 49*113
    wheel = prod(p for p in range(2, n+1) if prime[p])
    base = {p for p in range(2, 2*bound+1) if prime[p] and (p >= n or not prime[n-p])}
    base |= {u for u in range(3, n//2, 2) if not prime[n-u]}
    base |= {2*u for u in B-V}
    smooth = bytearray(b"\x01")*(2*bound+1)
    for p in range(n+1, 2*bound+1):
        if prime[p]:
            smooth[p::p] = bytes(2*bound//p)
    assert 2*bound <= n**3
    base |= {u for u in range(n, 2*bound+1) if smooth[u] and not prime[u]}
    rows = [(), ((7, 109),), ((7, 109), (5, 109)), ((7, 109), (7, 113))]
    observed = []
    for actions in rows:
        A = base | {p*q for p, q in actions}
        assert all(prime[p] and prime[q] and p < n < q for p, q in actions)
        assert all(a >= n or (n-a not in A and not prime[n-a]) for a in A)
        ok = bytearray(2*bound+1)
        ok[1] = 1
        for a in A:
            for b in range(1, 2*bound//a+1):
                if ok[b]:
                    ok[a*b] = 1
        missing = {m for m in range(1, bound+1) if not ok[2*m]}
        assert missing == {v*t for v in V for t in range(1, bound//v+1)
                           if gcd(t, wheel) == 1 and all(v % p or t % q for p, q in actions)}
        observed.append(missing)
    assert observed[0]-observed[1] == {35*109, 49*109}
    assert observed[1] == observed[2] and observed[2]-observed[3] == {35*113, 49*113}
    assert residual(V, rows[1]) == residual(V, rows[2]) > residual(V, rows[3])
    print("108: actual closures through", 2*bound, "miss counts", list(map(len, observed)))


def greedy(prime):
    n = 1056
    _, V, E = graph(n, prime)
    assert V == {269, 295, 329, 379, 409, 413, 425, 439, 443, 449}
    assert {p: v for p, v in E.items() if len(v) > 1} == {
        5: {295, 425}, 59: {295, 413}, 7: {329, 413}}
    qs = [q for q in range(n+1, 1152) if prime[q]]
    assert len(qs) == 13 and qs[0] == 1061 and qs[-1] == 1151
    center = weight(E[59])
    sides = weight((E[5] | E[7])-E[59])
    # Other actions can discount any covered vertex at most twelve times.
    worst = center*Q(1060, 1061)**12
    assert worst > max(weight(E[5]), weight(E[7]))
    assert worst/1151 > Q(1, 269*1061)
    assert E[59] < (E[5] | E[7])
    remain = [prod(Q(q-1, q) for q in qs[:j]) for j in range(14)]
    actions = set()
    for k in range(1, 14):
        values = []
        for j in range(k//2+1):
            chosen = {(p, q) for p in (5, 7) for q in qs[:j]} | {(59, q) for q in qs[j:k-j]}
            gain = center*(1-remain[k-j])+sides*(1-remain[j])
            assert len(chosen) == k and gain == weight(V)-residual(V, chosen)
            values.append(gain)
        i = int(k == 13)
        assert all(values[i] > v for j, v in enumerate(values) if i != j)
        # Independent greedy replay. Any q beyond these thirteen can be
        # improved by using an unused, smaller one.
        best = min((residual(V, actions | {(p, q)}), p, q)
                   for p in E for q in qs if (p, q) not in actions)
        actions.add(best[1:])
        assert actions == {(59, q) for q in qs[:k]}
        assert best[0] == weight(V)-values[0]
    gap = values[1]-values[0]
    assert Q(887, 10**10) < gap < Q(888, 10**10)
    print("1056: the 13th assignment makes the greedy solution strictly suboptimal.")


def envelope(prime):
    _, V, E = graph(112320, prime)
    shared = {p: vertices for p, vertices in E.items() if len(vertices) >= 2}
    free = sorted(V-set().union(*shared.values()))
    assert (len(V), len(shared), len(free)) == (136, 9, 116)
    # Singleton edges already in a shared edge are dominated. Enumerate all
    # shared choices and fill from the smallest remaining singleton vertices.
    scale = lcm(*V)
    prefix = [0]
    for v in free:
        prefix.append(prefix[-1]+scale//v)
    options = []
    for j in range(len(shared)+1):
        for S in combinations(sorted(shared), j):
            covered = set().union(*(shared[p] for p in S))
            options.append((sum(scale//v for v in covered), S))
    assert len(options) == 512
    b, optimum = [], []
    full = sum(scale//v for v in V)
    for j in range(len(V)+1):
        scores = [(v+prefix[min(j-len(S), len(free))], S) for v, S in options if len(S) <= j]
        value = max(v for v, _ in scores)
        b.append(value)
        optimum.append({S for v, S in scores if v == value})
        if value == full:
            break
    assert len(b)-1 == 124 and b[-1] == full
    assert optimum[27] == optimum[28] == {(17, 29, 31, 67, 199)}
    assert optimum[29] == {(17, 29, 31, 199, 463, 487, 727)}
    assert free[22] == 34981
    assert [j for j in range(1, 124) if b[j-1]+b[j+1] > 2*b[j]] == [28]
    gap = Q(b[27]+b[29]-2*b[28], scale)
    assert gap == weight([36577, 40421, 42893])-Q(1, 55141)-Q(2, 34981)
    assert gap == Q(10251623737778348, 122323082548387507435801) > 0
    hull = [2*v for v in b]
    hull[28] = b[27]+b[29]
    assert all(hull[j-1]+hull[j+1] <= 2*hull[j] for j in range(1, 124))
    print("112320: tau=124, only j=28 lies strictly below the upper concave envelope.")


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    table = sieve(112320)
    actual(table)
    greedy(table)
    envelope(table)


if __name__ == "__main__":
    check()
