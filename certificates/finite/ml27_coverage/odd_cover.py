"""Actual small odd labels at a fixed cutoff, without an asymptotic claim."""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, lcm

N, Y = 673540, 447


def sieve(limit):
    prime = bytearray(b"\x01")*(limit+1)
    prime[:2] = bytes(2)
    for d in range(2, isqrt(limit)+1):
        if prime[d]:
            prime[d*d::d] = bytes((limit-d*d)//d+1)
    return prime


def closure(limit, generators):
    ok = bytearray(limit+1)
    ok[1] = 1
    for d in generators:
        for n in range(1, limit//d+1):
            if ok[n]:
                ok[d*n] = 1
    return ok


def profiles(U, edges, rank):
    # Split at sqrt(Y). Distinct larger labels have disjoint supports.
    scale = lcm(*U)
    weights = {u: scale//u for u in U}
    small = sorted(p for p in edges if p*p <= Y)
    large = sorted(set(edges)-set(small))
    assert small == [3, 11, 13]
    assert all(not (edges[a] & edges[b]) for a, b in combinations(large, 2))
    winners = [-1]*(rank+1)
    sets = [None]*(rank+1)
    unique = [False]*(rank+1)
    for mask in range(1 << len(small)):
        S = {p for j, p in enumerate(small) if mask >> j & 1}
        covered = set().union(*(edges[p] for p in S))
        gain = sum(weights[u] for u in covered)
        more = sorted(((sum(weights[u] for u in edges[p]-covered), p)
                       for p in large), reverse=True)
        for j in range(len(more)+1):
            k = len(S)
            if k > rank:
                break
            if gain > winners[k]:
                winners[k] = gain
                sets[k] = S.copy()
                unique[k] = j == 0 or j == len(more) or more[j-1][0] > more[j][0]
            elif gain == winners[k]:
                unique[k] = False
            if j == len(more):
                break
            value, p = more[j]
            gain += value
            S.add(p)
    assert all(unique) and all(a < b for a, b in zip(winners, winners[1:]))
    assert winners[-1] == sum(weights.values())
    gains = [Q(v, scale) for v in winners]
    # Independently replay the greedy strategy on the current uncovered set.
    greedy, left = set(), U.copy()
    for k in range(1, 6):
        scores = {p: sum(weights[u] for u in edges[p] & left) for p in edges.keys()-greedy}
        p = max(scores, key=scores.get)
        assert sum(x == scores[p] for x in scores.values()) == 1
        greedy.add(p)
        left -= edges[p]
        if k <= 4:
            assert greedy == sets[k]
    assert greedy == {3, 11, 41, 53, 71}
    assert Q(sum(weights[u] for u in left), scale)-(gains[-1]-gains[5]) == Q(34903199, 51118091709)
    return sets, gains


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    assert Y**2 < N//2
    prime = sieve(N)
    J = {u for u in range(3, Y*Y+1, 2) if prime[N-u]}
    R = {r for r in range(3, Y*Y+1, 2) if prime[r]
         and any(u in J for u in range(r, Y*Y+1, 2*r))}
    B = {r for r in R if prime[N-r]}
    assert (len(J), len(R), len(B)) == (15065, 5915, 3078)
    odd = {u for u in range(3, Y+1, 2) if not prime[N-u]}
    generated = closure(Y, odd)
    U = {u for u in range(3, Y+1, 2) if not generated[u]}
    banned = {p for p in B if p <= Y}
    star = {53, 71, 83, 89, 113, 137, 149}
    assert len(banned) == 18 and len(U) == 27 and U <= J
    assert U == banned | {143, 341} | {3*p for p in star}
    assert N-3 == 31*21727 and prime[3] and 3 in odd
    edges = {r: {u for u in U if u % r == 0} for r in R if r <= Y}
    edges = {r: hit for r, hit in edges.items() if hit}
    assert set(edges)-banned == {3, 13, 31}
    assert edges[3] == {3*p for p in star} and edges[11] == {11, 143, 341}
    assert all(sum(u % p == 0 for p in banned) == 1 for u in U)

    sets, gains = profiles(U, edges, len(banned))
    assert sets[4] == {3, 11, 41, 53}
    assert sets[5] == {11, 41, 53, 71, 83} and sets[6] == sets[5] | {89}
    assert [i for i in range(1, len(sets)) if 3 in sets[i]] == [2, 3, 4]
    assert [i for i in range(1, 18) if gains[i-1]+gains[i+1] > 2*gains[i]] == [5]
    assert gains[5]-gains[4] == Q(53596218838, 3629384511339)
    assert gains[6]-gains[5] == Q(4, 267)
    assert gains[6]-2*gains[5]+gains[4] == Q(776582830, 3629384511339)
    # Directly test every candidate cofactor h in p*h | 2*p*u.
    low = odd | {2*d for d in range(1, Y+1)}
    ok = closure(2*Y, low)
    assert N-3*200063 == 73351 and prime[N-3*200063]
    for p in (N-11, 200063):
        assert prime[p] and prime[N-p] and p > Y*Y and p not in R
        allowed = set(edges) if p == N-11 else set(edges)-{3}
        for h in range(3, 2*Y+1):
            if p*h < N and prime[N-p*h]:
                continue
            hit = {u for u in U if 2*u % h == 0 and ok[2*u//h]}
            assert any(hit <= edges[r] for r in allowed)
            if h == 6:
                assert not hit
        if p == N-11:
            plans = sets
        else:
            # Without 3, every useful free label is dominated by 11.
            assert edges[13] < edges[11] and edges[31] < edges[11]
            groups = sorted(banned, key=lambda r: sum(Q(1, x) for x in edges[r]), reverse=True)
            plans = [set(groups[:i]) for i in range(len(groups)+1)]
            assert plans[2] == {11, 53} and sets[2] == {3, 11}
        for j, I in enumerate(plans):
            attached = {p*z for z in {2} | I}
            A = low | attached
            assert all(g >= N or (not prime[N-g] and N-g not in A) for g in A)
            hits = set()
            for u in U:
                target = 2*p*u
                if any(target % g == 0 and ok[target//g] for g in attached):
                    hits.add(u)
            assert hits == set().union(*(edges[r] for r in I))
            value = sum((Q(1, u) for u in hits), Q(0))
            if p == N-11:
                assert value == gains[j]
            else:
                assert (value < gains[j]) == (2 <= j <= 4)
    print("N=673540 Y=447: 27 missing odd labels, 18 forbidden primes.")
    print("Unique optima at costs 0..18. Free prime 3 used exactly at costs 2..4.")
    print("Greedy fails at 5. The sixth gain exceeds the fifth by", gains[6]-2*gains[5]+gains[4])


if __name__ == "__main__":
    check()
