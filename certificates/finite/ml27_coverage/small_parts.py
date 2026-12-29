"""Large labels with small deleted factors. One finite construction, no extrapolation."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt, prod


def sieve(limit):
    prime = bytearray(b"\x01")*(limit+1)
    prime[:2] = bytes(2)
    for d in range(2, isqrt(limit)+1):
        if prime[d]:
            prime[d*d::d] = bytes((limit-d*d)//d+1)
    return prime


def mass(P):
    return prod(Q(p-1, p) for p in P)


def generated(P, limit):
    # Nondecreasing prime factors, with repetition.
    def visit(x, start):
        yield x
        for i in range(start, len(P)):
            if x*P[i] > limit:
                break
            yield from visit(x*P[i], i)
    return set(visit(1, 0))


def centers(prime):
    for n, wanted in [(394, {5, 11}), (470, {3, 7}), (624, {5, 7, 11}),
                      (3934, {3, 5, 11})]:
        D = {p for p in range(3, n, 2) if prime[p] and prime[n-p]}
        assert D.intersection({3, 5, 7, 11}) == wanted
    # The shifts 3,5,7 cover all three classes mod 3.
    assert {p % 3 for p in (3, 5, 7)} == set(range(3))


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    n, T, K = 3934, 27, 3895199
    assert T**5 <= n**2 < (T+1)**5 and K**6 <= n**11 < (K+1)**6
    assert Q(2, 5) < (Q(11, 6)-1)/2
    cap = n*T
    prime = sieve(cap)
    centers(prime)
    D = {p for p in range(3, n, 2) if prime[p] and prime[n-p]}
    S = {p for p in D if p <= T}
    H = D-S
    U = sorted(p for p in H if 2*p > n)
    assert S == {3, 5, 11, 17, 23} and min(H) == 53
    assert len(D) == 114 and len(U) == 57 and U[0]*U[1] == 4060081 > K
    C = mass(S)
    assert C == Q(512, 1173) and 1-C > Q(1, 2)
    low = generated(sorted(S), T)
    assert low == {1, 3, 5, 9, 11, 15, 17, 23, 25, 27}
    tail = 1-C*sum(Q(1, d) for d in low)
    assert tail == Q(460281491, 3405424275)
    print("Small tail beyond 27", tail)

    # Rebuild the open-prefix optimum. The half-center is odd, so V is empty.
    minimal, blocked = set(), {1}
    for u in range(3, n//2, 2):
        if not any(u % g == 0 for g in minimal):
            (blocked if prime[n-u] else minimal).add(u)
    assert not any(n//2-u in blocked for u in blocked)
    A = minimal | {2*u for u in blocked}
    A |= {p for p in range(2, n) if prime[p] and p not in D}
    A.update(range(n, cap+1))
    assert all(a >= n or (not prime[n-a] and n-a not in A) for a in A)
    cost = sum(not prime[a] for a in A)
    assert cost == 92833 < K
    ok = bytearray(cap+1)
    ok[1] = 1
    for a in A:
        for b in range(1, cap//a+1):
            if ok[b]:
                ok[a*b] = 1
    assert all(ok[2::2])

    # Check 2*p*q*w by assigning one generator to each of p and q. Neither
    # can occur alone and their product exceeds the largest composite in A.
    # Thus the cofactors a,b are at least 2 and independently capped.
    primes = [p for p in range(2, cap//U[0]+1) if prime[p]]
    wheel = prod(H)
    sample = {w for w in range(1, 201) if gcd(w, wheel) == 1}
    sample.update(generated(sorted(S), 10000))
    choices = {}
    for w in sample:
        divs = [x for x in range(2, cap//U[0]+1) if 2*w % x == 0]
        choices[w] = [(a, b) for a in divs for b in divs
                      if 2*w % (a*b) == 0 and ok[2*w//(a*b)]]
    total, missed, wrong = Q(0), Q(0), Q(0)
    checked = 0
    CH = mass(H)
    for p, q in combinations(U, 2):
        end = cap//p
        helpers = {r for r in primes if r <= end and r not in H}
        total += CH/(p*q)
        assert S <= helpers
        missed += CH*mass(helpers)/(p*q)
        wrong += CH*mass(helpers-S)/(p*q)
        for w in sample:
            actual = any(a <= end and b <= cap//q for a, b in choices[w])
            assert actual == any(w % r == 0 for r in helpers)
            checked += 1
    values = [sum(Q(1, p) for p in D), mass(D), CH, tail, total, (1-C)*total, missed]
    assert len(sample) == 300 and checked == 1596*300
    assert wrong == Q(1173, 512)*missed
    bounds = [894934666, 368621571, 844517780, 135161276, 154456, 87038, 22448]
    assert all(b < x*10**9 < b+1 for b, x in zip(bounds, values))
    print("Composite cost", cost, "sample", len(sample), "checks", checked)
    print("Floors in billionths", bounds)


if __name__ == "__main__":
    check()
