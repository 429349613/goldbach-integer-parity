"""Exact budget curves for the layer where the D-part is a single prime."""
from fractions import Fraction as F
from math import gcd, isqrt, prod


def sieve(limit):
    p = bytearray(b"\x01")*(limit+1)
    p[:2] = bytes(2)
    for d in range(2, isqrt(limit)+1):
        if p[d]:
            p[d*d::d] = bytes((limit-d*d)//d+1)
    return p


def structure(n, prime):
    m = n//2
    D = {p for p in range(2, n) if prime[p] and prime[n-p]}
    pairs = {(p, m-p) for p in D if p < m-p and m-p in D}
    Q = D.intersection({m-1}) | {q for p, q in pairs}
    assert all(n < 4*q < 2*n for q in Q)
    return D, pairs, Q


def optimum(n, prime, budget):
    D, pairs, Q = structure(n, prime)
    free = [p for p in range(2, len(prime)) if prime[p] and p not in D][:budget]
    assert len(free) == budget and free[0] == 2
    B = [F(1)]
    for p in free:
        B.append(B[-1]*F(p-1, p))
    choices = [(F(1, p), 2*p, p, 1) for p in D-Q]
    for q in Q:
        choices.extend((B[j]/(q*r), 2*q*r, q, r) for j, r in enumerate(free))
    choices.sort(reverse=True)
    assert len({row[0] for row in choices}) == len(choices)
    assert [row[1] for row in choices[:len(D)]] == sorted(2*p if p not in Q else 4*p for p in D)
    assert all((i < len(D)) == (row[0] > F(1, n)) for i, row in enumerate(choices))
    losses = [sum(F(1, p) for p in D)]
    for i in range(budget):
        losses.append(losses[-1]-(choices[i][0] if i < len(choices) else 0))
    if budget >= len(D):
        benchmark = sum(F(1, 2*q) for q in Q)
        error = [x-sum(F(1, p) for p in sorted(D)[k:]) for k, x in enumerate(losses)]
        assert losses[len(D)] == max(error) == benchmark
        assert error[:len(D)+1] == sorted(error[:len(D)+1]) and min(error) == 0
        assert not Q or all(x > y for x, y in zip(error[len(D):], error[len(D)+1:]))
    return D, pairs, Q, B, choices[:budget], losses


def independent(n, D, pairs, B):
    # Exhaust the local allocations without prescribing the chosen endpoint.
    # Costs count available slots, so leaving a slot unused is also allowed.
    k = len(B)-1
    total = [F(0)]*(k+1)
    used = {x for pair in pairs for x in pair}
    groups = list(pairs)+[(p,) for p in D-used]
    for group in groups:
        p = group[0]
        local = []
        for j in range(k+1):
            if len(group) == 1:
                value = B[j]/p if (j == 0 or p == n//2-1) else F(0)
            else:
                q = group[1]
                value = min(B[i]/p+B[j-i]/q for i in range(j+1))
                if j:
                    value = min(value, B[j-1]/p, B[j-1]/q)
            local.append(value)
        total = [min(total[j-i]+local[i] for i in range(j+1)) for j in range(k+1)]
    return total


def closure(n, prime, D, choices, losses):
    limit = 12000
    wheel = prod(D)
    members = {p for p in range(2, limit+1) if prime[p] and p not in D}
    ok = bytearray(limit+1)
    ok[1] = 1

    def add(g):
        assert g >= n or (n-g not in members and not prime[n-g])
        members.add(g)
        for t in range(1, limit//g+1):
            if ok[t]:
                ok[g*t] = 1

    for p in sorted(members):
        add(p)
    sample = {p: [t for t in range(1, limit//(2*p)+1) if gcd(t, wheel) == 1] for p in D}
    purchased = {p: [] for p in D}
    for k, loss in enumerate(losses):
        if 0 < k <= len(choices):
            _, g, p, r = choices[k-1]
            assert g not in members and not prime[g]
            add(g)
            purchased[p].append(r)
        cost = F(0)
        for p in D:
            labels = purchased[p]
            cost += F(1, p)*prod(F(r-1, r) for r in labels)
            assert all(bool(ok[2*p*t]) == any(t % r == 0 for r in labels) for t in sample[p])
        assert cost == loss


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    prime = sieve(12000)
    samples = {12: {5}, 16: {5}, 24: {7, 11}, 40: {17}, 144: {41, 71}, 194: set()}
    starts = {12: [14, 20], 16: [6, 20, 22, 26], 24: [10, 26, 28, 34, 38, 44],
              40: [6, 22, 46, 58, 68, 74]}
    for n in [*range(6, 81, 2), 144, 194]:
        k = n if n in (12, 16, 24, 40) else 32
        D, pairs, Q, B, choices, losses = optimum(n, prime, k)
        assert losses == independent(n, D, pairs, B)
        if n in samples:
            closure(n, prime, D, choices, losses)
            scale = prod(F(p-1, p) for p in D)
            assert Q == samples[n]
            if n in starts:
                assert [x[1] for x in choices[:len(D)]] == starts[n]
            if n == 16:
                assert scale*losses[4] == F(32, 715)
            if n == 194:
                assert len(D) == 13 and not losses[13]
            print(n, "size", len(D), "larger or blocked endpoints", sorted(Q), "budgets 0..", k)
    print("Single D-part only. All tested budgets agree with the independent allocation.")


if __name__ == "__main__":
    check()
