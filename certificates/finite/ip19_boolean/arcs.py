"""Finite cyclic supports and exact rational calibration. No prime asymptotics."""
from collections import Counter
from fractions import Fraction as Q
from math import gcd, isqrt, lcm, prod

PRIMES = [p for p in range(3, 102, 2) if all(p % i for i in range(2, isqrt(p)+1))]
CONCENTRATED = 600*Q(18, 100)
FLAT = 10*Q(18, 100)


def generator(p):
    for g in range(2, p):
        if len({pow(g, j, p) for j in range(p-1)}) == p-1:
            return g
    raise AssertionError("No generator")


def arc(p, g, r):
    return {pow(g, u, p) for u in range(-r, r+1)}


def hist(A, B, p):
    return Counter(x*y % p for x in A for y in B)


def stages(p):
    g = generator(p)
    j, radius = p**3-p-4, (p-1)//2
    old = arc(p, g, radius)
    assert old == set(range(1, p))
    while radius:
        r = radius//2
        new = arc(p, g, r)
        assert 0 < len(new) < len(old) and new < old
        if j == p**3-p-4:
            assert len(new)*2 >= p-1
        assert 3*len(new) >= len(old)
        yield j, r, old, new
        old, radius = new, r
        j += 1
    assert old == {1} and j-1 <= p**3-5


def local(p, r, A, B):
    """Uniform small mass H on X and unit large mass on Y, target uniform on B."""
    ab, bb, aa = hist(A, B, p), hist(B, B, p), hist(A, A, p)
    free, restricted = Q(0), Q(0)
    for b in B:
        assert ab[b] == len(B) and bb[b] >= r+1 and aa[b] >= len(A)-r
        assert 6*bb[b] >= len(A) and 3*ab[b] >= len(A)
        for X, Y, count, kept in ((A, A, aa[b], ab[b]), (A, B, ab[b], ab[b]),
                                  (B, A, ab[b], bb[b]), (B, B, bb[b], bb[b])):
            # Free: large residue in Y. Restricted: insist that it lies in B.
            for k in (count, kept):
                threshold = Q(len(X)*len(Y), len(B)*k)
                probability = threshold/CONCENTRATED
                assert 0 < probability <= Q(1, 12)
                assert CONCENTRATED*k*probability/(len(X)*len(Y)) == Q(1, len(B))
            free = max(free, Q(len(X)*len(Y), len(B)*count))
            restricted = max(restricted, Q(len(X)*len(Y), len(B)*kept))
    assert free <= 3 and restricted <= 9
    return free, restricted


def calibration(M, A, B, d):
    """Lift both stages to L=lcm(d,M). Use the stricter, current large-factor set."""
    L = lcm(d, M)
    units = [x for x in range(L) if gcd(x, L) == 1]
    before = [x for x in units if x % M in A]
    now = {x for x in before if x % M in B}
    assert len(before)*len(B) == len(now)*len(A)
    # A band split across successive stages. The small masses sum to 108.
    mix = Q(2, 5)
    weights = {x: CONCENTRATED*(mix/len(before)+(1-mix)*int(x in now)/len(now))
               for x in before}
    assert sum(weights.values()) == 108
    target, restored = Counter(), Counter()
    for z in now:
        good = [x for x in before if z*pow(x, -1, L) % L in now]
        mass = sum(weights[x] for x in good)
        assert 36 <= mass <= 108
        target[z % d] += Q(1, len(now))
        # The two real-variable factors in (6) have been canceled analytically.
        # The large-factor pool can come from either stage, even within a band.
        delivered = Q(0)
        for i, x in enumerate(good):
            pool = before if i % 2 == 0 else now
            assert z*pow(x, -1, L) % L in pool
            rho = Q(len(pool), len(now))/mass
            assert 0 < rho <= Q(1, 12)
            delivered += weights[x]*rho/len(pool)
        assert delivered == Q(1, len(now))
        restored[z % d] += delivered
    assert sum(restored.values()) == 1
    assert all(restored[c] == target[c] for c in range(d))


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    assert CONCENTRATED == 108 and FLAT == Q(9, 5) and 1/FLAT == Q(5, 9)
    previous, steps, lifts = 0, 0, 0
    worst_free = worst_restricted = Q(0)
    for p in PRIMES:
        assert p**3-p-4 > previous
        for j, r, A, B in stages(p):
            steps += 1
            u, v = local(p, r, A, B)
            worst_free, worst_restricted = max(worst_free, u), max(worst_restricted, v)
            if p <= 13:
                old_mod = prod(q for q in PRIMES if q < p)
                M = old_mod*p
                # All previous coordinates have reached 1. New coordinates
                # are unrestricted before their first contraction.
                before = {x for x in range(1, M, old_mod) if x % p in A}
                now = {x for x in before if x % p in B}
                assert (len(before), len(now)) == (len(A), len(B))
                W = prod(q for q in PRIMES if q**3 <= j)
                assert all((x-1) % W == 0 for x in before)
                for d in (1, 6, 8, 9, 35, 77):
                    calibration(M, before, now, d)
                    lifts += 1
            previous = j
    assert (worst_free, worst_restricted) == (3, 9)
    # At p=5 the last transition is 3 -> 1. Both pools are old.
    _, _, A, B = list(stages(5))[-1]
    assert (len(A), len(B)) == (3, 1)
    mass = CONCENTRATED/3
    assert mass == 36 and 3/mass == Q(1, 12)
    assert mass*(1/mass)/3 == Q(1, 3)  # Omitting the old/new density ratio.
    # Direct jump to {1} at 13. Only one old small residue works.
    A, B = set(range(1, 13)), {1}
    usable = hist(A, B, 13)[1]
    assert Q(usable, len(A)) == Q(1, 12) < Q(1, 6)
    mass = CONCENTRATED*usable/len(A)
    assert mass == 9 and Q(len(A), len(B))/mass == Q(4, 3) > 1
    print(f"{len(PRIMES)} odd primes through 101, {steps} transitions, {lifts} CRT tests")
    print("Uniform mass thresholds: free 3, restricted 9. Direct jump at 13 requires 4/3.")


if __name__ == "__main__":
    check()
