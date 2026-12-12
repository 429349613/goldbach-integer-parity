"""Integer-only acceptance tests for the previously fixed prefix ending at 100004."""
from fractions import Fraction
from math import isqrt
import numpy as np


def prime_table(top):
    mask = np.ones(top + 1, dtype=bool)
    mask[:2] = False
    for q in range(2, isqrt(top) + 1):
        if mask[q]:
            mask[q*q::q] = False
    return mask


def triple_table(top, primes):
    triples = np.zeros(top + 1, dtype=bool)
    for i, a in enumerate(primes):
        a = int(a)
        if a**3 > top:
            break
        last = primes.searchsorted(isqrt(top//a), side="right")
        for j in range(i, last):
            b = int(primes[j])
            end = primes.searchsorted(top//(a*b), side="right")
            triples[a*b*primes[j:end]] = True
    return triples


def verify():
    top = 100_004
    prime = prime_table(top)
    primes = np.flatnonzero(prime)
    triple = triple_table(top, primes)
    rough = np.ones(top + 1, dtype=bool)
    rough[:2] = False
    cutoffs = {int(q)**5: int(q) for q in primes if int(q)**5 <= top}
    cutoffs = sorted(cutoffs.items())
    active = 0
    failed = []
    extra = 0
    anchor_pass = 0
    worst = (1, 1)
    last_range_worst = (1, 1)
    min_anchor = top
    for n in range(4, top + 1, 2):
        while active < len(cutoffs) and cutoffs[active][0] <= n:
            rough[cutoffs[active][1]::cutoffs[active][1]] = False
            active += 1
        lo, hi = primes.searchsorted((n//3 + 1, (2*n + 2)//3))
        t = n - primes[lo:hi]
        t = t[rough[t]]
        mass = len(t)
        anchors = int(np.count_nonzero(prime[t]))
        certified = anchors
        assert mass > 0
        if 10*anchors <= 3*mass:
            certified += int(np.count_nonzero(triple[t]))
            if 10*certified <= 3*mass:
                failed.append((n, mass, certified))
            else:
                extra += 1
        else:
            anchor_pass += 1
        if n >= 354:
            min_anchor = min(min_anchor, anchors)
            if certified*worst[1] < worst[0]*mass:
                worst = (certified, mass)
                witness = n
        if n > 7**5 and anchors*last_range_worst[1] < last_range_worst[0]*mass:
            last_range_worst = (anchors, mass)
            last_witness = n
    assert [n for n, _, _ in failed] == [16, 38, 44, 62, 86, 148, 224, 242, 352]
    assert (anchor_pass, extra) == (49913, 79)
    assert Fraction(*worst) == Fraction(40, 133) and witness == 2988
    assert Fraction(*last_range_worst) == Fraction(157, 475)
    print("anchor only, additional triple certificates, exceptions:", anchor_pass, extra, len(failed))
    print("exceptions (center, mass, odd):", failed)
    print("from 354: least certified fraction, center, eta:",
          Fraction(*worst), witness, 2*Fraction(*worst)-Fraction(3, 5))
    print("after 7^5: least anchor fraction and center:", Fraction(*last_range_worst), last_witness)
    print("minimum central prime anchors from 354:", min_anchor)


if __name__ == "__main__":
    verify()
