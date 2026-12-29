"""One 16-for-16 local trade, not a replacement for the full prime reference."""
from collections import Counter
from fractions import Fraction as Rat
from itertools import combinations
from math import isqrt, prod

N = 17118314
LABELS = (17, 19, 23, 31, 37)
PAIRS = (8559091, 8558827, 8558731)
H = (26501, 22093, 16229, 13523, 19583, 14347, 12241, 12011, 10337, 7393)
S = ((514343, 480959, 532283), (442237, 465169, 428977), (415097, 316817, 429137),
     (261301, 295153, 299053), (224683, 221719, 210643))
R = 13
LAST = 7392


def prime(a):
    return a >= 2 and all(a % d for d in range(2, isqrt(a)+1))


def capacity_bounds():
    # Upper coefficients in the narrow five-factor band, without asymptotic errors.
    lo, width = Rat(199, 1000), Rat(2, 1000)
    one = 110*width**3/(24*lo**4)
    two = 110*width**2/(6*lo**3)
    assert one < Rat(3, 100000) and two < Rat(1, 100)
    # On 0.491 < b < 0.492, use log x < x-1 to bound the only
    # positive term in the numerator of J_aa after clearing denominators.
    a, bl, bu = Rat(1, 8), Rat(491, 1000), Rat(492, 1000)
    assert 0 < 1-a-bu < 1-a-bl < bl < bu < Rat(1, 2)
    assert (1-2*a)*(bu/(1-a-bu)-1) < a*(1-a)/(1-a-bl)
    print("Narrow-band coefficients and curvature sign verified.")


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    capacity_bounds()
    assert prime(N//2) and N % 2 == 0
    assert all(prime(p) and p**8 > N and N**17 < p**100 < N**22 for p in LABELS)
    assert N**13 < LAST**25  # N^0.52 < LAST
    assert max(map(prod, combinations(LABELS, 2))) <= isqrt(N)
    assert min(map(prod, combinations(LABELS, 3))) > LAST

    # Work in m coordinates. The deleted sources are N-m for m in plus.
    P = {p for t in PAIRS for p in (t, N-t)}
    assert len(P) == 6 and all(prime(p) and p != N//2 for p in P)
    F = prod(LABELS)
    assert F == 8521063 and N-F == 13*661327
    plus, minus = set(P), {F}
    for (a, b), q in zip(combinations(LABELS, 2), H, strict=True):
        assert q > LAST and prime(q)
        plus.add(a*b*q)
    for a, row in zip(LABELS, S, strict=True):
        assert len(row) == 3
        for v in row:
            assert v > LAST and prime(v)
            minus.add(a*v)
    assert len(plus) == len(minus) == 16 and plus.isdisjoint(minus)
    assert all(N < 4*m < 3*N and m % 12 == (N-m) % 12 == 7 for m in plus | minus)
    assert all(prime(N-m) for m in plus)
    assert all(not prime(m) for m in (plus | minus)-P)

    # Every new source is R*q with both factors already forced prime deletions.
    added = {N-m for m in minus}
    assert not added & minus and prime(R) and R % 12 == 1
    reserve = {R}
    for s in added:
        q, rem = divmod(s, R)
        assert not rem and R < q and prime(q) and not prime(s)
        assert s % 12 == q % 12 and not prime(N-s)
        reserve.add(q)
    assert len(reserve) == 17 and all(4*p < N and prime(N-p) for p in reserve)
    assert P.isdisjoint(reserve) and R**8 > N
    assert 31*37*(LAST+1) == 8479771 and 8479771 in plus

    # All points lie in the same residue, so these are also the separate
    # mod-12 rows. Recompute from divisibility, independently of the slot ledger.
    ordinary = Counter({1: 16})
    ordinary.update({p: 4 for p in LABELS})
    ordinary.update({a*b: 1 for a, b in combinations(LABELS, 2)})
    for d in range(1, LAST+1):
        assert sum(m % d == 0 for m in plus) == ordinary[d]
        assert sum(m % d == 0 for m in minus) == ordinary[d]
    assert sum(m % (LAST+1) == 0 for m in plus) == 1
    assert not any(m % (LAST+1) == 0 for m in minus)
    assert len(plus)-3*len(P)//2 == 7
    print(f"N={N}, F={F}: 6P+10H -> F+15S, 16 sites per side, excess 7")
    print(f"All mod-12 ordinary rows through {LAST}, first mismatch {LAST+1}, "
          f"{len(reserve)} forced prime factors")


if __name__ == "__main__":
    check()
