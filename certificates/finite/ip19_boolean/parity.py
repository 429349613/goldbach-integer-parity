"""Integer/rational bounds for the ordinary-row price with central labels.

The first graph enumeration extends orientation.py (prices in tenths).
It covers a superset of the realizable patterns. No LP solver is needed.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb

POWER = F(507, 1000)
BOTTOM = F(1, 8)
CENTER_LO = 1-POWER
CENTER_HI = POWER


def subsets(n, size):
    return tuple(frozenset(U) for U in combinations(range(n), size))


def masks(items):
    for bits in range(1 << len(items)):
        yield {x for i,x in enumerate(items) if (bits >> i) & 1}


def small_graphs(eps):
    # n=1 or a factor above D cannot have any central labels.
    patterns = faces_tested = 0
    for n in range(1, 6):
        V = frozenset(range(n))
        pairs, triples = subsets(n, 2), subsets(n, 3)
        for long in masks(pairs):
            if any(not (e & f) for e,f in combinations(long,2)):
                continue
            patterns += 1
            edges = set(pairs)-long
            allowed = [t for t in triples if not any(e <= t for e in long)]
            # Every subset of a short face must be short.
            for faces in masks(allowed):
                faces_tested += 1
                value = F(10*n-4*len(edges)+len(faces),10)
                assert 1 <= value <= 3
                if n == 1:
                    assert value == 1
                    continue

                def can_be_short(s):
                    return (all(e in edges for e in pairs if e <= s)
                            and all(t in faces for t in triples if t <= s))

                # A central label has no short strict superset. It also
                # has a short complement. These necessary tests suffice.
                c1 = sum(not any(p in e for e in edges) and can_be_short(V-{p})
                         for p in V)
                c2 = sum(not any(e <= t for t in faces) and can_be_short(V-e)
                         for e in edges)
                # Every central-central split has at least one side of
                # size at most two. Thus j <= C1+C2, with C_i <= c_i.
                assert value-2*eps*c1 >= 1, (n,edges,faces,c1,c2,value)
                assert value+2*eps*c2 <= 3, (n,edges,faces,c1,c2,value)
    assert patterns == 114 and faces_tested == 3832
    print('Patterns up to 5 short prime labels', patterns, 'with faces', faces_tested)


def large_graphs(eps):
    # Six or seven distinct short labels. All pairs are short and none
    # can be a central singleton. For six labels exactly t=10+ell faces
    # are short, where ell counts doubly visible complementary triples.
    for ell in range(11):
        value = F(10*6-4*15+10+ell,10)
        for c2 in range(16):
            # A central pair forces four long triples containing it.
            # Each of the 10-ell long triples can account for <=3 pairs.
            if 4*c2 > 3*(10-ell):
                continue
            j = c2+ell
            corrected = value+eps*c2
            assert corrected-eps*j >= 1 and corrected+eps*j <= 3
    # In seven labels all 35 triples are short. A central four-set has
    # each of its primes below N^(CENTER_HI-3*BOTTOM). At most six such
    # primes for N sufficiently large, since 7*.132 < 1.
    assert 7*(CENTER_HI-3*BOTTOM) < 1
    assert 5*BOTTOM > CENTER_HI
    value = F(10*7-4*21+35,10)
    assert value-eps*comb(6,4) >= 1 and value+eps*comb(6,4) <= 3
    print('Six-label face counts and seven-label four-sets verified')


def check():
    if not __debug__:
        raise SystemExit('Run without -O so assertions remain enabled.')
    assert BOTTOM*8 == 1 and POWER*2 > 1 and 4*BOTTOM+POWER > 1
    assert CENTER_HI <= POWER and 1-CENTER_LO <= POWER
    assert CENTER_LO+BOTTOM > POWER
    # No long prime factor when a central short divisor is present.
    assert CENTER_LO+POWER >= 1
    for eps in (F(1,1000), F(3,50)):
        print('Price displacement per central split',eps)
        small_graphs(eps)
        large_graphs(eps)


if __name__ == '__main__':
    check()
