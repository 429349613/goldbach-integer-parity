"""Check the continuous capacity certificate for prime products of length 3 and 4.

All computations are exact. No LP solver, floating point, or external data.
The finite certificate does not verify the transfer to actual reflected primes.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb, factorial

N = 48  # denominator of exponent intervals
DEN = 10**8
# Cell weights A=NUM/DEN. Triples first, then quadruples, lexicographic in each.
NUM = (
    1639751, 1624060, 1639751, 1616326, 1624060, 807682, 1616326, 1519181, 1500000, 1519181,
    1488721, 1500000, 1485000, 1488721, 742500, 1434782, 1411764, 1434782, 1396825, 1411764,
    1389473, 1396825, 694280, 1389473, 1377391, 1350000, 1377391, 1331092, 1350000, 1320000,
    1331092, 1316343, 1320000, 658171, 1341614, 1309090, 1341614, 1285714, 1309090, 1270588,
    1285714, 1263157, 1270588, 631117, 1263157, 1324414, 1285714, 1324414, 1257142, 1285714,
    1237500, 1257142, 1226006, 1237500, 1222222, 1226006, 386916, 639053, 661147, 1243328,
    1278106, 1218461, 1243328, 1202429, 1218461, 1194570, 1202429, 596797, 917217, 606122,
    620811, 1190977, 1212244, 1178571, 1190977, 1022012, 1135885, 587246, 586666, 594780,
    640965, 1101278, 311126, 1030858, 371817, 501375, 452415,
    0, 0, 0, 0, 0, 171727, 0, 0, 0, 53894,
    0, 14222, 42989, 0, 187455, 33400, 0, 103240, 0, 0,
    58337, 0, 167657, 383318, 85305, 336734, 367346, 91565, 285062, 355236,
    314285, 319011, 346355, 311974, 144108, 340279, 27774, 200392, 364389, 312686,
    303428, 95722, 314285, 326530, 350649, 305378, 314285, 336734, 299319, 305378,
    326373, 295798, 299319, 319011, 161632, 170953, 132854, 308571, 323265, 342857,
    297744, 308571, 326530, 290109, 297744, 314285, 285234, 290109, 305378, 147641,
    153935, 161632, 285714, 295283, 308571, 207080, 285714, 297744, 69679, 124745,
    147641, 28788, 168750, 116413, 160714, 168750, 177036, 154687, 160714, 103086,
    150303, 154687, 167619, 145804, 150303, 162461, 145588, 147321, 158796, 40968,
    145588, 156444, 166666, 178570, 314285, 308769, 358695, 300000, 314285, 337500,
    289473, 300000, 321428, 282051, 289473, 309375, 277310, 282051, 300607, 275000,
    277310, 294642, 148500, 156707, 166666, 284210, 297000, 314285, 275000, 284210,
    300000, 268778, 275000, 289473, 84927, 268778, 282051, 136363, 141783, 148500,
    264705, 272727, 284210, 0, 264705, 275000, 0, 132102, 136363, 51734,
    55302, 59503, 146666, 3626, 145809, 140350, 105297, 153759, 135802, 140350,
    76749, 132730, 135802, 144236, 72584, 132730, 140537, 0, 115491, 138175,
    138947, 146260, 91225, 266666, 275968, 170158, 258823, 266666, 280701, 209293,
    258823, 271604, 0, 46298, 265460, 128342, 133030, 138947, 250000, 256684,
    266666, 0, 87260, 258823, 0, 99523, 128342, 44000, 7152, 21898,
    127058, 102384, 3540, 123750, 127058, 132963, 16682, 123750, 129053, 0,
    0, 126571, 122727, 126770, 132000, 240000, 245454, 254117, 0, 0,
    247500, 0, 0, 47899, 13641, 40786, 629, 0, 0, 52549,
    0, 0, 119727, 0, 0, 110667, 0, 0, 38861,
)


def cells(size):
    for z in combinations_with_replacement(range(N//8, N//2), size):
        if not 1 <= N-sum(z) < size:
            continue
        if size == 4 and (z[2] == z[3] or z[1]+z[2]+2 > N//2):
            continue
        yield z


def density(k, t):
    """Projected slice volume of k unit intervals with sum t."""
    t = Q(t)
    return sum((-1)**j * comb(k, j) * max(Q(0), t-j)**(k-1)
               for j in range(k+1)) / factorial(k-1)


def point_bound(z, weight):
    """Maximize the product by filling the smallest coordinates first."""
    r = N-sum(z)
    result = weight/N
    for i, count in sorted(Counter(z).items()):
        extra = min(r, count)
        result *= factorial(count) * (i+Q(extra, count))**count
        r -= extra
    assert r == 0
    return result


def bernstein(z):
    """Degree-two Bernstein coefficients of density(k-1, r-v)."""
    k, r = len(z), N-sum(z)
    left, mid, right = (density(k-1, r-v) for v in (0, Q(1, 2), 1))
    return left, 2*mid-(left+right)/2, right


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    triples, quads = list(cells(3)), list(cells(4))
    assert (len(triples), len(quads)) == (87, 239)
    assert len(NUM) == len(triples)+len(quads)
    assert all(type(a) is int and a >= 0 for a in NUM)
    # upper bounds for G + Q_low - Q_top, and each nonnegative Q marginal
    single, low, top, pairs = Counter(), Counter(), Counter(), Counter()
    total = peak = Q(0)
    for z, num in zip(triples+quads, NUM, strict=True):
        weight = Q(num, DEN)
        peak = max(peak, point_bound(z, weight))
        r = N-sum(z)
        if len(z) == 3:
            total += weight*density(3, r)
        for slot, i in enumerate(z):
            upper = Q(i+1, N)
            coeff = weight*N*upper*(1-upper)
            for j, value in enumerate(bernstein(z)):
                term = coeff*value
                if len(z) == 3:
                    single[i, j] += term
                elif slot < 3:
                    low[i, j] += term
                    single[i, j] += term
                else:
                    top[i, j] += term
                    single[i, j] -= term
        if len(z) == 4:
            for i, j in combinations(z[:3], 2):
                u, v = Q(i+1, N), Q(j+1, N)
                assert u+v <= Q(1, 2)
                coeff = weight*N**2*(1+(i == j))*u*v*(1-u-v)
                for t in (0, 1, 2):
                    pairs[i, j, t] += coeff*density(2, r-t)
    assert isinstance(total, Q) and isinstance(peak, Q)
    assert all(isinstance(v, Q) for row in (single, low, top, pairs) for v in row.values())
    assert total == Q(50648146, 10**8) > Q(1, 2)
    assert peak <= Q(99, 100)
    assert max(single.values()) < Q(991, 1000)
    assert max(low.values()) < Q(516, 1000)
    assert max(top.values()) < Q(328, 1000)
    assert max(pairs.values()) < Q(99, 100)
    assert sum(NUM[len(triples):]) == 40547444
    assert max(single.values()) == Q(29700013, 30000000)
    assert max(low.values()) == Q(824307939, 1600000000)
    assert max(top.values()) == Q(6557201, 20000000)
    assert max(pairs.values()) == Q(197999791, 200000000)
    # Loss from removing near-square-root labels, then repairing signed excess.
    eps, theta = Q(1, 5000), Q(5001, 10000)
    end = Q(1, 2)-eps
    assert end < 1-theta and theta > Q(1, 2)
    # log(3)<11/10 by the exponential series.
    assert sum(Q(11, 10)**i/factorial(i) for i in range(8)) > 3
    assert (max(single.values()) + 2*max(top.values()) + Q(11, 10))/(end*(1-end)) < 12
    assert total-12*eps > Q(504, 1000)
    print("G and Q cells", len(triples), len(quads))
    print("G bound after removing and repairing the boundary:", total-12*eps)
    print('G mass', total, 'point bound', peak)
    print('Net, low Q and top Q bounds', *(max(c.values()) for c in (single, low, top)))
    print('Pair bound', max(pairs.values()))


if __name__ == '__main__':
    check()
