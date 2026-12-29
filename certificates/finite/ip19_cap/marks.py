"""Exact finite checks for split readings and a variable coefficient in the cost."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import ceil, prod

PRIME = (1, 0, 0)
Q0, Q1 = (4, 4, 0), (4, 4, 1)
T0, T3, S1 = (3, 2, 0), (3, 3, 0), (2, 1, 0)


def readings(hist):
    M = K = V = A = 0
    for (factors, b, v), x in hist.items():
        M += x
        K += (-1)**factors * (b-2)*x
        V += v*x
        A += b*x
    return M, K, V, A


def greedy(hist, lam, cap):
    """Maximize composite mass directly by ascending cost, independently of the formula."""
    M, K, V, _ = readings(hist)
    budget = 2*M-K+lam*V
    cells = sorted((2-(-1)**r*(b-2)+lam*v, count)
                   for (r, b, v), count in hist.items() if r > 1)
    total = 0
    for cost, count in cells:
        assert cost >= 0
        x = cap*count if cost == 0 else min(cap*count, budget/cost)
        total += x
        budget -= x*cost
    assert budget == 0
    return max(0, M-total)


def weighted(hist, lam):
    M, K, V, _ = readings(hist)
    a = 2-lam
    score = K-lam*V
    q0, q1, t = hist[Q0], hist[Q1], hist[T0]
    first = F(M, t)
    cap0 = max(score/(2*q0+a*q1), (score-a*M)/(lam*q0))
    assert 0 < score < M and first < cap0
    for cap in (first, (first+cap0)/2, cap0-F(1, 1000), cap0, cap0+1):
        assert cap >= first
        mass = max(F(0), (score-a*cap*q1)/2, (score-a*M)/lam)
        q = min(mass, cap*q0)
        p = mass-q
        y = (score-2*mass)/a if a else F(0)
        weights = {PRIME: p, Q0: q, Q1: y, T0: M-mass-y}
        assert all(0 <= x <= cap*hist[key] for key, x in weights.items())
        xM, xK, xV, _ = readings(weights)
        assert xM == M and xK-lam*xV == score
        assert p == greedy(hist, lam, cap)
        assert (p == 0) == (cap >= cap0)
    return cap0


def noisy(hist):
    """Keep M and K-V fixed, allowing absolute error e on V alone."""
    M, K, V, _ = readings(hist)
    q0, q1, t = hist[Q0], hist[Q1], hist[T0]
    score = K-V
    low = max(F(M, t), F(V, q1))
    first = F(score, 2*q0+q1)
    crossover = score-V-2*q0*first
    assert low < first and 0 < crossover < score
    for e in (F(0), crossover/2, crossover, crossover+1, F(score)):
        threshold = max(first, (score-V-e)/(2*q0))
        for cap in (low, (low+threshold)/2, threshold, threshold+1):
            y = min(cap*q1, V+e, F(score))
            x = min(cap*q0, (score-y)/2)
            p = (score-y)/2-x
            weights = {PRIME: p, Q0: x, Q1: y, T0: M-(score+y)/2}
            assert all(0 <= a <= cap*hist[c] for c, a in weights.items())
            m, k, v, _ = readings(weights)
            assert m == M and k-v == score and abs(v-V) <= e
            assert 2*p == max(0, score-cap*(2*q0+q1), score-V-e-2*cap*q0)
            assert (p == 0) == (cap >= threshold)


def split(hist, expected):
    M, K, V, A = readings(hist)
    P, t = hist[PRIME], hist[T0]
    B = F(K-2*V, 2*hist[Q0])
    floor = max(F(1), F(V, hist[Q1]), (M-F(K, 2))/t)
    assert floor < B and B == weighted(hist, F(2))
    for cap in (floor, (floor+B)/2, B, B+1):
        x = min(cap, B)*hist[Q0]
        weights = {Q0: x, Q1: V, T0: M-F(K, 2), PRIME: F(K, 2)-V-x}
        assert all(0 <= value <= cap*hist[cell] for cell, value in weights.items())
        assert readings(weights)[:3] == (M, K, V)
        assert weights[PRIME] == max(0, F(K-2*V, 2)-cap*hist[Q0])

    limit = ceil(B)
    integral = {Q0: (K+1)//2-V, Q1: V, T0: M-(K+1)//2-K%2, S1: K%2}
    assert all(isinstance(x, int) and 0 <= x <= limit*hist[c] for c, x in integral.items())
    assert readings(integral)[:3] == (M, K, V)
    assert 2*(limit-1)*hist[Q0] < K-2*V

    # Add the ordinary prime-mark total. Verify every column of the minorant.
    for r, b, v in hist:
        assert 2-b+(-1)**r*(b-2) == 4*(r == 1)-2*((r, b, v) == T3)
    full = hist.copy()
    full[PRIME] -= F(hist[T3], 2)
    full[T0] += F(3*hist[T3], 2)
    full[T3] = 0
    full_cap = 1+F(3*hist[T3], 2*t)
    assert all(0 <= x <= full_cap*hist[c] for c, x in full.items())
    assert readings(full) == (M, K, V, A)
    assert full[PRIME] == F(2*M-A+K, 4) == P-F(hist[T3], 2) > 0
    assert (B, limit, tuple(integral.values()), A, full[PRIME]) == expected
    print(f"split cap={B}, integer cap={limit}, zero witness={integral}, "
          f"extra mark A={A}, retained={full[PRIME]} at cap={full_cap}")


def check(n, hist, old_threshold):
    M, K, V, _ = readings(hist)
    assert F(K-2*V, 2*hist[Q0]+hist[Q1]) > F(M, hist[T0])
    for i in range(41):
        cap = weighted(hist, 1+F(i, 40))
        if i == 0:
            assert cap == old_threshold
    noisy(hist)
    fixtures = {
        9699690: (882, 882, (25578, 2608, 270855, 0), 228116, F(213169, 2)),
        9699722: (F(11471, 16), 717, (5736, 648, 61777, 1), 52067, 24256),
    }
    split(hist, fixtures[n])


def constants():
    mat = ((1, -3, -2, -1), (1, 1, -2, -1), (1, 1, 2, -1), (1, 1, 2, 3))
    det = sum((-1)**sum(s[i] > s[j] for i, j in combinations(range(4), 2))
              * prod(mat[i][s[i]] for i in range(4)) for s in permutations(range(4)))
    assert F(abs(det), 4**4) == F(1, 4)
    assert F(4**4, 4*12) == F(16, 3)

    def value(i, j):
        x, y = F(i+2, 10), F(j+2, 10)
        return 1/(x*y*(1-x-y))
    upper = F(0)
    for i in range(4):
        for j in range(4-i):
            upper += value(i, j)+value(i+1, j)+value(i, j+1)
            if i+j <= 2:
                upper += value(i+1, j)+value(i, j+1)+value(i+1, j+1)
    upper /= 200*3*6
    assert upper == F(241, 576)
    assert F(1, 2*200)*F(125, 3) == F(5, 48)
    assert 2-F(7, 5)-upper-4*F(5, 288)-F(5, 48) == F(23, 2880)
