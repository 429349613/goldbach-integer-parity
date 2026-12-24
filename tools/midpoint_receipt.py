"""Numerical audit of Hexagon 2612.01320v1, Appendix A and Table 2.

Wren Aquila, Chen's theorem on either side of the midpoint (2026), CC BY 4.0.
https://hexagonmath.org/pdf/2612.01320v1#page=25
https://creativecommons.org/licenses/by/4.0/
Reimplemented and rearranged here with explicit checks against the paper.
These checks concern the finite arithmetic, not the dispersion proof.
Run from the repository root with py -3.14 -I -S -B tools/midpoint_receipt.py.
"""
from collections import Counter
from itertools import product
from fractions import Fraction as Q
from math import factorial
if not __debug__:
    raise RuntimeError('Enable assertions')
U = 10 ** 6
h = 955285
h0 = h - 50
tau = U - h
theta = 455155
a, b = (93700, 282400)

def pick(x, y, D, q, smooth=False):
    """Select a split and method (all exponent inputs in millionths)."""
    start = D - x + U - h0
    points = {i + j for i in (start, (4 * U - 7 * x - 50) // 12, q, D - q, (D - 2 * x + tau) // 2) for j in (24, 80, 160, 300, 650, 1200)} | {start + j for j in (2400, 4300, 7600, 12500, 20500, 32500)} | {D - q - j for j in (30, 120, 900)}
    best = (-1,)
    j = x - 51
    for s in points:
        r = D - s
        m0 = min(x - 1 + h0 - U - r, theta - r, j - s, h0 - D - s, max(r, s) - q)
        if m0 < 1 or min(r, s) < 1:
            continue
        z = D + s + y - h0
        t = (2 if smooth else 4) * max(0, z) + 100
        if smooth:
            best = max(best, (min(m0, j - s - t, t - 2 * z, D - 4 * z, 2 * j - D - 4 * z - max(0, tau + s + t - j)), s, 'terminal-A'))
            continue
        for m in (1, 2):
            beta = m * s - z - 100
            c = r + (2 + m) * s
            for w in {0, beta}:
                if w >= 0:
                    best = max(best, (min(m0, m * s - z - w, c - 4 * z, 2 * j - c - 4 * z - max(0, tau - w)), s, f'direct{m}'))
            for label, p, C in [(f'outer-A{m}', r, (2 + m) * s)] + ([('moving-A', 2 * s, D)] if m == 1 else []):
                best = max(best, (min(m0, beta, m * s - z - beta, j - p - t, t - 4 * z, C - 8 * z, 2 * j - C - 8 * z - max(0, tau + p + t - j - beta)), s, label))
    return best
cnt = Counter()
minima = {}

def test(x, y, D, q, smooth=False):
    """Check each candidate bin width at all sixteen corners."""
    val, S, mode = pick(x, y, D, q, smooth)
    R = D - S
    assert val >= 25 and max(R, S) > q
    m = 2 if mode.endswith('2') else 1
    ztop = D + S + y - h0
    t = (2 if smooth else 4) * max(0, ztop) + 100

    def margin(B):
        M = 10 ** 10
        for f, v, r, s in product([0, 50], [x, y], [0, R], [theta - R, S]):
            j = v - f - 1
            z = f + r + 2 * s + v - h
            M = min(M, 8 * min(h + v - U - f - r - 1, s, j - s, h - f - r - 2 * s))
            if smooth:
                C = r + s
                M = min(M, 8 * (j - s - t), 4 * t - 8 * z, 2 * C - 8 * z, 4 * j - 2 * C - 8 * z - 2 * max(0, tau + s + t - j))
            elif mode.startswith('direct'):
                C = r + (2 + m) * s
                M = min(M, 4 * (m * s - z - B), 2 * C - 8 * z, 4 * j - 2 * C - 8 * z - 2 * max(0, tau - B))
            else:
                p, C = (2 * s, r + s) if mode == 'moving-A' else (r, (2 + m) * s)
                M = min(M, 4 * (m * s - z - B), 8 * (j - p - t), 2 * t - 8 * z, C - 8 * z, 2 * j - C - 8 * z - max(0, tau + p + t - j - B))
        return M
    widths = [0] if smooth else [m * S - ztop - 100] + ([0] if mode.startswith('direct') else [])
    gain = max((margin(B) for B in widths if B >= 0))
    assert gain > 0
    cnt[mode] += 1
    minima[mode] = min(minima.get(mode, 10 ** 9), gain)

# A.1. Physical cells, followed by raw switched splits.
tiers = []
for u in [387300, 386000, *range(383000, 340999, -3000)]:
    q = h0 - U + (U - u) // 2 - 450
    D = h0 - 500000 + (15820 if u == 387300 else min((U - 2 * u) // 14, (3 * u - U) // 10) - 400)
    tiers.append((q, D))
    for smooth, l, r in [(True, (U - u) // 2 - 6, u + 6), (False, u - 6, U // 2)]:
        for x in range(l, r, 160):
            test(x, min(x + 160, r), D, q, smooth)
levels = []
for x in range(333000, 500000, 500):
    l, r = (0, 50000)
    while r - l > 50:
        m = (l + r) // 2
        if pick(x, x + 500, h0 - 500000 + m, 0)[0] >= 25:
            l = m
        else:
            r = m
    D = h0 - 500000 + l
    if l:
        test(x, x + 500, D, 0)
    levels.append(max(471055, D))
print(cnt, sum(cnt.values()), minima, len(levels), min(levels), max(levels))
assert sum(cnt.values()) == 19740 and len(levels) == 334
assert minima == dict(zip(('direct1', 'direct2', 'moving-A', 'outer-A1', 'outer-A2', 'terminal-A'), (124, 304, 200, 200, 200, 400)))
assert (min(levels), max(levels)) == (471055, 496494)

# A.2. Directed logarithm bounds at precision P and sums in ticks T.
P = 10 ** 32
T = 10 ** 18

def lo(p, q):
    """Scaled lower integer bound for twice atanh(p/q)."""
    assert 0 <= 3 * p <= q
    power = P * p // q
    r = power
    d = 1
    ss = P * p * p // (q * q)
    while power:
        power = ss * power // P
        d += 2
        r += power // d
    assert d <= 81
    return 2 * r
g = lo(1, 3)
anch = [lo(j, j + 512) for j in range(256)]

def log(p, q, up=True):
    """Scaled upper or lower bound for log(p/q)."""
    assert p >= q > 0
    if p == q:
        return 0
    shift = p.bit_length() - q.bit_length()
    if q << shift > p:
        shift -= 1
    q <<= shift
    i = p * 256 // q
    return g * shift + anch[i - 256] + lo(p * 256 - i * q, p * 256 + i * q) + (256 * (shift + 2) if up else 0)

def ln(x, up=True):
    return log(x.numerator, x.denominator, up)

def upper(x):
    return -(-x * T // 1)

# A lower bound for the common factor, then the original prime term.
g0 = Q(5772, 10000)
assert sum((Q(1, k) for k in range(1, 101))) - Q(log(100, 1), P) - Q(1, 200) > g0
assert 2 * sum((g0 ** i / factorial(i) for i in range(9))) > Q(3562, 1000)
n = 48000
s = Q(471055, a)
step = (s - 4) / n
assert 5 < s < 6
acc = 0
for i in range(n):
    l = 3 + i * step
    r = l + step
    d = r - 1
    acc += ln(l - 2, False) * ln((s - 1) / r, False) * d.denominator * T // (P * P * d.numerator)
original = (Q(ln(s - 1, False), P) + step * Q(acc, T)) * T // s

# Upper sum for the marked primes.
marked = 0
l = Q(a)
for q, D in tiers:
    r = Q(min(b, q))
    s = Q(D - l, a)
    assert 1 < Q(D - r, a) <= s < 5

    def ratio(v):
        return ln(v * (D - l) / (l * (D - v)))
    v = Q(ratio(r), P)
    if s > 3:
        step = (s - 3) / n
        acc = 0
        for i in range(n):
            u = 3 + i * step
            d = u - 1
            acc -= -ln(u + step - 2) * ratio(min(r, D - a * u)) * d.denominator * T // (P ** 2 * d.numerator)
        v += step * Q(acc, T)
    marked += upper(v * a / (2 * D))
    if r >= b:
        break
    l = r
assert r == b

def tri(i):
    """Upper sum for triples with i marks, including the half-weight."""
    total = 0
    scale = 3 * U
    lim = 3 * (a if i else b)
    for l in range(U, scale - 3 * b - lim):
        t = 2 * max(lim, scale - 2 * l - 2)
        w = min(scale - l, 2 * (scale - l - 3 * b), 6 * b if i else 2 * scale)
        if w <= t:
            continue
        rr = 2 * (scale - l - 1)
        j = (min(l, scale - l - 1) - 999000) // 1500
        k = (min(l + 1, scale - l, scale // 2) - 999000) // 1500
        assert 0 < t < w < rr and 0 <= j <= min(333, k)
        D = min(levels[j:k + 1])
        total -= -a * scale * log(w * (rr - t), t * (rr - w)) * T // ((1 + i) * D * l * (scale - l - 1) * P)
    return total

# The two triple debits.
p0, p1 = (tri(0), tri(1))

# The quartet debit.
c = [(-1) ** (i - 1) * sum((Q(1, j * 2 ** (i - j + 1)) for j in range(1, i + 1))) / (i + 1) for i in range(1, 10)]
p4 = 0
step = Q(U - 3 * b - a, 3200)
for i in range(3200):
    l = a + i * step
    z = (U - l) / b - 3
    assert 0 <= z < Q(21, 100)
    val = sum((v * z ** (2 + j) for j, v in enumerate(c)))
    D = min(levels[((U + 2 * l) / 3 - 333000) // 500:(U - 2 * b - 333000) // 500 + 1])
    p4 += upper(step * a * U * val / (2 * l * (U - l - step) * D))

# Table 2.
net = original - marked - p0 - p1 - p4
print(original, marked, p0, p1, p4, net, net * 3562 // 1000)
assert (original, marked, p0, p1, p4) == (280270552445100329, 185683050515266292, 10604283153117831, 83781401883887966, 200435492896498)
assert net == 1381399931742 and net * 3562 // 1000 == 4920546556865
