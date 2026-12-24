"""Finite checks only. Run py -3.14 -I -B tools/spectral/check_parity_scout.py.

Four readings use the open middle third, t=5/2, and count units (A removed
from both sides). The two translates and the reflected sets are subsets.
IP-19 uses its own open window and an independent quadratic residue table.
"""

import json
from collections import Counter
from fractions import Fraction as Q
from math import gcd, isqrt, prod
from pathlib import Path


def factors(m):
    out = []
    d = 2
    while d*d <= m:
        while m % d == 0:
            m //= d
            out.append(d)
        d = 3 if d == 2 else d+2
    return out + ([m] if m > 1 else [])


def prime(m):
    return factors(m) == [m]


X = (Q(1), Q(6, 5), Q(8, 5), Q(2))
W = (32, -50, 25, -6)
V = (190592, -246250, 83125, -14046)


def linear(values):
    return sum(w*v for w, v in zip(W, values, strict=True))


def improved(values):
    return sum(w*v for w, v in zip(V, values, strict=True))/Q(sum(V))


def sharp_absolute(bounds):
    """Sharp only for unrestricted nonnegative coefficients at these nodes.

    The extremal polynomial has degrees 1,4,5 and no constant. Its errors
    alternate at all four nodes. Eliminate with exact rational row operations
    to enclose each coefficient and the common error on the exponential box.
    """
    assert sum(V) == 13421 and sum(map(abs, V)) == 534013
    for j in range(1, 8):
        moment = improved(x**j for x in X)
        assert moment == 0 if j in (1, 4, 5) else moment < 0
    # Each negative term beats its preceding positive term from j=8 on.
    for i in (0, 2):
        assert X[i] < X[i+1] and V[i]*X[i]**8 < -V[i+1]*X[i+1]**8
    rows = [[x, x**4, x**5, Q((-1)**i)] + [Q(i == k) for k in range(4)]
            for i, x in enumerate(X)]
    for i in range(4):
        rows[i] = [v/rows[i][i] for v in rows[i]]
        for k in range(4):
            if k != i:
                rows[k] = [u-rows[k][i]*v for u, v in zip(rows[k], rows[i])]
    assert rows[3][4:] == [Q(w, 534013) for w in V]
    for row in rows:
        low = sum(w*b[w < 0] for w, b in zip(row[4:], bounds))
        high = sum(w*b[w > 0] for w, b in zip(row[4:], bounds))
        assert 0 < low < high
    assert Q('0.0158013313122') < low < high < Q('0.0158013313123')
    print(f'nonnegative coefficient cone, sharp absolute error~{float(low):.13f}')


def four_points():
    # Lagrange coefficients at zero. For j>=4 the moment is minus
    # prod(X) times the complete homogeneous polynomial of degree j-4.
    assert tuple(prod(y/(y-x) for y in X if x != y) for x in X) == W
    h = [Q(1)] + [Q(0)]*60
    for x in X:
        for i in range(1, len(h)):
            h[i] += x*h[i-1]
    for j in range(65):
        moment = linear(x**j for x in X)
        assert moment == (int(j == 0) if j < 4 else -prod(X)*h[j-4])
    # Enclose exp(x) by Taylor and a geometric majorant for the tail.
    bounds = []
    for x in X:
        term = s = Q(1)
        for k in range(1, 41):
            term *= x/k
            s += term
        bounds.append((s, s + term*x/41/(1-x/42)))
    low = linear(b[w < 0] for b, w in zip(bounds, W))
    high = linear(b[w > 0] for b, w in zip(bounds, W))
    norm = sum(map(abs, W))
    rel = [sum(abs(w)*b[k] for w, b in zip(W, bounds)) for k in (0, 1)]
    assert Q('0.4706463901560') < low < high < Q('0.4706463901561')
    assert Q('0.0041650123022') < low/norm < high/norm < Q('0.0041650123023')
    assert Q('0.0011175240636') < low/rel[1] < high/rel[0] < Q('0.0011175240637')
    # Adversarial errors at the l-infinity threshold cancel the lower bound.
    assert linear((-1 if w > 0 else 1)*low/norm for w in W) == -low
    print(f'exp margin~{float(low):.13f} abs~{float(low/norm):.13f} rel~{float(low/rel[1]):.13f}')
    sharp_absolute(bounds)
    # Conditional limit model only. At a=-1 all even prefixes have
    # D_m=1/2 although the constant term of exp(z)-exp(-z) vanishes.
    for a in (Q(-1), Q(-2, 3), Q(0), Q(1)):
        for m in range(1, 21):
            d = sum(max(0, -(-1)**k*a) for k in range(1, m+1))/Q(m)
            assert abs(2*d-abs(a)) <= abs(a)/m
            if m % 2 == 0:
                assert 2*d == abs(a)


def window(n):
    flags = bytearray([1])*(n+1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if flags[p]:
            flags[p*p::p] = bytes((n-p*p)//p+1)
    ms = [n-p for p in range(n//3+1, (2*n+2)//3) if flags[p]]
    assert all(n < 3*m < 2*n for m in ms)
    counts = Counter(len(factors(m))-1 for m in ms)
    pairs = sum(flags[m] for m in ms)
    assert pairs == counts[0] and pairs % 2 == flags[n//2]
    t = Q(5, 2)
    readings = [sum(c*(x/t)**j for j, c in counts.items()) for x in X]
    lower = linear(readings)
    control = linear(v-pairs for v in readings)
    assert lower <= pairs and lower-pairs == control <= 0
    assert improved(v-pairs for v in readings) == improved(readings)-pairs <= 0
    assert (control == 0) == (max(counts) <= 3)
    print(f'N={n} layers={tuple(counts[i] for i in range(max(counts)+1))} '
          f'pairs={pairs} lower={lower} deleted={control} alternate={improved(readings)}')
    return pairs


def translated(n, w, a, shift, exponent, first):
    b = tuple(m+shift for m in a)
    assert shift % w == 0 and len(set(a+b)) == 2*len(a)
    for m in a+b:
        f = factors(m)
        assert n < 3*m < 2*n and prime(n-m) and gcd(m, n*w) == 1
        assert len(set(f)) == len(f) and min(f)**exponent > n
    assert sum(map(prime, a)) == len(a)-1 and not any(map(prime, b))
    assert [m-a[0] for m in a] == [m-b[0] for m in b]

    def row(points, d):
        return Counter(m % w for m in points if m % d == 0)

    for d in range(1, first):
        assert row(a, d) == row(b, d)
    assert not row(a, first) and sum(row(b, first).values()) == 1
    print(f'N={n} W={w} first={first} B residues={dict(row(b, first))} '
          f'pairs={len(a)-1}/0')


def reflected():
    n = 40056
    a, b = (24133, 15923, 26653, 13403), (17413, 22643, 24323, 15733)
    assert len(set(a+b)) == 8

    def label(m):
        f = factors(m)
        assert n < 3*m < 2*n and gcd(m, 840*n) == 1
        assert len(f) == 1 or (len(f) == 2 and f[0] < f[1] and f[0]**6 > n)
        return (0 if len(f) == 1 else f[0], m % 840)

    for points, target in ((a, 2), (b, 0)):
        assert set(points) == {n-m for m in points}
        assert sum(prime(m) and prime(n-m) for m in points) == target
    assert Counter(map(label, a)) == Counter(map(label, b))
    assert Counter((label(m), label(n-m)) for m in a) != Counter(
        (label(m), label(n-m)) for m in b)
    print('N=40056 matched labels, different joint labels, ordered pairs=2/0')


def signed():
    path = Path(__file__).resolve().parents[2]/'.agents/skills/integer-goldbach-parity/examples/signed.json'
    data = json.loads(path.read_text(encoding='utf-8'))
    n = data['N']
    assert n == 60666 and data['cutoff'] == 280 and data['signed']
    assert data['window'] == ['1/4', '3/4'] and not data['extra'] and not data['radius']
    a, b = data['reference'], [m for m, weight in data['weights'] if weight == 1]
    assert len(set(a)) == len(set(b)) == len(a) == len(data['weights']) == 20
    fs = {m: factors(m) for m in a+b}
    for m, f in fs.items():
        assert n < 4*m < 3*n and prime(n-m)
        assert len(set(f)) == len(f) and min(f)**5 > n
    assert sum(map(prime, a)) == 1 and not any(map(prime, b))

    def row(points, d, sign):
        return sum(sign**len(fs[m]) for m in points if m % d == 0)

    for sign in (1, -1):
        for d in range(1, 281):
            assert row(a, d, sign) == row(b, d, sign)
        assert row(a, 281, sign) != row(b, 281, sign)
    residues = {p: {r*r % p for r in range(1, p)} for f in fs.values() for p in f}
    qs = (431, 823)
    assert all(prime(q) for q in qs)

    def signs(m, q):
        assert gcd(m, q) == 1
        return [1 if q % p in residues[p] else -1 for p in fs[m]]

    def jacobi(m):
        return tuple(prod(signs(m, q)) for q in qs)

    def split(m, tests):
        return all(s == 1 for q in tests for s in signs(m, q))

    assert Counter(map(jacobi, a)) == Counter(map(jacobi, b))
    for q, total in zip(qs, (3, 8)):
        for points in (a, b):
            assert sum(split(m, (q,)) for m in points) == total
    assert [m for m in a if split(m, qs)] == [15227, 26063]
    assert [m for m in b if split(m, qs)] == [26063]
    print('IP-19 C,H through 280, Jacobi tuples match, individual split 3/3 and 8/8, joint 2/1')



def joint_dual():
    """All eligible true-source points. Quadratic characters have numerator b."""
    path = Path(__file__).resolve().parents[2]/'.agents/skills/integer-goldbach-parity/examples/signed.json'
    data = json.loads(path.read_text(encoding='utf8'))
    a, b = data['reference'], [m for m, w in data['weights'] if w == 1]
    n = 60666
    source = {}
    for m in range(n//4+1, (3*n+3)//4):
        if not prime(n-m):
            continue
        f = factors(m)
        if f[0]**5 > n and len(f) == len(set(f)):
            source[m] = f
    assert Counter(map(len, source.values())) == {1:762, 2:867, 3:158}

    def sign(q, t):
        v = pow(t, (q-1)//2, q)
        return v if v <= 1 else -1

    def joint(m, *parameters):
        return int(all(sign(q,t) == 1 for q in source[m] for t in parameters))

    def stats(points, params):
        singles = [sum(joint(m, t) for m in points) for t in params]
        counts = Counter(tuple(prod(sign(q,t) for q in source[m]) for t in params)
                         for m in points)
        symbols = tuple(counts[k] for k in ((1,1),(1,-1),(-1,1),(-1,-1)))
        assert sum(symbols) == len(points)
        return singles, symbols, sum(joint(m, *params) for m in points)

    def old(points):
        return tuple(sum(s**len(source[m]) for m in points if not m%d)
                     for d in range(1,281) for s in (1,-1))

    # The replacement is a multiset. No assumption of a cap of one.
    r = [m for m in b if m not in (26077,26179,26413,44759)] + [23119,26743,38537,44473]
    assert Counter(r)[44473] == 2 and len(set(r)) == 19
    assert all(len(source[m]) > 1 for m in r)
    assert old(a) == old(b) == old(r)
    assert stats(a,(431,823)) == stats(r,(431,823)) == ([3,8],(7,2,6,5),2)
    assert stats(b,(431,823)) == ([3,8],(7,2,6,5),1)
    simple = [m if m != 26179 else 36989 for m in b]
    assert len(set(simple)) == 20 and old(simple) == old(a)
    assert not any(prime(m) for m in simple)
    assert sum(joint(m,431,823) for m in simple) == 2
    params = (431,1871)
    assert stats(a,params) == ([3,8],(6,3,5,6),3)
    assert stats(b,params) == ([3,8],(6,3,5,6),2)
    assert [m for m in a if joint(m,*params)] == [15227,26063,26413]
    qs = (53,61,67,103,107,157)
    def cost(points):
        return tuple(sum(not m%q and not len(source[m])%2 for m in points) for q in qs)
    assert cost(a) == cost(b) == (0,1,1,0,0,0)
    assert cost(source) == (22,20,17,17,13,11)
    passing = [m for m in source if joint(m,*params)]
    assert Counter(len(source[m]) for m in passing) == {1:202, 2:30}
    assert {source[m][0] for m in passing if len(source[m]) > 1} == set(qs)
    slack = Counter(int(prime(m))-joint(m,*params)+sum(cost([m])) for m in source)
    assert slack == {0:1157, 1:630}
    for q in qs:
        # Removing any single deduction violates the pointwise inequality.
        assert any(not m%q and not prime(m) and sum(cost([m])) == 1 for m in passing)
    print('IP-19 reweighted witness 431,823: zero prime mass; 431,1871:',
          '1787 pointwise tests, lower=1, full-window lower=132, actual=762')
    # A second pair with characters in the reverse orientation. Not a test of the first pair.
    x = (33787,37609,37789,38909,39259,39559,41239,41393,43703,44473,44759)
    y = (15847,16159,16907,17963,18469,22919,23309,25597,28303,30277,15359)
    def code(m, ell):
        v = [sign(ell,q) for q in source[m]]
        assert 0 not in v
        return 0 if min(v) == 1 else 1 if prod(v) < 0 else 2
    def cross(z):
        return Counter((code(m,7),code(m,19)) for m in z)
    assert old(x)[:504] == old(y)[:504] and old(x)[504] != old(y)[504]
    mat = ((1,1,1),(1,1,3),(0,2,1))
    assert cross(x) == cross(y) == Counter({(i,j):mat[i][j] for i in range(3) for j in range(3)})
    assert not any(map(prime,x)) and sum(map(prime,y)) == 1
    print('Reverse characters mod 7,19: all 9 labels match, cutoff 252, prime counts=0/1')



def local_obstructions():
    n = 10**6
    left = [q for q in range(500, 1000) if prime(q)]
    right = [r for r in range(167, 1334) if prime(r)]
    points = [(q,r) for q in left for r in right
              if q <= r and n < 3*q*r < 2*n and prime(n-q*r)]
    assert (len(left), len(right), len(points)) == (73,179,307)
    moduli = [d for d in range(3,151,2)
              if gcd(d,n) == 1 and len(factors(d)) == len(set(factors(d)))]
    assert len(moduli) == 50 and sum(not prime(d) for d in moduli) == 17
    for d in moduli:
        for q,r in points:
            value = prod(p-1 if (n-q*r)%p == 0 else -1 for p in factors(d))
            assert value == (-1)**len(factors(d))
    print('N=1000000 forbidden residue checks:',len(moduli)*len(points))
    # Full-group color mod 3 for a finite support check, powers included.
    for n in (60666,200006,1000000):
        d = 3
        pool = {m:factors(m) for m in range(n//3+1,(2*n+2)//3) if prime(n-m)}
        pool = {m:f for m,f in pool.items() if min(f)**5>n}
        hits = Counter()
        for m,f in pool.items():
            v = f[0]%d
            assert v and 1 <= len(f) <= 4
            if any(q%d != v for q in f):
                continue
            hits['all'] += 1
            if len(f) == 1:
                hits['prime'] += 1
                continue
            q = f[0]
            assert q*q <= m and (m//q)%d in {pow(v,j,d) for j in (1,2,3)}
            hits['composite'] += 1
        assert hits['all'] == hits['prime']+hits['composite']
        print(f'N={n} color mod 3 pointwise inclusion only',dict(hits))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    four_points()
    assert window(6) == 1  # Open endpoints, midpoint included once.
    assert factors(27) == [3]*3
    for N in (128, 846, 10006, 60666, 1000000):
        window(N)
    print('held out')
    window(200006)
    translated(3000010, 2520, (1842389, 1746629, 1245149), -89*2520, 4, 6263)
    translated(3000000, 840, (937*1109, 1183613), 787080, 3, 1777)
    reflected()
    signed()
    joint_dual()
    local_obstructions()
