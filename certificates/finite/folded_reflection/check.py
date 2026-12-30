"""Integer checks for one folded reflection statistic. No estimates from floats."""
from collections import Counter
from math import comb, isqrt

REGRESSION = (2038, 128, 16384, 2310, 30030, 95, 121, 1001, 1019, 105)
HELD_OUT = (96, 100, 104, 108)


def prime_table(limit):
    a = bytearray(b"\x01")*(limit+1)
    a[:2] = bytes(2)
    for p in range(2, isqrt(limit)+1):
        if a[p]:
            a[p*p::p] = bytes((limit-p*p)//p+1)
    return a


def floor_root(x, d):
    lo, hi = 0, 1
    while hi**d <= x:
        hi *= 2
    while lo+1 < hi:
        u = (lo+hi)//2
        if u**d <= x:
            lo = u
        else:
            hi = u
    assert lo**d <= x < (lo+1)**d
    return lo


def read_total(n, P, w, mods):
    """Compute sum of the folded counts. No exact match lookup."""
    H = 0
    for q in mods:
        row = [0]*q
        for p, v in zip(P, w):
            row[p % q] += v
        H += sum(v*row[(n-a) % q] for a, v in enumerate(row))
    return H


def orient(n, P):
    # Finite witness only. All distances use the same direction.
    if n % 2:
        return (1,)*len(P)
    anchor = next((p for p in P if p % 3 == n % 3), None)
    assert n % 3 == 0 or anchor is not None
    options = []
    for eps in (-1, 1):
        options.append([2*int(p == anchor or eps*(2*p-n) > 0) for p in P])
    w = max(options, key=sum)
    surplus = sum(w)-len(P)
    assert surplus >= 0
    for i in range(len(w)):
        used = min(w[i], surplus)
        w[i] -= used
        surplus -= used
    assert sum(w) == len(P) and all(0 <= a <= 2 for a in w)
    return tuple(w)


def prepare(n):
    prime = prime_table(n)
    P = tuple(x for x in range(n//4+1, (3*n-1)//4+1) if prime[x])
    Q = floor_root(n*n-1, 3)+1
    assert (Q-1)**3 < n*n <= Q**3 and 2*Q <= n
    candidates = [q for q in range(Q, 2*Q) if prime[q]]
    unit, w = (1,)*len(P), orient(n, P)
    records = []
    for requested in (floor_root(n, 4), floor_root(n**5-1, 12)+1):
        mods = tuple(candidates[:requested])
        assert mods
        k = len(mods)
        total = read_total(n, P, unit, mods)
        trial = read_total(n, P, w, mods)
        tol = floor_root(k**48*n**47, 48)
        records.append((requested, mods, total, trial, tol))
    return n, Q, P, unit, w, records


def scoring_convolution(P, w):
    # Ordered sums, including the midpoint once. Used only after preparation.
    result = Counter()
    for i, p in enumerate(P):
        if w[i]:
            result[2*p] += w[i]**2
            for j in range(i):
                if w[j]:
                    result[p+P[j]] += 2*w[i]*w[j]
    assert sum(result.values()) == sum(w)**2
    return result


def aliases(n, mods, sums):
    shifts = set()
    for q in mods:
        for t in range(1, (n-1)//(2*q)+1):
            for h in (q*t, -q*t):
                assert h not in shifts and 0 < 2*abs(h) < n
                shifts.add(h)
    return sum(sums[n+h] for h in shifts), shifts


def exhaust(n, P, records):
    # All integer weights with the original total. The Fourier test is
    # automatic here by the L1 bound. Work with integer numerators K*C.
    m = len(P)
    assert n >= 95 and m <= 400*isqrt(n)
    info = [Counter(), Counter()]
    weights = [0]*m
    # Triangular recurrence, including twice each off-diagonal product.
    coefficients = []
    for i, p in enumerate(P):
        cols = []
        for j in range(i+1):
            z = p+P[j]-n
            mul = 1 if j == i else 2
            values = [mul*sum(z % q == 0 for q in row[1]) for row in records]
            if z == 0 or any(values):
                cols.append((j, mul*int(z == 0), *values))
        coefficients.append(cols)

    def visit(i, left, g, first, last):
        if i == m:
            assert left == 0
            info[0][first, g] += 1
            info[1][last, g] += 1
            return
        for xi in range(max(0, left-2*(m-i-1)), min(2, left)+1):
            weights[i] = xi
            x, y, z = g, first, last
            if xi:
                for j, a, b, c in coefficients[i]:
                    f = weights[j]*xi
                    x += f*a
                    y += f*b
                    z += f*c
            visit(i+1, left-xi, x, y, z)

    visit(0, m, 0, 0, 0)
    count = sum(comb(m, a)*comb(m-a, a) for a in range(m//2+1))
    out = []
    for table, (_, mods, total, trial, tol) in zip(info, records):
        assert sum(table.values()) == count and table[trial, 0] > 0
        exact = min(g for h, g in table if h == total)
        relaxed = min(g for h, g in table if abs(h-total) <= tol)
        price = min(abs(h-total) for h, g in table if g == 0)
        assert relaxed == 0 and (price == 0) == (exact == 0)
        out.append((exact, price))
    return count, *out


def complete(S, locked):
    """Symmetric prefill, 0/1/2 entries. Return deviations from the all-ones table."""
    used = [set() for _ in range(S)]
    changes = {}
    loads = [0]*S

    def reserve(i, j, change):
        assert 0 <= i < S and 0 <= j < S and j not in used[i]
        assert change in (-1, 0, 1)
        used[i].add(j)
        used[j].add(i)
        changes[i, j] = changes[j, i] = change

    for (i, j), value in locked.items():
        assert i <= j
        reserve(i, j, value-1)
    d = max(1, max(map(len, used)), sum(i in row for i, row in enumerate(used)))
    assert S > 24*d+6
    for (i, j), value in locked.items():
        a = value-1
        if a == 0:
            continue
        if i == j:
            h = next(v for v in range(S) if loads[v] < 2*d and v != i
                     and v not in used[i] and v not in used[v])
            reserve(i, h, -a)
            reserve(h, h, a)
            loads[h] += 1
        else:
            h = next(v for v in range(S) if loads[v] < 2*d and v not in (i, j)
                     and v not in used[i])
            l = next(v for v in range(S) if loads[v] < 2*d and v not in (i, j, h)
                     and v not in used[j] and v not in used[h])
            reserve(i, h, -a)
            reserve(j, l, -a)
            reserve(h, l, a)
            loads[h] += 1
            loads[l] += 1
    assert all(changes[x, y]+1 == v for (x, y), v in locked.items())
    assert all(changes[i, j] == changes[j, i] for i, j in changes)
    assert all(sum(changes[i, j] for j in used[i]) == 0 for i in range(S))
    assert max(loads) <= 2*d


def synthetic_checks():
    # The completion step is separate from any claim that a small prime set
    # meets the sufficient degree bound.
    for d in (1, 2, 4, 8):
        S = 24*d+7
        locked = {(i, i): 2*(i % 2) for i in range(d)}
        for j in range(d, S-d+1, d):
            for i in range(j, j+d):
                for h in range(i+1, j+d):
                    locked[i, h] = (i+h) % 3
        complete(S, locked)

    # Two different moduli sharing a factor can count one nonzero shift twice.
    try:
        aliases(100, (6, 10), Counter())
    except AssertionError:
        pass
    else:
        raise AssertionError("a repeated shift was accepted")


def negative_controls(n, P):
    # Scoring only: on P x P both Liouville pair weights vanish.
    # A complementary rough flip is a different vertex reweighting.
    marked = set(P)
    z = floor_root(n, 5)
    deleted = mixed = 0
    rough_flip = {}
    for p in P:
        t = n-p
        deleted += int(t not in marked)
        parity, least = 1, t
        d = 2
        while d*d <= t:
            while t % d == 0:
                least = min(least, d)
                t //= d
                parity = -parity
            d += 1
        if t > 1:
            least = min(least, t)
            parity = -parity
        if n-p in marked:
            minus = 1-(-1)*parity
            evil = (1+parity)*(1-int(n-p in marked))
            assert parity == -1 and minus == evil == 0
        rough_flip[p] = 1+parity if least > z else 1
        mixed += rough_flip[p]*int(n-p in marked)
    assert mixed == 0 and all(0 <= v <= 2 for v in rough_flip.values())
    return len(P)-deleted, sum(rough_flip.values())-len(P)


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    synthetic_checks()
    # Prepare all scalar observations and both orientations before scoring.
    cases = [prepare(n) for n in REGRESSION+HELD_OUT]
    # Sizes, Q, true ordered count, then (requested, used, unit total,
    # oriented total) for each group and the exact enumeration where run.
    expected = {
        2038: (144, 161, 29, (6, 6, 713, 768), (24, 24, 2232, 2572), None),
        128: (13, 26, 2, (3, 3, 6, 0), (8, 6, 12, 0), (212941, (2, 6), (2, 12))),
        16384: (905, 646, 138, (11, 11, 13369, 13480), (58, 58, 57386, 57700), None),
        2310: (163, 175, 106, (6, 6, 1057, 600), (26, 26, 4015, 2045), None),
        30030: (1566, 967, 846, (13, 13, 34861, 29032), (74, 74, 169669, 138260), None),
        95: (11, 21, 0, (3, 3, 13, 13), (7, 5, 16, 16), (25653, (0, 0), (0, 0))),
        121: (14, 25, 0, (3, 3, 23, 23), (8, 6, 38, 38), (616227, (0, 0), (0, 0))),
        1001: (79, 101, 0, (5, 5, 294, 294), (18, 18, 838, 838), None),
        1019: (81, 102, 0, (5, 5, 275, 275), (18, 18, 846, 846), None),
        105: (12, 23, 0, (3, 3, 13, 13), (7, 6, 18, 18), (73789, (0, 0), (0, 0))),
        96: (11, 21, 6, (3, 3, 19, 0), (7, 5, 31, 0), (25653, (6, 15), (6, 27))),
        100: (12, 22, 6, (3, 3, 19, 4), (7, 6, 37, 4), (73789, (6, 15), (6, 33))),
        104: (12, 23, 6, (3, 3, 19, 0), (7, 6, 37, 0), (73789, (6, 15), (6, 33))),
        108: (13, 23, 8, (3, 3, 25, 4), (8, 6, 49, 4), (212941, (8, 21), (8, 45))),
    }
    for n, Q, P, unit, w, records in cases:
        fsum = scoring_convolution(P, unit)
        wsum = scoring_convolution(P, w)
        g = fsum[n]
        assert wsum[n] == 0
        # log n > 4 here. Triangle inequality certifies the continuum.
        assert len(P) <= 400*isqrt(n)
        if n % 2:
            assert g == 0
            prime = prime_table(n)
            assert sum(prime[i]*prime[n-i] for i in range(2, n-1)) == (2 if n == 105 else 0)
        assert g % 2 == int(n % 2 == 0 and n//2 in P)
        missing, bias = negative_controls(n, P)
        assert missing == g
        row = []
        for requested, mods, total, trial, tol in records:
            k = len(mods)
            a, shifts = aliases(n, mods, fsum)
            b, shifts2 = aliases(n, mods, wsum)
            assert shifts == shifts2 and Q*len(shifts) < n*k
            assert total == k*g+a and trial == b
            assert abs(total-trial) <= tol
            # Check the shift Cauchy inequality before the norm estimate.
            square = sum((fsum[n+h]-wsum[n+h])**2 for h in shifts)
            assert (total-trial-k*g)**2 <= len(shifts)*square
            if g:
                assert total != a
            if n % 2 == 0 and n//2 in P:
                assert total != k*(g-1)+a
            # Bound w <= 2 f pointwise, hence 0 <= C(w) <= 4 C(f).
            assert 3*total <= tol
            row.append((requested, k, total, trial))
        assert (row[0][1]*Q)**12 <= n**11
        assert ((row[1][1]*Q)**12 >= n**13) == (n > 128)
        assert (row[1][1] < row[1][0]) == (n <= 128)
        extra = exhaust(n, P, records) if n <= 128 else None
        observed = (len(P), Q, g, *row, extra)
        assert observed == expected[n], (n, observed)
        if n in HELD_OUT or n == 128:
            for entry, (exact, price) in zip(row, extra[1:]):
                requested, k, total, trial = entry
                residual = int(n != 128)
                assert total-k*g == residual
                assert exact == g and price == total-4*residual
        print(n, observed, "rough flip mass change", bias)


if __name__ == "__main__":
    check()
