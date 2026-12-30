"""Exact arithmetic for signed prime translates. Run with python3 -I -S -B."""
from fractions import Fraction
from itertools import combinations, product
from math import isqrt

if not __debug__:
    raise RuntimeError("verification requires assertions")

CENTRES = (2038, 128, 16384, 2310, 30030, 95, 121, 1001, 1019, 105)
HOLDOUT = (4096, 8192, 6006, 10000)
SHIFTS = tuple(a for a in range(-144, 145, 6) if a)


def halves(n):
    prime = bytearray([1]) * (n + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(n) + 1):
        if prime[p]:
            prime[p*p::p] = bytes(n//p - p + 1)
    ps = [p for p in range(n) if n < 4*p < 3*n and prime[p]]
    return [p for p in ps if 2*p <= n], [p for p in ps if 2*p > n]


def threshold(n):
    u = 1
    while u**3 < n:
        u += 1
    assert (u-1)**3 < n <= u**3
    return u


def bits(points):
    return sum(1 << x for x in points)


def features(x, width):
    # Pack (x_i x_j : i <= j) in increasing lexicographic order.
    out = 0
    k = 0
    for i in range(width):
        if x >> i & 1:
            out |= (x >> i) << k
        k += width - i
    return out


def select(n, points, mask):
    # Only positive lags. Negative lags give identical sums.
    width = n.bit_length()
    size = width * (width + 1) // 2
    step = isqrt(1 << (2*size + 1)) | 1
    cols = [(x, features(x, width)) for x in points]
    diameter = points[-1] - points[0] if points else 0
    overlaps = [(h, mask & (mask >> h)) for h in range(1, diameter + 1)]
    overlaps = [(h, row, row.bit_count()) for h, row in overlaps if row]
    budget = sum(r*r for _, _, r in overlaps)
    assert sum(r for _, _, r in overlaps) == len(points)*(len(points)-1)//2
    for k in range(1, (1 << size) + 1):
        seed = k * step % (1 << size)
        neg = bits(x for x, col in cols if (seed & col).bit_count() % 2)
        cost = sum(r * (r - 2*(row & (neg ^ (neg >> h))).bit_count())**2
                   for h, row, r in overlaps)
        if cost <= 2*budget:
            return neg, k, cost, budget
    raise AssertionError("no sign choice")


def translate(mask, a):
    return mask >> a if a >= 0 else mask << -a


def sample_rows(mask, neg, cut):
    moved = {h: mask & translate(mask, h) for h in SHIFTS}
    signed = {h: translate(neg, h) for h in SHIFTS}
    for a, b, c in combinations(SHIFTS, 3):
        row = moved[a] & moved[b] & moved[c]
        if row.bit_count() >= cut:
            yield row, row & (signed[a] ^ signed[b])


def insert(pivots, row):
    while row:
        key = row.bit_length()
        if key not in pivots:
            pivots[key] = row
            return
        row ^= pivots[key]


def rank2(rows):
    pivots = {}
    for row, _ in rows:
        insert(pivots, row)
    return len(pivots)


def prepare(n, points):
    mask = bits(points)
    neg, k, cost, budget = select(n, points, mask)
    assert cost <= 2*budget
    rows = list(sample_rows(mask, neg, threshold(n)))
    return (len(points), k, len(rows), rank2(rows)), rows, neg


# Prime order, left then right. Unknowns are recovered by exact elimination.
WITNESSES = {
    4096: (
        "11111111111111111111111111111111111111111111111111111111111111111111111111111111111111"
        "11111111111111111111111111111111111111111111111111102020020210201102220022021000022100"
        "12020220000102222200220221202020000202002021001222121001112002120020100002200020120220"
        "222222222"
    ),
    6006: (
        "02200022222202?2??????2????2?202??2???2????22??0???2??22?2??2002?22?0????22?20???0?2??"
        "????0??2?2?020????2??2???0?2?0?2??????????00?2????22?2?22???????222??2??002??0???????2"
        "?0?2???220202222022222202020020002202020200000000020?000002000220002020000022022200020"
        "2020020000202020220200200?002020222220002202000020200200002022002200200000202200002220"
        "022002020002000002020200202"
    ),
    8192: (
        "00111101111111111111111111111111111111111111111111111111111111111111111111111111111111"
        "11111111111111111111111111111111111111111111111111111111111111111111111111111111111111"
        "11111111111111111111111111111111111111111111111111111111111111111111111111111101110000"
        "00000000000000000000000020002000020000100000000000000022000000000000000000000000020000"
        "00012022222222220202022220022202210222222022222222220222222222222002220220220222222021"
        "20220222202222222222222202222020222022022020222220202022222222"
    ),
    10000: (
        "00111111111111111111111111111111111111111111111111111111111111111111111111111111111111"
        "11111111111111111111111111111111111111111111111111111111111111111111111111111111111111"
        "11111111111111111111111111111111111111111111111111111111111111111111111111111111111111"
        "11111111111111111111111111111111111111001011000000000022020220000200211221000100210122"
        "20000012122010220010202002020120122020220000212002121220200002022200220020100102120222"
        "00122110002201011121200220022221101122212202202001021001220022022102022122000221020020"
        "2020100120011020102221002202022202001022222022201221222222200222222"
    ),
    16384: (
        "11111111111111111111111111111111111111111111111111111111111111111111111111111111111111"
        "11111111111111111111111111111111111111111111111111111111111111111111111111111111111111"
        "11111111111111111111111111111111111111111111111111111111111111111111111111111111111111"
        "11111111111111111111111111111111111111111111111111111111111111111111111111111111111111"
        "11111111111111111111111111111111111111111111111111111111111111111111111111111111111111"
        "11111111111111111111111111111111112202202200?020?02?22?2?202??0??02?020022220??0???2??"
        "020022?20002????0??00200?0????02000?2??2?00??22??22?02220???0222?20?0?????20200?2220?0"
        "?202?200????02000??02022?2?220?0???2?0??020???0020??00???200202222?00?2?20?2?20000?00?"
        "0?20002022?020000?0??22??202200?00??02??0?22?2000020?2220???0???2?0?020?0?0?2202???002"
        "??2220220?222220220?0??20?020002??22?202020200?2220222?0002?0?202??2220?22?0?2?20?0?02"
        "?0?2000????0?000??22?020?20?0?2??2?20?2020222"
    ),
}


def full(n, points, neg):
    """The full matrix, compressed modulo 2. Only stop on a full minor."""
    if not points:
        return 0, 0, []
    mask = bits(points)
    span = points[-1] - points[0]
    cut = threshold(n)
    moves = [(a, mask & translate(mask, a)) for a in range(-span, span+1) if a]
    moves = sorted(((a, row) for a, row in moves if row.bit_count() >= cut),
                   key=lambda item: -item[1].bit_count())
    pivots = {}
    covered = 0
    accepted = []
    for i, (a, first) in enumerate(moves):
        # Enumerate the last index of an unordered triple first.
        good = [(b, first & other) for b, other in moves[:i]
                if (first & other).bit_count() >= cut]
        for (b, second), (c, third) in combinations(good, 2):
            row = second & third
            if row.bit_count() < cut:
                continue
            covered |= row
            accepted.append((row, a, b, c))
            insert(pivots, row)
            if len(pivots) == len(points):
                return len(points), len(points), None
    signed = []
    # Swapping the two signed slots leaves the same linear form.
    for row, a, b, c in accepted:
        for j, k in combinations((a, b, c), 2):
            signed.append((row, row & (translate(neg, j) ^ translate(neg, k))))
    return len(pivots), covered.bit_count(), signed


def dot(row, values):
    support, minus = row
    ans = 0
    while support:
        x = support.bit_length() - 1
        ans += (-1 if (minus >> x) & 1 else 1) * values[x]
        support ^= 1 << x
    return ans


def recover(points, rows, code):
    """Solve a stored active set over Q, then check every original row."""
    assert len(points) == len(code)
    w = {p: int(v) for p, v in zip(points, code) if v != '?'}
    missing = [x for x in points if x not in w]
    if not missing:
        return w
    base = {x: w.get(x, 1) - 1 for x in points}
    eqs = [[(u >> x & 1) - 2*(minus >> x & 1) for x in missing] +
           [-dot((u, minus), base)] for u, minus in rows]
    eqs.append([1]*len(missing) + [-sum(base.values())])
    previous = 1
    for i in range(len(missing)):
        k = next(k for k in range(i, len(eqs)) if eqs[k][i])
        eqs[k], eqs[i] = eqs[i], eqs[k]
        pivot = eqs[i][i]
        for line in eqs[i+1:]:
            fac = line[i]
            for j in range(i+1, len(missing)+1):
                value = pivot * line[j] - fac * eqs[i][j]
                quotient, remainder = divmod(value, previous)
                assert remainder == 0
                line[j] = quotient
        previous = pivot
    for i in reversed(range(len(missing))):
        rhs = eqs[i][-1] - sum(a * (w[x]-1) for x, a in
                               zip(missing[i+1:], eqs[i][i+1:-1]))
        w[missing[i]] = 1 + Fraction(rhs, eqs[i][i])
    return w


def validate(n, points, rows, w):
    assert set(w) == set(points) and sum(w.values()) == len(points)
    assert all(0 <= v <= 2 for v in w.values())
    delta = {p: v-1 for p, v in w.items()}
    assert all(dot(row, delta) == 0 for row in rows)
    assert sum(v * w.get(n-p, 0) for p, v in w.items()) == 0


def direct_gram(points, neg):
    """Enumerate the untrimmed distinct-offset Gram entries directly."""
    sign = {x: 1 - 2*((neg >> x) & 1) for x in points}
    shapes = {}
    for x in points:
        for u, v, z in product(points, repeat=3):
            if len({x, u, v, z}) == 4:
                key = u-x, v-x, z-x
                shapes.setdefault(key, {})[x] = sign[u]*sign[v]
    for x, y in product(points, repeat=2):
        h = y-x
        pairs = [sign[p]*sign[p+h] for p in points if p+h in sign]
        r = len(pairs)
        k = sum(pairs)
        gamma = max(0, r-3)*((k-sign[x]*sign[y])**2 - (r-1))
        assert gamma == sum(t.get(x, 0)*t.get(y, 0) for t in shapes.values())
        if h:
            assert abs(gamma) <= r*k*k + r*r
    return max(map(len, shapes.values()), default=0)


def brute_frontier(n, points, g):
    """Exhaust all 0/1/2 weights of the specified mass on small inputs."""
    m = len(points)
    idx = {p: i for i, p in enumerate(points)}
    pairs = [(i, idx[n-p]) for i, p in enumerate(points) if n-p in idx]
    count = 0
    best = g
    for k in range(m//2+1):
        for zero in combinations(range(m), k):
            base = [int(i not in zero) for i in range(m)]
            for two in combinations([i for i in range(m) if base[i]], k):
                w = base.copy()
                for i in two:
                    w[i] = 2
                best = min(best, sum(w[i]*w[j] for i, j in pairs))
                count += 1
        assert best == max(0, g-2*k)
    return count


def negative_controls(n, points, rows, w):
    # The 4096 witness needs the specified signs. Its unsigned residual
    # cannot be substituted for the signed one, even with the same support.
    delta = {p: v-1 for p, v in w.items()}
    assert any(dot((u, 0), delta) for u, _ in rows)
    for u, neg in rows:
        x = next((p for p in points if u >> p & 1 and delta[p]), None)
        if x is not None:
            assert dot((u, neg ^ (1 << x)), delta) != 0
            break
    else:
        raise AssertionError("missing sign fault")
    # A mass-preserving move from a two to a zero can revive a pair.
    donor = next(p for p in points if w[p] == 2)
    x = next(p for p in points if not w[p] and w.get(n-p) == 1)
    bad = dict(w)
    bad[donor] -= 1
    bad[x] += 1
    assert sum(bad.values()) == len(points)
    assert sum(v * bad.get(n-p, 0) for p, v in bad.items()) > 0


def check(n):
    left, right = halves(n)
    data = [prepare(n, h) for h in (left, right)]
    all_rows = [full(n, h, d[2]) for h, d in zip((left, right), data)]
    points = left + right
    m = len(points)
    # The mass-only comparator uses a strict half without pairing labels.
    side = max([p for p in left if 2*p < n], right, key=len)
    assert 2*len(side) >= m
    base = dict.fromkeys(points, 0)
    base.update({x: max(0, min(2, m-2*i)) for i, x in enumerate(side)})
    # Only after fixing all masks, signs and ranks do we score reflections.
    validate(n, points, [], base)
    support = set(points)
    g = sum(n-x in support for x in points)
    mid = int(n % 2 == 0 and n//2 in support)
    k = (g + mid)//2
    assert 2*k <= m and 2*k == g + mid
    ranks = tuple(info[0] for info in all_rows)
    if n == 6006:
        common = bits(left) & translate(bits(left), -66) & translate(bits(left), 144)
        counts = [(common & translate(bits(left), a)).bit_count() for a in (-126, -120)]
        assert counts == [threshold(n)-1, threshold(n)]
        touched = 0
        for row, _ in all_rows[1][2]:
            touched |= row
        assert bits(right) ^ touched == 1 << 3191
    locked = all(rank == covered for rank, covered, _ in all_rows) and sum(ranks) >= m-1
    # At zero observation error, full rank on covered columns pins those
    # weights. Total mass fixes the last one if only one was missed.
    if locked:
        minimum = g
    else:
        rows = [row for _, _, rs in all_rows if rs is not None for row in rs]
        if not g:
            w = dict.fromkeys(points, 1)
        elif n == 4096:
            assert ranks[0] == len(left)
            w = recover(points, rows, WITNESSES[n])
            assert all(w[p] == 1 for p in left)
        else:
            assert all(rs == [] for _, _, rs in all_rows)
            w = base
        validate(n, points, rows, w)
        if n == 4096:
            assert len({row for row, _ in rows}) == 12
            assert len(rows) == 36 and all(int(v) == v for v in w.values())
            negative_controls(n, points, rows, w)
        minimum = 0

    short = data[0][1] + data[1][1]
    if n in WITNESSES:
        w = recover(points, short, WITNESSES[n])
        validate(n, points, short, w)
        partial = 'integer zero' if all(int(x) == x for x in w.values()) else 'rational zero'
    elif n == 30030:
        assert data[0][0][-1] == len(left) and not mid
        assert 2*(g-len(right)) == 168
        partial = 'at least 168'
    else:
        assert not short and not minimum
        partial = 'integer zero'
    tables = 0
    if n <= 128:
        for h, (_, _, neg) in zip((left, right), data):
            assert direct_gram(h, neg) < threshold(n)
        tables = brute_frontier(n, points, g)
    return (threshold(n), g, data[0][0], data[1][0], ranks, minimum, partial, tables)


# Threshold, unit count, then (size, seed index, sampled rows, sampled
# rank) per half, full ranks, full minimum, sampled result and table count.
EXPECTED = {
    2038: (13, 29, (74, 1, 0, 0), (70, 1, 0, 0), (0, 0), 0, 'integer zero', 0),
    128: (6, 2, (7, 1, 0, 0), (6, 1, 0, 0), (0, 0), 0, 'integer zero', 212941),
    16384: (26, 138, (464, 1, 660, 463), (441, 1, 149, 149), (464, 441), 138, 'rational zero', 0),
    2310: (14, 106, (85, 1, 0, 0), (78, 1, 0, 0), (0, 0), 0, 'integer zero', 0),
    30030: (32, 846, (804, 1, 2049, 804), (762, 1, 406, 406), (804, 762), 846, 'at least 168', 0),
    95: (5, 0, (6, 2, 0, 0), (5, 1, 0, 0), (0, 0), 0, 'integer zero', 25653),
    121: (5, 0, (7, 1, 0, 0), (7, 1, 0, 0), (0, 0), 0, 'integer zero', 616227),
    1001: (11, 0, (42, 1, 0, 0), (37, 1, 0, 0), (0, 0), 0, 'integer zero', 0),
    1019: (11, 0, (43, 1, 0, 0), (38, 1, 0, 0), (0, 0), 0, 'integer zero', 0),
    105: (5, 0, (6, 2, 0, 0), (6, 1, 0, 0), (0, 0), 0, 'integer zero', 73789),
    4096: (16, 44, (137, 1, 71, 71), (130, 1, 0, 0), (137, 12), 0, 'integer zero', 0),
    8192: (21, 70, (255, 1, 257, 250), (237, 1, 3, 3), (255, 237), 70, 'integer zero', 0),
    6006: (19, 190, (192, 1, 105, 105), (179, 1, 4, 4), (192, 178), 190, 'rational zero', 0),
    10000: (22, 104, (302, 1, 390, 297), (281, 1, 41, 41), (302, 281), 104, 'integer zero', 0),
}


if __name__ == '__main__':
    assert [threshold(i) for i in (124, 125, 126)] == [5, 5, 6]
    for n in CENTRES + HOLDOUT:
        result = check(n)
        assert result == EXPECTED[n], (n, result)
        print(n, result)
