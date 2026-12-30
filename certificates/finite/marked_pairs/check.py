"""Fixed true sources, a masked writer, and exact off-diagonal prices."""

from array import array
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt

FLIP = bytes([1, 0]+list(range(2, 256)))
CONTROLS = (2038, 128, 16384, 2310, 30030, 95, 121, 1001, 1019, 105)
HELD_OUT = (270142, 704018, 2400038, 4721002)


def primes(limit):
    tab = bytearray(b"\x01")*(limit+1)
    tab[:2] = bytes(2)
    for p in range(2, isqrt(limit)+1):
        if tab[p]:
            tab[p*p::p] = bytes((limit-p*p)//p+1)
    return tab


def band(n, q):
    return q**3 <= n < q**4


def window(n):
    return n//4+1, (3*n-1)//4


def cutoff(n):
    z = 1
    while (z+1)**5 <= n:
        z += 1
    return z


def inventory(n, total, read):
    """Only query a source after exhibiting a proper product at its mirror."""
    lo, hi = window(n)
    z = cutoff(n)
    limit = hi//(z+1)
    # The table only covers factors, strictly below the central window.
    assert n >= 95 and limit < lo
    least = list(range(limit+1))
    for p in range(2, isqrt(limit)+1):
        if least[p] == p:
            for t in range(p*p, limit+1, p):
                if least[t] == t:
                    least[t] = p
    factors = [p for p in range(z+1, isqrt(hi)+1) if least[p] == p]
    rows = {}
    for q in factors:
        if not band(n, q):
            continue
        for u in range(max(2, (lo+q-1)//q), hi//q+1):
            if least[u] > z and 2*q*u != n and read(q, u):
                rows.setdefault(q, []).append(q*u)
    visible = {m for row in rows.values() for m in row}
    needed = (total-len(visible)+1)//2
    guard, restricted = set(), set()
    # Enumerate each product once via its least prime. A missing product
    # never licenses a primality inference. No central m is factored.
    for r in factors:
        if band(n, r):
            continue
        power = r**100
        triples = r**40 <= n**9
        for u in range(max(r, (lo+r-1)//r), hi//r+1):
            s = least[u]
            if s < r:
                continue
            m = r*u
            if 2*m == n or m in visible:
                continue
            eligible = power <= m**49
            alt = False
            if len(restricted) < needed and not band(n, s):
                if s == u:
                    alt = True
                elif triples:
                    t = u//s
                    alt = least[t] == t and not band(n, t)
            if (eligible or alt) and read(r, u):
                if eligible:
                    guard.add(m)
                if alt:
                    restricted.add(m)
    assert guard.isdisjoint(visible) and restricted.isdisjoint(visible)
    return rows, guard, restricted


def write(total, locked, pool):
    """Return a sparse integer witness or None. All omitted weights are zero."""
    remaining = total-len(locked)
    if not 0 <= remaining <= 2*len(pool):
        return None
    result = dict.fromkeys(locked, 1)
    for m in sorted(pool):
        if not remaining:
            break
        assert m not in result
        result[m] = min(remaining, 2)
        remaining -= result[m]
    assert remaining == 0
    return result


def disjoint(rows):
    owners = {}
    for q in sorted(rows):
        for m in rows[q]:
            owners.setdefault(m, q)
    return tuple(Counter(owners.values()).values())


def ordered(weights):
    return sum(weights)**2-sum(x*x for x in weights)


def optimum_case(sizes):
    ones = sizes.count(1)
    multi = len(sizes)-ones
    base = 0
    value = mass = F(0)
    for d in sizes:
        if d == 1:
            mass += 2
            continue
        normalizer = 2*(d//2)
        base += d*(d-1)//normalizer
        # One nonintegral coordinate achieves the price in each row.
        w = [2]*(d//2) + [0]*((d-1)//2) + [F(1, 2)+(d % 2)]
        assert len(w) == d and sum(w) == d+F(1, 2)
        value += ordered(w)/normalizer
        mass += sum(w)
    assert value == base and mass == sum(sizes)+ones+F(multi, 2)
    return mass-sum(sizes)


def small_boxes():
    # Compute the optimum by enumerating all integer assignments. The
    # values are capacities before adding the total on the whole carrier.
    locked = [w for w in product(range(3), repeat=4)
              if w[0]*w[1]+5*w[2]*w[3] == 6]
    assert locked == [(1, 1, 1, 1)]
    for d in range(2, 9):
        normalizer = 2*(d//2)
        for w in product(range(3), repeat=d):
            assert ordered(w)-d*(d-1) >= normalizer*(2*(sum(w)-d)-1)
    for sizes in ((1,), (2,), (1, 2, 3), (3, 4), (2, 3, 3), (1, 1, 2, 4)):
        budget = sum(d*(d-1)//(2*(d//2)) for d in sizes if d > 1)
        best = 0
        for w in product(range(3), repeat=sum(sizes)):
            i = 0
            value = F(0)
            for d in sizes:
                if d > 1:
                    value += F(ordered(w[i:i+d]), 2*(d//2))
                i += d
            if value <= budget:
                best = max(best, sum(w))
        assert best == sum(sizes)+int(optimum_case(sizes))


def overlap(rows):
    # N=2038. Count the weights 2 in the private groups and at their
    # shared vertex. Include at most one additional fractional coordinate.
    assert sorted(rows) == [7, 11]
    a, b = set(rows[7]), set(rows[11])
    assert (len(a), len(b), a & b) == (11, 9, {539})
    cap = F(0)
    for left, right, common in product(range(11), range(9), range(2)):
        x = [2]*left+[0]*(10-left)
        y = [2]*right+[0]*(8-right)
        u, v = x+[common], y+[common]  # share is 1/2
        paid = 34*ordered(u)+42*ordered(v)
        assert paid == 136*left*(left-1+common)+168*right*(right-1+common)
        if paid > 6088:
            continue
        slopes = []
        if left < 10:
            slopes.append(68*sum(u))
        if right < 8:
            slopes.append(84*sum(v))
        if not common:
            slopes.append(34*sum(u)+42*sum(v))
        for slope in slopes+[None]:
            part = 0 if slope is None else 2 if slope == 0 else min(2, F(6088-paid, slope))
            cap = max(cap, 2*(left+right+common)+part)
    baseline = 34*ordered([1]*10+[F(1, 2)])+42*ordered([1]*8+[F(1, 2)])
    assert baseline == 6088 and cap == F(1701, 85)
    return cap


def evaluate(n):
    lo, hi = window(n)
    z = cutoff(n)
    prime = primes(n)
    rough = bytearray(b"\x01")*(hi+1)
    for p in range(2, z+1):
        if prime[p]:
            rough[p::p] = bytes(hi//p)
    carrier = {m for m in range(lo, hi+1) if 2*m != n and rough[m] and prime[n-m]}

    def run(mask):
        trace = array("q")
        def read(r, u):
            m = r*u
            assert min(r, u) >= 2 and lo <= m <= hi and 2*m != n
            assert r < lo and u < lo and prime[r]
            hit = m in mask
            # Record the whole ordered query and answer, not only successes.
            trace.append((r*n + m)*(1 if hit else -1))
            return hit
        rows, guard, alt = inventory(n, len(carrier), read)
        visible = {m for row in rows.values() for m in row}
        return rows, guard, alt, trace, write(len(carrier), visible, guard), write(len(carrier), visible, alt)

    # The score is computed only after the writer has finished.
    rows, guard, alt, trace, x, y = run(carrier)
    winners = {m for m in carrier if prime[m]}
    V = {m for row in rows.values() for m in row}
    assert V.isdisjoint(winners)
    assert (rows, guard, alt, trace, x, y) == run(carrier-winners)
    # Outside addresses that yielded true answers no other coordinate is needed.
    assert (rows, guard, alt, trace, x, y) == run({v % n for v in trace if v > 0})
    for solution in (x, y):
        if solution is not None:
            assert set(solution) <= carrier-winners
            assert sum(solution.values()) == len(carrier)
            assert all(solution[m] == 1 for m in V)
            assert all(v in (1, 2) for v in solution.values())

    sizes = disjoint(rows)
    charge = optimum_case(sizes)
    g, h, v = len(winners), len(carrier-V-winners), len(V)
    assert g+h+v == len(carrier)
    zeros = (max(0, g-h-v), max(0, g-h-charge), max(0, g-h))
    assert 0 <= zeros[2]-zeros[1] <= len(rows)
    # Sign controls belong exclusively to scoring.
    sign = bytearray(b"\x01")*(hi+1)
    for p in range(2, hi+1):
        if prime[p]:
            power = p
            while power <= hi:
                sign[power::power] = sign[power::power].translate(FLIP)
                power *= p
    wm = {m: 2*sign[m] for m in carrier}
    assert not any(wm[m] for m in winners)
    assert all(wm[m] != 1 for m in V)
    assert all(wm[m] == (1-prime[m])*(2*sign[m]) for m in carrier)
    deleted = carrier-winners
    assert len(deleted) == len(carrier)-g and deleted.isdisjoint(winners)
    # There are no prime hits left. A local Liouville twist may only add
    # positive-sign sites outside the frozen addresses while removing all g.
    plus = sum(sign[m] for m in deleted-V)
    assert 0 <= plus <= h
    assert (len(deleted) == len(carrier)) == (g == 0)
    if n == 2038:
        assert overlap(rows) == F(1701, 85)
        assert len(carrier)-2*h-overlap(rows) == F(84, 85)
    if n == 128:
        assert x is not None and y is not None
        # A mass-preserving move onto an unmarked position breaks the full lock.
        changed = dict(x)
        v0 = min(V)
        changed[v0] -= 1
        h0 = next(m for m in sorted(carrier-V-winners) if changed.get(m, 0) < 2)
        changed[h0] = changed.get(h0, 0)+1
        assert sum(changed.values()) == len(carrier) and any(changed[m] != 1 for m in V)
    if n % 2:
        assert not carrier and not winners
        assert sum(prime[p] and prime[n-p] for p in range(2, n-1)) == (2 if n == 105 else 0)
    margin = 2*len(guard)-g-h
    assert (x is not None) == (margin >= 0)
    if h < g:
        assert x is None and y is None and plus < g
    if n in HELD_OUT:
        assert h < g
    assert max(0, g-h-int(charge)) == -(-zeros[1]//1)
    return (len(carrier), v, g, h, len(guard), len(alt), sizes.count(1),
            len(sizes)-sizes.count(1), str(zeros[0]), str(zeros[1]), str(zeros[2]))


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    small_boxes()
    bound = 2*sum(F(5, 11)**j/j for j in (1, 3, 5, 7))
    assert bound > F(49, 50)
    width = F(1, 4)-F(1, 5)
    areas = (width**2/2, width*((1-(F(1, 4)+F(1, 5))/2)/2-F(1, 3)))
    assert areas == (F(1, 800), F(13, 4800))
    assert F(49, 50)+27*sum(areas)-1-F(4, 49) == F(411, 78400) > F(1, 200)
    # L, v, g, h, guarded inventory, restricted writer (stops at target),
    # singleton rows, other rows and the three real-valued minima.
    expected = {
        2038: (73, 19, 28, 26, 25, 26, 0, 2, '0', '1', '2'),
        128: (13, 4, 2, 7, 6, 5, 0, 1, '0', '0', '0'),
        16384: (344, 83, 138, 123, 121, 120, 0, 4, '0', '13', '15'),
        2310: (163, 14, 106, 43, 42, 43, 0, 1, '49', '125/2', '63'),
        30030: (1566, 326, 846, 394, 363, 394, 0, 5, '126', '899/2', '452'),
        95: (0, 0, 0, 0, 0, 0, 0, 0, '0', '0', '0'),
        121: (0, 0, 0, 0, 0, 0, 0, 0, '0', '0', '0'),
        1001: (0, 0, 0, 0, 0, 0, 0, 0, '0', '0', '0'),
        1019: (0, 0, 0, 0, 0, 0, 0, 0, '0', '0', '0'),
        105: (0, 0, 0, 0, 0, 0, 0, 0, '0', '0', '0'),
        270142: (3216, 793, 1330, 1093, 1036, 1067, 0, 10, '0', '232', '237'),
        704018: (8566, 2164, 3398, 3004, 2865, 2968, 0, 14, '0', '387', '394'),
        2400038: (20764, 5063, 8104, 7597, 7310, 7374, 0, 20, '0', '497', '507'),
        4721002: (47716, 11514, 18992, 17210, 16475, 16844, 0, 25, '0', '3539/2', '1782'),
    }
    for n in CONTROLS+HELD_OUT:
        actual = evaluate(n)
        assert actual == expected[n], (n, actual)
        print(n, actual)


if __name__ == "__main__":
    check()
