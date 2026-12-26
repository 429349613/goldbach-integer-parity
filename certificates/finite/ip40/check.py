"""Check the finite IP-40 divisor-window and Gram certificates, without writes.

The first calculation uses exact powers in the atanh expansion. The second
uses a different series and sieve. Both evaluate the finite inequalities
IP40.Windows.adjacent_quarter_error and IP40.Windows.optimum_bounds.
See README.md for the hypotheses, normalizations and all error terms.
"""

from __future__ import annotations

from array import array
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
import json
from math import gcd, isqrt, lcm
from operator import mul
from pathlib import Path

HERE = Path(__file__).resolve().parent


def unique_keys(items: list[tuple[str, object]]) -> dict:
    obj = dict(items)
    if len(obj) != len(items):
        raise ValueError("Duplicate JSON field")
    return obj


def read_certificate(name: str) -> dict:
    return json.loads((HERE / name).read_text(encoding="utf-8"), object_pairs_hook=unique_keys)


def check_fields(got: object, expected: object, where: str) -> None:
    """Check types as well as values. In particular, booleans are not integer certificates."""
    if type(got) is not type(expected):
        raise ValueError(f"Type mismatch at {where}")
    if isinstance(expected, dict):
        if got.keys() != expected.keys():
            raise ValueError(f"Unexpected or missing field at {where}")
        for key, value in expected.items():
            check_fields(got[key], value, f"{where}.{key}")
    elif isinstance(expected, list):
        if len(got) != len(expected):
            raise ValueError(f"Unexpected length at {where}")
        for i, value in enumerate(expected):
            check_fields(got[i], value, f"{where}[{i}]")
    elif got != expected:
        raise ValueError(f"Incorrect field at {where}")


# First pass: prime-power groups from Eratosthenes and directed atanh sums.
B = 10**18
Q = B * B
TERMS = 22
CENTERS = (20_000, 300_000, 10**6, 10**8, 10**10, 10**12)
RADII = (1, 5, 30)


def ceildiv(a: int, b: int) -> int:
    assert b > 0
    return -((-a) // b)


def fmt(value: int, up: bool = False, *, scale: int = Q, places: int = 12) -> str:
    scaled = ceildiv(value * 10**places, scale) if up else (value * 10**places) // scale
    return f"{'-' if scaled < 0 else ''}{abs(scaled) // 10**places}.{abs(scaled) % 10**places:0{places}d}"


def twice_atanh(a: int, b: int) -> tuple[int, int]:
    """Bracket B * 2*atanh(a/b) for 0 <= a/b <= 1/3; termwise integer floors.

    The sum truncates before degree J=2*TERMS+1. The omitted series is at most
    2*(1/3)^J / (J*(1-1/9)) = 9/(4 J 3^J). Every included term loses <1 unit.
    """
    assert 0 <= 3 * a <= b and b > 0
    if not a:
        return 0, 0
    aa, bb = a * a, b * b
    n, d = a, b
    lower = 0
    j = 2 * TERMS + 1
    for k in range(1, j, 2):
        lower += (2 * B * n) // (k * d)
        n, d = n * aa, d * bb
    return lower, lower + TERMS + ceildiv(9 * B, 4 * j * 3**j)


LOG2 = twice_atanh(1, 3)


@lru_cache(maxsize=100_000)
def log_bounds(n: int) -> tuple[int, int]:
    """Bracket B*log(n) using n / 2^k in [1,2)."""
    assert n >= 1
    k = n.bit_length() - 1
    u = 1 << k
    lo, hi = twice_atanh(n - u, n + u)
    return lo + k * LOG2[0], hi + k * LOG2[1]


def prime_list(y: int) -> list[int]:
    sieve = bytearray(b"\1") * (y + 1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(y) + 1):
        if sieve[p]:
            sieve[p*p :: p] = b"\0" * ((y - p*p) // p + 1)
    return [p for p in range(2, y + 1) if sieve[p]]


def prime_groups(n: int, y: int) -> list[tuple[int, int, int, tuple[int, ...]]]:
    """List every active prime power once. wl/B <= log(p)/log(n) <= wu/B."""
    nl, nu = log_bounds(n)
    assert nl > 0
    rows = []
    for p in prime_list(y):
        pl, pu = log_bounds(p)
        wl, wu = (B * pl) // nu, ceildiv(B * pu, nl)
        assert 0 < wl <= wu < B
        powers = [p]
        while powers[-1] * p <= y:
            powers.append(powers[-1] * p)
        rows.append((p, wl, wu, tuple(powers)))
    return rows


def local_upper(u2: int, d: int, e: int) -> int:
    """Ceiling of Q * w(d) w(e) * localLoss when d,e share a prime base."""
    if d == e:
        return ceildiv(u2, d * d)
    return ceildiv(u2, max(d, e)) + ceildiv(u2, d * e)


def exact_local(d: int, e: int) -> Fraction:
    if d == e:
        return Fraction(1, d*d)
    if gcd(d, e) == 1:
        return Fraction()
    return Fraction(1, lcm(d, e)) + Fraction(1, d*e)


def radius(lo: int, hi: int, c: int = Q // 8) -> int:
    assert lo <= hi
    return max(abs(lo - c), abs(hi - c))


def assemble(n: int, h: int, rows: list, p0: int, p1: int) -> dict:
    """Evaluate the supplied prime band. No search or optimality assumptions."""
    y = isqrt(n + 2*h)
    first, last = n // 3 + 1, (2*n - 1) // 3
    m, count = last - first + 1, 2*h + 1
    assert m > 0 and n - 2*h - last > y and n + 2*h - first < n
    assert 2*h < p0 <= p1 <= y
    diag_lo = diag_hi = total_d = dd = 0
    tl = tu = total_p = pd = pp = size = 0
    missing = [[0, 0] for _ in range(h + 1)]
    support_size = 0
    for p, wl, wu, powers in rows:
        assert powers[-1] <= y < powers[-1] * p
        lo2, hi2 = wl**2, wu**2
        support_size += len(powers)
        total_d += wu * len(powers)
        for d in powers:
            dlo, dhi = lo2 // d, ceildiv(hi2, d)
            diag_lo += dlo
            diag_hi += dhi
            # d | 2k iff d/gcd(d,2) | k. Subtract the identical rounded
            # contributions below, leaving the sum over the complement.
            q = d // gcd(d, 2)
            for k in range(q, h + 1, q):
                missing[k][0] += dlo
                missing[k][1] += dhi
            dd += sum(local_upper(hi2, d, e) for e in powers)
        if p0 <= p <= p1:
            assert p > 2*h and p % 2
            tl += lo2 // p
            tu += ceildiv(hi2, p)
            total_p += wu
            pd += sum(local_upper(hi2, p, e) for e in powers)
            pp += local_upper(hi2, p, p)
            size += 1
    assert size > 0
    round_dd = ceildiv(3 * total_d**2, m)
    round_pd = ceildiv(3 * total_p * total_d, m)
    round_pp = ceildiv(3 * total_p**2, m)
    upper_cost = radius(diag_lo, diag_hi) + dd + round_dd
    floor_cost = radius(tl, tu) + count * (2 * (pd + round_pd) + pp + round_pp)
    band = dict(p_min_inclusive=p0, p_max_inclusive=p1, n_p=size,
                diag_p_lo=tl, diag_p_hi=tu, total_p_hi=total_p,
                shared_pd_hi=pd, shared_pp_hi=pp, round_pd_hi=round_pd,
                round_pp_hi=round_pp, floor_cost_hi=floor_cost)
    # The same divisor set D is used for every nonzero |k|<=h.
    costs = []
    for k in range(1, h+1):
        lo, hi = missing[k]
        diag_error = radius(diag_lo - lo, diag_hi - hi)
        costs.append(2 * diag_error + 4 * dd + ceildiv(4 * total_d**2, m))
    worst = max(costs)
    floor = Q // 8 - floor_cost
    top = Q // 8 + upper_cost
    assert floor <= top
    return {
        "n": n, "h": h, "n_shifts_including_zero": count,
        "first": first, "last": last, "m": m, "r": n - first, "y": y,
        "d_count": support_size, "diag_d_lo": diag_lo, "diag_d_hi": diag_hi,
        "total_d_hi": total_d, "shared_dd_hi": dd, "round_dd_hi": round_dd,
        "upper_cost_hi": upper_cost, **band,
        "inf_lo": fmt(max(0, floor)), "inf_hi": fmt(top, True),
        "raw_inf_lower": fmt(floor),
        "adj_lo": fmt(max(0, Q // 4 - worst)), "adj_hi": fmt(Q // 4 + worst, True),
        "adj_worst_positive_shift": costs.index(worst) + 1, "adj_errors_hi": costs,
    }


def independent_small_check(row: dict, groups: list) -> None:
    """Cross-check the grouping and every ceiling against ungrouped rational sums.

    All products here use upper weights for costs, lower or upper weights for
    nonnegative diagonal sums. The log enclosure itself is generated above.
    """
    d = {q: (lo, hi) for _, lo, hi, group in groups for q in group}
    ps = {p for p in range(row["p_min_inclusive"], row["p_max_inclusive"] + 1)
          if p >= 2 and all(p % u for u in range(2, isqrt(p)+1))}
    assert len(ps) == row["n_p"] and ps <= d.keys()
    assert all(p > 2 * row["h"] and gcd(p, 2) == 1 for p in ps)
    assert set(d) == {x for x in range(2, row["y"]+1)
                      if len([p for p in range(2,x+1) if x % p == 0 and
                              all(p % j for j in range(2,isqrt(p)+1))]) == 1}
    for tag, s, t in (("pd", ps, d), ("pp", ps, ps), ("dd", d, d)):
        value = sum(d[i][1] * d[j][1] * exact_local(i, j) for i in s for j in t)
        assert value <= row[f"shared_{tag}_hi"] <= value + 2*len(s)*len(t)
        raw = Fraction(3 * sum(d[i][1] for i in s) * sum(d[j][1] for j in t), row["m"])
        assert raw <= row[f"round_{tag}_hi"] < raw + 1
    for tag, s in (("p", ps), ("d", d)):
        assert row[f"diag_{tag}_lo"] <= sum(Fraction(d[i][0]**2, i) for i in s)
        assert row[f"diag_{tag}_hi"] >= sum(Fraction(d[i][1]**2, i) for i in s)
    for k, v in enumerate(row["adj_errors_hi"], 1):
        mass = [sum(Fraction(d[i][j]**2, i) for i in d if (2*k) % i) for j in (0, 1)]
        assert v >= 2 * max(abs(x - Q//8) for x in mass) + 4 * row["shared_dd_hi"] + \
            Fraction(4 * row["total_d_hi"]**2, row["m"])


def check_primary(data: dict) -> None:
    rows = data["cases"]
    expected = [(n, h) for n in CENTERS for h in RADII]
    assert len(rows) == len(expected) == 18
    computed = []
    groups = None
    key = None
    for (n, h), row in zip(expected, rows, strict=True):
        check_fields(row["n"], n, "windows.n")
        check_fields(row["h"], h, "windows.h")
        p0 = row["p_min_inclusive"]
        p1 = row["p_max_inclusive"]
        if type(p0) is not int or type(p1) is not int:
            raise ValueError("Prime band endpoints must be integers")
        pair = n, isqrt(n + 2*h)
        if pair != key:
            key = pair
            groups = prime_groups(*key)
        first = assemble(n, h, groups, p0, p1)
        if n == 20_000:
            independent_small_check(first, groups)
        computed.append(first)
    regenerated = dict(scale_for_totals_and_log=B, scale_for_costs_and_masses=Q,
                       atanh_terms=TERMS, decimal_places=12, cases=computed)
    check_fields(data, regenerated, "windows")
    log_bounds.cache_clear()


# Second pass: linear least-prime-factor sieve and the series for -log(1-z).
FINE = 10**27
FINE_SQ = FINE * FINE
LOG_TERMS = 96


def upper(n: int, d: int) -> int:
    assert n >= 0 and d >= 1
    return (n+d-1)//d


def minus_log1m(a: int, b: int) -> tuple[int, int]:
    """0 <= z=a/b <= 1/2. Each recursive power floor loses <2 units.

    The sum of the first J contributions loses at most 3J units. The rest is
    <= 2 z^(J+1)/(J+1) <= 1/(2^J (J+1)). No logarithm library is called.
    """
    assert b >= 1 and 0 <= 2*a <= b
    low, power = 0, FINE
    for j in range(1, LOG_TERMS+1):
        power = (power*a)//b
        low += power//j
    return low, low + 3*LOG_TERMS + upper(FINE, (1 << LOG_TERMS) * (LOG_TERMS+1))


L2, U2 = minus_log1m(1, 2)


@lru_cache(maxsize=100_000)
def logs(x: int) -> tuple[int, int]:
    e = x.bit_length() - 1
    y = 1 << e
    a, b = minus_log1m(x-y, x)
    return a + e * L2, b + e * U2


@lru_cache(maxsize=1)
def prime_power_groups(y: int) -> dict[int, list[int]]:
    """Linear SPF sieve. q is a prime power iff q is prime or q/p is a power of its SPF p."""
    spf = array("I", [0]) * (y+1)
    is_power = bytearray(y+1)
    primes = []
    answer = defaultdict(list)
    for q in range(2, y+1):
        if spf[q] == 0:
            spf[q] = q
            primes.append(q)
        p = spf[q]
        if q == p or (is_power[q//p] and spf[q//p] == p):
            answer[p].append(q)
            is_power[q] = 1
        for d in primes:
            if q*d > y or d > p:
                break
            spf[q*d] = d
    return answer


def recompute(n: int, h: int, p0: int, p1: int) -> dict:
    r = (2*n-1)//3
    a = n//3+1
    assert 3*a > n >= 3*(a-1) and 3*r < 2*n <= 3*(r+1)
    m = r-a+1
    assert m > 0
    y = isqrt(n+2*h)
    assert (y+1)**2 > n + 2*h >= y*y and n-r-2*h > y
    groups = prime_power_groups(y)
    ln, un = logs(n)
    weights = {p: (FINE*logs(p)[0]//un, upper(FINE*logs(p)[1], ln)) for p in groups}
    dset = {d: p for p, powers in groups.items() for d in powers}
    pset = [p for p in groups if p0 <= p <= p1]
    assert pset and all(2*h < p and gcd(p, 2) == 1 for p in pset)
    total_d = sum(weights[b][1] for b in dset.values())
    total_p = sum(weights[p][1] for p in pset)

    def mass(s, k: int = 0) -> tuple[int, int]:
        low = high = 0
        for d in s:
            if k and (2*k) % d == 0:
                continue
            l, u = weights[dset[d]]
            low += (l*l)//d
            high += upper(u*u, d)
        return low, high

    def shared(s, right_is_p: bool = False) -> int:
        value = 0
        for d in s:
            p = dset[d]
            # All right indices from any other group have gcd=1 and distinct labels.
            for e in ([p] if right_is_p else groups[p]):
                u = weights[p][1]
                z = u*u
                if d == e:
                    value += upper(z, d*e)
                else:
                    t = lcm(d, e)
                    value += upper(z*(d*e+t), d*e*t)
        return value

    def radius(interval: tuple[int, int]) -> int:
        a, b = interval
        assert a <= b
        return max(FINE_SQ//8 - a, b - FINE_SQ//8)

    sd, spd, sp = shared(dset), shared(pset), shared(pset, True)
    rd = upper(3 * total_d**2, m)
    rpd = upper(3 * total_p * total_d, m)
    rp = upper(3 * total_p**2, m)
    dm, pm = mass(dset), mass(pset)
    upper_error = radius(dm) + sd + rd
    lower_error = radius(pm) + (2*h + 1) * (2*(spd + rpd) + sp + rp)
    errors = [2*radius(mass(dset, k)) + 4*sd + upper(4*total_d**2, m) for k in range(1, h+1)]
    return dict(first=a, last=r, r=n-a, m=m, n_shifts_including_zero=2*h + 1, y=y,
                n_p=len(pset), d_count=len(dset), total_p_hi=total_p, total_d_hi=total_d,
                shared_dd_hi=sd, shared_pd_hi=spd, shared_pp_hi=sp,
                round_dd_hi=rd, round_pd_hi=rpd, round_pp_hi=rp,
                diag_d_lo=dm[0], diag_d_hi=dm[1], diag_p_lo=pm[0], diag_p_hi=pm[1],
                upper_cost_hi=upper_error, floor_cost_hi=lower_error, adj_errors_hi=errors)


def check_independent(data: dict) -> None:
    rows = data["cases"]
    assert {(row["n"], row["h"]) for row in rows} == {
        (n, h) for n in (20_000, 300_000, 10**6, 10**8, 10**10, 10**12) for h in (1, 5, 30)
    }
    assert len(rows) == 18
    old_b = data["scale_for_totals_and_log"]
    old_q = data["scale_for_costs_and_masses"]
    assert old_q == old_b*old_b and FINE > old_b and FINE % old_b == 0
    for row in rows:
        n, h = row["n"], row["h"]
        new = recompute(n, h, row["p_min_inclusive"], row["p_max_inclusive"])
        for key, val in new.items():
            old = row[key]
            if key == "adj_errors_hi":
                assert len(val) == len(old) == h
                assert all(x*old_q <= y*FINE_SQ for x, y in zip(val, old, strict=True))
            elif key.endswith("_lo"):
                assert old*FINE_SQ <= val*old_q
            elif key.startswith("total_"):
                assert val*old_b <= old*FINE
            elif key.endswith("_hi"):
                assert val*old_q <= old*FINE_SQ
            else:
                assert old == val
        lower = max(0, FINE_SQ//8 - new["floor_cost_hi"])
        top = FINE_SQ//8 + new["upper_cost_hi"]
        delta = max(new["adj_errors_hi"])
        assert Fraction(row["inf_lo"]) <= Fraction(lower,FINE_SQ) <= Fraction(top,FINE_SQ) <= Fraction(row["inf_hi"])
        assert Fraction(row["adj_lo"]) <= Fraction(max(0,FINE_SQ//4-delta),FINE_SQ)
        assert Fraction(row["adj_hi"]) >= Fraction(FINE_SQ//4+delta,FINE_SQ)
        if n == 10**12:
            assert Fraction(row["inf_lo"]) > Fraction({1:70, 5:45, 30:12}[h], 1000)
            assert Fraction(row["inf_hi"]) < Fraction(145, 1000)
            assert Fraction(row["adj_lo"]) > Fraction(205, 1000)
            assert Fraction(row["adj_hi"]) < Fraction(295, 1000)
            print(f"CRT N={n} H={h} M={new['m']} P={new['n_p']} "
                  f"inf=[{row['inf_lo']}, {row['inf_hi']}] "
                  f"adj=[{row['adj_lo']}, {row['adj_hi']}]")
    print("CRT PASS: 18 windows, 216 positive shifts and their negatives, two integer enclosures.")
    prime_power_groups.cache_clear()
    logs.cache_clear()


# Direct interval Gram matrices. The center coefficient is fixed at one.
def outward(x: Fraction, top: bool = False, digits: int = 18) -> str:
    scaled = x * 10**digits
    v = -((-scaled.numerator) // scaled.denominator) if top else scaled.numerator // scaled.denominator
    return f"{'-' if v < 0 else ''}{abs(v)//10**digits}.{abs(v)%10**digits:0{digits}d}"


def power_family() -> dict:
    """Check exact W0 for m=2^t. Only 2^j, j>=1, can contribute."""
    for t in range(4, 1025):
        m, n = 2**t, 2**(t+1)
        y = isqrt(n+2)
        j = y.bit_length()-1
        assert 2**j <= y < 2**(j+1) and j < t and 3*m > n and 3*m < 2*n
        assert j == (t+1)//2
        w0 = Fraction(j, t+1)
        assert 1 - w0 >= Fraction(1, 2)
        assert (1 - w0)*(t+1) == (t+2)//2
    return {"first_exponent":4, "last_exponent":1024, "tests":1021, "minimum_gap":"1/2"}


def gram(z: list[int], m: int, shifts: list[int | None], h: int) -> list[list[int]]:
    # Reversing the row order of the complete sample leaves its Gram matrix invariant.
    columns = [[FINE]*m if i is None else z[2*(h+i):2*(h+i)+m] for i in shifts]
    a = [[0]*len(shifts) for _ in shifts]
    for i, u in enumerate(columns):
        assert len(u) == m
        for j in range(i+1):
            a[i][j] = a[j][i] = sum(map(mul, u, columns[j]))
    return a


def schur(a: list[list[int]]) -> Fraction:
    """Free all coordinates except the last. Positive leading minors certify strict convexity."""
    n = len(a)
    x = [r[:] for r in a]
    prev = 1
    for i in range(n-1):
        pivot = x[i][i]
        assert pivot > 0
        for j in range(i+1,n):
            for k in range(i+1,n):
                d, rem = divmod(pivot*x[j][k] - x[j][i]*x[i][k], prev)
                assert rem == 0
                x[j][k] = d
        prev = pivot
    assert x[-1][-1] > 0
    exact = Fraction(x[-1][-1], prev)
    # Independent elimination over Fraction, solving normal equations in reverse order.
    y = [[Fraction(t) for t in row] for row in a]
    for i in reversed(range(n-1)):
        assert y[i][i] > 0
        for j in [*range(i), n-1]:
            factor = y[j][i]/y[i][i]
            for k in [*range(i), n-1]:
                y[j][k] -= factor*y[i][k]
    assert y[-1][-1] == exact
    return exact


def solve(n: int, include_right: bool = False) -> tuple[dict, Fraction, Fraction]:
    h = 5
    a = n//3 + 1
    b = (2*n if include_right else 2*n-1)//3
    m = b - a + 1
    y = isqrt(n + 2*h)
    assert y == isqrt(n + 60)  # Same cutoff as the legacy program on these inputs only.
    start = n-b-2*h
    end = n-a+2*h
    assert y < start <= end < n
    lo, hi = [0]*(end-start+1), [0]*(end-start+1)
    l, u = logs(n)
    for p, ds in prime_power_groups(y).items():
        wl, wu = FINE*logs(p)[0]//u, upper(FINE*logs(p)[1],l)
        for d in ds:
            for k in range((-start)%d, end-start+1, d):
                lo[k] += wl
                hi[k] += wu
    assert 0 <= min(lo) and all(v <= w for v, w in zip(lo, hi, strict=True))
    shifts = [None, *range(-h,0), *range(1,h+1), 0]  # intercept, 10 free predictors, target
    low, high = gram(lo,m,shifts,h), gram(hi,m,shifts,h)
    assert low[0][0] == high[0][0] == m * FINE*FINE
    ncol = len(shifts)
    radius = [sum(high[i][j] - low[i][j] for j in range(ncol)) for i in range(ncol)]
    # For every complex x, |x* (G-low) x| <= sum_i radius_i |x_i|^2.
    # This uses symmetry and 2|x_i x_j| <= |x_i|^2 + |x_j|^2.

    def score(sign: int) -> Fraction:
        c = [row[:] for row in low]
        for i in range(ncol):
            c[i][i] += sign * radius[i]
            for j in range(ncol):
                assert 0 <= low[i][j] <= high[i][j]
                assert low[i][j] == low[j][i] and high[i][j] == high[j][i]
        return schur(c)/(m*FINE*FINE)

    left, right = score(-1), score(1)
    assert Fraction(118,1000) < left <= right < Fraction(128,1000)
    assert right-left < Fraction(1,10**18)
    record = dict(n=n, h=h, first=a, last=b, sample_size=m, cutoff=y,
                  include_right=include_right, shifts=shifts,
                  denominator=m*FINE*FINE, gram_lo=low, gram_hi=high, diagonal_radius=radius,
                  mse_lo=outward(left), mse_hi=outward(right, True))
    assert Fraction(record["mse_lo"]) <= left <= right <= Fraction(record["mse_hi"])
    return record, left, right


def check_gram(data: dict) -> None:
    assert len(data["gram_cases"]) == 4
    power = power_family()
    print("Power family checked for 4 <= t <= 1024, pointwise gap >= 1/2.", flush=True)
    records, exact = [], []
    for n, right in [(20_000, False), (100_000, False), (300_000, False), (300_000, True)]:
        row, lo, hi = solve(n,right)
        records.append(row)
        exact.append((lo,hi))
        print(f"N={n} right_inclusive={right} M={row['sample_size']} "
              f"all-10 MSE=[{row['mse_lo']}, {row['mse_hi']}]",flush=True)
    oldlo, oldhi = exact[-1]
    newlo, newhi = exact[-2]
    delta = [outward(newlo-oldhi),outward(newhi-oldlo,True)]
    assert Fraction(delta[1]) >= Fraction(delta[0]) > 0
    print(f"Strict minus inclusive MSE: [{delta[0]}, {delta[1]}]",flush=True)
    regenerated = dict(power_family=power, gram_cases=records, strict_minus_inclusive=delta)
    check_fields(data, regenerated, "gram")
    print("Gram PASS: 4 intervals, all 8 SPD certificates, exact reverse-order elimination.")


def main() -> None:
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    windows = read_certificate("window_certificates.json")
    check_primary(windows)
    check_independent(windows)
    check_gram(read_certificate("gram_certificates.json"))


if __name__ == "__main__":
    main()
