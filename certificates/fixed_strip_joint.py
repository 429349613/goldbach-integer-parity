"""Rational certificates for the one fixed near-square divisor strip."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import ceil, floor, isqrt, prod
import sys

from complementary_factor_probe import weight
from even_endpoint_packing import triple_volume_upper
from marked_sieve_bounds import log_bounds
from semiprime_short_block import ratio_ceiling, short_block_credit


LEFT, RIGHT = Q(9, 20), Q(1, 2)
ROUGH, SPECTRAL = Q(1, 5), Q(7, 32)
DENOM = Q(148035, 100000)
SCALE = 10**12


def receipts(cells=2048):
    """Unweighted strip, weighted strip, and weighted four-factor contamination."""
    width = (RIGHT-LEFT)/cells
    sums = [[0, 0], [0, 0], [0, 0]]
    for i in range(cells):
        x, y = LEFT+i*width, LEFT+(i+1)*width
        l3, _ = log_bounds(4-5*y, 15)
        _, h3 = log_bounds(4-5*x, 15)
        l4, _ = log_bounds(5*x-1, 15)
        _, h4 = log_bounds(5*y-1, 15)
        density_lo, density_hi = l3/(y*(1-y)), h3/(x*(1-x))
        lo, hi = weight(x)*density_lo, weight(y)*density_hi
        for acc, a, b in zip(sums, [density_lo, lo, lo*l4], [density_hi, hi, hi*h4]):
            acc[0] += floor(SCALE*a)
            acc[1] += ceil(SCALE*b)
    return [(lo*width/SCALE, hi*width/SCALE) for lo, hi in sums]


@cache
def sieve_value(index, mesh):
    s = Q(index, mesh)
    if s <= 2:
        return 0, 0
    if s > 4:
        raise ValueError("the explicit lower-sieve formula ends at four")
    lo, hi = log_bounds(s-1, 14)
    return floor(SCALE*2*lo/s), ceil(SCALE*2*hi/s)


def old_level(t):
    return min((1-t)/2, (2-SPECTRAL-5*t)/2)


def one_mark_ceiling(steps=2048, mesh=8192):
    # H_64-log(65) <= gamma. Certify exp(-gamma) < 57/100.
    harmonic = sum(Q(1, j) for j in range(1, 65))
    _, log2_hi = log_bounds(Q(2), 24)
    _, rem_hi = log_bounds(Q(6500, 57*64), 24)
    if harmonic <= 6*log2_hi+rem_hi:
        raise ValueError("Euler constant bound failed")
    left, right = Q(1, 8), Q(19, 96)
    dt = (right-left)/steps
    total = 0
    for i in range(steps):
        x, y = left+i*dt, left+(i+1)*dt
        lower = Q(sieve_value(floor(mesh*old_level(y)/y), mesh)[0], SCALE)
        total += ceil(SCALE*(Q(57, 100)-lower)/(4*x*x))
    return dt*total/SCALE


@cache
def saving_at_factor_interval(lo, hi, t_steps, mesh):
    # Keep cellwise increments so the role of the two small primes can change with t.
    t0, t1 = Q(1, 8), Q(19, 96)
    width = (t1-t0)/t_steps
    lower = []
    for k in range(t_steps):
        x, y = t0+k*width, t0+(k+1)*width
        level = min(1-hi-2*y, (2-SPECTRAL+3*lo-2*y)/5)
        if level <= hi or 2*hi+y-level >= Q(1, 2):
            # The fourth modulus constraint is paid using the stronger 7/32 bound.
            lower.append(0)
            continue
        left = sieve_value(floor(mesh*level/y), mesh)[0]
        right = sieve_value(ceil(mesh*old_level(x)/x), mesh)[1]
        lower.append(floor(max(0, left-right)/(4*y*y)))
    return lower


def savings(cells=36, t_steps=256, mesh=8192):
    """Unweighted and weighted integrals of the extra fractional saving."""
    dc, du = (RIGHT-LEFT)/cells, Q(1, cells)
    dt = (Q(19, 96)-Q(1, 8))/t_steps
    raw = tagged = 0
    for i in range(cells):
        c0, c1 = LEFT+i*dc, LEFT+(i+1)*dc
        j0, j1 = (1-c1)/2-ROUGH, (1-c0)/2-ROUGH
        for j in range(cells):
            u0, u1 = j*du, (j+1)*du
            a0, a1 = ROUGH+j0*u0, ROUGH+j1*u1
            b0, b1 = 1-c1-ROUGH-j0*u1, 1-c0-ROUGH-j1*u0
            g1 = saving_at_factor_interval(a0, a1, t_steps, mesh)
            g2 = saving_at_factor_interval(b0, b1, t_steps, mesh)
            net = dt*sum(map(max, g1, g2))/SCALE
            lower = dc*du*j0*net/(a1*b1*c1)
            raw += floor(SCALE*lower)
            tagged += floor(SCALE*lower*weight(c0))
    return Q(raw, SCALE), Q(tagged, SCALE)


def check_rectangle():
    n = 18012930
    short = [(2027,), (43, 47)]
    long = [(5021,), (29, 173)]
    def prime(v):
        return v >= 2 and all(v % d for d in range(2, isqrt(v)+1))
    for a, b in product(short, long):
        factors = a+b
        m = prod(factors)
        if not (len(set(factors)) == len(factors) and all(map(prime, factors))
                and prime(n-m) and n < 3*(n-m) < 2*n and min(factors)**5 > n):
            raise ValueError("invalid arithmetic rectangle")
        divisors = [prod(q for j, q in enumerate(factors) if mask & (1 << j))
                    for mask in range(1 << len(factors))]
        observed = [d for d in divisors if d**20 > m**9 and d*d < m]
        if observed != [prod(a)] or m//observed[0] != prod(b):
            raise ValueError("unexpected divisor in the frozen strip")
    def integer_log(v):
        k = v.bit_length()-1
        base = log_bounds(Q(2), 24)
        rest = log_bounds(Q(v, 2**k), 24)
        return tuple(k*x+y for x, y in zip(base, rest))
    if weight(integer_log(2027)[0]/integer_log(2027*5017)[1]) <= Q(6797, 10000):
        raise ValueError("rectangle's weighted change is too small")


def count_example():
    """Enumerate the entire frozen candidate set for the rectangle's even N."""
    n = 18012930
    first, last = n//3+1, (2*n-1)//3
    prime = bytearray([1])*(last+1)
    prime[0:2] = bytes(2)
    for d in range(2, isqrt(last)+1):
        if prime[d]:
            prime[d*d::d] = bytes((last-d*d)//d+1)
    factors = [d for d in range(2, isqrt(last)+1) if prime[d]]
    rough = bytearray([1])*(last-first+1)
    for d in factors:
        if d**5 > n:
            break
        start = (-first) % d
        rough[start::d] = bytes((last-first-start)//d+1)
    total = triples = marked = 0
    pair_counts = {(i, j): 0 for i, j in product((1, 2), repeat=2)}
    for offset, ok in enumerate(rough):
        m = first+offset
        if not ok or not prime[n-m]:
            continue
        total += 1
        if prime[m]:
            continue
        k, primes = m, []
        for d in factors:
            if d*d > k:
                break
            while k % d == 0:
                primes.append(d)
                k //= d
            if prime[k]:
                break
        if k > 1:
            primes.append(k)
        if len(primes) == 3:
            triples += 1
            q = primes[-1]
            if q*q < m and q**20 > m**9:
                marked += 1
        if len(set(primes)) == len(primes):
            for size in (1, 2):
                for chosen in combinations(primes, size):
                    short = prod(chosen)
                    if short*short < m and short**20 > m**9:
                        pair_counts[size, len(primes)-size] += 1
    return total, triples, marked, pair_counts


def verify():
    check_rectangle()
    (unweighted_lo, unweighted_hi), (i3_lo, i3_hi), (_, i4_hi) = receipts()
    raw, tagged = savings()
    factor = Q(8, 3)/DENOM
    new_band = (Q(6877, 3000)*i3_hi-Q(8, 3)*tagged)/DENOM
    old_whole = ratio_ceiling(short_block_credit())
    whole = old_whole-factor*raw
    four = Q(6877, 3000)*i4_hi/DENOM
    volume = triple_volume_upper()
    headroom = Q(3, 10)-(volume-i3_lo)/(1+volume)
    old_box_rate = factor*(1-Q(1404395, 10**7))
    outside_low = old_whole - factor/Q(2**32) - old_box_rate*unweighted_hi
    outside_high = old_whole - old_box_rate*unweighted_lo
    mark_limit = one_mark_ceiling()
    optimistic_cost = (old_box_rate-factor*mark_limit)*i3_lo
    if not (raw > Q(53, 100000) and tagged > Q(363, 10**6)
            and new_band < Q(1024, 10000) and whole < Q(62567, 100000)
            and four < Q(3245, 100000) and headroom > Q(584, 10000)
            and Q(4759, 10000) < outside_low < outside_high < Q(4762, 10000)
            and mark_limit < Q(15, 100) and optimistic_cost > Q(85, 1000)):
        raise ValueError("strip or whole-domain certificate failed")
    print(f"band integral interval [{float(i3_lo):.9f}, {float(i3_hi):.9f}]")
    print(f"extra unweighted credit >= {float(raw):.9f}; weighted >= {float(tagged):.9f}")
    print(f"band cost / M <= {float(new_band):.9f}; whole upper {float(whole):.9f}")
    print(f"four term / M <= {float(four):.9f}; odd-model headroom >= {float(headroom):.9f}")
    print(f"unchanged off-strip bound (a method cost) in ({float(outside_low):.9f},"
          f" {float(outside_high):.9f})")
    print(f"one-mark optimistic separate cost still >= {float(optimistic_cost):.9f} M")
    return new_band, whole, four


if __name__ == "__main__":
    if sys.argv[1:] == ["--example"]:
        print("N=18012930; M, T3, marked triples, squarefree short/long pair counts:",
              count_example())
    elif not sys.argv[1:]:
        verify()
    else:
        raise SystemExit("usage: fixed_strip_joint.py [--example]")
