"""Recompute finite identities from the integer and permutation definitions.
No files, third-party modules, network, randomness, or prior experimental data.
Run with py -3.14 -I -B verify.py (do not use -O).
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import permutations, product
from math import comb, factorial, fsum, gcd, isqrt, lcm, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

HOLDOUT = (210, 1006, 12288)
B = 10**36
PREC = 10**46


def ceil_div(a, b):
    return -(-a // b)


def show(q):
    return f"{float(q):.12g}"


@cache
def factors(x):
    # Full list with multiplicities, obtained by trial division.
    result = []
    d = 2
    while d*d <= x:
        while x % d == 0:
            x //= d
            result.append(d)
        d += 1
    if x > 1:
        result.append(x)
    return tuple(result)


@cache
def support(x):
    return frozenset(factors(x))


def prime(x):
    return len(factors(x)) == 1


def moebius(x):
    return (-1)**len(factors(x)) if len(factors(x)) == len(support(x)) else 0


def open_range(lo, hi):
    return range(lo.numerator // lo.denominator + 1,
                 ceil_div(hi.numerator, hi.denominator))


def unit_log(a, b):
    # log(a/b) = 2 atanh(z), 1 <= a/b <= 2.
    assert b <= a <= 2*b
    c, d = a-b, a+b
    x, y, lo, hi = c, d, 0, 0
    for i in range(56):
        num, den = 2*PREC*x, (2*i+1)*y
        lo += num // den
        hi += ceil_div(num, den)
        x, y = x*c*c, y*d*d
    hi += ceil_div(2*PREC*x*d*d, 113*y*(d*d-c*c))
    return lo, hi


@cache
def log_bound(n):
    k = n.bit_length()-1
    return tuple(k*t+v for t, v in zip(unit_log(2, 1), unit_log(n, 2**k)))


def expneg(lo, hi):
    # Input and output integer bounds in units 1/PREC.
    # Taylor through degree 60 gives the upper bound, degree 61 the lower.
    assert 0 <= lo <= hi <= 2*PREC
    a = b = lower = upper = PREC
    for i in range(1, 62):
        a = a*lo // (i*PREC)
        b = ceil_div(b*hi, i*PREC)
        if i % 2 == 0:
            lower += a
            upper += b
        else:
            lower -= b
            if i < 61:
                upper -= a
    assert lower <= upper
    return lower, upper


def exp_q(a, b):
    lo, hi = expneg(PREC*a//b, ceil_div(PREC*a, b))
    return Q(lo, PREC), Q(hi, PREC)


@cache
def u_bounds(n, p):
    # p=0 is a sentinel for exp(-1/2).
    v, w = log_bound(n)
    a, b = log_bound(p or n)
    lo, hi = expneg(PREC*a//(2*w), ceil_div(PREC*b, 2*v))
    l, h = lo*B//PREC, ceil_div(hi*B, PREC)
    assert 0 < l <= h < B and h-l <= 2
    return l, h


def constants():
    # The polynomial in the shifted convolution has two poles after
    # division by z*(z+1)^2. Verify the partial fractions by interpolation.
    for z in range(5):
        assert 16*(z+Q(1, 2))**4 == (
            16*z*z*(z+1)**2 + (z+1)**2 + 7*z*(z+1) - z)
        assert 4*(z+Q(1, 2))**2 == 4*z*z+4*z+1
    print("constants: enclosing endpoints displayed rounded; tests use exact ratios")
    table = defaultdict(list)
    for u, v, w, t, j, l, log15 in product(
            exp_q(1, 2), exp_q(1, 1), exp_q(2, 3),
            exp_q(1, 4), exp_q(1, 10), exp_q(2, 5),
            [Q(x, PREC) for x in unit_log(3, 2)]):
        k = 1-u
        c1, c2 = 1/(4*k*k), (1+6*v)/(16*k**4)
        aa, pa = 4/(1-2*v), 2/k
        rhs = (48*pa+aa)/625
        cap = 4*Q(24, 25)**2+rhs
        values = dict(k=k, C1=c1, C2=c2, AA=aa, PA=pa,
                      no_pair=rhs, no_BV=aa/25, full=cap, gap=c2-cap,
                      two_short=1/(64*(1-v)**2), one_short=1/(27*t*(1+u)),
                      K_cap=2*(1-4*k*k), K_loss=(2*k-Q(1, 2))**2,
                      R_cap=(2+Q(9, 2)*(1-w))**2/25,
                      positive=4*log15*(1-j)**8/k**2,
                      semi=((1-j)*(1-l)/k)**2)
        for key, value in values.items():
            table[key].append(value)
    for key, row in table.items():
        assert max(row)-min(row) < Q(1, 10**38)
        print(f"  {key}={show(min(row))}")
    for key, threshold in dict(two_short=".04", one_short=".04", K_cap=".762",
                               R_cap=".703", no_pair=".415", no_BV=".606",
                               full="4.100994").items():
        assert max(table[key]) < Q(threshold)
    for key, threshold in dict(K_loss=".0823", gap="4.262", positive=".00000007",
                               semi=".0063", C2="8.363207").items():
        assert min(table[key]) > Q(threshold)
    assert min(table["C2"])-max(table["full"]) > Q("4.262")
    old = Q(3, 2)*(Q("1.48035")*(1-Q(".6224708486"))-Q(".034768"))
    assert old > Q(".78616") and old*Q(".0126") > Q(".0099")
    print("  conditional old arithmetic", show(old), show(old*Q(".0126")))


@cache
def sf_divisors(x):
    # Divisor pairs, tested independently of the Euler product construction.
    return tuple(d for u in range(1, isqrt(x)+1) if x % u == 0
                 for d in {u, x//u} if moebius(d))


def crt_count(n, first, last, d, e):
    g = gcd(d, e)
    if n % g:
        return 0
    mod = e//g
    base = d * ((n//g)*pow(d//g, -1, mod) % mod)
    step = d*mod
    return (last-base)//step - (first-1-base)//step


def crt_rows(n, grid, maximum):
    pairs = Counter((a, b) for m in grid
                    for a in sf_divisors(m) for b in sf_divisors(n-m))
    for (a, b), count in pairs.items():
        assert count == crt_count(n, grid[0], grid[-1], a, b)
        assert n % gcd(a, b) == 0
    # Each p | r has three positions, including both divisors. Audit
    # even the classes with no representative in this particular window.
    rows = {}
    for r in range(1, maximum+1):
        if not moebius(r):
            continue
        ps = sorted(support(r))
        row = []
        for places in product((1, 2, 3), repeat=len(ps)):
            d = prod(p for p, side in zip(ps, places) if side & 1)
            e = prod(p for p, side in zip(ps, places) if side & 2)
            assert pairs[d, e] == crt_count(n, grid[0], grid[-1], d, e)
            if n % gcd(d, e) == 0:
                row.append((d, e))
        rows[r] = row
    return pairs, rows


def ratio_bounds(n, x):
    # Rigorous upper/lower enclosures for W/A. Pure powers are retained.
    u = [u_bounds(n, p) for p in sorted(support(x))]
    v = [u_bounds(n, p) for p in support(x) if p*p <= n]
    k0, k1 = u_bounds(n, 0)
    h = len(v)
    def at(i):
        return Q(prod(B-t[i] for t in u)**2 * B**(2+4*h),
                 (B-(k0, k1)[1-i])**2 * B**(2*len(u))
                 * prod(B**4-t[1-i]**4 for t in v))
    # For the upper end use the smaller u in f, larger u in a,
    # and larger exp(-1/2) in the normalization.
    return at(1), at(0)


def pointwise(n):
    grid = open_range(Q(n, 3), Q(2*n, 3))
    bounds = {m: ratio_bounds(n, m) for m in grid}
    exceptional = {m for m in grid if not prime(m) and len(support(m)) == 1}
    worst, good, zero, counter = (Q(0), 0), 0, 0, []
    for x in grid:
        y = n-x
        assert x+y == n and y in grid
        assert 0 < bounds[x][0] <= bounds[x][1]
        assert prime(x) == all(x % d for d in range(2, isqrt(x)+1))
        if prime(x):
            assert x*x > n and bounds[x][1] <= 1
        elif x not in exceptional:
            assert bounds[x][1] < Q(1, 25)
            worst = max(worst, (bounds[x][1], x))
        if prime(x) and prime(y):
            good += 1
        elif not {x, y} & exceptional:
            assert bounds[x][1]*bounds[y][1] < Q(1, 25)
            zero += 1
        elif bounds[x][0]*bounds[y][0] > Q(1, 25):
            counter.append(x)
    print(f"N={n} central points={len(grid)} ordered_PP={good} "
          f"midpoint_prime={prime(n//2)} pure_powers={len(exceptional)} "
          f"nonPP_checked={zero} max_upper_W/A={show(worst[0])}@{worst[1]} "
          f"failure_if_powers_kept={len(counter)}")
    if n == 20:
        assert 9 in counter and prime(11)
        print("  injected 9+11, lower WW/AA =", show(bounds[9][0]*bounds[11][0]))


def integer_split(n, low, high):
    grid = open_range(n*low, n*high)
    width = n*(high-low)
    assert abs(len(grid)-width) <= 1
    # In these finite samples the nominal asymptotic cutoff is <1.
    assert log_bound(n)[0]**10 > n*PREC**10
    cuts = (0, 1, 2, isqrt(n), n//3, n)
    pairs, rows = crt_rows(n, grid, max(cuts))
    amax = max(len(support(x)) for x in range(1, n+1))
    print(f"  open ({low},{high}) points={len(grid)} pairs={len(pairs)} "
          f"CRT_cells={sum(map(len, rows.values()))} terms={sum(pairs.values())}")
    for j in (1, 2):
        scale = B**j
        norm = (B-u_bounds(n, 0)[0])**(2*j)*scale**(2*amax-2)
        assert B-u_bounds(n, 0)[1] > B//3

        def theta(p):
            u = u_bounds(n, p)[0]
            return u if j == 1 else u*(2*B-u)

        @cache
        def weight(d):
            return (moebius(d) * prod(theta(p) for p in support(d))
                    * scale**(amax-len(support(d))))

        def euler(x):
            return (prod(B-u_bounds(n, p)[0] for p in support(x))**j
                    * scale**(amax-len(support(x))))

        direct = sum(euler(m)*euler(n-m) for m in grid)
        hist = Counter()
        for (a, b), count in pairs.items():
            hist[lcm(a, b)] += count*weight(a)*weight(b)
        assert direct == sum(hist.values())
        main, error = {}, {}
        for r, cells in rows.items():
            merged = (prod(-2*theta(p)*scale + (n % p == 0)*theta(p)**2
                           for p in support(r))*scale**(2*(amax-len(support(r)))))
            actual = sum(weight(a)*weight(b)*pairs[a, b] for a, b in cells)
            assert merged == sum(weight(a)*weight(b) for a, b in cells)
            assert actual == hist[r]
            main[r] = width*merged/r
            error[r] = actual-main[r]
            assert abs(error[r]) <= 3**len(support(r))*scale**(2*amax)
        # Summation of uniform derivative bounds in the normalized products.
        budget = Q((648*amax+1944)*sum(pairs.values()), B)
        assert budget < Q(1, 10**25)
        print(f"    j={j} Euler={show(Q(direct, norm))} raw_split_error<={show(budget)}")
        for cut in cuts:
            lo = sum(hist[r] for r in rows if r <= cut)
            hi = sum(v for r, v in hist.items() if r > cut)
            assert lo + hi == direct
            # Display rounded numbers only. The per-r error test is rational.
            density = fsum(float(v/norm) for r, v in main.items() if r <= cut)
            print(f"      D={cut} low={show(Q(lo, norm))} "
                  f"high={show(Q(hi, norm))} density={density:.10g}")
        if n == 210 and low == Q(1, 3):
            assert hist[2] != 0 and pairs[2, 2] != 0
            wrong = sum(count*weight(a)*weight(b) for (a, b), count in pairs.items()
                        if a*b <= 2)
            right = hist[1]+hist[2]
            assert wrong != right
            print("      injected de in place of lcm, missing low mass",
                  show(Q(right-wrong, norm)))
            assert crt_count(n, grid[0], grid[-1], 11, 11) == 0


def valuation(x, p, cap):
    i = 0
    while i < cap and x % p == 0:
        i += 1
        x //= p
    return i


def local_weight(p, k, i, j):
    a = Q(p-1, p)
    if i == j < k:
        return p**i/a
    if i == j == k:
        return p**k*(1-Q(2, p))/a**2
    if min(i, j) == k:
        return p**k/a
    return Q(0)


def local_tables(n):
    entries = tests = 0
    for p in (2, 3, 5, 7, 11):
        k = factors(n).count(p)
        t = k+3
        size = p**t
        actual = Counter((valuation(x, p, t), valuation(n-x, p, t))
                         for x in range(size))
        indices = range(t+1)
        mass = [Q(p-1, p**(i+1)) if i < t else Q(1, size) for i in indices]
        assert sum(mass) == 1
        base = local_weight(p, k, 0, 0)
        def w(i, j):
            return local_weight(p, k, i, j)/base if min(i, j) >= 0 else 0
        for i in indices:
            for j in indices:
                entries += 1
                assert Q(actual[i, j], size) == mass[i]*mass[j]*base*w(i, j)
                diff = w(i, j)-w(i-1, j)-w(i, j-1)+w(i-1, j-1)
                if k == 0:
                    fixed = {(0, 0): 1, (1, 0): Q(1, p-2), (0, 1): Q(1, p-2),
                             (1, 1): -Q(p, p-2)}
                    assert diff == fixed.get((i, j), 0)
                elif max(i, j) > k+1:
                    assert diff == 0
            for r in indices:
                phi = 1 if r <= k else p**(r-k-1)*(p-1)
                cond = Q(sum(actual[i, j] for j in indices if j >= r), size)/mass[i]
                assert cond == Q(int(min(i, r) == min(k, r)), phi)
                tests += 1
        for a, b in product(range(3), repeat=2):
            count = sum(v for (i, j), v in actual.items() if a <= i < 2 and b <= j < 2)
            predicted = ((p*p-2+(k >= 2)) if a == b == 0 else
                         (p-1-(k == 1)) if max(a, b) <= 1 and min(a, b) <= k else 0)
            assert count*p*p == size*predicted
    # Independent simultaneous CRT over p^2 for p=2,3,5 with no square omitted.
    mod = 2**2 * 3**2 * 5**2
    tests_crt = 0
    for d, e in product(range(1, 31), repeat=2):
        if mod % d or mod % e:
            continue
        xs = [x for x in range(0, mod, d) if (n-x) % e == 0]
        sf = sum(all(x % (p*p) and (n-x) % (p*p) for p in (2, 3, 5)) for x in xs)
        compat = int(n % gcd(d, e) == 0)
        assert len(xs) == compat*mod//lcm(d, e)
        assert sf == compat*moebius(d)**2*moebius(e)**2*prod(
            p*p-2+(n % (p*p) == 0) if d*e % p else p-1-(factors(n).count(p) == 1)
            for p in (2, 3, 5))
        tests_crt += 1
    print(f"  joint local cells={entries} conditional={tests} squarefree=45 "
          f"CRT900={tests_crt} v2={factors(n).count(2)}")


def joint_small(n, cells, y, expect_valid):
    # A finite exercise of the scalar correction with rational 0/1 F.
    # All nontrivial entries have the same omitted positive factor S/H.
    grid = open_range(Q(n, 3), Q(2*n, 3))
    blocks = defaultdict(list)
    for m in grid:
        i, rem = divmod((3*m-n)*cells, n)
        if not rem and 2*m > n:
            i -= 1
        blocks[i].append(m)
    assert all([n-m for m in reversed(xs)] == blocks[cells-1-i]
               for i, xs in blocks.items())
    # Group by (prime, Mobius, Liouville, F) only after checking every pair.
    def state(m):
        return (prime(m), moebius(m), (-1)**len(factors(m)), min(support(m)) > y)
    @cache
    def weight(p, i, j):
        k = factors(n).count(p)
        return local_weight(p, k, i, j)/local_weight(p, k, 0, 0)
    table = defaultdict(Q)
    off = 0
    for i, xs in blocks.items():
        for m, t in product(xs, blocks[cells-1-i]):
            if not moebius(m) or not moebius(t):
                continue  # correction identically zero here
            val = prod(weight(p, int(m % p == 0), int(t % p == 0))
                       for p in support(m) | support(t))
            assert val >= 0
            if val:
                off += m+t != n
                table[state(m), state(t)] += val
    assert all(val == table[b, a] for (a, b), val in list(table.items()))
    aa, ab, bb, pa, pb = [sum(v for (a, b), v in table.items() if test(a, b))
                        for test in (lambda a, b: a[3] and b[3],
                                     lambda a, b: a[3] and not b[3],
                                     lambda a, b: not a[3] and not b[3],
                                     lambda a, b: a[0] and b[3],
                                     lambda a, b: a[0] and not b[3])]
    assert pb > 0 and bb > 0
    alpha = pa/pb
    beta = (2*alpha*ab-aa)/bb
    assert (alpha <= 1 and abs(beta) <= 1) == expect_valid and off > 0
    negative = 0
    residual = [Q(0)]*3
    pp = bad_unbalanced = Q(0)
    for (a, b), mass in table.items():
        coef = 1 if a[3] and b[3] else -alpha if a[3] or b[3] else beta
        delta = -a[1]*b[1]*coef*mass
        negative += delta+mass < 0
        if a[0] and b[0]:
            pp += mass
            assert delta+mass == 0
        for i, value in enumerate((a[0]*b[1], a[1]*b[1], a[2]*b[2])):
            residual[i] += delta*value
        bad_unbalanced -= a[1]**2*b[1]**2*a[3]*b[3]*mass
    assert not any(residual) and pp > 0 and bad_unbalanced != 0
    assert (negative == 0) == expect_valid
    print(f"joint scalar toy N={n} bins={cells} y={y} alpha={show(alpha)} "
          f"beta={show(beta)} off_line={off} PP>0->0 exact_deltas=0,0,0 "
          f"negative_groups={negative} "
          "injected_no_correction=detected")


def cycle_type(perm):
    used, out = set(), []
    for i in range(len(perm)):
        if i in used:
            continue
        length = 0
        while i not in used:
            used.add(i)
            i = perm[i]
            length += 1
        out.append(length)
    return tuple(sorted(out))


def brute_perm(n):
    types = Counter(cycle_type(perm) for perm in permutations(range(n)))
    denom = factorial(n)
    q, b = Q(3, 4), n//3
    u, uq = Counter(), Counter()
    types_data = {}
    k_avg = r_avg = 0
    for c, count in types.items():
        sign = (-1)**len(c)
        p = int(len(c) == 1)
        prob = Q(count, denom)
        qd = Counter()
        choices = {}
        for mask in range(1 << len(c)):
            chosen = tuple(x for i, x in enumerate(c) if mask >> i & 1)
            d = sum(chosen)
            choices[mask] = d
            qd[d] += (-1)**len(chosen)
            u[chosen] += count*sign
            uq[chosen] += count*sign*(n-c.count(1))
        U = sum(Q(n-2*d, 2*n)*qd[d] for d in range((n+1)//2))
        assert U*(1-sign) == p
        for r in range(1, n-1):
            a = sum(Q(n-r-j, n)*qd[j] for j in range(n-r))
            h = sign*sum(Q(r-j, n)*qd[j] for j in range(r))
            assert a-h == p
        # Enumerate actual marked sets instead of expanding H^2.
        R = 0
        for mask in choices:
            chance = prod(q**j if mask >> i & 1 else 1-q**j for i, j in enumerate(c))
            sub, H = mask, 0
            while True:
                H += (-1)**sub.bit_count()*max(b-choices[sub], 0)
                if not sub:
                    break
                sub = (sub-1) & mask
            R += chance*Q(H*H, b*b)
        assert R >= prod(1-q**j for j in c if 2*j <= n)
        r_avg += prob*R
        k_avg += prob*prod(1-q**j for j in c)
        types_data[c] = (n*prob, sign, p, U, U*sign)
    assert k_avg == 1-q
    assert b*b*r_avg == sum(q**j*(1+(b-1-j)*(1-q))**2 for j in range(b))
    assert all(not v for a, v in u.items() if sum(a) <= n-2)
    assert all(not v for a, v in uq.items() if sum(a) <= n-3)
    assert Q(n*u[n-1,], denom) == Q(n, n-1)
    if n >= 4:
        assert uq[n-2,] != 0
    stats = Counter()
    for (w, s, p, f, z), (v, t, r, g, y) in product(types_data.values(), repeat=2):
        weight = w*v*(1-s*t)
        assert weight >= 0
        for name, val in zip(("UU", "PU", "UP", "PP", "ZZ", "ss"),
                             (f*g, p*g, f*r, p*r, z*y, s*t)):
            stats[name] += weight*val
    assert stats == dict(UU=1, PU=1, UP=1, PP=0, ZZ=-1, ss=-n*n)
    print(f"S{n} permutations={denom} types={len(types)} "
          f"last_blind={n-2} rest_one={Q(n*u[n-1,], denom)} "
          f"nE_R(q=3/4)={n*r_avg} ss={stats['ss']}")


def centered_perm(n):
    # Sum over the number of fixed points only. The signed sum over
    # derangements on t points is (-1)^t det(J-I) = 1-t, including t=0.
    fac = [factorial(i) for i in range(n+1)]
    der = [1, 0]
    for i in range(2, n+1):
        der.append((i-1)*(der[-1]+der[-2]))
    def numerator(j):
        t = n+1-2*j
        return (4*t**3-3*t*(n-1)**2)**2
    a_num = sum(comb(n, j)*der[n-j]*numerator(j) for j in range(n+1))
    a_den = fac[n]*numerator(0)
    mean = Q(a_num, a_den)
    assert 0 < mean < Q(1, 2)
    f = [fac[n]*numerator(j)-a_num for j in range(n+1)]
    fd = a_den-a_num
    assert f[0] == fd and max(map(abs, f)) <= fd
    # Counts of mark types with no singleton, split by their total size.
    parts = [1]+[0]*n
    for w in range(2, n+1):
        for l in range(w, n+1):
            parts[l] += parts[l-w]
    def transport(l, a):
        r = n-l
        signed = sum(comb(r, j)*(-1)**j*(1-r+j)*f[a+j] for j in range(r+1))
        ordinary = sum(comb(r, j)*der[r-j]*f[a+j] for j in range(r+1))
        return Q(n*signed, fd*fac[r]), Q(n*ordinary, fd*fac[r])
    shapes = blind = 0
    # For each mark m of length l with a singletons, multiply transport
    # by s_m/z_m for u_m and 1/z_m for v_m.
    hq, hsq = Counter(), Counter()
    for l in range(n+1):
        for a in range(l+1):
            t = l-a
            if not parts[t]:
                continue
            raw_u, raw_v = transport(l, a)
            shapes += parts[t]
            if l <= n-8:
                assert raw_u == 0
                blind += parts[t]
            hq[l] += raw_u*Q(der[t], fac[t]*fac[a])
            hsq[l] += raw_v*Q((-1)**a*(1-t), fac[t]*fac[a])
    assert shapes == sum(sum(parts[:i+1]) for i in range(n+1))
    assert all(hsq[d] == hq[n-d] for d in range(n+1))
    assert hsq[0] == 0 and all(not hsq[d] for d in range(8, n+1))
    edge = -transport(n-7, 0)[0]/(n-7)
    signed_single = transport(1, 1)[1]
    t6, t7 = (sum(Q(d, n)*hsq[d] for d in range(1, r+1)) for r in (6, 7))
    assert edge and signed_single and t7 == -1 and t6 != -1
    uh = sum(Q(n-2*d, 2*n)*hq[d] for d in range((n+1)//2))
    assert uh == 0
    expected = {
        23: (684, Q(1552153, 3266568), Q(23, 3428830),
             -Q(53070131, 3428830), -Q(1714359, 1714415)),
        25: (1212, Q(305537, 628849), Q(25, 5819616),
             -Q(2775375, 161656), -Q(323305, 323312))
    }
    assert (blind, mean, edge, signed_single, t6) == expected[n]
    print(f"S{n} centered total_mark_types={shapes} blind={blind} "
          f"EX={mean} edge={edge} v1={signed_single} hT6={t6} hT7={t7}")


def minimal():
    # I=(8/3,16/3) consists of 3,4,5. The pair (4,4) is counted once.
    assert list(open_range(Q(8, 3), Q(16, 3))) == [3, 4, 5]
    for j in (1, 2):
        t = {p: 1-(1-Q(u_bounds(8, p)[0], B))**j for p in (2, 3, 5)}
        low = 2+(1-t[2])**2
        high = 2*((1-t[3])*(1-t[5])-1)
        raw = Counter()
        for x in (3, 4, 5):
            for d, e in product(sf_divisors(x), sf_divisors(8-x)):
                raw[lcm(d, e) <= 2] += moebius(d)*moebius(e)*prod(
                    t[p] for p in factors(d)+factors(e))
        assert (low, high) == (raw[True], raw[False])
    bad = []
    for n in range(6, 21, 2):
        for x in open_range(Q(n, 3), Q(2*n, 3)):
            if prime(x) or len(support(x)) != 1:
                continue
            if ratio_bounds(n, x)[0]*ratio_bounds(n, n-x)[0] > Q(1, 25):
                bad.append((n, x, n-x))
    assert bad[0] == (8, 4, 4)
    single = next(case for case in bad if prime(case[2]))
    assert single == (14, 9, 5)
    print(f"minimum N>=6 injected pure powers={bad[0]}, opposite prime={single}")


def log_split(n):
    # Compare integer coefficient vectors of prime logarithms.
    sf = skipped = 0
    for x in open_range(Q(n, 3), Q(2*n, 3)):
        mu = moebius(x)
        if not mu:
            skipped += 1
            continue
        sf += 1
        for a, b in ((1, 2), (1, 3), (2, 5)):
            for p in support(x):
                v, t, u, h = 0, 0, 0, 0
                for d in sf_divisors(x):
                    c = int(d % p == 0)
                    if d**b < x**(b-a):
                        v += moebius(d)*(1-c)
                        u += moebius(d)*(b-a-b*c)
                    if d**b <= x**a:
                        t += moebius(d)*c
                        h += moebius(d)*(a-b*c)
                assert v+mu*t == prime(x)
                assert u-mu*h == b*prime(x)
    print(f"  integer log identities squarefree={sf} trivial_nonsquarefree={skipped}")


def selberg(n):
    D = min(13, isqrt(n))
    for j in (1, 2):
        g = {}
        for p in range(2, D+1):
            if not prime(p):
                continue
            z = Q(u_bounds(n, p)[0], B)**4
            # One source side is conditioned on a reduced class when j=1.
            if j == 1:
                value = sum((z for x in range(1, p) if (n-x) % p == 0), Q(0))/(p-1)
                assert value == (z/(p-1) if n % p else 0)
            else:
                value = sum(1-(1-z)**((x == 0)+((n-x) % p == 0))
                            for x in range(p))/p
                assert value == (2*z-(n % p == 0)*z*z)/p
            if value:
                g[p] = value
        ds = [d for d in range(1, D+1) if moebius(d) and all(p in g for p in support(d))]
        hs = {d: prod((g[p]/(1-g[p]) for p in support(d)), start=Q(1)) for d in ds}
        G = sum(hs.values())
        wt = {d: moebius(d)*sum(hs[e] for e in ds if d*e <= D and gcd(d, e) == 1)
              / G / prod(1-g[p] for p in support(d)) for d in ds}
        assert wt[1] == 1 and max(map(abs, wt.values())) <= 1
        form = sum(wt[d]*wt[e]*prod(g[p] for p in support(d) | support(e))
                   for d, e in product(ds, repeat=2))
        assert form*G == 1
        print(f"  Selberg toy D={D} j={j} eligible={len(ds)} form_times_G=1")


def transport_cells(n, lo, hi):
    grid = open_range(Q(n, 3), Q(2*n, 3))
    odd = [m for m in grid if m % 2]
    pi = {x for x in odd if prime(x)}
    ref = sum(n-p in pi for p in pi)
    c = prod(Q(p-1, p) for p in range(lo+1, hi+1) if prime(p))
    F = (0, -c/(1-c), 1)
    pp, rows = Q(0), []
    for u in (1, 3):
        cell = [m for m in odd if m % 4 == u]
        counts = Counter((moebius(x), (min(support(x)) > lo)+(min(support(x)) > hi))
                         for x in cell)
        assert all((n-x) % 4 == u for x in cell)
        alpha = {s: sum(F[i]*counts[s, i] for i in range(3))/counts[s, 0]
                 for s in (-1, 1)}
        h = {(s, i): s*(F[i] if i else -alpha.get(s, 0)) for s, i in counts}
        assert all(not sum(v*counts[a, i] for (a, i), v in h.items() if a == s)
                   for s in (-1, 0, 1))
        assert h[-1, 2] == -1 and all(m > hi for m in pi)
        peak = max(map(abs, h.values()))
        # The diagonal detects failure of nonnegativity for E*=E.
        assert (1-peak**2 >= 0) == (lo == 13)
        pcount = len(pi.intersection(cell))
        pp += Q(pcount*pcount, len(cell))
        rows.append((len(cell), pcount, show(peak)))
    assert (ref, pp) == {
        100006: (400, Q(4380540971, 7716358)),
        100042: (361, Q(821113371, 1447859))
    }[n]
    print(f"attack X={n} band=({lo},{hi}] cells(size,prime,max_abs_h)={rows} "
          f"reflection_PP={ref} K0_PP={pp} K1_PP=0 nonnegative={lo == 13}")


def envelope_constants():
    from math import comb, factorial
    # Independently integrate the deficit after substituting x = (j/4) t.
    bounds = {}
    for j in (1, 2):
        t = Q(j, 4)
        integral = 16 * j * t**2 * sum(
            (-t)**a * comb(2, a) * Q(factorial(a+1)*factorial(j), factorial(a+j+2))
            for a in range(3))
        assert integral == (Q(41, 320) if j == 1 else Q(13, 30))
        bounds[j] = factorial(j) / (t**j * (1-integral))
    cap = (126*bounds[1] + bounds[2]) / 4096
    assert cap == Q(19505, 134912) < Q(144576, 1000000)
    # Elementary rational enclosures; tanh(1/8) uses exp(1/4).
    def enclosure(x):
        s = sum(x**i / factorial(i) for i in range(17))
        return s, s + x**17 / factorial(17) / (1-x/18)
    el, eh = enclosure(Q(1))
    ul, uh = enclosure(Q(1, 4))
    assert 6*(uh-1)/(uh+1) < (1-1/el**2)**2
    def diff(x):
        return (40/(1-1/x)+16/(1-3/x**2))/36
    assert Q(25059, 10000) < diff(eh) < diff(el) < Q(2506, 1000)
    # Bernstein coefficients on each half of [0,1/2] prove nonnegativity.
    # The i-th degree-three coefficient of g(a+bt) uses binom(i,k)/binom(3,k).
    for j in range(2):
        a, b = Q(j, 4), Q(1, 4)
        coeffs = [1-a-12*a*a+24*a**3, (-1-24*a+72*a*a)*b,
                  (-12+72*a)*b*b, 24*b**3]
        values = [sum(coeffs[k]*Q(comb(i,k),comb(3,k)) for k in range(i+1))
                  for i in range(4)]
        assert min(values) >= 0, values
    # One distinct prime power does not satisfy the claimed composite comparison.
    assert Q(1, 8) < 1/(uh+1)
    print(f"envelope P,Y={bounds[1]} Y,Y={bounds[2]} cap={cap} "
          f"T_bound<{float(diff(el)):.9f}+1e-9")


def envelope_points(limit):
    from math import log, expm1, prod
    import array
    cutoff = (2*limit-1)//3
    small = array.array('I', [0]) * (cutoff+1)
    for p in range(2, cutoff+1):
        if not small[p]:
            for multiple in range(p, cutoff+1, p):
                small[multiple] = p
    count = pure = pp = 0
    csum = square = aa = 0.
    k = -expm1(-.5)
    L = log(limit)
    def evaluate(n):
        nonlocal count, pure
        count += 1
        z, x, y, u, distinct = n, 1., 1., 1., 0
        while z != 1:
            p = small[z]
            distinct += 1
            while z % p == 0:
                z //= p
            t = log(p)/L
            x *= -expm1(-t/2)
            if p*p <= limit:
                y *= 4*t*(1-t)
                u *= -expm1(-4*t)
        x /= k
        if distinct > 1:
            assert x <= y/8 + 2e-14 and x <= u/6 + 2e-14
        elif small[n] != n:
            pure += 1
        return x, small[n] == n
    for a in range(limit//3+1, limit//2+1):
        b = limit-a
        left, p = evaluate(a)
        right, q = (left, p) if a == b else evaluate(b)
        mult = 1 if a == b else 2
        value = left*right
        aa += mult*value
        square += mult*value*value
        if p and q:
            pp += mult
        else:
            csum += mult*value*value
    assert count == cutoff - limit//3
    assert aa >= square >= csum >= 0
    print(f"envelope finite N={limit} points={count} powers={pure} PP={pp} "
          f"AA={aa:.8f} WW={square:.8f} WW_others={csum:.8f}")


def run():
    envelope_constants()
    for limit in (210, 1006, 12288, 90090, 2000002):
        envelope_points(limit)
    constants()
    for n in range(3, 10):
        brute_perm(n)
    for n in (23, 25):
        centered_perm(n)
    minimal()
    pointwise(20)
    for n in HOLDOUT:
        pointwise(n)
        local_tables(n)
        log_split(n)
        selberg(n)
        for low, high in ((Q(1, 3), Q(2, 3)), (Q(3, 8), Q(9, 16))):
            integer_split(n, low, high)
    for args in ((1006, 3, 13, True), (1006, 7, 13, False),
                 (12288, 199, 19, True), (12288, 129, 13, False)):
        joint_small(*args)
    for args in ((100006, 13, 521), (100042, 13, 521), (100006, 3, 53)):
        transport_cells(*args)
    print("PASS finite identities and expected failures only")


if __name__ == "__main__":
    run()
