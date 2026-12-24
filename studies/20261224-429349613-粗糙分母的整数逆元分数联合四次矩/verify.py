"""Independent finite checks for the integer fourth-moment and divisor-label notes.

Requires Python 3.14 with only its standard library. No input files or network.
All modular frequencies represent ordinary integer rational phases.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import ceil, comb, exp, factorial, floor, fsum, gcd, isqrt, lcm, log, prod
import cmath
import math
import sys


def check(ok, *context):
    if not ok:
        raise AssertionError(context)


def compare(a, b, *context):
    check(a == b, *context, a, b)


faults = []


def trap(name, original, broken):
    """Run a deliberately mutated formula through the equality checker."""
    try:
        compare(original, broken, name)
    except AssertionError:
        faults.append(name)
        return
    raise RuntimeError("undetected fault: " + name)


@cache
def factors(n):
    check(n > 0, "factor domain", n)
    out = []
    p = 2
    while p * p <= n:
        while n % p == 0:
            n //= p
            out.append(p)
        p += 1 if p == 2 else 2
    if n > 1:
        out.append(n)
    return tuple(out)


@cache
def primes(n):
    return frozenset(factors(n))


def divisors(n):
    out = [1]
    for p, k in Counter(factors(n)).items():
        out = [a * p**j for a in out for j in range(k + 1)]
    return out


def mu(n):
    k = len(factors(n))
    return (-1)**k if k == len(primes(n)) else 0


def rough(n):
    return all(p > 10 for p in factors(n)) and mu(n) != 0


def ram(q, n):
    # Local definition from subtracting nonunits at each prime power.
    c = 1
    for p, k in Counter(factors(q)).items():
        h = p**(k - 1)
        if n % h:
            return 0
        c *= h * (p - 1 if n % (p * h) == 0 else -1)
    return c


def units(q):
    return [w for w in range(q) if gcd(q, w) == 1]


def root(k, q):
    return cmath.exp(2j * math.pi * ((k % q) / q))


def polar(a):
    return f"{a.real:+.10f}{a.imag:+.10f}i"


def atan_recip(x):
    # Alternating series bracketing arctan(1/x) at adjacent partial sums.
    s = sum(F((-1)**i, (2*i+1)*x**(2*i+1)) for i in range(36))
    return s, s + F(1, 73*x**73)


a0, a1 = atan_recip(5)
b0, b1 = atan_recip(239)
SCALE = 10**45
PL = F(floor((16*a0-4*b1)*SCALE), SCALE)
PH = F(ceil((16*a1-4*b0)*SCALE), SCALE)


def down(x):
    return F(floor(x*SCALE), SCALE)


def up(x):
    return F(ceil(x*SCALE), SCALE)


def eneg(x):
    """Rigorous bounds via positive exp series and outward squaring."""
    check(x >= 0)
    k = 0
    while x > F(1, 2):
        x /= 2
        k += 1
    y = sum(x**j / factorial(j) for j in range(25))
    lo, hi = down(1 / (y + 2*x**25/factorial(25))), up(1/y)
    for _ in range(k):
        lo, hi = down(lo*lo), up(hi*hi)
    return lo, hi


@cache
def log_unit(x):
    check(1 <= x <= 2)
    y = (x-1)/(x+1)
    t = 2*sum(y**(2*k+1)/(2*k+1) for k in range(31))
    return down(t), up(t + 2*y**63 / (63*(1-y*y)))


def log_positive(x):
    check(x >= 1)
    k = 0
    while x > 2:
        x /= 2
        k += 1
    a, b = log_unit(x)
    c, d = log_unit(F(2))
    return a + k*c, b + k*d


@cache
def kernel_bounds(v):
    if not v:
        return F(1), F(1)
    r, s = eneg(2*PH*v)[0], eneg(2*PL*v)[1]
    lo, hi = down(1/(PH*v)-2*s/(1-s)), up(1/(PL*v)-2*r/(1-r))
    check(0 < lo <= hi < 1, "G", v, lo, hi)
    check(-1/(PH*v*v) + 4*PH*s/(1-s)**2 < 0, "G'", v)
    check(2/(PH*v**3) - 8*PH**2*s*(1+s)/(1-s)**3 > 0, "G''", v)
    return lo, hi


def inverse_bounds(a, b, count=256):
    """Y=1, a=2*pi*lambda and b=2*pi*t. Logarithmic finite differences."""
    def h(x):
        return x/(x*x+b*b)
    z = 1 + a*count
    lo, hi = log_positive((z*z+b*b)/(1+b*b))
    terms = [h(1+a*n) for n in range(1, count+1)]
    tail = 2*h(z) - a*(z*z-b*b)/(3*(z*z+b*b)**2)
    rem = a**3/(30*z**4)
    return (2*lo/a - 4*sum(map(up, terms)) + tail - rem,
            2*hi/a - 4*sum(map(down, terms)) + tail + rem)


def gc(z, v):
    x = math.pi * cmath.exp(z) * v
    if abs(x) < .01:
        return 1 - x/3 + x**3/45 - 2*x**5/945 + x**7/4725
    r = cmath.exp(-2*x)
    return 1/x - 2*r/(1-r)


def complex_inverse(z, lam, b):
    a = 2*math.pi*lam*cmath.exp(z)
    n = 2048
    def primitive(p):
        s = p+n*a
        return (2/a*cmath.log(s/p) - 2*sum(1/(p+k*a) for k in range(1,n+1))
                + 1/s - a/(6*s*s))
    by_log = primitive(1+1j*b) + primitive(1-1j*b)
    # Independent Simpson integration in the original continuous frequency.
    n = 32768
    dx = 32/n
    def term(j):
        x = j*dx
        weight = 1 if j in (0, n) else 4 if j%2 else 2
        return weight * gc(z, lam*x) * exp(-x) * math.cos(b*x)
    quad = 2*dx/3*sum(term(j) for j in range(n+1))
    return abs(by_log-quad)


def certified_psd(bounds):
    # Subtract a diagonal error budget, then use fraction-free elimination.
    n = len(bounds)
    row = [floor(l*SCALE) for l,_ in bounds]
    cost = n * max(ceil(h*SCALE)-row[i] for i,(_,h) in enumerate(bounds))
    t = [[row[abs(i-j)] - cost*(i==j) for j in range(n)] for i in range(n)]
    prev = 1
    for i in range(n):
        pivot = t[i][i]
        check(pivot > 0, "Toeplitz pivot", i)
        for j in range(i+1,n):
            for k in range(i+1,n):
                t[j][k], rem = divmod(pivot*t[j][k] - t[j][i]*t[i][k],prev)
                check(not rem, "Bareiss")
        prev = pivot


def continuous():
    # Strict finite convexity implies a positive mixture of triangle kernels.
    grids = 0
    for step, lam in product([F(1,16), F(1,3), F(3)], [F(1,32), F(1,2), F(1), F(8)]):
        for sub in ([0, F(1,8)] if lam <= 1 else [0]):
            bounds = []
            for i in range(25):
                a, b = kernel_bounds(lam*step*i)
                c, d = eneg(step*i)
                bounds.append((min((a-sub)*c,(a-sub)*d), max((b-sub)*c,(b-sub)*d)))
            if sub:
                certified_psd(bounds)
                grids += 1
                continue
            check(bounds[-1][0] > 0 and bounds[-2][0] > bounds[-1][1])
            for i in range(1,24):
                check(bounds[i-1][0]+bounds[i+1][0] > 2*bounds[i][1],
                      "triangle", lam, step, sub, i)
            grids += 1
    tests = 0
    low, high, gap = 99., 0., 0.
    for a, b in product(map(F, ["1/16", "1/3", 1, 3, 6, 25, 60]),
                        map(F, [0, "1/7", 1, 4, 8, 32])):
        lo, hi = inverse_bounds(a,b)
        phi = 2/(1+b*b)
        check(0 < lo <= hi, "inverse sign", a,b)
        if a <= 6:
            check(lo > phi/8, "inverse ratio", a,b)
            check(max(abs(lo-phi), abs(hi-phi)) < (4*a/(2*PH))*phi,
                  "dual loss", a,b)
            low = min(low,float(lo/phi))
            high = max(high,float(hi/phi))
        gap = max(gap,float(hi-lo))
        tests += 1
    err = max(complex_inverse(z,r,b) for z,r,b in
              product([.125, -.125, .125j, -.125j], [.03125,1,4], [0,1,4]))
    check(err < 1e-8, "complex inverse", err)
    # Taylor coefficients from a circle, powers split into individual rows.
    A = 1000
    aa = (1009,1013,1019,1021)
    u = [log(a/A) for a in aa]
    f = F(prod(aa),A**4)
    z = log(float(f))
    check(0 < z < 1/8)
    err_split = 0.
    for v in [.01, .3, 2, 16]:
        theta = [root(j,128)/8 for j in range(128)]
        coeff = [sum(gc(t,v)/t**k for t in theta)/len(theta) for k in range(19)]
        val = 0j
        for k,c in enumerate(coeff):
            p = 0
            for i in range(k+1):
                for j in range(k-i+1):
                    for l in range(k-i-j+1):
                        m = k-i-j-l
                        p += (comb(k,i)*comb(k-i,j)*comb(k-i-j,l)
                              *u[0]**i*u[1]**j*u[2]**l*u[3]**m)
            val += c*p
        err_split = max(err_split,abs(val-gc(0,v*float(f))))
    check(err_split < 1e-10, "split Taylor", err_split)
    try:
        certified_psd([(F(0),F(0))]+bounds[1:])
    except AssertionError as ex:
        check(ex.args[0][0]=="Toeplitz pivot")
        faults.append("G(0) set to 0 in finite PSD test")
    else:
        raise RuntimeError("zero diagonal went undetected")
    # The unscaled Y/(pi*(Y^2+t^2)) has transform exp(-2*pi*Y*abs(xi)).
    trap("wrong Cauchy scale at Y=xi=1", True, abs(exp(-1)-exp(-2*math.pi))<1e-8)
    print(f"kernel rational points={kernel_bounds.cache_info().currsize} finite_grids={grids} (12 convex + 9 PSD)"
          f" inverse_intervals={tests} max_width={gap:.3g} ratio_small_lambda=[{low:.6f},{high:.6f}]")
    print(f"kernel floating complex_inverse=36 max_diff={err:.3g} Taylor_split=4 max_diff={err_split:.3g}")


# Exact scaled enclosures of pi*W(q/b), via the partial-fraction definition.
RATE = 10**21
P2 = floor(RATE*PL**2/3), ceil(RATE*PH**2/3)
P4 = floor(RATE*PL**4/45), ceil(RATE*PH**4/45)
P6H = ceil(RATE*2*PH**6/945)


@cache
def pw(q, b):
    n, d = b.numerator, b.denominator*q
    if q < 128 or d < 10*n:
        # Integral comparison for the tail after the first M fractions.
        m = 1536
        num = RATE*2*n*d
        nn, dd = n*n, d*d
        a = sum(num//(dd*i*i+nn) for i in range(1,m+1))
        u = F(n,d)
        low = 2*u*(F(1,m+1)-u*u/(3*m**3))
        high = 2*u/m
        return a+floor(RATE*low), a+m+ceil(RATE*high)
    # 1-t <= 1/(1+t) <= 1-t+t², t=(u/k)^2. Sum zeta(2), zeta(4), zeta(6).
    return (P2[0]*n//d - P4[1]*n**3//d**3 - 1,
            P2[1]*n//d + 1 - P4[0]*n**3//d**3 + P6H*n**5//d**5 + 1)


def direct_diff(D, x, b, T):
    check(x > 0)
    lo = hi = 0
    for q in range(1,T+1):
        if gcd(q,D) != 1:
            continue
        c = ram(q,x)
        if not c:
            continue
        l,r = pw(q,b)
        u,v = pw(q,x/b)
        y,z = sorted((c*(l-v), c*(r-u)))
        lo += y//q
        hi -= (-z)//q
    # |c_q(x)| <= gcd(q,x). Split gcd by sum phi(d), keep all multiples.
    tail = 0
    for d in divisors(x):
        phi = prod((p-1)*p**(k-1) for p,k in Counter(factors(d)).items())
        tail += F(phi, d*d*(T//d))
    tail *= PH**2*(b+x/b)/3
    return F(lo,RATE)-tail, F(hi,RATE)+tail


def smooth_numbers(P, limit):
    out = [1]
    for p in P:
        new = []
        for k in out:
            while k <= limit:
                new.append(k)
                k *= p
        out = new
    return out


def reflect_formula(D, x, b, bad=False):
    y = x
    while (g := gcd(D,y)) > 1:
        y //= g
    g = 1 if bad else x//y
    S = 10**19
    sl = smooth_numbers(sorted(primes(D)),S)
    lo = hi = 0
    div = divisors(y)
    for d,s in product(div,sl):
        left, right = d*s/b, d*g/(b*s)
        w = RATE * (2*left/(1+left**2)-2*right/(1+right**2))/s
        lo += floor(w)
        hi += ceil(w)
    err = 2*sum((b/d + d*g/b) for d in div)/S
    return F(lo,RATE)-err, F(hi,RATE)+err


def overlap(a,b):
    return max(a[0],b[0]) <= min(a[1],b[1])


def multiplier(D,g):
    # Truncate by the SIZE of s, sum the dilation coefficients after grouping.
    z = 1/3+5j
    T = 10**24
    P = sorted(primes(D))
    dilation = defaultdict(F)
    for r,s in product(divisors(prod(P)), smooth_numbers(P,T)):
        dilation[F(g*r,s)] += F(mu(r), r*s)
    val = sum(float(h)*cmath.exp(-z*log(float(u))) for u,h in dilation.items())
    euler = prod((1-p**(-1-z))/(1-p**(z-1)) for p in P)
    exact_form = g**(-z)*euler
    bound = T**(-.5) * prod((1+p**(-4/3))/(1-p**(-1/6)) for p in P)
    check(abs(val-exact_form) <= bound+2e-12, "Euler", D,g)
    if g > 1:
        trap(f"Euler g=1 D={D}", True, abs(val-euler) <= bound+2e-12)
    compare(prod((1-F(1,p))/(1-F(1,p)) for p in P),1)
    return 1-val, abs(val-exact_form), bound


def reflection():
    b, T = F(31,3), 2**16
    for D,x in [(1,15),(77,15),(143,1),(77,14),(2,2),(11**2*13*17,1232)]:
        direct = direct_diff(D,x,b,T)
        dual = reflect_formula(D,x,b)
        check(overlap(direct,dual), "reflected intervals", D,x)
        y = x
        while (h := gcd(y,D)) > 1:
            y //= h
        g = x//y
        if g > 1:
            broken = reflect_formula(D,x,b,True)
            check(not overlap(broken,dual))
            trap(f"force gcd=1 D={D}", True, overlap(broken,direct))
        # Exact unrestricted reciprocity (both sides multiplied by pi).
        def free(v):
            return sum(2*d*v/(v*v+d*d) for d in divisors(x))
        compare(free(b),free(x/b))
        val,err,tail = multiplier(D,g)
        centre = float(sum(dual)/(2*PL))
        low = floor(10**7*min(direct[0]/PL,direct[0]/PH))/10**7
        high = ceil(10**7*max(direct[1]/PL,direct[1]/PH))/10**7
        print(f"complement D={D} x={x} g={g} q<={T} direct=[{low:.7f},"
              f"{high:.7f}] dual~{centre:.12f} pi_width~{float(dual[1]-dual[0]):.3g}"
              f" multiplier~{polar(val)} diff={err:.2g} tail_bound~{tail:.3g}")
    # x=0 must retain a cutoff. The two disjoint dyadic shells add positive mass.
    masses = []
    for m in [512,1024,2048]:
        l = sum(F(ram(q,0)*pw(q,b)[0],q*RATE) for q in range(m,2*m) if q%11)
        check(l>0)
        masses.append(round(float(l/PH),6))
    trap("zero diagonal discarded", True, masses[0] == 0)
    print("diagonal x=0 D=11^4 shell_lower_rounded=",masses)


# Exact orthogonality in Z[u]/Phi_q using the polynomial of primitive roots.
def divide(poly, divisor):
    tmp = list(poly)
    quotient = [0]*(len(poly)-len(divisor)+1)
    for i in range(len(quotient)-1,-1,-1):
        quotient[i] = tmp[i+len(divisor)-1]
        for j, x in enumerate(divisor):
            tmp[i+j] -= quotient[i]*x
    return quotient, tmp[:len(divisor)-1]


@cache
def cyclo(q):
    a = [-1]+[0]*(q-1)+[1]
    for d in sorted(divisors(q)):
        if d < q:
            a,r = divide(a,cyclo(d))
            check(not any(r))
    return a


@cache
def orbit(q):
    val = []
    for r in range(q):
        a = [0]*q
        for w in units(q):
            a[(w*r)%q] += 1
        _, rem = divide(a,cyclo(q))
        check(not any(rem[1:]), q,r)
        val.append(rem[0])
        compare(rem[0],ram(q,r),q,r)
    return val


def alpha(a):
    return (5,-5,3+4j,-3+4j,4-3j,-5j,0)[a%7]


def pairs(row, L, q, difference):
    # Integer coefficients (Gaussian integer components are < 2**53 here).
    data = [(t*(L//a), (t*pow(a,-1,q))%q, alpha(a)) for a,t in row]
    result = defaultdict(complex)
    if difference:
        for x,r,c in data:
            for y,s,d in data:
                result[x-y,(r-s)%q] += c*d.conjugate()
    else:
        for x,_,c in data:
            for y,_,d in data:
                result[x+y] += c*d
    return result


def sparse_coeff(row,L,q):
    # Left side starts with original phases and the difference spectrum.
    d = pairs(row,L,q,True)
    c = pairs(row,L,q,False)
    lhs, rhs = defaultdict(complex), defaultdict(complex)
    for ((i,r),v),((j,s),w) in product(d.items(),repeat=2):
        lhs[abs(i-j)] += v*w.conjugate()*orbit(q)[(r-s)%q]
    for (i,v),(j,w) in product(c.items(),repeat=2):
        rhs[abs(i-j)] += v*w.conjugate()*ram(q,i-j)
    compare(dict(lhs),dict(rhs),"sparse exponents",q)
    check(all(v.imag==0 and abs(v.real)<2**53 for v in lhs.values()))
    return len(lhs)


def phase_integral(row,L,q,Y):
    # For each actual w, integrate the original difference spectrum with
    # exp(-Y |x-y|) by a left-to-right exponential moving sum.
    data = []
    prev = 0
    for (x,r),v in sorted(pairs(row,L,q,True).items()):
        if not v:
            continue
        data.append((exp(-Y*((x-prev)/L)) if data else 0.,r,v))
        prev = x
    table = [root(i,q) for i in range(q)]
    ans = []
    for w in units(q):
        z = [table[(w*i)%q] for i in range(q)]
        acc = 0j
        val = 0.
        for decay,r,c in data:
            acc *= decay
            term = c*z[r]
            val += (term.conjugate()*(term+2*acc)).real
            acc += term
        ans.append(val)
    return fsum(ans)/q


def sieve_integral(row,L,q,Y):
    # Square Z instead and gather equal residues at each divisor of q.
    data = sorted(pairs(row,L,q,False).items())
    total, point = [], []
    for d in divisors(q):
        coeff = d*mu(q//d)
        if not coeff:
            continue
        state = {}
        row0 = defaultdict(complex)
        val = 0.
        for x,c in data:
            r = x%d
            y,acc = state.get(r,(x,0j))
            acc *= exp(-Y*((x-y)/L))
            val += (c.conjugate()*(c+2*acc)).real
            state[r] = x,acc+c
            row0[r] += c
        total.append(coeff*val)
        point.append(coeff*fsum(abs(v)**2 for v in row0.values()))
    return fsum(total)/q, fsum(point)/q


def moment():
    qs = (1,2,15,32,101)
    cases = sparse = labels = n_units = 0
    worst = worst0 = 0.
    for A,H in product((25,77,143),(1,5,19)):
        den = [a for a in range(A,2*A) if rough(a)]
        J = {1:1,5:7,19:61}[H]
        Y = (A/H)*J
        vals = []
        for q in qs:
            aa = [a for a in den if gcd(a,q)==1]
            L = lcm(*aa)
            row = [(a,t) for a in aa for t in range(1,H+1) if gcd(a,t)==1]
            check(row and gcd(L,q)==1)
            labels += len(row)
            n_units += len(units(q))
            # An interior interval and four predetermined denominators.
            cut = {aa[0],aa[-1],aa[len(aa)//2],aa[1]}
            small = [(a,t) for a,t in row if a in cut and H//2 < t <= H//2+3]
            sparse += sparse_coeff(small,L,q)
            by_phase = phase_integral(row,L,q,Y)
            by_residue, at_zero = sieve_integral(row,L,q,Y)
            exact0 = fsum(abs(sum(alpha(a)*root(w*t*pow(a,-1,q),q)
                                  for a,t in row))**4 for w in units(q))/q
            diff = abs(by_phase-by_residue)/max(1,abs(by_residue))
            diff0 = abs(at_zero-exact0)/max(1,abs(at_zero))
            check(by_residue >= 0 and diff < 1e-9 and diff0 < 1e-9,
                  "full q moment", A,H,q,diff,diff0)
            worst, worst0 = max(worst,diff), max(worst0,diff0)
            vals.append(f"{by_phase/(5*A*H)**4:.6g}")
            cases += 1
            if (A,H,q)==(25,5,15):
                trap("unit sum divided by phi(q)",True,
                     abs(by_phase*q/len(units(q))-by_residue)<1e-9*by_residue)
                # Mutate a negative row to a positive weight before conjugation.
                wrong = sum((sum(alpha(a)*root(w*t*pow(a,-1,q),q)
                                 for a,t in row))**2 *
                            (sum(alpha(a)*root(-w*t*pow(a,-1,q),q)
                                 for a,t in row))**2 for w in units(q))/q
                trap("missing complex conjugation",True,abs(wrong-at_zero)<1e-9*at_zero)
        print(f"moment A={A} H={H} J={J} q={qs} values=" + " ".join(vals))
    compare(orbit(1),[1])
    compare(phase_integral([],1,1,1),0)
    compare(sieve_integral([(1,1)],1,1,1),(625.,625.))
    compare([a for a in range(25,28) if rough(a)],[])
    trap("q=1 dropped",625.,phase_integral([],1,1,1))
    print(f"moment full_cases={cases} unit_rows={n_units} raw_labels={labels} exact_sparse_coeffs={sparse}"
          f" max_rel_integrated={worst:.3g} max_rel_at_zero={worst0:.3g}")


def dyadic():
    A,H = 11,5
    Y = A/H
    tested = 0
    for Q in [1,2,15,32,101]:
        ratios = []
        for h in [0,2,5]:
            block, point = 0.,0.
            for q in range(Q,2*Q):
                aa = [a for a in range(A,2*A) if canonical_prime(a) and gcd(a,q)==1]
                L = lcm(*aa)
                row = [(a,t) for a in aa for t in range(1,h+1)]
                val, z = sieve_integral(row,L,q,Y)
                direct = fsum(abs(sum(alpha(a)*root(w*t*pow(a,-1,q),q)
                                      for a,t in row))**4 for w in units(q))/q
                check(abs(z-direct)<1e-9*max(1,abs(z)))
                check(z <= 2*val + 1e-9*max(1,val), "point retrieval",Q,h,q)
                block += val
                point += direct
                tested += 1
            if h:
                ratios.append(round(point/block,8))
            else:
                compare((block,point),(0.,0.))
        print(f"dyadic Q={Q} point/integral h=2,5 ratios={ratios}")
    print("dyadic q-prefix cases including h=0",tested)


def reduced_rows():
    counts = Counter()
    for A,H in [(25,25),(121,11),(143,11),(143,13),(187,17),(242,22),(323,19)]:
        aa = [a for a in range(A,2*A) if rough(a)]
        tags = sorted(set().union(*(primes(a) for a in aa)) | {11})
        for q in [1,6,11,13,15,32,101]:
            raw, collapsed = Counter(), Counter()
            for a in aa:
                if gcd(q,a) == 1:
                    for t in range(1,H+1):
                        raw[t*pow(a,-1,q)%q, F(t,a)] += alpha(a)
            for v in range(1,H+1):
                if not rough(v) or gcd(v,q)>1:
                    continue
                for b in range(ceil(F(A,v)),ceil(F(2*A,v))):
                    if not rough(b) or gcd(b,v*q)>1:
                        continue
                    for l in range(1,H//v+1):
                        if gcd(l,b)==1:
                            collapsed[l*pow(b,-1,q)%q,F(l,b)] += alpha(v*b)
            compare(raw,collapsed,"unreduced",A,H,q)
            counts["unreduced"] += 1
            for p in tags:
                if p*H > A or not any(a%p==0 for a in aa):
                    continue
                lhs, main, sub = Counter(), Counter(), Counter()
                for a in aa:
                    if a%p==0 and gcd(a,q)==1:
                        for t in range(1,H+1):
                            if gcd(t,a)==1:
                                lhs[t*pow(a,-1,q)%q,F(t,a)] += alpha(a)
                if q%p:
                    for b in range(ceil(F(A,p)),ceil(F(2*A,p))):
                        if not rough(b) or gcd(b,p*q)>1:
                            continue
                        for l in range(1,H+1):
                            if gcd(l,b)>1:
                                continue
                            r = l*pow(p,-1,q)*pow(b,-1,q)%q
                            main[r,F(l,b)/p] += alpha(p*b)
                            if p*l<=H:
                                sub[l*pow(b,-1,q)%q,F(l,b)] += alpha(p*b)
                else:
                    counts["p_divides_q"] += 1
                if (A,H,p,q)==(143,13,11,1):
                    trap("drop second small-p row",lhs,main)
                main.subtract(sub)
                compare(main,lhs,"small prime",A,H,q,p)
                counts["small"] += 1
                counts["threshold"] += p*H==A
                counts["subtracted"] += any(sub.values())
    check(min(counts.values())>0)
    print("exact row coefficient maps",dict(counts))


def selectors():
    # Exact circular quadrature, retaining z as a formal variable.
    pc, marked = [], []
    for k in range(5):
        pc.append(2**k*sum(c for r,c in [(0,F(1)),(1,F(1,2)),(-1,F(1,2))]
                            if (r+k)%8==0))
        laurent = Counter()
        for h in range(-4,5):
            if (k-h)%16==0:
                e = comb(abs(h),2)*(1 if h>0 else -1)
                laurent[e] += F(4**k,4**abs(h))
        compare(laurent, Counter({comb(k,2):1}))
        marked.append(next(iter(laurent)))
    compare(pc,[1,1,0,0,0])
    check(2*sum(F(1,4**k) for k in range(1,5))<1)
    # Recover 1/m by exact Fourier projection mod Phi_13.
    inv = []
    for m in range(13):
        coeff = [F(0)]*13
        for j,r in product(range(13),range(1,13)):
            coeff[(j*(m-r))%13] += F(1,13*r)
        _, rem = divide(coeff,cyclo(13))
        check(not any(rem[1:]))
        inv.append(rem[0])
        compare(inv[-1], F(1,m) if m else 0)
    trap("selector uses conjugate on negative row",pc[2],4*pc[0])
    return pc,marked,inv


def large_prime_envelope():
    # Integer upper bounds on the actual Laplace-weighted nonzero differences.
    # exp(-z) <= 1/(1+z+z^2/2) for z >= 0. No grouping by the signed numerator.
    cases = cross = 0
    top = F(0)
    for A,H in [(25,25),(143,13),(143,19),(242,22)]:
        marked = defaultdict(list)
        for a in range(A,2*A):
            if rough(a):
                for p in primes(a):
                    if p*H>A:
                        marked[p].append(a)
        for pp in marked.values():
            for a,b in product(pp,repeat=2):
                diffs = [abs(t*b-u*a) for t,u in product(range(1,H+1),repeat=2)
                         if gcd(t,a)==gcd(u,b)==1]
                compare(diffs.count(0),sum(gcd(t,a)==1 for t in range(1,H+1)) if a==b else 0)
                for J in (1,5,19,207,10**6):
                    d = a*b*H
                    val = 0
                    for delta in diffs:
                        if delta:
                            n = A*J*delta
                            val -= (-RATE*2*d*d)//(2*d*d+2*d*n+n*n)
                    ratio = F(val*J,RATE*H*H)
                    check(ratio <= 16, "nonzero pair envelope",A,H,a,b,J)
                    top = max(top,ratio)
                    cases += 1
                    cross += a!=b
    check(cross>0)
    print(f"large prime Laplace envelope cases={cases} unequal_denominators={cross} "
          f"max_upper_ratio~{float(top):.8g}")


def shared_quartets():
    pc,marked,inv = selectors()
    aa = (143,149,151,187,209,221,247)
    check(all(143<=a<286 and rough(a) for a in aa))
    exps = (1,1,-1,-1)
    intervals = [(1,2),(2,3),(1,2,3),(3,)]
    tally = Counter()
    raw, projected = Counter(), Counter()
    mutated = Counter()
    for v in product(aa,repeat=4):
        D, L = prod(v), lcm(*v)
        n = Counter(p for a in v for p in primes(a))
        tags = sum(len(primes(gcd(u,w))) for u,w in combinations(v,2))
        selection = prod(pc[k] for k in n.values())
        m = sum(marked[k] for k in n.values())
        compare(m,tags)
        compare(selection, int(all(gcd(i,j)==1 for i,j in combinations(v,2))))
        compare(tags*inv[m],1-selection)
        c = prod(alpha(a+i) if i<2 else alpha(a+i).conjugate() for i,a in enumerate(v))
        for tt in product(*intervals):
            numer = sum(e*t*(D//a) for e,t,a in zip(exps,tt,v))
            stamp = F(abs(numer),D)
            tally["quad"] += 1
            if selection:
                check(numer and gcd(numer,D)==1)
                tally["pc"] += 1
            if not numer:
                check(D%(L*L)==0 and all(k>1 for k in n.values()))
                tally["zero"] += 1
            tally["multiple"] += tags>1
            for q in [1,11,15,32]:
                if gcd(q,D)>1:
                    continue
                r = sum(e*t*pow(a,-1,q) for e,t,a in zip(exps,tt,v))
                term = orbit(q)[r%q]*c
                val = ram(q,numer)*c
                compare(term,val)
                raw[q,stamp] += term*int(tags>0)
                projected[q,stamp] += val*int(inv[m]*tags)
                mutated[q,stamp] += val*tags
    compare(raw,projected,"mixed shared projection")
    trap("repeat every marked pair",raw,mutated)
    check(tally["zero"] and tally["pc"] and tally["multiple"])
    # A genuine q=2 resonance far outside the permitted polynomial window.
    A = 1024
    pp = [p for p in range(A,2*A) if len(factors(p))==1]
    theta2 = prod(pp)
    check(theta2>2*(10**6)**32 and all((theta2//p+1)%2==0 for p in pp))
    v = (11,13,17,19)
    D = prod(v)
    bad = sum(e*t*(D//a) for e,t,a in zip(exps,(11,1,1,1),v))
    trap("coprime conclusion without reduced t",1,gcd(bad,D))
    print("shared mixed quadruples",dict(tally),"coeff_keys",len(raw),
          "q2_resonance_prime_count",len(pp))


def scales():
    def energy(A,H,R,j):
        return max(F(1,H**4),F(R,(A*H)**2),min(F(1),F(A,R*H*j)))
    count = 0
    for (A,H),Q,j in product([(25,5),(77,19),(143,19),(143,143)],
                              [2,3,17,101,2017,200000],[1,11,301,10**12]):
        U,T = (A*H)**2, A**3*H
        tau = energy(A,H,Q,j)
        if tau>=1:
            continue
        B0,B = U*tau,F(3,2)*U*tau
        check(B0>=Q and Q*B0*j>=T)
        for R in [F(1), F(Q),B0/2,B0,B,U,2*U]:
            if R<1:
                continue
            E = energy(A,H,R,j)
            if R>=B0:
                compare(E,R/U)
            if R<=B0:
                check(E<=tau*B0/R)
                for u in [F(1,8192), F(1), F(91)]:
                    check(energy(A,H,R,j+T/(R*B*u)) <= F(3,2)*tau*(1+u))
            check(E<=F(3,2)*tau*max(R/B,B/R))
            count += 1
    print("exact scale tests",count)


# Exact arithmetic on the two-sided divisor labels.
def canonical_prime(x):
    return x>1 and all(x%d for d in range(2,isqrt(x)+1))


def original_identity():
    # 2 log X times each weight, as exact coefficients of log p.
    prime = {}
    for x in range(1,2049):
        u, z = Counter(), Counter()
        for d in divisors(x):
            if not mu(x):
                continue
            n = x//d
            if d<n:
                u.update({p:mu(d) for p in primes(n)})
                u.subtract({p:mu(d) for p in primes(d)})
            if d>n:
                z.update({p:mu(d) for p in primes(d)})
                z.subtract({p:mu(d) for p in primes(n)})
        compare(z,Counter({p:mu(x)*v for p,v in u.items()}))
        u.subtract(z)
        prime[x] = canonical_prime(x)
        compare(u,Counter({x:2}) if prime[x] else Counter())
    counts = Counter()
    for X in range(4,1025,2):
        for m in range(1,X):
            if X<3*m<2*X and prime[m] and prime[X-m]:
                counts["ordered"] += 1
                counts["mid"] += 2*m==X
    trap("delete prime midpoint",counts["ordered"],counts["ordered"]-counts["mid"])
    print("original U,Z x<=2048 central even X<=1024",dict(counts))


def delta(p,X):
    return F(p-1-(X%p==0 and X%(p*p)!=0),p*p-2+(X%(p*p)==0))


def local_density():
    P = (2,3,5,7)
    rad = prod(P)
    N = rad*rad
    dd = {d:divisors(d) for d in divisors(rad)}
    tests = 0
    for X in [4,6,10,12,18,30,90,90_000_000]:
        # One full common period, no independent-prime assumption in this count.
        c = Counter()
        for m in range(N):
            if any(m%(p*p)==0 or (X-m)%(p*p)==0 for p in P):
                continue
            for q in dd[gcd(m,rad)]:
                for b in dd[gcd(X-m,rad)]:
                    c[q,b] += 1
        star = prod(p*p-2+(X%(p*p)==0) for p in P)
        for q,b in product(dd,repeat=2):
            val = star*(X%gcd(q,b)==0)*prod(delta(p,X) for p in primes(q*b))
            compare(c[q,b],val,X,q,b)
            if X%4==2 and (q*b)%2==0:
                compare(val,0)
            tests += 1
        if X==4:
            trap("shared local prime counted twice",c[2,2],star*delta(2,X)**2)
    print("finite CRT period",N,"cases",tests)


def boundary(X,k):
    """Smallest t with t^1000 >= X^k. No floating comparison at an edge."""
    y = X**k
    lo,hi = 0,1
    while hi**1000<y:
        hi*=2
    while hi-lo>1:
        m = (hi+lo)//2
        if m**1000<y:
            lo = m
        else:
            hi = m
    check((hi-1)**1000 < y <= hi**1000)
    return hi


def spline(y):
    # Density of four centred uniform variables, translated by 1/2.
    d = F(1,24)
    return sum((-1)**i*comb(4,i)*max(F(0),y-F(1,2)+(2-i)*d)**3
               for i in range(5))/(6*d**4)


def poisson(step, residue):
    # All nonzero frequencies via the Fourier series of B4 on R/Z.
    d = F(1,24)
    def bern(x):
        u = x%1
        return u*u*(1-u)**2-F(1,30)
    t = sum((-1)**i*comb(4,i)*bern(residue+((2-i)*d-F(1,2))*step)
            for i in range(5))
    return step - t/(24*d**4*step**3)


def whole_box(X,box,multiple=False):
    Q,A,B = [range(boundary(X,k),boundary(X,k+2)) for k in box]
    qq = [q for q in Q if mu(q)]
    aa = [a for a in A if canonical_prime(a)]
    bb = [b for b in B if mu(b)]
    if multiple:
        chosen = {p for p in range(2,A.stop) if canonical_prime(p) and X**15<p**100<X**17}
        aa = [a for a in A if mu(a) and primes(a)<=chosen]
        bb = [b for b in bb if not (primes(b)&chosen)]
        check(aa==[17*19] and chosen=={17,19})
    check(qq and aa and bb and min(aa)>max(bb) and all(X%a for a in aa))
    plain = defaultdict(list)
    accepted, clipped, clipped_crt = {}, set(), set()
    cut = [1,2,3,5]
    expected = Counter()
    counts = Counter()
    for q in qq:
        for e in range(X//(3*q)+1, (2*X-1)//(3*q)+1):
            m = q*e
            n = X-m
            counts["e"] += 1
            for a in aa:
                if n%a:
                    continue
                for b in bb:
                    c = a*b
                    if n%c:
                        continue
                    j = n//c
                    plain[q,a,b].append(m)
                    counts["raw"] += 1
                    # Original labels, with a direct test for either square tail.
                    squarefree = all(y%(d*d) for y in (m,n) for d in range(2,isqrt(y)+1))
                    if squarefree:
                        key = m,q,c
                        check(key not in accepted and a*a>c)
                        check(X<3*m<2*X and q*q>m and c*c>n)
                        compare(F(q*q,m),F(m,e*e))
                        compare(F(c*c,n),F(n,j*j))
                        sign = mu(m)*mu(e)*mu(n)*mu(j)
                        check(abs(sign)==1)
                        accepted[key] = sign
                        counts["common"] += gcd(q,b)>1
                        if 2*m<=X and 1200<=e<1950 and 550<=j<=900:
                            clipped.add(key)
                            counts["clipped"] += 1
                    for s,r in product(cut,repeat=2):
                        if m%(s*s)==n%(r*r)==0:
                            expected[m,q,c] += mu(r)*mu(s)
    # Independent lattice enumeration after square expansion.
    actual, landed = Counter(), {}
    scale = {}
    badsign, badstep = [], []
    for q,a,b in product(qq,aa,bb):
        if gcd(q,a)>1:
            check((q,a,b) not in plain)
            continue
        for s,r in product(cut,repeat=2):
            R,C = lcm(q,s*s),lcm(b,r*r)
            h,d = gcd(R,C),gcd(R,X)
            truth = [m for m in plain.get((q,a,b),()) if m%(s*s)==(X-m)%(r*r)==0]
            if X%h:
                check(not truth)
                counts["incompatible"] += 1
                continue
            k,M,c = d//h,R//d,C//h
            w = ((X//d)*pow(c,-1,M))%M
            t = (w*pow(a,-1,M))%M
            check(gcd(w,M)==1)
            if c<M:
                label = s,r,R//q,C//b,h,d,M,w
                compare(scale.setdefault(label,(q,b)),(q,b))
            f = a*C*k
            start = X//(3*f)+1
            ran = range(start+(t-start)%M,(2*X-1)//(3*f)+1,M)
            out = sorted(X-f*i for i in ran)
            compare(out,truth,"CRT lattice",q,a,b,s,r)
            counts["compatible"] += 1
            for m in out:
                key = m,q,a*b
                actual[key] += mu(s)*mu(r)
                if s==r==1 and mu(m)*mu(X-m):
                    check(key not in landed)
                    landed[key] = mu(a)*mu(q)*mu(b)
                    E0,J0 = m//R, (X-m)//f
                    e0,j0 = (R//q)*E0, (C//b)*k*J0
                    compare((q*e0,a*b*j0),(m,X-m))
                    if m<=X//2 and 1200<=e0<1950 and 550<=j0<=900:
                        clipped_crt.add(key)
                counts["k>1"] += k>1
                counts["h>1"] += h>1
            if truth or counts["empty_spline"]<32:
                y = sum(spline(F(X-m,X)) for m in truth)
                step,res = F(X*h,a*R*C), F(t,M)
                compare(y,poisson(step,res),"B4 Poisson",q,a,b,s,r)
                counts["spline"] += 1
                counts["empty_spline"] += not truth
                counts["positive_spline"] += y>0
                if y and M>2:
                    badsign.append(poisson(step,-res)==y)
                if y and h>1:
                    badstep.append(poisson(step/h,res)==y)
    compare(accepted,landed,"signed original labels")
    compare(clipped,clipped_crt,"original mark windows")
    compare(expected,actual,"square cut 5")
    check(badsign and badstep and counts["k>1"] and counts["h>1"])
    trap(f"reverse frequency sign X={X} box={box[0]}",True,all(badsign))
    trap(f"drop h in step X={X} box={box[0]}",True,all(badstep))
    counts["wrong_sign_failed/tested"] = (badsign.count(False),len(badsign))
    counts["lost_h_failed/tested"] = (badstep.count(False),len(badstep))
    counts["tail_changes"] = sum(actual[key]!=abs(accepted.get(key,0)) for key in expected)
    check(counts["tail_changes"]>0 and counts["clipped"]>0)
    values = []
    for (m,q,c),sign in accepted.items():
        y = (X-m)/X
        lhs = log(q*q/m)*log(c*c/(X-m))/(4*log(X)**2)
        rhs = (log(q)/log(X)-.5-.5*log(1-y)/log(X))*(log(c)/log(X)-.5-.5*log(y)/log(X))
        check(abs(lhs-rhs)<1e-14 and lhs>0)
        values.append(lhs*sign)
    print(f"box X={X} left_per_mille={box} sizes={len(qq)},{len(aa)},{len(bb)} "
          f"accepted={len(accepted)} signs={dict(sorted(Counter(accepted.values()).items()))}"
          f" T_signed~{fsum(values):.10f} T_abs~{fsum(map(abs,values)):.10f}")
    print("  exact lattice and spline",dict(counts))
    return set(accepted)


def application():
    original_identity()
    local_density()
    X = 90_000_000
    support = set()
    for box in [(565,313,285),(568,319,279)]:
        r,a,b = box
        margins = b, 2000-3*(r+2)-(b+2), 3000-2*(r+2)-4*(a+2)-2*(b+2)
        check(min(margins)>=9 and 4*(r+a+b-1000)-b>0)
        rows = whole_box(X,box)
        reverse = {(X-m,c,q) for m,q,c in rows}
        check(not (rows & reverse or (rows|reverse)&support))
        support |= rows|reverse
        print("  margin per mille",margins)
    for u,v in [(F(11,30), F(9,20)), (F(2,5), F(17,40))]:
        low, high = max((1-u)/2, 2-u-3*v), u+v-F(1,2)
        compare(low,high)
        trap(f"non-strict interval u={u}",low<high,low<=high)
    print("oriented labels including reflection",len(support))
    print("two-prime test P={17,19}")
    whole_box(72_000_000,(568,319,279),True)


if __name__ == "__main__":
    print("Integer K4 independent finite replay. Python",sys.version.split()[0])
    continuous()
    reflection()
    scales()
    reduced_rows()
    large_prime_envelope()
    shared_quartets()
    moment()
    dyadic()
    application()
    print("Rejected mutations:",len(faults))
    for n,desc in enumerate(faults,1):
        print(f"{n:2d}. {desc}")
    print("PASS: finite cases only. No asymptotic, Goldbach or Lean conclusion.")
