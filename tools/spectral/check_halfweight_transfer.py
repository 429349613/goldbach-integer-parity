"""Independent finite checks for the signed sieve and transfer examples. Run from the repository root.

py -3.14 -I -B tools/spectral/check_halfweight_transfer.py
Only standard output is used. All assertions of equality are exact.
"""

from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from math import isqrt, log, prod


def check(cond, where):
    if not cond:
        raise AssertionError(where)


def sieve(n):
    flag = bytearray([1]) * (n + 1)
    flag[0:2] = b"\0\0"
    for p in range(2, isqrt(n) + 1):
        if flag[p]:
            flag[p*p::p] = bytes((n - p*p)//p + 1)
    return flag


prime = sieve(10**6)
primes = [i for i, b in enumerate(prime) if b]


def factor(n):
    check(1 <= n <= 10**11, "factor table coverage")
    ff = []
    for q in primes:
        if q*q > n:
            break
        while n % q == 0:
            n //= q
            ff.append(q)
    if n > 1:
        ff.append(n)
    return tuple(ff)


def middle(N, x):
    return N//3 < x <= (2*N-1)//3


def rough(N, ff):
    return ff[0]**5 > N


def det(rows):
    a = [list(map(Fraction, row)) for row in rows]
    answer = 1
    for i in range(len(a)):
        j = next(k for k in range(i, len(a)) if a[k][i])
        if j != i:
            answer = -answer
            a[i], a[j] = a[j], a[i]
        answer *= a[i][i]
        for k in range(i+1, len(a)):
            scale = a[k][i] / a[i][i]
            a[k] = [x-scale*y for x, y in zip(a[k], a[i])]
    return answer


def products(N):
    """Generate nondecreasing tuples; no least-prime-factor table."""
    hi = (2*N-1)//3
    start = next(i for i, p in enumerate(primes) if p**5 > N)

    def visit(x, ff, lo):
        for i in range(lo, bisect_right(primes, hi//x)):
            q = primes[i]
            m = x*q
            if m > N//3 and prime[N-m]:
                yield m, ff+(q,)
            if m*q <= hi:
                yield from visit(m, ff+(q,), i)

    yield from visit(1, (), start)


def target(N, expected, picked):
    print(f"\nrough support N={N} m in [{N//3+1},{(2*N-1)//3}]")
    order = ("P", "H", "S", "Tl", "Tm", "Th", "D")
    grouped = {g: [] for g in order}
    rows, seen = {}, set()
    repeated = squares = 0
    for m, ff in products(N):
        p = N-m
        check(m not in seen and middle(N, p) and middle(N, m), ("window", m))
        seen.add(m)
        check(prime[p] and prod(ff) == m and rough(N, ff), m)
        k = len(ff)
        check(k <= 4 and prime[m] == (k == 1), ("layers", m))
        lam = (-1)**k
        vmax2 = sum(2*(q*q < m) + (q*q == m) for q in ff)
        high = k == 3 and ff[-1]**2 > m
        four = k == 4
        # Test the original multiplicity convention too, before exclusions.
        check(6*prime[m] == 4-vmax2-2*lam-2*high+6*four, ("plan", m))
        if len(set(ff)) != k:
            repeated += 1
            squares += k == 2
            continue
        # Count B via q^3 <= (m/q)^2. Compute K via the quotient sign.
        marks = [q for q in ff if q**3 <= (m//q)**2]
        B = len(marks)
        K = -sum((-1)**len(factor(m//q)) for q in marks)
        V = sum(q < m//q for q in ff)
        check(B == sum(q**5 <= m*m for q in ff) and K == lam*B, ("B,K", m))
        check(2*V == vmax2, ("square root", m))
        if k == 1:
            g = "P"
        elif k == 2:
            g = "H" if ff[0]**5 > m*m else "S"
        elif k == 3:
            g = "Th" if high else "Tl" if ff[-1]**5 <= m*m else "Tm"
        else:
            g = "D"
        H, Tl, Tm = g == "H", g == "Tl", g == "Tm"
        row = (1, lam, V, int(high), int(four), B, K)
        check(rows.setdefault(g, row) == row, ("same layer", g))
        grouped[g].append(m)
        G4 = (1-lam)*(2-B)
        check(B == V-H-Tm and K == 1+lam-V+6*four-H+Tm, ("B,K rows", m))
        check(2*Tm == K-B-1-lam+2*V-6*four, ("Tm", m))
        check(G4 == 2-2*lam-B+K == 3-lam-2*V+6*four+2*Tm
              == 4*prime[m]-2*Tl, ("4G", m))
        check(K-B == -4*(Tm+high)-6*Tl, ("K-B", m))
    counts = [len(grouped[g]) for g in order]
    check((len(seen), counts) == expected, ("target totals", N, counts))
    # Here N = 1 mod 3. For any q > 3, N-q^2 is divisible by 3.
    check(repeated == len(seen)-sum(counts) and squares == 0 and N%3 == 1, "exclusions")
    table = [rows[g] for g in order]
    check(det(table) == -12, "layer determinant")
    totals = tuple(sum(k*c for k, c in zip(counts, col)) for col in zip(*table))
    U, M, V, Th, D, B, K = totals
    check(3*counts[0] == 2*U-V-M-Th+3*D, "total 3r")
    G = Fraction(2*U-2*M-B+K, 4)
    check(G == counts[0]-Fraction(counts[3], 2), "total G")
    print(f"rough={len(seen)} repeated={repeated} prime_squares={squares} squarefree={U}")
    print(f"r,H,S,Tl,Tm,Th,D={counts} det=-12; U,M,V,Th,D,B,K={totals}")
    print(f"sum G={G} (negative exactly on {counts[3]} Tl points, each -1/2)")
    check(picked == [min(grouped[g]) for g in ("H", "Tl", "S", "Tm")], "minima")
    pairs = []
    for label, names, two in (("left", ("H", "Tl"), picked[:2]),
                              ("right", ("S", "Tm"), picked[2:])):
        tot = tuple(map(sum, zip(*(rows[g] for g in names))))
        pairs.append(tot)
        for g, m in zip(names, two):
            check(not prime[m] and factor(N-m) == (N-m,), ("witness", m))
            print(f"  {label} {g} m={m} factors={factor(m)} p={N-m} unit mass")
        print(f"  {label} rows={tot} sum G={Fraction(2*tot[0]-2*tot[1]-tot[5]+tot[6],4)}")
    check(pairs == [(2,0,4,0,0,3,-3), (2,0,4,0,0,3,-1)], "witness rows")
    print("negative control: claiming matched K is rejected")


# Polynomials with integer coefficients in the formal variables log(prime).
# Zero coefficients are dropped. No numerical logarithms enter these checks.
def const(n):
    return {(): n} if n else {}


def linear(*terms):
    c = Counter()
    for scale, f in terms:
        for monomial, value in f.items():
            c[monomial] += scale*value
    return {k: v for k, v in c.items() if v}


def mult(*polys):
    result = const(1)
    for f in polys:
        c = Counter()
        for i, a in result.items():
            for j, b in f.items():
                c[tuple(sorted(i+j))] += a*b
        result = {k: v for k, v in c.items() if v}
    return result


def logpoly(n):
    return dict(Counter((q,) for q in factor(n)))


def sub(f, g):
    return linear((1, f), (-1, g))


def inspect_point(N, m):
    p = N-m
    ff = factor(m)
    check(middle(N, m) and middle(N, p) and factor(p) == (p,), ("source", m, p))
    check(len(set(ff)) == len(ff) and prod(ff) == m, ("squarefree", m))
    # Direct integer division scan, independently of the stated factor tuples.
    below = [d for d in range(1, isqrt(m)+1) if m % d == 0]
    check(len(below)*2 == 2**len(ff), ("divisor count", m))
    check(below[-1]**20 < N**9 and (m//below[-1])**20 > N**11, ("closed band", m))
    mu = (-1)**len(ff)
    slope, offset = 0, {}
    short2 = {}
    lm = logpoly(m)
    for d in below:
        s = (-1)**len(factor(d))
        ds = logpoly(d)
        slope += s
        offset = linear((1, offset), (-s, ds))
        sc = (-1)**len(factor(m//d))
        short2 = linear((1, short2), (sc, lm), (-2*sc, ds))
    # H_D = slope * t + slope * u * log(m) + offset, log D = t + u log(m).
    ucoef = linear((slope, lm))
    twiceH = linear((1, ucoef), (2, offset))
    check(short2 == linear((mu, twiceH)) ==
          linear((1, twiceH), (-2*(len(ff) == 1), lm)), ("T_sqrt and mu H", m))
    return (ff, mu, len(below)*2, const(slope), ucoef, offset, short2)


def attack(N, ns, small_q):
    print(f"\ncentral ramps N={N} m in [{N//3+1},{(2*N-1)//3}]")
    check(len(set(ns)) == 8, "distinct support")
    names = ("Q-", "Q+", "x", "T-", "T+", "E-", "E+", "y")
    info = [inspect_point(N, m) for m in ns]
    x, y = ns[2], ns[7]
    q = info[7][0][0]
    check(q == small_q and 1 < q*q < x < q**4, "1 < alpha < 2")
    check([len(row[0]) for row in info] == [5,5,1,3,3,4,4,2], "factor layers")
    check(sum(z[2] for z in info) == 118, "divisor totals")
    check([names[i] for i,z in enumerate(info) if rough(N,z[0])] == ["x","y"], "rough support")
    check(all(m**20 > N**18 and m**20 < N**22 for m in ns), "sqrt in band")
    # Clear the positive common denominator 6 * 2log(q) * product of
    # the three endpoint log gaps. Then verify each component by expansion.
    lm = list(map(logpoly, ns))
    lx, ly = lm[2], lm[7]
    gaps = [sub(lm[i+1], lm[i]) for i in (0,3,5)]
    a_den = linear((2, logpoly(q)))
    den = mult(const(6), a_den, *gaps)
    A, D = [{} for _ in ns], [{} for _ in ns]
    A[2] = den
    D[7] = mult(const(6), lx, *gaps)
    numeric_a = [0.0]*8
    numeric_d = [0.0]*8
    numeric_a[2] = 1.0
    numeric_d[7] = log(x)/(2*log(q))
    for j, (i,v) in enumerate(((0,2), (3,2), (5,7))):
        check(ns[i] < ns[v] < ns[i+1], ("nonnegative interpolation", i))
        common = mult(*(g for k,g in enumerate(gaps) if k != j))
        coeff = [a_den, mult(const(5),a_den),
                 linear((12,a_den),(-6,lx))][j]
        endpoint = (sub(lm[i+1],lm[v]), sub(lm[v],lm[i]))
        for h, piece in enumerate(endpoint):
            D[i+h] = mult(common, coeff, piece)
            if i == 5:
                A[i+h] = mult(common, const(12), a_den, piece)
        left = log(ns[i+1]/ns[v])/log(ns[i+1]/ns[i])
        for h, t in enumerate((left,1-left)):
            numeric_d[i+h] = [1/6,5/6,2-numeric_d[7]][j]*t
            if i == 5:
                numeric_a[i+h] = 2*t
    # Both endpoint weights of E are <2. The larger atom of A is >1
    # and D gives y mass >1. The exact inequalities above ensure positivity.
    check(y*y > ns[5]*ns[6], "A(E+) > 1")
    for name, m, z, aa, dd in zip(names, ns, info, numeric_a, numeric_d):
        ff, mu, num, slope, _, offset, _ = z
        print(f"  {name:2} m={m} f={ff} p={N-m} mu={mu:2} divisors={num:2} "
              f"A~{aa:.9f} D'~{dd:.9f}")
        want = (6 if name.startswith("Q") else 1 if name=="x" else 0)
        term = linear((-3,logpoly(m))) if name.startswith("Q") else logpoly(q) if name=="y" else {}
        check(slope == const(want) and offset == term, ("H affine", name))

    def moment(w, column):
        return linear(*((1,mult(wi,fi)) for wi,fi in zip(w,column)))

    for weights, direct, signed in ((A,1,-1), (D,0,1)):
        check(linear(*((1,wi) for wi in weights)) == mult(const(3),den), "mass")
        for sign, n, goal in ((-1,1,lx), (1,2,ly)):
            mask = [const(int(z[1] == sign)) for z in info]
            check(moment(weights, mask) == mult(const(n),den), ("parity mass", sign))
            check(moment(weights,[mult(t,v) for t,v in zip(mask,lm)]) ==
                  mult(const(n),goal,den), ("log moment", sign))
        check(moment(weights,[const(int(len(z[0])==1)) for z in info]) ==
              mult(const(direct),den), "prime mass")
        for j, want in ((3,const(1)), (4,lx), (5,{}), (6,mult(const(signed),lx))):
            check(moment(weights,[z[j] for z in info]) == mult(want,den), ("aggregate", j))
    print("118 divisors; band empty on all 8 points. Only x,y survive the fifth-root cut.")
    print("Exact A and D': mass=3; (mu=-1,+1) mass=(1,2), log moments=(log x,2 log y).")
    print("Both H sums = t+u log x for log D=t+u log m inside the band.")
    print("Prime mass 1 -> 0; 2*sum mu H_sqrt = -log x -> +log x.")
    print("Nonnegative masses, not unit-capped: A(E+)>1, D'(y)>1. Halving suffices.")
    print("Q ramps negative at lower cutoff, zero at sqrt(m), positive at upper cutoff.")
    # Spoil one weight but keep total mass: move D'(Q-) to the other endpoint.
    damaged = D.copy()
    damaged[1] = linear((1,D[0]), (1,D[1]))
    damaged[0] = {}
    check(linear(*((1,wi) for wi in damaged)) == mult(const(3),den)
          and moment(damaged, [z[5] for z in info]) != {}, "damaged interpolation")
    print("Mutation Q- -> Q+: mass still 3 but the exact constant coefficient no longer matches.")


def main():
    print("py -3.14 -I -B tools/spectral/check_halfweight_transfer.py")
    print("Integer checks and formal log-polynomials. Decimal masses are display only.")
    check(not middle(300,100) and not middle(300,200) and middle(300,150), "open endpoints")
    check(not rough(11**5,(11,)) and rough(11**5-1,(11,)), "strict cutoff")
    print("Boundary controls: open thirds excluded; midpoint included; exact fifth root excluded.")
    check((169,(13,13)) in set(products(300)), "prime square control")
    v2 = sum(2*(q*q < 169) + (q*q == 169) for q in factor(169))
    check(v2 == 2 and 4-v2-2 == 0, "half weight at equality")
    print("No prime square can occur in either sample (N=1 mod 3).")
    print("Separate boundary control 300=131+13^2: V=1, omitted in squarefree family.")
    target(200002, (1814,[714,296,600,47,90,17,1]), [66719,67379,66881,66833])
    target(1000000, (8737,[3386,1284,2989,230,545,151,7]), [333797,337157,333353,334799])
    attack(10**10, [4735950701,5609828153,5172889433,4000000053,5900000253,
                    4000003161,5900008191,5173128563], 1597)
    attack(10**11, [43978395533,56444712377,50211554207,40000001727,59000000493,
                    40000008279,59000003139,50212102979], 3313)
    print("\nPASS finite identities only. No asymptotic estimate or holdout claim.")


if __name__ == "__main__":
    main()
