"""Independent finite replay. Run with Python 3.14 -I -B. No external data."""
from cmath import exp
import gc
from collections import Counter
from fractions import Fraction as Q
from math import fsum, gcd, isqrt, log, prod, sqrt

SAMPLES = (10082, 16384, 30030, 65538, 97042)
LIMIT = (2 * max(SAMPLES) - 1) // 3
FAULTS = {}


def require(ok, *context):
    if not ok:
        raise AssertionError(context)


def reject(name, wrong, correct, witness):
    """Record the first witness separating a deliberate mutation."""
    if wrong != correct:
        FAULTS.setdefault(name, (witness, wrong, correct))


# Enumerate divisors independently of any factorization. Compute mu recursively.
D = [[] for _ in range(LIMIT + 1)]
for d in range(1, LIMIT + 1):
    for x in range(d, LIMIT + 1, d):
        D[x].append(d)
MU = [0, 1]
PR = [[], []]
for x in range(2, LIMIT + 1):
    MU.append(-sum(MU[d] for d in D[x][:-1]))
    PR.append([p for p in D[x] if len(D[p]) == 2])
    require(MU[x] == (0 if any(x % (p*p) == 0 for p in PR[x])
                      else (-1)**len(PR[x])), "mu", x)


def mark(ds, num, den=1, absolute=False):
    """exp(2 L * weight), cutoff squared num/den, in exact rationals."""
    top = bottom = 1
    for d in ds:
        j = den*d*d
        if j == num or MU[d] == 0:
            continue
        if j > num and not absolute:
            continue
        if (num > j) == (MU[d] == 1):
            top *= num
            bottom *= j
        else:
            top *= j
            bottom *= num
    return Q(top, bottom)


def weight(q, L):
    return (log(q.numerator) - log(q.denominator)) / (2*L)


def grouped(x, n, whole, short, count):
    # Use the entire <=11-smooth part, including every prime power.
    r = x
    for p in (2, 3, 5, 7, 11):
        while r % p == 0:
            r //= p
    a = x // r
    require(gcd(a, r) == 1 and all(p > 11 for p in PR[r]), "split", x)
    left = right = frozen = swing = Q(1)
    for u in D[r]:
        if not MU[u]:
            continue
        v = mark(D[a], x, u*u)
        w = mark(D[a], n, 4*u*u)
        left *= v**MU[u]
        right *= w**MU[u]
        # Wrong variant: keep only divisors active at the short cutoff.
        frozen *= mark([d for d in D[a] if 4*(d*u)**2 < n], x, u*u)**MU[u]
        # Max and min of G on a closed interval occur at endpoints or knots.
        values = [v, w] + [mark(D[a], d*d) for d in D[a]
                           if MU[d] and n < 4*(d*u)**2 < 4*x]
        swing *= max(values) / min(values)
        if len(PR[a]) >= 2:
            rad = prod(PR[a])
            for s, t, val in [(x, u*u, v), (n, 4*u*u, w)]:
                if s >= t*rad**2 or s <= t:
                    require(val == 1, "outside compact support", a, u, s, t)
            count["multi"] += 1
    require((left, right) == (whole, short), "grouping", n, x)
    require(max(whole/short, short/whole) <= swing, "variation", n, x)
    count["osc"] += swing != 1
    reject("freeze-active-set", frozen, whole, (n, x))


def pairs(n):
    L = log(n)
    I = range(n//3 + 1, (2*n - 1)//3 + 1)
    require(list(I) == [m for m in range(n) if n < 3*m < 2*n], "window", n)
    require(sqrt(n)/L**10 < 1 and n**.002 < 2, "short range", n)
    reject("closed-window", sum(n <= 3*m <= 2*n for m in range(n)), len(I), n)
    count = Counter()
    U, P, C, V, Vs = {}, {}, {}, {}, {}
    for x in I:
        sf = all(x % (p*p) for p in PR[x])
        prime = all(x % a for a in range(2, isqrt(x)+1))
        pos_even = sf and len(PR[x]) >= 2 and len(PR[x]) % 2 == 0
        whole = mark(D[x], x)
        short = mark(D[x], n, 4)    # nondegenerate finite comparison only
        p = x*x if prime else 1
        u = whole if sf else Q(1)
        c = mark(D[x], x, absolute=True) if pos_even else Q(1)
        require(p == u**(1-MU[x]) and c == u**(1+MU[x]) and
                c*p == u**2 and u**MU[x] == u/p, "point", n, x)
        require(c == 1 or (pos_even and not prime), "support", n, x)
        reject("omit-square-mask", whole, u, (n, x))
        reject("force-C-nonnegative", max(c, 1/c), c, (n, x))
        if x % 4 == 0:
            reject("split-repeated-prime", mark(D[x//2], x) / mark(D[x//2], x, 4),
                   whole, (n, x))
        if isqrt(x)**2 == x:
            require(mark([d for d in D[x] if d != isqrt(x)], x) == whole,
                    "cutoff tie", x)
            count["squares"] += 1
        count["nonsf"] += not sf
        count["nonsf-active"] += not sf and whole != 1
        count["C+"] += c > 1
        count["C-"] += c < 1
        count["even-zero"] += pos_even and c == 1
        count["primes"] += prime
        grouped(x, n, whole, short, count)
        U[x], P[x], C[x], V[x], Vs[x] = [weight(t, L) for t in (u, p, c, short, whole)]
    for m in I:
        k = n - m
        # Exact coefficients of U(m) U(k), including reflected windows.
        a, b = MU[m], MU[k]
        require((1+a)*(1+b) - (1-a)*(1-b) == 2*(a+b), "pair", n, m)
        count["PP"] += P[m] > 0 and P[k] > 0
        count["CC"] += C[m]*C[k] != 0
        count["CC-"] += C[m]*C[k] < 0
        count["shared"] += gcd(m, k) != 1
        count["mid"] += m == k
    require(count["mid"] == 1, "midpoint", n)
    reject("delete-midpoint", 0, int(U[n//2] != 0), n)
    print(f"N={n} |I|={len(I)} R10={sqrt(n)/L**10:.4g} V10=0 y_max={n**.0001:.6f}")
    print("  " + " ".join(f"{k}={v}" for k, v in count.items()))
    for label, J in [("full", I), ("left", range(I.start, n//2))]:
        def dot(f, g):
            return fsum(f[m]*g[n-m] for m in J)
        pp, cc = dot(P, P), dot(C, C)
        mu = fsum(MU[m]*U[m]*U[n-m] for m in J)
        rev = fsum(MU[n-m]*U[n-m]*U[m] for m in J)
        require(abs(cc-pp-2*(mu+rev)) < 1e-10, "window identity", n, label)
        if label == "full":
            require(mu == rev, "reflection", n)
            print(f"  [P,P]={pp:.8f} [C,C]={cc:.8f} 4[mu U,U]={4*mu:.8f}")
        else:
            reject("unreflected-subwindow", round(4*mu, 6), round(cc-pp, 6), n)
    for name, w in [("Vhalf", V), ("Vstar", Vs), ("U", U), ("P", P)]:
        total = fsum(abs(U[m]-V[m])*abs(w[n-m]) for m in I)
        moved = fsum(abs(Vs[m]-V[m])*abs(w[n-m]) for m in I)
        mask = fsum(abs(U[m]-Vs[m])*abs(w[n-m]) for m in I)
        require(total <= moved + mask + 1e-10, "triangle", n, name)
        print(f"  W={name} absdiff={total:.6f} move={moved:.6f} mask={mask:.6f}")
    return I, V, P


def crt(n, I, V, P):
    # Keep zero-mu divisors as a separate test of the congruence count.
    H = isqrt((n-1)//4)
    mods = range(1, H+1)
    direct = Counter((d, e) for m in I for d in D[m] if d <= H
                     for e in D[n-m] if e <= H)
    # Scale one- and two-variable residual Euler coefficients by d and d*e.
    h1 = {d: prod(1 if n % p == 0 else Q(-1, p-1) for p in PR[d]) for d in mods}
    h2 = {(d, e): prod((p if n % p == 0 else 0)-1 for p in PR[d])
          for d in mods for e in mods if PR[d] == PR[e]}
    w = {d: .5*log(n/(4*d*d)) for d in mods}
    mixed, both, D1, D2 = [], [], [], []
    incompatible = shared = 0
    for d in mods:
        phi = sum(gcd(d, i) == 1 for i in range(d))
        ar = [m for m in I if P[m] and (n-m) % d == 0]
        require(gcd(n, d) == 1 or not ar, "prime class", n, d)
        mixed.append(MU[d]*w[d]*fsum(P[m] for m in ar)/log(n))
        coef = Q(d*MU[d], phi) if gcd(n, d) == 1 else Q(0)
        require(coef == sum(h1[r]*MU[d//r] for r in D[d]), "D1", n, d)
        D1.append(float(coef)*w[d]/d)
        for e in mods:
            g = gcd(d, e)
            ell = d*e//g
            good = n % g == 0
            if good:
                base = d*((n//g)*pow(d//g, -1, e//g) % (e//g))
                c = (I.stop-1-base)//ell - (I.start-1-base)//ell
                require(abs(3*c*ell-n) <= 3*ell, "CRT rounding", n, d, e)
                shared += g > 1 and c > 0
                if g > 1:
                    reject("discard-shared", 0, c, (n, d, e))
            else:
                c = 0
                incompatible += 1
                reject("no-compatibility", n//(3*ell), c, (n, d, e))
            require(c == direct[d, e], "CRT count", n, d, e)
            coef2 = g*MU[d]*MU[e] if good else 0
            require(coef2 == sum(h2.get((r, s), 0)*MU[d//r]*MU[e//s]
                                 for r in D[d] for s in D[e]), "D2", n, d, e)
            D2.append(coef2*w[d]*w[e]/(d*e))
            both.append(MU[d]*MU[e]*w[d]*w[e]*c)
    vv = fsum(V[m]*V[n-m] for m in I)
    pv = fsum(P[m]*V[n-m] for m in I)
    require(abs(vv-fsum(both)/log(n)**2) < 1e-10 and
            abs(pv-fsum(mixed)) < 1e-10, "CRT weighted", n)
    require(abs(vv*log(n)**2 - n/3*fsum(D2)) <= fsum(w.values())**2 <= n/4,
            "D2 floor cost", n)
    print(f"  CRT pairs={H**2} incompatible={incompatible} shared_hit={shared} "
          f"D1={fsum(D1):.7f} D2={fsum(D2):.7f} VV={vv:.6f} PV={pv:.6f}")


def local(n):
    kinds = Counter()
    for g in [v for v in (1, 2, 3, 4, 6, 8, 9, 11, 13, 16) if n % v == 0]:
        M = n//g
        for A, B in [(1, 1), (2, 3), (3, 2), (5, 1)]:
            if gcd(A*B, M) != 1:
                continue
            q = 7*B
            if gcd(M, 7) != 1:
                q = 17*B
            for d in range(2, 32):
                if not MU[d] or gcd(d, A*q) > 1:
                    continue
                inv = pow(q, -1, d)
                good = bad = line = 0
                for u in range(d):
                    for v in range(d):
                        x = (M - A*u*v)*inv % d
                        good += gcd(u*v*x, d) == 1
                        bad += (u*v*x) % d == 0
                        if u == 1:
                            line += gcd(v*x, d) == 1
                b = {p: p-1-(M % p != 0) for p in PR[d]}
                require(good == prod((p-1)*b[p] for p in PR[d]) and
                        bad == prod(p*p-(p-1)*b[p] for p in PR[d]) and
                        line == prod(b.values()), "local", n, g, A, B, d)
                if len(PR[d]) == 1:
                    p = d
                    kinds["divides" if M % p == 0 else "unit"] += 1
                    if p == 2:
                        kinds["two-empty" if good == 0 else "two-live"] += 1
                    reject("use-N-after-reduction", (p-1)*(p-1-(n % p != 0)),
                           good, (n, g, A, B, p))
                    reject("omit-x", (p-1)**2, good, (n, g, A, B, p))
                else:
                    kinds["CRT"] += 1
    print("  local " + " ".join(f"{k}={v}" for k, v in kinds.items()))


def boxes(n, I):
    # Finite algebra only: y=5, smooth coefficients on {2,3}. Enlarged box.
    Y = 5
    ab = (1, 2, 3, 4, 6, 9, 12)
    lo = isqrt(n)//2 + 1
    hi = isqrt(25*n//16)
    require(log(hi/lo) <= 1, "box width", n)
    box = range(lo, hi+1)
    def direct_side(m):
        for a in ab:
            if m % a == 0 and gcd(m//a, 6*n*a) == 1:
                for u in D[m//a]:
                    if u in box:
                        yield a, u, m//(a*u)
    direct = Counter()
    for m in I:
        for a, u, v in direct_side(m):
            for b, w, x in direct_side(n-m):
                direct[a, b, u, v, w, x] += 1
    actual = Counter()
    for a in ab:
        for b in ab:
            g = gcd(a, b)
            A, B, M = a//g, b//g, n//g
            if n % g or gcd(A*B, M) > 1:
                continue
            for w in box:
                if gcd(w, 6*n*a*b) > 1:
                    continue
                q = B*w
                C = M*pow(A, -1, q) % q
                require(gcd(q, C) == 1, "unit", n, a, b, w)
                for u in box:
                    if gcd(u, q) > 1:
                        continue
                    start = C*pow(u, -1, q) % q
                    for v in range(start, (M-1)//(A*u)+1, q):
                        x = (M-A*u*v)//q
                        if (a*u*v in I and gcd(u*v*w*x, n*a*b) == 1 and
                                all(u*v*w*x % p for p in (2, 3) if p < Y)):
                            actual[a, b, u, v, w, x] += 1
    require(actual == direct, "boxes", n)
    both = sum(a == b == 1 and n**49 <= u**100 <= n**51 and
               n**49 <= w**100 <= n**51 for a, b, u, v, w, x in direct)
    common = sum(gcd(a, b) > 1 for a, b, *_ in direct)
    repeats = sum(any((u*v*w*x) % (p*p) == 0 for p in {*PR[u], *PR[v], *PR[w], *PR[x]})
                  for a, b, u, v, w, x in direct)
    reject("drop-rough-squares", len(direct)-repeats, len(direct), n)
    print(f"  finite boxes=[{lo},{hi}] y=5 count={len(direct)} gcd_ab_gt1={common} "
          f"rough_repeats={repeats} a=b=1_narrow={both}")


def fourier(a):
    # Treat log p as a formal variable indexed by p. Integrate on each
    # linear segment via its slope and intercept, collecting monomials.
    knots = [d for d in D[a] if MU[d]]
    area, first = Counter(), Counter()
    waves = {t: 0j for t in (.125, .5, 1., 3., 20.)}
    def add(dest, scale, factors):
        subs = [()]
        for d in factors:
            subs = [mon+(p,) for mon in subs for p in PR[d]]
        for mon in subs:
            dest[tuple(sorted(mon))] += scale
    require(sum(MU[d] for d in knots) == 0 and
            all(sum(MU[d] for d in knots if d % p == 0) == 0 for p in PR[a]),
            "right tail", a)
    for l, r in zip(knots, knots[1:]):
        active = [d for d in knots if d <= l]
        slope = sum(MU[d] for d in active)
        intercept = -fsum(MU[d]*log(d) for d in active)
        for d, sign in [(l, -1), (r, 1)]:
            add(area, Q(sign*slope, 2), (d, d))
            add(first, Q(sign*slope, 3), (d, d, d))
            for k in active:
                add(area, -sign*MU[k], (k, d))
                add(first, -Q(sign*MU[k], 2), (k, d, d))
            x = log(d)
            for t in waves:
                z = -1j*t
                waves[t] += sign*exp(z*x)*((slope*x+intercept)/z-slope/z**2)
    key = tuple(PR[a])
    require(area == Counter({key: 1} if len(key) == 2 else {}), "area", a)
    expected = Counter()
    if len(key) == 2:
        for p in key:
            expected[tuple(sorted(key+(p,)))] = Q(1, 2)
    if len(key) == 3:
        expected[key] = -1
    require(first == expected, "moment", a)
    err = max(abs(waves[t] + prod(1-exp(-1j*t*log(p)) for p in key)/t**2)
              for t in waves)
    require(err < 1e-10, "Fourier", a, err)
    print(f"  G_{a} knots={len(knots)} exact area/first OK Fourier max error={err:.2e}")
    return [(d, MU[d]) for d in knots]


def constants():
    # All decimals here are exact rationals.
    h, Y, r = map(Q, (".51", ".49", ".002"))
    single = (h+r)/2 + h-Y
    per_w = single + 6*r
    summed, w_error = per_w + h, 1-Y+2*r
    outer = Q(".90")+2*r
    require((single, per_w, summed, w_error, outer) ==
            tuple(map(Q, (".276", ".288", ".798", ".514", ".904"))),
            "box exponents")
    require(max(summed, w_error) < Q(".81") and outer < 1 and
            1-2*r-h > Q(".48") and 6*Q(".0001")/r == Q(".3"), "slack")
    require((Q(3, 2)-2*Q(1, 30))**2 > 2 and Q(1, 30) > Q(1, 40),
            "rho and final exponent")
    require(Q(".001")*10**6 == 1000 and Q(".001")-Q(".00005") == Q(".00095"),
            "exception thresholds")
    loss = Q(15, 2) + 2
    require(loss-Q(999, 2) == -490 and loss-50 == Q("-40.5"), "fourth moments")
    require((1-4, 1-10+6, 1-10+2) == (-3, -3, -7), "BV powers")
    print("  exponents single=.276 per_w=.288 sum=.798 w_error=.514 outer=.904")
    print("  normalized powers smooth=-490 big_square=-40.5 BV=(-3,-3,-7)")
    require(Q(17, 12)**2 > 2, "rho > 1/12")
    print(f"  rho={1.5-sqrt(2):.10f} rho > 1/12, rho/2 > 1/30 > 1/40")


def main():
    # Hand check: N=14 has m=5,...,9; only 7+7 contributes to [P,P].
    tiny = [mark(D[m], m) if MU[m] else 1 for m in range(5, 10)]
    require(tiny == [5, 4, 7, 1, 1], "tiny")
    reject("delete-midpoint", 0, int(tiny[2] != 1), 14)
    print("N=14 exp(2LU)=(5,4,7,1,1), midpoint retained")
    print("For all samples Vhalf uses sqrt(N)/2. R10 is the actual short cutoff.")
    for n in SAMPLES:
        I, V, P = pairs(n)
        crt(n, I, V, P)
        local(n)
        boxes(n, I)
        gc.collect()
    print("Fourier and exponent checks")
    require(fourier(6) == fourier(12) and fourier(30) == fourier(60), "prime powers")
    for a in (210, 2310):
        fourier(a)
    constants()
    print("Injected errors, first witness and wrong vs correct value")
    require(len(FAULTS) == 12, "missing fault", list(FAULTS))
    for fault, (witness, wrong, correct) in sorted(FAULTS.items()):
        print(f"  {fault} {witness}: {wrong} vs {correct}")
    print(f"PASS total positions={sum((2*n-1)//3-n//3 for n in SAMPLES)} "
          f"CRT pairs={sum(isqrt((n-1)//4)**2 for n in SAMPLES)} "
          f"mutations={len(FAULTS)}. Finite checks only.")


if __name__ == "__main__":
    main()
