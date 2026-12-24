"""Finite checks for centred reflection. Python 3.14, standard library only."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product, takewhile
from math import cos, fsum, gcd, log, pi, prod, sin, tau

K = range(4)
EPS = 2e-10


def check(condition, what):
    if not condition:
        raise AssertionError(what)


def reject(name, bad_test):
    try:
        bad_test()
    except AssertionError:
        print("REJECT", name)
        return
    raise AssertionError("undetected fault " + name)


def factors(x):
    f = []
    p = 2
    while p * p <= x:
        while x % p == 0:
            f.append(p)
            x //= p
        p += 1
    if x > 1:
        f.append(x)
    return tuple(f)


def window(n, m):
    return n < 3*m < 2*n and gcd(n, m) == 1


def bin_of(n, p):
    if p**6 <= n:
        return None
    return next((i for i in K if n**(i+2) <= p**12 < n**(i+3)), None)


def weight(m, f):
    """Twice W in the free basis log_N p. Check by paired small divisors."""
    if len(set(f)) < len(f):
        return (0,) * len(f)
    full, half = [0]*len(f), [0]*len(f)
    for bits in product((0, 1), repeat=len(f)):
        a = prod(p for p, bit in zip(f, bits) if bit)
        mu = (-1)**sum(bits)
        for j, bit in enumerate(bits):
            u = mu * (1 - 2*bit)
            full[j] += u if a*a < m else -u
            if a*a < m and len(f) % 2 == 0:
                half[j] += 2*u
    check(full == half, ("W", m))
    if len(f) == 2:
        check(full == [4, 0], "semiprime weight")
    return full


def source(n):
    vals, labels, weights = {}, {}, {}
    for m in range(2, n):
        if not window(n, m):
            continue
        f = factors(m)
        vals[m] = f
        if len(f) == 1:
            labels[m] = 0
        if len(f) == 2 and f[0] < f[1] and f[0]**6 > n:
            labels[m] = f[0]
        w = weight(m, f)
        if any(w):
            check(len(f) % 2 == 0 and len(f) == len(set(f)), "W support")
            weights[m] = (f, w)
    # Independent construction by prime products, including both open endpoints.
    primes = []
    for x in range(2, (2*n)//3+1):
        if all(x%p for p in takewhile(lambda p:p*p<=x, primes)):
            primes.append(x)
    prim = [p for p in primes if n % p]
    other = {p: 0 for p in prim if 3*p > n and 3*p < 2*n}
    for p in prim:
        if 3*p*p >= 2*n:
            break
        if p**6 <= n:
            continue
        for q in prim:
            if 3*p*q >= 2*n:
                break
            if p < q and 3*p*q > n:
                check(p*q not in other, "unique labels")
                other[p*q] = p
    check(labels == other, "trial division vs prime products")
    return labels, weights, len(vals)


def exact(n, labels, weights):
    """Integer count identities and finite residual identity with rational test data."""
    pairs = {m: (p, labels[n-m]) for m,p in labels.items() if n-m in labels}
    pairs_count = Counter(pairs.values())
    c = len(pairs)
    if not c:
        print("N", n, "C=0 stop")
        return pairs
    dpp = pairs_count[0, 0]
    u = sum(p == 0 for p,r in pairs.values())
    t = [sum(bool(p) and bin_of(n, p) == i for p,r in pairs.values()) for i in K]
    r = [Q(x,c) for x in t]
    check(sum(t) + u == c, "partition")
    check(all(p != q or not p for p,q in pairs.values()), "shared divisor")
    check(all(pairs[n-m] == (q,p) for m,(p,q) in pairs.items()), "symmetry")
    a = [{x: 1 for x,p in labels.items() if p and bin_of(n,p) == i} for i in K]
    A = {x: 1 for x,p in labels.items() if p}
    P = {x: 1 for x,p in labels.items() if not p}

    def br(v, w):
        return sum(z*w[n-x] for x,z in v.items() if n-x in w)

    h = [{x: a[i].get(x,0) - r[i] for x in labels} for i in K]
    cov = [[br(h[i],h[j]) for j in K] for i in K]
    for i,j in product(K, repeat=2):
        check(cov[i][j] == br(a[i],a[j]) - t[i]*r[j], "covariance")
        check(cov[i][j] == br(a[i],h[j]), "one-sided")
    check(sum(map(sum,cov)) == dpp-Q(u*u,c), "total")
    phi = sum(gcd(x,n)==1 for x in range(1,n))
    m,v = u-dpp,len(labels)
    H = [sum(col.values()) for col in h]
    check(sum(map(sum,cov))-sum(H)**2/phi ==
          dpp-Q(u*u,c)-(len(P)-Q(u*v,c))**2/phi, "principal total")
    if c>dpp:
        c0 = c-dpp
        b0 = [{x: a[i].get(x,0)-Q(t[i],c0) for x in labels} for i in K]
        gamma = Q(0)
        for i,j in product(K,repeat=2):
            rij = br(a[i],b0[j])
            check(rij == cov[i][j]-Q(t[i]*t[j]*dpp,c*c0), "PP correction")
            check(br(b0[i],b0[j]) == rij+Q(t[i]*t[j]*dpp,c0*c0), "two-sided PP")
            gamma -= rij-len(a[i])*sum(b0[j].values())/phi
        check(gamma == Q(m*m,c0)+len(A)*sum(sum(col.values()) for col in b0)/phi, "Gamma")
        if n == 128:
            reject("drop PP from two-sided product", lambda:
                   check(br(b0[0],b0[0]) == br(a[0],b0[0]),"PP term"))
    print("N", n, "C,U,D", c,u,dpp, "T", *t, "sumK", dpp-Q(u*u,c))
    # B and d_i are arbitrary in the EXACT algebra. Probe rational specializations
    # of log_N(p), not approximations to an asymptotic singular series.
    B = Q(n,100)
    di = [Q(6-i,11) for i in K]
    d = sum(di)
    for cutoff in (25000, 8):
        w = {}
        for x,(f,v) in weights.items():
            if n.bit_length() <= cutoff or f[0]**cutoff > n:
                w[x] = Q(sum((p % 17+1)*u0 for p,u0 in zip(f,v)), 31)
        e0 = br(w,w)-dpp
        ei = [br(a[i],w)+br(a[i],P)-2*B*di[i] for i in K]
        M = [2*B*di[i]-br(a[i],w) for i in K]
        T = [M[i]+br(a[i],A) for i in K]
        C = br(w,w)+2*sum(M)+br(A,A)
        dc = e0-2*sum(ei)
        check(C == c+dc and all(T[i] == t[i]-ei[i] for i in K), "recovery")
        test = [r, [Q(2*i+1,7) for i in K]]
        if C > B/20:
            test.append([max(Q(0), min(Q(1), x/C)) for x in T])
        for s in test:
            b = [di[i]+(1-d)*s[i] for i in K]
            es = [di[i]-(1+d)*s[i] for i in K]
            e = [di[i]-(1+d)*r[i] for i in K]
            F = [{x: a[i].get(x,0)+s[i]*(w.get(x,0)-A.get(x,0))
                  for x in w.keys() | A.keys()} for i in K]
            for i,j in product(K, repeat=2):
                correction = (c*(s[i]-r[i])*(s[j]-r[j]) + s[j]*ei[i] + s[i]*ei[j]
                              + s[i]*s[j]*dc + B*(e[i]*e[j]-es[i]*es[j]))
                left = br(F[i],F[j])-B*b[i]*b[j]
                right = cov[i][j]-B*e[i]*e[j]+correction
                check(left == right, "exact correction")
                if n == 210 and cutoff == 25000 and s is r and i == j == 0:
                    reject("wrong sign of corrected e_i e_j", lambda:
                           check(left == right+2*B*e[i]*e[j], "sign"))
    return pairs



def transport(n, pairs):
    labels = sorted({p for p,q in pairs.values() if p})
    edges = set(pairs.values())
    v = [Counter(p for m,(p,q) in pairs.items() if m%5 == a) for a in range(5)]
    witnesses = {}
    for a,b in enumerate((n-a)%5 for a in range(5)):
        for p,q in product(v[a], v[b]):
            if p and q and bin_of(n,p)+2 <= bin_of(n,q) and (p,q) not in edges:
                witnesses.setdefault((p,q), (a, v[a][p], v[b][q]))
    p,q = min(witnesses)
    first = (p,q,*witnesses[p,q])
    print("holdout", n, "pairs", len(witnesses), "first", *first)
    expected = {40014:(50,(7,149,1,54,2)),65546:(133,(7,41,2,36,8))}
    check((len(witnesses),first) == expected[n], "witness")
    ratios = []
    for mod in (1,5):
        tables = {}
        for a in range(mod):
            x = Counter(p for m,(p,q) in pairs.items() if m%mod == a)
            y = Counter(q for m,(p,q) in pairs.items() if m%mod == a)
            c = x.total()
            if not c:
                continue
            # Remove the prime row and column. Rebuild every other entry, then
            # independently sum both marginals and check transpose consistency.
            V = c-x[0]-y[0]
            template = {(p,q):x[p]*y[q] for p,q in product(labels,repeat=2) if p!=q}
            scale = Q(V,sum(template.values()))
            table = {k:w*scale for k,w in template.items()}
            for p in labels:
                table[p,0] = x[p]-sum(table[p,q] for q in labels if q!=p)
                table[0,p] = y[p]-sum(table[q,p] for q in labels if q!=p)
            table[0,0] = c-sum(table.values())
            check(min(table.values()) >= 0 and table[0,0] == 0, "nonnegative zero PP")
            rx,ry = Counter(),Counter()
            for (p,q),entry in table.items():
                rx[p] += entry
                ry[q] += entry
                if p*q and entry:
                    check(c*entry/(x[p]*y[q]) == scale*c < 1, "attainment")
            check(rx == x and ry == y, "transport margins")
            tables[a] = table
            ratios.append(str(c*scale))
            print("transport", n, mod, a, "C", c, "PP", table[0,0], "ratio", c*scale)
        for a,table in tables.items():
            check(tables[(n-a)%mod] == {(q,p):u for (p,q),u in table.items()}, "transpose")
    expected_ratios = {40014:"17901/106598 145/779 6160/47087 145/779",
                       65546:"49640/150119 1269/3721 3416/11023 1269/3721"}
    check(" ".join(ratios) == expected_ratios[n], "transport ratios")


def real_weights(n, labels, weights, pairs):
    w = {x: fsum(u*log(p) for p,u in zip(f,v))/(2*log(n)) for x,(f,v) in weights.items()}
    ww = fsum(a*w.get(n-x,0) for x,a in w.items())
    for x,p in labels.items():
        exact_w = 2*log(p)/log(n) if p else 0
        check(abs(w.get(x,0)-exact_w) < EPS, "W on E")
    print("real W", len(w), "layers", dict(sorted(Counter(len(f) for f,v in weights.values()).items())),
          "WW", f"{ww:.9f}")
    if pairs:
        # The identity works at any normalization. Use B0 with no singular
        # factor to avoid introducing a numerical infinite-product estimate.
        B0 = n/(3*log(n)**2)
        d = log(5)
        di = [log((i+3)*(10-i)/((i+2)*(9-i))) for i in K]
        near(sum(di),d)
        C = len(pairs)
        D = sum(p==q==0 for p,q in pairs.values())
        A = [{x for x,p in labels.items() if p and bin_of(n,p)==i} for i in K]
        T = [sum(x in pairs for x in a) for a in A]
        r = [t/C for t in T]
        aa = [[sum(n-x in b for x in a) for b in A] for a in A]
        M = [2*B0*di[i]-fsum(w.get(n-x,0) for x in A[i]) for i in K]
        err = [sum(labels.get(n-x)==0 for x in A[i])-M[i] for i in K]
        C0 = ww+2*sum(M)+sum(map(sum,aa))
        near(C0-C,ww-D-2*sum(err))
        if C0 > B0/20:
            s = [max(0,min(1,(M[i]+sum(aa[i]))/C0)) for i in K]
            b = [di[i]+(1-d)*s[i] for i in K]
            es = [di[i]-(1+d)*s[i] for i in K]
            e = [di[i]-(1+d)*r[i] for i in K]
            F = [{x: (x in A[i])+s[i]*(a-bool(labels.get(x))) for x,a in w.items()} for i in K]
            for i,j in product(K,repeat=2):
                val = fsum(v*F[j].get(n-x,0) for x,v in F[i].items())-B0*b[i]*b[j]
                k = aa[i][j]-C*r[i]*r[j]
                shift = (C*(s[i]-r[i])*(s[j]-r[j])+s[j]*err[i]+s[i]*err[j]
                         +s[i]*s[j]*(C0-C)+B0*(e[i]*e[j]-es[i]*es[j]))
                near(val,k-B0*e[i]*e[j]+shift)
    return w


def near(a,b):
    check(abs(a-b) < EPS, ("absolute error",a,b))


def kernel(n, R):
    """Independent primitives on arcs and complementary gaps, vs centre-width sum."""
    intervals = []
    centres = []
    for q in range(1,R+1):
        for a in range(q):
            if gcd(a,q) != 1:
                continue
            centre = Q(a,q)
            w = Q(R,q*n)
            centres.append((float(centre),float(w)))
            for shift in (-1,0,1):
                l = max(Q(0), centre+shift-w)
                r = min(Q(1), centre+shift+w)
                if l < r:
                    intervals.append((l,r))
    intervals.sort()
    gaps = [(b,c) for (_,b),(c,_) in zip(intervals,intervals[1:])]
    check(all(l <= r for l,r in gaps), "overlapping arcs")
    def primitive(k,t):
        t = float(t)
        return t if k == 0 else complex(sin(tau*k*t),-cos(tau*k*t))/(tau*k)
    major,minor = {},{}
    for k in range(2-n,n-1):
        u = sum(primitive(k,r)-primitive(k,l) for l,r in intervals)
        v = sum(primitive(k,r)-primitive(k,l) for l,r in gaps)
        w = fsum(cos(tau*k*a)*sin(tau*k*d)/(pi*k) if k else 2*d for a,d in centres)
        near(u,w)
        near(v+u,int(k==0))
        major[k],minor[k] = u.real,v.real
    return major,minor


def spectral(n, labels, w):
    # n = 2^h. Direct product generated by -1 and 5, including n=8.
    units = list(range(1,n,2))
    d = n//4
    loc = {(-1)**a*pow(5,j,n)%n:(a,j) for a in (0,1) for j in range(d)}
    check(sorted(loc) == units, "unit enumeration")
    chars = {}
    for b,k in product((0,1), range(d)):
        chars[b,k] = [(-1)**(a*b)*complex(cos(tau*k*j/d),sin(tau*k*j/d))
                      for a,j in map(loc.get,units)]
    size = len(units)
    def dot(x,y):
        return sum(a*b for a,b in zip(x,y))
    def star(x):
        return [a.conjugate() for a in x]
    for a,b in product(chars, repeat=2):
        near(dot(star(chars[a]),chars[b])/size, int(a==b))
    def projection(remove):
        check(all((b,-k%d) in remove for b,k in remove), "not closed")
        def apply(v):
            c = {a:dot(star(u),v)/size for a,u in chars.items()}
            r = [v[j]-sum(chars[a][j]*c[a] for a in remove) for j in range(size)]
            s = [sum(chars[a][j]*c[a] for a in chars.keys()-remove) for j in range(size)]
            for a,b in zip(r,s):
                near(a,b)
                near(a.imag,0)
            near(dot(v,v)-dot(r,r),size*sum(abs(c[a])**2 for a in remove))
            return [a.real for a in r]
        return apply
    R = next(t for t in range(1,n) if (t+1)**3 > n)
    J = next(t for t in range(1,n) if (t+1)**4 > n)
    major,minor = kernel(n,R)
    def apply_arc(M,v):
        return [fsum(M[x+y-n]*a for y,a in zip(units,v)) for x in units]
    P0 = projection({(0,0)})
    delta3 = [int(x==3) for x in units]
    comm = P0(apply_arc(major,delta3))[0]-apply_arc(major,P0(delta3))[0]
    print("spectral", n, "phi", size, "R,J", R,J, "commutator(1,3)", f"{comm:.12f}")
    if n == 8:
        near(comm,-1/(6*pi))
        reject("commute principal deletion with arcs", lambda:near(comm,0))
        return
    remove = {(0,0), (1,0), (0,1), (0,d-1)}
    reject("one-sided conjugate deletion", lambda:projection(remove-{(0,1)}))
    proj = projection(remove)
    pairs = [(x,p) for x,p in labels.items() if n-x in labels]
    def col(i):
        def flag(p):
            return int(bool(p) and bin_of(n,p) == i)
        r = sum(flag(p) for x,p in pairs)/len(pairs)
        return [flag(labels.get(x,0))+r*(w.get(x,0)-bool(labels.get(x,0))) for x in units]
    f,g = col(0),col(2)
    ticks = [x for x in range(1,n) if n < 3*x < 2*n]
    blocks = [set(ticks[b*len(ticks)//J:(b+1)*len(ticks)//J]) for b in range(J)]
    left = [[a*(x in B) for x,a in zip(units,f)] for B in blocks]
    right = [[a*(n-x in B) for x,a in zip(units,g)] for B in blocks]
    for b,c in product(range(J), repeat=2):
        if b != c:
            near(dot(left[b],right[c][::-1]),0)
    def matrix(W):
        return [[dot(proj(u),apply_arc(W,proj(v))) for v in right] for u in left]
    M,H = matrix(major),matrix(minor)
    for b,c in product(range(J),repeat=2):
        u,v = proj(left[b]),proj(right[c])
        near(M[b][c]+H[b][c],dot(u,v[::-1]))
        near(dot(proj(u),u),dot(u,u))
        spec = sum((-1)**a[0]*dot(star(chars[a]),left[b])*dot(chars[a],right[c])
                   for a in chars.keys()-remove)/size
        near(M[b][c]+H[b][c],spec)
    near(sum(map(sum,H)), dot(proj(f),apply_arc(minor,proj(g))))
    near(sum(map(sum,M)), dot(proj(f),apply_arc(major,proj(g))))
    print("removed", sorted(remove), "bins 1,3")
    for name,B in (("major",M),("minor",H)):
        for row in B:
            print(name, *(f"{x:.10f}" for x in row))
    reject("omit reflected block order", lambda:
           near(sum(map(sum,M))+sum(map(sum,H)),dot(proj(f),proj(g))))
    # Exhaust the stress-test budget of two additional characters, with
    # conjugation closure, and optimize after evaluating every deletion.
    base = (0,0)
    real = sorted(a for a in chars if a!=base and 2*a[1]%d==0)
    pool = [s for j in range(3) for s in combinations(real,j)]
    pool.extend(((b,k),(b,d-k)) for b,k in chars if 0<k<d//2)
    scores = []
    for extra in pool:
        cut = projection({base,*extra})
        scores.append((dot(cut(f),apply_arc(minor,cut(g))),extra))
    check(len(scores)==37,"deletion count")
    print("post hoc, <=2 extra",len(scores),"min",min(scores),"max",max(scores))


def rank_one_table():
    """Exact countercheck for 20261224-429349613-分段亏损的维数与秩一反测.md. B=1, C is a rational table mass."""
    d = [Q(a, 20) for a in (8, 6, 5, 5, 4, 4)]
    ids, total = range(len(d)), sum(d)
    w = [[u*v for v in d] for u in d]
    t = [d[i] + sum(w[i]) for i in ids]
    c = sum(t) + total
    e = [d[i] - (1+total)*t[i]/c for i in ids]
    y = [[w[i][j] - t[i]*t[j]/c - e[i]*e[j] for j in ids] for i in ids]
    check(c == Q(144, 25) and sum(map(sum, y)) == -Q(169, 324), "rank one mass")
    for i, j, h in product(ids, repeat=3):
        check(y[i][j] == -(1+c)*d[i]*d[j]/c**2 < 0, "rank one sign")
        check(t[i]*y[j][h] == t[j]*y[i][h], "row contrast")
    for (i, j), (p, q) in product(combinations(ids, 2), repeat=2):
        check(t[i]*(t[p]*y[j][q] - t[q]*y[j][p]) ==
              t[j]*(t[p]*y[i][q] - t[q]*y[i][p]), "four cells")
    print("rank one PP=0 C", c, "sum Y", sum(map(sum, y)), "225 contrasts vanish")


def finite_templates(n, pairs, weights, labels):
    """Keep finite calibration errors. No approximation to the singular series."""
    c = len(pairs)
    if not c:
        return
    pp = sum(p == r == 0 for p, r in pairs.values())
    u = sum(p == 0 for p, r in pairs.values())
    x, y = Q(u, c), 1-Q(u, c)
    # Synthetic exact B,d test the algebra, including the two finite errors in (2).
    b, d = Q(41, 3), Q(8, 5)
    for aw, ww in [(Q(0), Q(0)), (Q(13, 7), Q(19, 11)), (2*d*b-u+pp, Q(pp))]:
        aa = sum(bool(p and r) for p, r in pairs.values())
        agg = x*x*(aa-b*d*d) + 2*x*y*(aw-b*d) + y*y*(ww-b)
        error = 2*x*y*(aw+u-pp-2*d*b) + y*y*(ww-pp)
        check(agg == pp-Q(u*u,c)-b*(x*d-y)**2+error, "convex calibration")
    if n not in (40014, 65546):
        return
    # Exact bin assignment: index floor(24 log_N p), including all even layers.
    # Use rational sample coefficients on types. Compare grouped vs point counts.
    def slot(p):
        return sum(p**24 >= n**i for i in range(1,25))
    types = {}
    for m in range((n//3)+1, (2*n+2)//3):
        if not window(n, m):
            continue
        f = factors(m)
        if len(f)%2 or len(f) != len(set(f)):
            continue
        key = tuple(slot(p) for p in f)
        types[m] = key
        check((len(key) == 2 and key[0] >= 4) ==
              (m in labels and labels[m] != 0), "template A")
    check(set(weights) <= set(types), "even layers")
    table = Counter((a, types[n-m]) for m,a in types.items() if n-m in types)
    margins = Counter(types.values())

    def coeff(key):
        return sum((-1)**len(t)*abs(sum(key)-2*sum(t)) for size in range(len(key)+1)
                   for t in combinations(key, size))
    cols = [{key: int(len(key) == 2 and key[0] >= 4) for key in margins},
            {key: Q(coeff(key),48) for key in margins}]
    for f,g in product(cols, repeat=2):
        direct = sum(f[key]*g[types[n-m]] for m,key in types.items() if n-m in types)
        model = b*sum(f[key] for key in types.values())*sum(g[key] for key in types.values())
        grouped = sum(f[a]*g[z]*(table[a,z]-b*margins[a]*margins[z])
                      for a,z in product(margins, repeat=2))
        check(grouped == direct-model, "type regrouping")
    print("fixed mesh", n, len(margins), "types", len(table), "occupied cells")


def main():
    rank_one_table()
    # A 2x2 check with the same marginals and a change of sign after centering.
    for table in (((3,1),(1,3)), ((0,4),(4,0))):
        x,y = map(sum,table)
        check(x == y == 4 and all(sum(c)==4 for c in zip(*table)), "margins")
        check(table[1][1]-Q(y*y,8)==table[0][0]-Q(x*x,8), "four cells")
        print("abstract PP, centered",table[0][0],table[1][1]-Q(y*y,8))
    check(not window(18,6) and not window(18,12) and not window(22,11), "endpoints")
    check(bin_of(64,2) is None and bin_of(16,2)==1, "strict lower and internal edge")
    labels,weights,_ = source(52)
    check(window(52,25) and 25 not in labels and 25 not in weights,"nonsquarefree")
    reject("closed threshold",lambda:check(bin_of(64,2)==0,"endpoint"))
    reject("accept equal prime factors",lambda:check(25 in labels,"square"))
    reject("retain common factor",lambda:check(window(22,11),"midpoint"))
    for n in (6,8,12,128,210,1006,2310,2312,30030,40014,65546):
        labels,weights,h = source(n)
        print("I units",h,"E",len(labels))
        pairs = exact(n,labels,weights)
        finite_templates(n,pairs,weights,labels)
        w = real_weights(n,labels,weights,pairs)
        if n in (8,128):
            spectral(n,labels,w)
        if n in (40014,65546):
            transport(n,pairs)
    print("PASS finite tests only")


if __name__ == "__main__":
    main()
