"""Independent rational and integer checks for SV-89.

These finite checks cover identities, exponent comparisons, and witnesses.
They do not prove the underlying analytic estimates or a prime-pair bound.
"""
from __future__ import annotations

import itertools as it
import math
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import isqrt, prod

if not __debug__:
    raise RuntimeError("Assertions required")

@cache
def factor(n):
    assert n > 0
    fs = []
    i = 2
    while i*i <= n:
        while n % i == 0:
            fs.append(i)
            n //= i
        i += 1 if i == 2 else 2
    if n > 1:
        fs.append(n)
    return tuple(fs)


@cache
def divisors(n):
    ans = [1]
    for p, e in Counter(factor(n)).items():
        ans = [m*p**t for m in ans for t in range(e+1)]
    return tuple(sorted(ans))


def prime(n):
    return n >= 2 and len(factor(n)) == 1


@cache
def mu(n):
    f = factor(n)
    return (-1)**len(f) if len(set(f)) == len(f) else 0


@cache
def phi(n):
    return math.prod(p**(e-1)*(p-1) for p,e in Counter(factor(n)).items())


@cache
def ram(q, n):
    g = math.gcd(q, n)
    return mu(q//g)*phi(q)//phi(q//g)


def cutoff(n, i, k):
    lo, hi = 0, n+1
    while lo+1 < hi:
        m = (lo+hi)//2
        if m**k <= n**i:
            lo = m
        else:
            hi = m
    return lo


def vector_sum(terms):
    c = Counter()
    for a, f in terms:
        for k, v in f.items():
            c[k] += a*v
    return {k: v for k,v in c.items() if v}


def formal_vaughan():
    # V1,V8,V10: each log prime is an independent variable. Coefficients
    # in weighted products are compared independently by prime pair.
    checked = 0
    for n in (30, 60, 90, 100, 144, 240, 256, 420, 462, 896):
        z, qmax = cutoff(n,6,25), cutoff(n,12,25)
        assert z*z <= qmax
        vals = range(1,n)
        log = {t: dict(Counter(factor(t))) for t in vals}
        lam = {t: {next(iter(log[t])): 1} if len(log[t]) == 1 else {} for t in vals}
        beta = {t: vector_sum((1, lam[d]) for d in divisors(t) if d > z) for t in vals}
        I, J, R, S = {}, {}, {}, {}
        for t in vals:
            ds = divisors(t)
            inner = [(1 if t <= z else 0,lam[t])]
            inner.extend((mu(d),log[t//d]) for d in ds if d <= z)
            inner.extend((-mu(d),lam[k]) for d in ds if d <= z
                         for k in divisors(t//d) if k <= z)
            I[t] = vector_sum(inner)
            J[t] = vector_sum((mu(d), beta[t//d]) for d in ds if d > z)
            C = [(mu(d),log[t//d]) for d in ds if z < d and d*z < n]
            C.extend((-mu(d), lam[k]) for d in ds if z < d and d*z < n
                     for k in divisors(t//d) if k <= z)
            assert J[t] == vector_sum(C)
            assert J[t] == vector_sum((mu(a),lam[d]) for d in ds if z < d and d*z < t
                                      for a in divisors(t//d) if a > z)
            assert vector_sum([(1,I[t]), (1,J[t])]) == lam[t]
            assert all(h >= 0 for h in beta[t].values())
            S[t] = {1:F(n,phi(n))*sum(F(mu(q)*ram(q,t),phi(q))
                                       for q in range(1,qmax+1) if math.gcd(q,n)==1)}
            R[t] = vector_sum([(1,lam[t]),(-1,S[t])])
            checked += 1

        def pair(f, g):
            return vector_sum((a*b,{tuple(sorted((p,q))):1})
                              for k in vals if math.gcd(k,n) == 1
                              for p,a in f[k].items() for q,b in g[n-k].items())

        base, jj, jr = pair(lam,lam), pair(J,J), pair(J,R)
        assert base == vector_sum([(2,pair(I,lam)),(-1,pair(I,I)), (1,jj)])
        assert base == vector_sum([(1,pair(lam,S)), (1,pair(I,R)), (1,jr)])
        if n == 60:
            # A nonzero degree-one coefficient in [J,R] cannot occur in [J,J].
            linear = [(q,v) for (p,q),v in jr.items() if p == 1 and q != 1 and v]
            assert {t: J[t] for t in vals if math.gcd(t,n)==1 and J[t]} == {49:{7:-1}}
            assert linear == [(7,F(35,8))]
            assert not jj and jr == {(7,11):-1,(1,7):F(35,8)}
            print(f"V8/V9 N={n} z={z} Q={qmax} [J,R] linear log(p) coefficients={sorted(linear)} [J,J]=0; [J,R]=(35/8-log(11))*log(7)")
    print(f"V1/V8/V10 exact formal identities n<N={checked}, 10 targets; star support and prime powers included")


def arithmetic_lemmas():
    # V8 compare each period to the progression main term, including d>Q.
    tests = 0
    for n in (18,30,36,70):
        for d in range(1,23):
            if math.gcd(d,n) > 1:
                continue
            for q in range(1,14):
                if not mu(q) or math.gcd(q,n)>1:
                    continue
                period = math.lcm(n,d,q)
                val = sum(ram(q,m) for m in range(n % d,period,d) if math.gcd(m,n)==1)
                assert val*d*n == period*phi(n)*mu(q)*int(d%q == 0)
                assert sum(F(a*mu(q//a),phi(a)) for a in divisors(q)) == F(1,phi(q))
                tests += 1
    for d in range(1,251):
        assert sum(F(mu(q)**2,phi(q)) for q in divisors(d)) == F(d,phi(d))
        for k in (1,2,3,4,6,8,9,14,25,30):
            assert F(phi(k)*phi(d),phi(k*d)) == F(phi(math.gcd(k,d)),math.gcd(k,d))
    n, q, d = 60, cutoff(60,12,25), 11
    assert math.gcd(d,n) == 1 and d > q
    missing = F(1,phi(d)) - sum(F(mu(r)**2,d*phi(r)) for r in divisors(d) if r<=q)
    assert missing == F(1,110)
    print(f"V8 progressions={tests}, shared-prime local ratios=2500; N=60 d=11 Q={q} missing main per unit={missing}")
    # Position of the endpoints and the composite-modulus alert in V10.
    n = 3542
    assert cutoff(n,6,25) == 7
    for c in ({31:-1,9:1}, {31:-1,9:1,25:1,15:-1}, {31:-1,1:1}):
        assert sum(c.values()) == 0
        assert all(prime(n-t) and math.gcd(n,t)==1 for t in c)
        assert not any(x>7 and t//x>7 for t in c for x in divisors(t))
        if 9 not in c or 15 in c:
            assert all(sum(v for t,v in c.items() if t%p==0)==0 for p in (3,5))
        assert sum(v for t,v in c.items() if t%15==0) == -int(15 in c)
    # With beta fixed, deleting just one endpoint per pair is invisible
    # to every row if the lost mass goes to the prime N-1. Work with
    # coefficient vectors of log p, not decimal samples of logarithms.
    n,z=60,cutoff(60,6,25)
    pairs=[(p,n-p) for p in range(2,n) if math.gcd(n,p)==1 and prime(p) and prime(n-p)]
    removed=[(p,q) for p,q in pairs if p<q]
    assert len(removed)==6 and len(pairs)==2*len(removed)
    edits={p:{p:-1} for p,q in removed}
    edits[n-1]={p:1 for p,q in removed}
    assert prime(n-1) and vector_sum((1,e) for e in edits.values())=={}
    assert all(not any(a>z and (n-p)//a>z for a in divisors(n-p)) for p in edits)
    assert all(p in edits or q in edits for p,q in pairs)
    assert not any(p in edits and q in edits for p,q in pairs)
    assert Counter(tuple(sorted(t)) for t in pairs)==Counter({t:2 for t in removed})
    print(f"V10 N=60 fixed-beta row changes 0; {len(removed)} unordered pairs erased, compensation at p=59")
    print("V10 changes at N=3542: prime 3,5 can miss borrowed composite 15 and endpoint 1")


def split3():
    # V9. Exponents of j via zeta=2^{-j} per rectangle. Exponents
    # of L are pairs (constant,delta-coefficient), handled by exact sums.
    for beta in (0,1):
        outer = 1-beta  # 1 for mu rows, 0 for beta rows
        L1 = (outer-(2-beta), -1)
        L2 = (outer-F(4-2*beta,2), -F(1,2))
        assert L1 == (-1,-1) and L2 == (-1,-F(1,2))
        j_layers = (1+1-1, F(1,2)+F(1,2)-1)
        assert j_layers == (1,0)
    # The small-borrower bound L_A B^2/L^6 for beta, L_B A^2/L^8
    # for mu, follows from the row errors L^-3 and L^-4.
    assert F((-5+5)+(-5+2),2) == -F(3,2)
    assert F(1,2) + F(12,25) == F(49,50) < 1
    assert 2*F(12,25) == F(24,25) < 1
    # Exact finite quadtree with integer proxy L^5=T.  A cell belongs
    # to the level if its parent straddles the cut and its upper corner
    # is inside. Test all remaining cells and disjointness by area.
    trees = nodes = 0
    for T, ratio in it.product((2,4,7,10),(F(11,10),F(3,2),F(2),F(7,3),F(4))):
        edge = ratio*(1-F(1,2*T))
        target = ratio*(1-F(1,T))
        depth = (100*T-1).bit_length()
        cells = [(1,1)]
        area = 0
        for j in range(depth+1):
            k=1<<j
            nxt = []
            counts = [0,0,0]
            for a,b in cells:
                nodes += 1
                if (a+1)*(b+1) <= edge*k*k:
                    counts[0]+=1
                    assert F(a+1,k)*F(b+1,k)+F(5,1000*T) < ratio
                    area += F(1,k*k)
                elif a*b > edge*k*k:
                    counts[1]+=1
                    area += F(1,k*k)
                else:
                    counts[2]+=1
                    if j < depth:
                        nxt.extend(it.product((2*a,2*a+1),(2*b,2*b+1)))
                    else:
                        assert a*b > target*k*k
                        assert (a+1)*(b+1) < ratio*k*k
                        area += F(1,k*k)
            assert counts[0] <= 8*k and counts[2] <= 4*k
            cells = nxt
        assert area == 1 and not cells
        trees += 1
    print(f"V9 exact quadtree instances={trees} visited={nodes} boundary shell OK; L1 rows exponent -1-delta, L2 -1-delta/2, edge -3/2")


class Exponent(tuple):
    """Exact affine function of (u,v,d)."""
    def __new__(cls, *vals):
        return super().__new__(cls, tuple(map(F,vals)))

    def __add__(self, other):
        if not isinstance(other, Exponent):
            other = Exponent(other,0,0,0)
        return Exponent(*[x+y for x, y in zip(self,other)])

    __radd__ = __add__

    def __mul__(self, val):
        return Exponent(*[x*val for x in self])

    __rmul__ = __mul__

    def __neg__(self):
        return (-1)*self

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return (-self)+other


def exponents():
    u,v,d = [Exponent(0,int(j==1),int(j==2),int(j==3)) for j in range(1,4)]
    h = u+v-1
    m = u-d
    assert h+u-(u+v) == u-1
    assert h+d+F(3,2)*v-(u+v) == d+F(3,2)*v-1
    v3 = [h+d+u+2*v, 2*h+d+2*v, 2*h+2*u+v+F(1,2)*(u+m)]
    assert [r-2*(u+v) for r in v3] == [d+v-1,d+2*v-2,F(1,2)*(6*u+2*v-4-d)]
    ae = [2*(v+h+m)+a+b-4*(u+v) for a,b in it.product(
        (v+h+m,2*h+2*m),(2*v+2*d,v+4*d))]
    assert ae == [2*u+4*v-3-d,2*u+3*v-3+d,4*h-2*d,4*u+3*v-4]
    be = [a+b-2*(u+v) for a,b in it.product(
        (v+h+d,2*h+2*d),(2*v+m,v+2*m))]
    assert be == [2*v-1,h-d,2*h+d-u,2*h-v]
    ee = [2*(v+m)+a+b-4*(u+v) for a,b in it.product(
        (v+m,2*m),(2*v+2*h+2*d,2*v+3*h+d,v+4*h+4*d))]
    assert ee == [u+3*v-2-d,2*u+4*v-3-2*d,3*u+4*v-4+d,
                  2*(h-d),3*(h-d),4*u+3*v-4]
    c = [d+v+2*h+2*m+t-2*(u+v) for t in (d,F(3,2)*v)]
    assert c == [2*u+v-2,2*u+F(5,2)*v-2-d]
    bc = 1-u-v+F(1,2)*(h+u+v)
    assert bc+F(7,20)*(h+u+v)+F(1,4)*v == F(3,20)+F(7,10)*(u+v)+F(1,4)*v
    assert bc+F(3,8)*(h+u+v)+F(1,8)*(h+v) == F(7,8)*(u+v)+F(1,8)*v
    print("EXP V3,V4,E3 affine coefficients: I/II 2+3 terms, A 4, B 4, E 6, C 2, Bettin-Chandee 2")
    # Conditions are strict. Every endpoint has at least one equality.
    a,b,c,d,e = F(1,2), F(17,33), F(10,19), F(8,15), F(7,13)
    assert a<b<c<d<e and (2*a,33*b,19*c,15*d,13*e)==(1,17,10,8,7)
    assert (4-7*e,6*e-3,3-5*e,8*e-4)==(F(3,13),F(3,13),F(4,13),F(4,13))
    assert (4-3*F(37,50))/4 == F(89,200)
    for a,t in ((F(1,2),F(63,200)), (F(1,4),F(151,400))):
        assert a+4*t+F(6,25)==2
    print("END 1/2,17/33,10/19,8/15,7/13. At 7/13: I2 upper=A lower=3/13, A upper=I1 lower=4/13; Core-I 89/200, V7 63/200,151/400")


def clip(poly, h):
    """Intersect a rational polygon with a*x+b*y<=c."""
    a,b,c=h
    f=lambda p:a*p[0]+b*p[1]-c
    out = []
    for p,q in zip(poly,poly[1:]+poly[:1]):
        dp,dq=f(p),f(q)
        if dp<=0:
            out.append(p)
        if dp*dq<0:
            out.append(tuple((x*dq-y*dp)/(dq-dp) for x,y in zip(p,q)))
    return out


def region(rect, halfspaces):
    p = rect
    for h in halfspaces:
        p = clip(p,h)
    return p


def box(x0,x1,y0,y1):
    return [(F(x),F(y)) for x,y in ((x0,y0),(x1,y0),(x1,y1),(x0,y1))]


def union_area(lo, hi, components):
    """Inclusion-exclusion from the half-planes; no hard-coded breakpoints."""
    total = F(0)
    start = clip(box(lo,hi,lo,hi),(1,-1,0))
    for r in range(1,len(components)+1):
        for sets in it.combinations(components,r):
            p = region(start, it.chain(*sets))
            total += (-1)**(r-1)*abs(sum(a*d-b*c for (a,b),(c,d)
                                       in zip(p,p[1:]+p[:1])))
    return total  # twice the area, so both halves are represented.


def areas():
    base = [[(1,1,1)], [(1,2,2),(3,1,2)], [(14,19,17),(7,8,8)]]
    middle = base + [[(0,3,2),(11,4,8),(1,2,2),(6,3,5),p] for p in ((12,7,10),(2,5,4))]
    early = [(2,0,1),(1,2,2),(4,3,4)]
    old = middle + [early,[(-19,0,-10),(3,8,6),(8,5,7)]]
    new = [[(1,1,1)],early,[(-2,0,-1),(23,0,12),(2,5,4),(11,4,8)],
           [(-23,0,-12),(13,0,7),(8,5,7)]]
    for lo,hi,expected in (
        (F(6,25),F(19,25),[F(160499,239811),F(1147759,1644201),
                            F(854727577,1153609548),F(21120641,28499484)]),
        (F(1,2),F(37,50),[F(625,90288),F(1375,20304),
                           F(1932625,27304368),F(144875,2023632)])):
        true = [union_area(lo,hi,parts) for parts in (base,middle,old,new)]
        assert true[-1]-true[-2]==F(1,21413)
        vals = [a/(hi-lo)**2 for a in true]
        assert vals==expected, vals
        print(f"AREA [{lo},{hi}] old+new exact={','.join(map(str,vals))} "
              f"pct={float(100*vals[-1]):.8f} delta_area={true[-1]-true[-2]}")
    assert all(8*x+5*y==7 for x,y in ((F(12,23),F(13,23)),
        (F(10,19),F(53,95)), (F(26,49),F(27,49))))
    # Verify every necessary strict slack over each open region. On the
    # closure it can vanish only on indicated facets excluded by the text.
    tiers=[(early,True), (new[2],False), (new[3],True)]
    for tier,(hs,rev) in enumerate(tiers):
        poly = region(box(0,1,0,1),[(1,-1,0),(-1,-1,-1)]+hs)
        assert poly
        for x,y in set(poly):
            u,v = (y,x) if rev else (x,y)
            h = u+v-1
            assert 3*h<=u and h<=1-F(3,2)*v and 1-v>=F(2,5)
            if tier == 0:
                assert 2*v<=1 and 2*u+v<=2 and 3*u+4*v<=4
            if tier == 1:
                assert 11*u+4*v<=8 and 2*u+5*v<=4
            if tier == 2:
                assert 5*u+8*v<=7 and 6*u+5*v<=6 and 4*u+3*v<=4
                assert 4*u+5*v<=5 and 4*u+7*v<=6 and 3*u+8*v<=6 and 5*u+6*v<=6
        print(f"AREA E4-tier={tier+1} rational closure vertices={len(set(poly))} necessary slacks nonnegative")
    # In M3 use (x,h) as coordinates; h>=2x-1 and h>=-1/100.
    # h=0 is the kink of the positive-part cutoff.
    npoints=0
    missing=set()
    for tier,(lo,hi) in enumerate(((F(9,50),F(47,100)),(F(47,100),F(21,40)),
                                     (F(21,40),F(7,13)))):
        for lower,upper in ((-F(1,100),0),(0,F(1,13))):
            polygon=region(box(lo,hi,lower,upper),[(2,-1,1)])
            for a,h in set(polygon):
                npoints+=1
                b=1+h-a
                w=max(h,F(0))
                if a not in (lo,hi):
                    missing.add((a,h))
                assert a<=b
                if tier==0:
                    assert b+a/2<1 and b>4*h and w<1-3*a/2 and 3*w<b
                else:
                    assert a+b/2<1 and 2*a+3*b<3 and w<1-3*b/2 and 3*w<a
                    if tier==1:
                        assert 7*a+4*h<4
                    else:
                        assert 4*a+3*b<4 and 5*a>2+8*h and a>6*h
                        assert a+6*h<=1 and (a+6*h==1)==(a==F(7,13))
    assert missing == {(F(99,200),-F(1,100)),(F(1,2),F(0))}
    assert npoints == 20
    print(f"M3 slacks on {npoints} piece vertices including kinks (x,h)=(99/200,-1/100),(1/2,0); equality only (7/13,1/13)")


def energies():
    # E1 with actual signed coefficients, h>d, h<d, and the 16/45 example.
    assert F(2*8,45)==F(16,45) and F(1,4)<F(16,45)<F(1,2)
    total=0
    for X,Y in ((2,45),(5,11),(9,5),(14,3),(8,8)):
        common = math.lcm(*range(Y,2*Y))
        vals=[(a,b,(-1)**(a+b)) for a in range(X,2*X) for b in range(Y,2*Y)]
        numeric = Counter()
        rational = Counter()
        for (a,b,u),(c,d,v) in it.product(vals,repeat=2):
            numeric[(common//b)*a+(common//d)*c]+=u*v
            r=F(a,b)
            s=F(c,d)
            p,q,h,l=r.numerator,r.denominator,s.numerator,s.denominator
            g=math.gcd(q,l)
            aa,bb=q//g,l//g
            C=p*bb+h*aa
            assert math.gcd(C,aa*bb)==1
            k=math.gcd(C,g)
            key=(C//k,g//k*aa*bb)
            assert (r+s)==F(*key)
            rational[key]+=u*v
            total+=1
        assert sum(v*v for v in numeric.values())==sum(v*v for v in rational.values())
    print(f"E1 signed rational versus common denominators: {total} pairs; P=16/45")
    # V7. Character orthogonality at prime-power lifts reduces to the
    # cube roots and the nullspace of [[2,1],[1,2]].
    families=0
    for p in (2,3,5,7,11,13):
        for a in range(1,5):
            q=p**a
            mul=Counter(pow(x,3,q) for x in range(q) if x%p)
            assert max(mul.values())<=3
            if p==2:
                assert max(mul.values())==1
            families+=1
        ker=sum(1 for x,y in it.product(range(p),repeat=2)
                if (2*x+y)%p==0 and (x+2*y)%p==0)
        assert ker==(3 if p==3 else 1)
        for a in range(3,20,2):
            assert 9*ker<=math.comb(a+2,2)**2
    # Composite moduli: grouped trilinear sums and orthogonality verified
    # as exact histograms, without evaluating exp(2 pi i /q).
    for q in (8,9,12,16,25,27,35,49,63,81):
        units=[x for x in range(1,2*q) if math.gcd(x,q)==1]
        jset=range(1,8)
        mask=Counter(j*pow(b,-1,q)%q for b in units for j in jset)
        direct=Counter(j*pow(a*b,-1,q)%q for j,a,b in it.product(jset,units,units))
        folded=Counter()
        for x,count in mask.items():
            for a in units:
                folded[x*pow(a,-1,q)%q]+=count
        assert direct==folded
        corr=Counter()
        pair=Counter()
        for a,b in it.product(mask, repeat=2):
            corr[(a-b)%q]+=mask[a]*mask[b]
            pair[(a+b)%q]+=mask[a]*mask[b]
        assert sum(v*v for v in corr.values())==sum(v*v for v in pair.values())
        assert all((pow(a,-1,q)*a+pow(q,-1,a)*q-1)%(a*q)==0 for a in units)
    print(f"V7/E2 prime-power unit cube families={families}, Hessian p=3 kernel=3; 10 composite residue histograms exact")


def budgets():
    # E7: exact terms before Hölder aggregation.
    x=F(7,13)
    for j,m,d,expected in ((1,4,3,(12,12,17,20)),(0,4,4,(11,11,18,23))):
        v=7
        first=v+j+m
        second=max(first,2*(j+m))
        third=max(2*v+d,v+2*d)
        fourth=max(2*v+2*d,v+4*d)
        assert (first,second,third,fourth)==expected
        assert F(second+third,26)==F(29,26)
        assert F(2*first+second+fourth,52)==2*x
    assert F(5*12+25,78)-2*x == F(1,78)
    for k in range(1,129):
        b=F(11)+15*(1-F(1,k))+F(16,2*k)+F(7+max(7+4*k,7*k+F(7,2)),2*k)
        assert b/26-2*x==max(0,F(6*k-7,104*k))
        if k==2:
            assert b/26==F(229,208)
        if k==3:
            assert b/26-2*x==F(11,312)
    # Comparing the two endpoint functions gives 2k^2 - 6k + 3.
    for k in (F(7,4),F(9,4),F(5,2),F(10)):
        cross=(6*k-5)*(4*k+3)-(2*k+2)*(11*k-9)
        assert cross == 2*k*k-6*k+3
    l,u=F(17320508,10**7),F(17320509,10**7)
    assert l*l<3<u*u
    assert F(54011,10**5)<(5+u)/(9+2*u)<(5+l)/(9+2*l)<F(54012,10**5)
    # Three-factor example including the reflected bands and I_C.
    a=F(27,50)
    h=2*a-1
    raw=[(h,4-7*a),(6*a-3,3-5*a),(4*a-2,4-7*a),(min(a,2*h+a/2),1-a)]
    full=sorted(raw+[(a-t,a-s) for s,t in raw])
    merged=[]
    for lo,hi in full:
        if lo>=hi:
            continue
        if merged and merged[-1][1]>lo:
            merged[-1]=(merged[-1][0],max(hi,merged[-1][1]))
        else:
            merged.append((lo,hi))
    assert merged==[(F(u,1000),F(v,1000)) for u,v in ((80,220),(240,300),(320,460))]
    pts=[F(z,1000) for z in (235,227,78)]
    subs=[sum(z) for size in (1,2) for z in it.combinations(pts,size)]
    assert sum(pts)==a and all(not(l<s<r) for s in subs for l,r in merged)
    assert 15*F(8,15)==8 and 11*F(6,11)==6
    print("E7 seam 29/26 vs 14/13; 1/78; 128 exponents; k=2 229/208 k=3 +11/312; bridge 0.54011..0.54012; 6 subset escapes")


def modular():
    # M1 derive Euler products both before and after ramanujan expansion.
    # The local prime exponent k of N can be smaller/larger than either
    # level exponent (including non-squarefree and common powers).
    tests=0
    for p in (2,3,5,7,11,13):
        z=F(1,p**4)
        for u,v,k in it.product(range(5),range(5),range(7)):
            direct=sum(p**h*(z**(max(u,h)+max(v,h))-
                               z**(max(u,h+1)+max(v,h+1))) for h in range(k+1))
            rams=sum(ram(p**h,p**k)*z**(max(u,h)+max(v,h)) for h in range(k+2))
            assert direct==rams
            t=min(u,v)
            if t>k:
                assert direct==0
                continue
            a=abs(u-v)
            def part(j):
                return F(0) if j<0 else z**(a-j)/(1+z) if j<a else F(1)
            cs=[part(j)-part(j-1) for j in range(a+1)]
            for ell in range(a+2):
                assert sum(c*z**(2*max(j-ell,0)) for j,c in enumerate(cs)) == z**max(a-ell,0)
            equiv=sum(F(1,p**(7*h))*part(h) for h in range(k-t+1))
            assert rams*p**(7*t)==(1-z*z)*equiv
            # M5 local factor of the derivative, e=0,1 or >=2.
            b=[1,-(1+p**3),p**3]
            local=sum(b[j]*z**max(a,j) for j in range(3)) / ((1-z)*(1-F(1,p)))
            assert local == (1 if not a else -F(1,p-1) if a==1 else 0)
            tests+=1
    assert F(9450,90**2)==F(7,6) and F(7,6*140)==F(480,240**2)
    # Independent sigma_3-inverse via the multiplicative formula.
    def inv(n):
        return math.prod([1,-(1+p**3),p**3][a] if a<3 else 0
                         for p,a in Counter(factor(n)).items())
    def sig(n,k):
        return sum(d**k for d in divisors(n))
    for n in range(1,321):
        assert sum(inv(d)*sig(n//d,3) for d in divisors(n))==int(n==1)
        assert vector_sum((-inv(d)*sig(n//d,3),Counter(factor(d))) for d in divisors(n))==(
            {factor(n)[0]:n**3+1} if len(set(factor(n)))==1 else {})
    # M2 at both endpoints and the exact Taylor coefficients.
    W={3:1,4:-3,5:3,6:-1}
    for j in range(64):
        assert sum(F(v,k+j+1) for k,v in W.items())==F(6,math.prod(range(j+4,j+8)))
    for j,c in enumerate((0,0,0,6,-72,360,-720)):
        at0=W.get(j,0)*math.factorial(j)
        at1=sum(v*math.perm(k,j) for k,v in W.items() if k>=j)
        assert at0==c and at1==(-1)**j*c
    print(f"M1/M2/M5 normalized Euler and cusp equations={tests} gcd-incompatible excluded; formal log n<=320; 64 Taylor coefficients and both endpoints")
    # M3/M4 explicit repeated-factor reduction, including all non-units.
    cases=imp=0
    for n in (16,36,72,81,96,125,210,900,1024,2310):
        for a,b in it.product(range(1,33), repeat=2):
            u,v=math.gcd(a,n),math.gcd(b,n)
            g=math.gcd(a,b)
            x,y=a//u,b//v
            assert (n%g==0)==(math.gcd(x,y)==1)
            if n%g:
                continue
            z=n//math.lcm(u,v)
            assert g==math.gcd(u,v) and math.gcd(x*y,z)==1 and F(x*y,z)==F(a*b,g*n)
            # Solve b*t=n mod a, without assuming primitive rhs.
            l=math.gcd(n//g,a//g)
            q=a//(g*l)
            r=pow(b//g,-1,q)*(n//(g*l))%q
            assert math.gcd(q,r)==1
            assert all(((b*t-n)%a==0)==(t%l==0 and (t//l-r)%q==0)
                       for t in range(1,a+1))
            cases+=1
            imp+=int(l>1)
    assert F(4,5)-F(9,50)>F(3,5)
    assert F(9,50)<F(2,5)*(F(3,5)-F(1,20))
    assert F(9,50)-F(3,10)<-F(1,60)
    assert F(1,40)>F(1,60)
    print(f"M3/M4 progression reductions={cases}, imprimitive rhs={imp}; truncation margins positive")


def logbounds(t, terms=24):
    """Exact positive rational enclosures. Series on [1,2]."""
    t = F(t)
    assert t>=1
    expo = 0
    while t>=2:
        t /= 2
        expo += 1
    def enclosure(x):
        u = (x-1)/(x+1)
        partial = 2*sum(u**(2*j+1)/(2*j+1) for j in range(terms))
        return partial, partial+2*u**(2*terms+1)/((2*terms+1)*(1-u*u))
    l,r=enclosure(t)
    a,b=enclosure(F(2))
    return l+expo*a, r+expo*b


def ceil5loglog(n, r):
    # A second, deliberately coarse rational enclosure keeps sizes small.
    l,h=logbounds(n,14)
    floor_l=F(math.floor(l*10**6),10**6)
    ceil_h=F(math.ceil(h*10**6),10**6)
    assert r-1 < 5*logbounds(floor_l)[0] <= 5*logbounds(ceil_h)[1] < r
    return l, h


def low_tail(n,d):
    vals=[]
    for islow in (True,False):
        cut=Counter()
        for z in divisors(n):
            if z>1 and (z<=d)==islow:
                cut[factor(z)[-1]]-=mu(z)
        vals.append({p:a for p,a in cut.items() if a})
    return tuple(vals)


def asda():
    # Compare coefficients of f_r(p), including repeated prime powers.
    count=mixed=powers=smooth=0
    for n in (60,105,216,256,420,630,1024,2310,30030):
        for r,s in ((1,2),(7,13),(2,3)):
            d=cutoff(n,r,s)
            for x in range(1,n,2):
                lo,tail=low_tail(x,d)
                fs=factor(x)
                full=vector_sum([(1,lo),(1,tail)])
                assert full==({fs[0]:1} if fs else {})
                if fs:
                    for p in set(fs):
                        assert tail.get(p,0)==sum(mu(q) for q in divisors(x//p)
                             if p*q>d and (q==1 or factor(q)[-1]<p))
                if len(fs)>1 and fs[-1]>d:
                    assert tail=={}
                    mixed+=1
                if len(fs)>1 and len(set(fs))==1:
                    assert not tail
                    powers+=1
                if len(fs)>1 and tail:
                    assert fs[-1]<=d and math.prod(set(fs))>d
                    assert max(sum(max(0,k*a) for a in tail.values()) for k in (-1,1))<=(
                        2**(len(set(fs))-1)-1)
                    smooth+=1
                count+=1
    assert (count,mixed,powers,smooth) == (52575,19108,465,15127)
    print(f"ASDA pointwise={count} large_factor_composites_zero={mixed} prime_powers_zero={powers} nonzero_smooth={smooth}")
    assert low_tail(15,9)[1]==low_tail(45,9)[1]=={5:-1}
    assert 9**13<60**7<10**13 and cutoff(216,1,3)==6
    assert low_tail(49,6)[1]=={7:1}
    a,b=1009*1013,1019*1021
    n=a+b
    d=cutoff(n,1,2)
    assert math.gcd(a*b,2*n)==1 and d<min(a,b) and 3*min(a,b)>n
    assert low_tail(a,d)[1]=={1013:-1} and low_tail(b,d)[1]=={1021:-1}
    assert ceil5loglog(n,14)[0]>14
    print(f"ASDA positive smooth-smooth term N=60 15+45; interior N={n} {a}+{b} gcd(ab,2N)=1 theta=1/2 D_floor={d} r=14 <= log N")
    print("ASDA theta<1/2 negative control N=216 D=6 n=49 tail=+f(7)")
    # A3/A4: a genuine prime pair may be erased from T'_PP, while
    # the old X^r tensor remains unchanged.
    x,y=29,31
    assert prime(x) and prime(y) and x+y==60
    assert low_tail(x,9)==({},{x:1}) and low_tail(y,9)==({},{y:1})
    modified = vector_sum([(2,low_tail(x,9)[1])])
    erased = vector_sum([(0,low_tail(y,9)[1])])
    assert modified == {29: 2} and not erased
    assert all(prime(z) for z in (1009,1013,1019,1021))
    # Neither mixed direction vanishes identically. At N=62 the ordered
    # pair 47+15 contributes -f(47)f(5), while the PP contribution is 0.
    assert cutoff(62,1,2)==7 and math.gcd(47*15,124)==1
    assert low_tail(47,7)==({},{47:1}) and low_tail(15,7)[1]=={5:-1}
    for u,v in ((47,15),(15,47)):
        assert prime(u)!=prime(v) and u+v==62
        assert math.prod(sum(low_tail(t,7)[1].values()) for t in (u,v))==-1
    print("ASDA both mixed directions nonzero: N=62, D_floor=7, {47,15}, coefficient -1")
    print("A4 N=60 pair=(29,31) multipliers=(2,0): X tensor coefficient stays 1, modified PP and full tail coefficient=0")
    l,u=logbounds(F(13,7))
    assert F(3095196,10**6)<5*l<5*u<F(3095197,10**6)
    assert 1 < 5*l-2 and 5*u<F(30952,10000)
    assert ceil5loglog(8192,11)[1]<11
    d=cutoff(8192,7,13)
    assert d==128 and d**13==8192**7 and not prime(d+1)
    vals={p:(p**128).bit_length()-1 for p in range(d+1,8192,2) if prime(p)}
    top=sum((q+1)**22 for p,q in vals.items() if prime(8192-p))
    bot=sum(q**22 for q in vals.values())
    assert 10**4*top < 1849*bot
    print(f"E6 floor=ceil=128, 129 composite, r=11>log8192, defect upper^2={float(F(top,bot)):.10f} <0.1849; 3.095196<5 log(13/7)<3.095197")


def branch_check():
    # Compare a pointwise cutoff x/p>=W with the required box bound p<=2Z/W.
    # Choose adjacent dyadic blocks beginning exactly at 2745.
    old,new=[0]*3,[0]*3
    diffs=[]
    for x in range(2745,14001,2):
        if not mu(x):
            continue
        p=factor(x)[-1]
        z=2745
        while 2*z<=x:
            z*=2
        assert z<=x<2*z and z>14**3
        if p<14:
            i=j=0
            a=1
            for r in factor(x):
                a*=r
                if a>=14:
                    break
            assert 14<=a<14**2 and x//a>14 and factor(a)[-1]<factor(x//a)[0]
        else:
            i=1 if x//p>=14 else 2
            j=1 if 14*p<=2*z else 2
            if j==1:
                assert x//p>=7
            else:
                assert x//p<14 and p>x//p
        old[i]+=1
        new[j]+=1
        if i!=j:
            assert (i,j)==(2,1)
            diffs.append((x,p,x//p,z))
    assert old==[2,2017,2544] and new==[2,2239,2322]
    assert len(diffs)==222 and diffs[0]==(2761,251,11,2745)
    print(f"E5 branches pointwise={old} fixed-box={new} changed={len(diffs)} first_x_p_b_Z={diffs[0]}")
    # E5 parity/CRT, including moduli with factors also dividing N,
    # counted by congruence among actual positive odd pairs.
    out=[0]*3
    for n in (63,64,210,2310,30030):
        odd=[r for r in range(3,84,2) if mu(r)]
        direct=Counter((a,b) for x in range(1,n,2) if (n-x)%2
                       for a in divisors(x) if 3<=a<84 and mu(a)
                       for b in divisors(n-x) if 3<=b<84 and mu(b))
        for a,b in it.product(odd,repeat=2):
            if n%2 or n%math.gcd(a,b):
                assert not direct[a,b]
                out[0]+=1
                continue
            c,e=math.gcd(a,n),math.gcd(b,n)
            j=math.lcm(c,e)
            u,q=a//c,b//e
            short=n//j
            assert F(short,2*u*q)==F(n*math.gcd(a,b),2*a*b)
            res=(q+short*pow(u,-1,q))%(2*q)
            assert res%2==1 and direct[a,b]==len(range(res*u,short,2*q*u))
            out[1+int(c*e>1)]+=1
    assert out==[1346,1864,2235]
    print(f"E5 all odd CRT classes from factored pairs={out}")


def check_geometry():
    def ceiling(x):
        if x < F(1, 2):
            return min(1 - x / 2, (4 - 4*x) / 3)
        if x <= F(12, 23):
            return min((4 - 2*x) / 5, (8 - 11*x) / 4)
        return (7 - 8*x)/5

    def intervals(u, v):
        h = u + v - 1
        r = [(h, 4 - 5*u - 2*v)]
        if 2*v < 1 and 2*u + v < 2:
            r.append((h, 2 - u - 2*v))
        if 4*u + 3*v < 4:
            r.extend([(max(h, u + 3*v - 2), 4 - 3*u - 4*v),
                      (max(2*h, 2*u + 4*v - 3), 3 - 2*u - 3*v)])
        return r + [(u-b, u-a) for a, b in r]

    # Partition at all interval endpoints. Include endpoints as tests in their own right.
    counts = [0, 0, 0]
    checks = 0
    for scale in (47, 91, 138, 240):
        for i in range(1, scale):
            x = F(i, scale)
            cap = ceiling(x)
            assert (x < cap) == (13*x < 7)
            for j in range(i, scale):
                y = F(j, scale)
                if x + y < 1 or 13*y < 7:
                    assert y < cap
                if x + y < 1 or y >= cap:
                    continue
                row = 0 if 2*x < 1 else 1 if 23*x <= 12 else 2
                counts[row] += 1
                u, v = (x, y) if row == 1 else (y, x)
                h = u + v - 1
                w = (h + min(u/3, 1 - 3*v/2, u - F(6, 25))) / 2
                assert 0 <= h < w and 3*w < u and 2*w < 2 - 3*v and 25*(u-w) > 6
                bands = intervals(u, v)
                knots = sorted({w, u-w} | {d for ab in bands for d in ab if w <= d <= u-w})
                for d in knots + [(a+b)/2 for a, b in pairwise(knots)]:
                    checks += 1
                    assert any(a < d < b for a, b in bands)
    endpoint = F(7, 13)
    gap = F(3, 13)
    assert 1 - 3 * endpoint / 2 < gap < endpoint / 2
    assert not any(a < gap < b for a, b in intervals(endpoint, endpoint))
    assert counts == [5120,177,29] and checks == 38230
    assert min(endpoint, 2*(2*endpoint-1)+endpoint/2) == F(11,26)
    assert endpoint-gap == F(4,13) < F(11,26)
    print("Exact geometry. Ordered supercritical boxes per row", counts, "strip tests", checks,
          "uncovered at 7/13", gap)


def check_asda():
    limit = 512
    # Trial division independent of the paper's sieve. Keep the multiplicity.
    def factors(n):
        result = []
        d = 2
        while d*d <= n:
            while n % d == 0:
                result.append(d)
                n //= d
            d += 1
        if n > 1:
            result.append(n)
        return result

    fac = {n: factors(n) for n in range(1, limit+1)}
    div = {n: [d for d in range(1, n+1) if n % d == 0] for n in fac}
    primes = {n for n in fac if len(fac[n]) == 1}
    mu = {n: (-1)**len(v) if len(v) == len(set(v)) else 0 for n, v in fac.items()}
    top = {n: max(v, default=1) for n, v in fac.items()}
    rad = {n: prod(set(v)) for n, v in fac.items()}
    f = lambda p: (p-1)*(p-5) + (p-1)
    g = lambda p: (p-1)*(p-11)
    W = lambda a: (3*a+5) % 31 - 13

    def coeff(D, p, k):
        return sum(mu[e] for e in div[k] if p*e > D and top[e] < p)

    def low_tail(D, n, weight):
        return (-sum(mu[d]*weight(top[d]) for d in div[n] if 1 < d <= D),
                -sum(mu[d]*weight(top[d]) for d in div[n] if d > D))

    totals = dict(cutoffs=0, fibers=0, mixed=0, smooth=0, pairs=0, edits=0)
    for n, fs in fac.items():
        least = min(fs, default=1)
        for D in range(1, n+1):
            totals["cutoffs"] += 1
            for p in set(fs):
                k = n // p
                c = coeff(D, p, k)
                assert c == -sum(mu[d] for d in div[n] if d > D and top[d] == p)
                totals["fibers"] += 1
                if p > D and k < p:
                    assert c == int(k == 1)
            lo, t = low_tail(D, n, f)
            assert lo + t == f(least)
            assert t == sum(coeff(D, p, n // p) * f(p) for p in set(fs))
            if rad[n] <= D:
                assert t == 0
            if n < (D+1)**2:
                hi = sum(coeff(D, p, n // p) * f(p) for p in set(fs) if p>D)
                assert hi == (f(n) if n in primes and n>D else 0)
                if n not in primes and top[n] > D:
                    totals["mixed"] += 1
                    assert t == 0
            if len(fs) == 2 and fs[0] < fs[1] <= D < n:
                totals["smooth"] += 1
                assert t == -f(fs[1])

    for N in range(2, limit+1):
        assert not (N % 2) or all((N - a) % 2 == 0 for a in range(1, N, 2))
        for D in sorted({isqrt(N), max(d for d in range(1, N) if d**13 <= N**7)}):
            for a in range(1, N, 2):
                b = N - a
                if not b % 2:
                    continue
                totals["pairs"] += 1
                la, ta = low_tail(D, a, f)
                lb, tb = low_tail(D, b, g)
                qa = f(a) if a in primes and a>D else 0
                qb = g(b) if b in primes and b>D else 0
                sa = sum(coeff(D,p,a//p)*f(p) for p in set(fac[a]) if p<=D)
                sb = sum(coeff(D,p,b//p)*g(p) for p in set(fac[b]) if p<=D)
                grouped = sum(W(a)*f(p)*g(q)*coeff(D,p,a//p)*coeff(D,q,b//q)
                              for p in set(fac[a]) for q in set(fac[b]))
                assert W(a)*ta*tb == grouped == W(a)*(qa*qb+qa*sb+sa*qb+sa*sb)
                if a in primes and b in primes and D < min(a, b):
                    totals["edits"] += 1
                    assert la*(tb + b**2) == la*tb and (ta - a**3)*lb == ta*lb
    assert totals == dict(cutoffs=131328, fibers=276676, mixed=11781,
                          smooth=26623, pairs=65727, edits=8723)
    assert low_tail(9, 15, f)[1] == low_tail(9, 45, f)[1] == -f(5) != 0
    print("Exact ASDA. n,N <=", limit, totals, "mixed counts composites with a prime factor above D")
    print("N=60, D=9, f(p)=(p-1)*(p-4), ordered smooth pair 15+45, tail product", f(5)**2)


if __name__ == "__main__":
    formal_vaughan()
    arithmetic_lemmas()
    split3()
    exponents()
    areas()
    energies()
    budgets()
    modular()
    asda()
    branch_check()
    check_geometry()
    check_asda()
    print("PASS SV-89 finite identities, rational budgets and counterexamples only")
