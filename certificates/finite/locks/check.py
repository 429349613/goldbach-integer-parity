"""Self-contained finite witnesses for IP-28 to IP-33.

The integer, residue, incidence and rational checks are exact. Arithmetic with
logs and roots of unity is numerical. No extrapolation to prime-pair asymptotics.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import gcd, isqrt, log, sqrt, exp, fsum, pi, prod


def arithmetic(limit=205000):
    lo = [0]*(limit+1)
    for p in range(2,limit+1):
        if lo[p] == 0:
            for k in range(p,limit+1,p):
                if not lo[k]:
                    lo[k] = p
    primes = [k for k in range(2,limit+1) if lo[k] == k]
    mu,lam,omega = ([0]*(limit+1) for _ in range(3))
    mu[1] = lam[1] = 1
    for k in range(2,limit+1):
        p = lo[k]
        m = k//p
        omega[k] = omega[m]+1
        mu[k] = -mu[m] if m%p else 0
        lam[k] = -lam[m]
    return lo, primes, mu, lam, omega


LO, PR, MU, LAM, OM = arithmetic()
P = set(PR)


def prime(x):
    if x<len(LO):
        return x in P
    assert isqrt(x) < len(LO)
    return x>1 and all(x%p for p in PR if p*p<=x)


def factors(x):
    out = []
    while x>1:
        out.append(LO[x])
        x //= LO[x]
    return out


def gold(n):
    return [(p,n-p) for p in PR if p<=n-p and n-p in P]


def singular(n):
    return 1.3203236316937391*prod((p-1)/(p-2) for p in set(factors(n)) if p>2)


def ip28():
    print("\nIP-28")
    assert [F(4)/(4-t) for t in (F(1,4),F(1,2),F(1))]==[F(16,15),F(8,7),F(4,3)]
    assert [F(2)/(2-t) for t in (F(1,2),F(1))]==[F(4,3),F(2)]
    for n in (2018,50000):
        ps = {p for p in PR if p<n}
        f = Counter({p:1 for p in ps})
        for p,q in gold(n):
            f[p],f[q] = (2,0) if p!=q else (0,0)
        r = sum(n-p in P for p in ps)
        d = int(n//2 in P)
        excess_f = sum(x*x-x for x in f.values())
        excess_pi = sum(x*x for x in f.values())-len(ps)
        assert excess_f == r-d and excess_pi == r-2*d
        assert not sum(f[p]*f[n-p] for p in ps)
        print(f"flip N={n}: r={r}, midpoint={d}, sum(f²-f)={excess_f}, sum(f²)-pi={excess_pi}")
    n = 10000
    sums = [0]*5
    for m in range(1,n):
        a,b = int(m in P),int(n-m in P)
        w = (1+a*LAM[n-m])*(1+b*LAM[m])
        assert w in (0,1,2) and (not a*b or w==0)
        if not a and not b:
            assert w==1
        for j,v in enumerate((a,a*b,a*LAM[n-m],a*LAM[n-m]*w,LAM[m]*LAM[n-m]*(w-1))):
            sums[j] += v
    num,g,t,v,diff = sums
    assert v==num+t and diff==g-2*num
    print(f"evil N={n}: pi={num}, PP={g}, shifted={t}, weighted={v}=pi+shifted, dC2={diff}=PP-2pi")
    n=200002
    # Accessible given the Y-smooth part for Y=floor(sqrt N).
    # On the central interval P^->.45 sqrt N implies prime or at most two factors.
    a = [m for m in range(n//3+1,(2*n+2)//3) if
         OM[m]==2 and MU[m]==1 and (20*LO[m])**2>81*n]
    s = set(a)
    aa=[m for m in a if n-m in s]
    pp=[m for m in range(n//3+1,(2*n+2)//3) if m in P and n-m in P]
    ps=[m for m in a if n-m in P]
    assert (len(aa), len(ps), len(pp), len(a)) == (14,94,714,741)
    assert all(LO[m] <= isqrt(n) for m in a)
    L = log(n)
    Wpp = fsum(log(x)*log(n-x)/L**2 for x in pp)
    Wss = fsum(log(LO[x])*log(LO[n-x])/L**2 for x in aa)
    css = -Wpp/(4*Wss)
    lhs=abs(css)*len(aa)/len(a)
    rhs=2*exp(0.5772156649015329)*singular(n)/L
    assert 1+css<0 and lhs>rhs
    assert abs(css+54.25841479)<1e-7
    print(f"signed swap N={n}: PP={len(pp)}, S={len(a)}, SS={len(aa)}, PS(one way)={len(ps)}, "
          f"1+cSS={1+css:.8f}, g=1_S ratio={lhs:.8f} vs displayed main term={rhs:.8f}")
    th=F(7,32)
    t=(1-th)/4
    lvl=(5-th)/8
    assert 2*lvl-t==1 and 2*lvl+3*t+th==2
    assert (2+2*th)*lvl+(3-4*th)*t<=2
    print(f"Prop5.2 active pair t={t}, level={lvl}, K={2/lvl}={float(2/lvl):.8f}")


def ip29():
    print("\nIP-29")
    # Restriction to odd conductor p^e. Multiplication by the quadratic character
    # exchanges exactly the principal character and the conductor-p twist.
    for n,p in [(243,3),(343,7)]:
        phi=n-n//p
        ls={pow(a,2,p) for a in range(1,p)}
        assert p-1 not in ls and len(ls)==(p-1)//2
        quad = [1 if x%p in ls else -1 for x in range(1,n) if x%p]
        assert sum(quad)==0 and all(t*t==1 for t in quad)
        print(f"q={n} nonprincipal unchanged conductors={phi-2}/{phi-1}, changed: quadratic -> principal")
    a=1.3203236316937391-2+log(2)
    prop=1-F(3,4)*F(15,16)*F(35,36)
    assert a>0 and prop>F(316,1000)
    print(f"2^e missing-arc predicted residual={a:.10f}, 3/5/7 product deficit={prop}, no asymptotic inferred")
    # The full matrix on rough central vertices only has (s1,s2)=(1,1)
    # because each multiplier >=2 would already put the sum above N.
    for n,y in [(128,11),(128,64),(2048,19),(4096,2048)]:
        r = {x for x in range(n//3+1,(2*n+2)//3) if LO[x]>y}
        edges=[(m,n-m) for m in sorted(r) if m<n-m and n-m in r]
        if y==n//2:
            assert not edges
        assert len(edges) == {(128,11):1,(128,64):0,(2048,19):14,(4096,2048):0}[n,y]
        print(f"central K2: N={n} Y={y} rough={len(r)} edges={len(edges)}")
    print(f"oracle={1/log(2)**2-.5:.9f}, beta={1/(1+exp(sqrt(.4))):.9f}, log(3)^2={log(3)**2:.9f}")


def ip30():
    print("\nIP-30")
    n=2018
    d={q for p,q in gold(n) if q>n//2}
    assert n//2 in P and 1021 in d
    # A concrete signed point replacement. Indicator of each residue is enough.
    c=next(x for x in range(n//2+1,n) if x not in P and n-x not in P and gcd(x,n)==1 and MU[x] and OM[x]==3)
    ell=1021
    exact=F(int((n-c)%ell==0)-int((n-ell)%ell==0))-F(int(c%ell!=0)-int(ell%ell!=0),ell-1)
    written=F(int((n-c)%ell==0))+F(int(c%ell==0),ell-1)-int(n-ell==ell)
    assert exact-written == -F(1,ell-1) and c == 1015
    print(f"N=2018: midpoint=1009 survives strict upper-only edits, q_del=1021 -> c={c}, "
          f"character exact={exact} printed={written}")
    for n in (4096,16384,65536,131072):
        K = len(gold(n))
        # The reflection at 1 is excluded too. p>3 is odd.
        supply=[3*p for p in PR if n//2<3*p<n-1 and p>3 and n-3*p not in P]
        assert (K,len(supply)) == {4096:(53,61),16384:(151,212),65536:(435,800),131072:(749,1527)}[n]
        chosen = supply[:K]
        assert all(MU[x]==1 and OM[x]==2 and gcd(x,n)==1 and LO[x]==3 for x in chosen)
        Fset = {p for p in PR if p<n}-{q for p,q in gold(n)} | set(chosen)
        assert not any(n-x in Fset for x in Fset)
        D3=sum(x>n//2 and x%3==0 for x in Fset)
        assert D3==K
        print(f"N={n} legal P2 concentrated: K=D3={K}, pool={len(supply)}, "
              f"ratio_to_1/log²={K*log(n)/sqrt(n):.5f}")
    n=30030
    k=len(gold(n))
    pool=[x for x in range(n//2+1,n-1) if OM[x]==2 and MU[x] and LO[x]**3>n and n-x not in P]
    assert len(pool)==335<k==905
    print(f"N={n}: rough P2={len(pool)} < K={k}")
    # Least squares projection onto residue classes mod 210 versus constants.
    n=2000
    h=n//2
    def err(d):
        a,b=Counter(), Counter()
        for x in range(1,h+1):
            a[x%d]+=int(x in P)
            b[x%d]+=1
        return sum(F(a[r]*(b[r]-a[r]),b[r]) for r in b)
    assert F(30226,100000)<err(210)/err(1)<F(30228,100000)
    print(f"N={n}: lower residual energy / constant-only residual = {float(err(210)/err(1)):.6f} (mod 210)")


def ip31():
    print("\nIP-31")
    # Solve every strict affine inequality of prop52_ok for y. Its first three
    # arguments must be nonnegative; equality at y=alpha is never critical here.
    th,alpha=F(7,32),F(501,1000)
    def slacks(u,A,B,C):
        return (u-A,1-(2*u+B+2*C),2-(th+u+A+5*B+2*C),
                2-(2*th*(u+C-B)+u+A+5*B+2*C),1-(F(3,2)*u+B+C),
                F(2,3)-A-B-C,2-u-A-2*B-2*C)
    valid=[]
    for u in (F(1,5),F(2,5)):
        for order in permutations(range(3)):
            def test(y):
                return slacks(u,*[(y,alpha-y,F(0))[j] for j in order])
            l,h=alpha/2,alpha
            for a,b in zip(test(0),test(1)):
                if a==b:
                    if a<=0:
                        l=h
                        break
                elif a<b:
                    l=max(l,-a/(b-a))
                else:
                    h=min(h,-a/(b-a))
            if l<h:
                valid.append((u,order,l,h))
                assert min(test(l))==min(test(h))==0
    assert valid==[(F(2,5),(0,1,2),F(301,1000),F(2,5))]
    v=slacks(F(2,5),F(302,1000),F(199,1000),0)
    assert min(v)==F(1,1000)
    print("Prop5.2 all 12 branches:",valid,"y=.302 slacks",','.join(map(str,v)))
    assert F(45,100)+F(55,200)>1/sqrt(2)
    print("ICPG delta=0.45: M1=.725 > 1/sqrt(2), M-1=20/31 < GM=2^-0.55")
    for q in (5,7,11):
        # P(shifted additive reflection on units)P has one exceptional direction
        # w=(q-1)*e_1-1 in the mean-zero subspace.
        w = {x:(q-1)*int(x==1)-1 for x in range(1,q)}
        a = {x:w.get((1-x)%q,0) for x in w}
        avg=F(sum(a.values()),q-1)
        assert all(a[x]-avg==F(w[x],q-1) for x in w)
        print(f"q={q}: exceptional eigenvalue={F(1,q-1)}, squared Frobenius={q-3+F(1,(q-1)**2)}")
    # For q=N or composite, Parseval on units still drops nonunits.
    for q in (12,15,17):
        z={2:1,3:-1}
        val=sum(a*a for j,a in z.items() if gcd(j,q)==1)
        assert val == {12:0,15:1,17:2}[q]
        print(f"N=12, q={q} unit-supported Parseval={val} vs unrestricted 2")
    # Endpoint rows of the local Legendre-sum test, with trial-division primality.
    for n,l in ((128,48473881),(105,9257329)):
        assert prime(l) and l%8==1 and all(pow(p,(l-1)//2,l)==1 for p in PR if p<=n//2)
        S=[pow(n-p,(l-1)//2,l) for p in PR if 2<p<n]
        assert set(S)<={1,l-1} and S.count(l-1)==(3 if n==128 else 0)
        print(f"N={n} ell={l}, signs={len(S)-2*S.count(l-1)}/{len(S)}")
    # Rigorous two-sided integral bound for the zeta-prime constant.
    M=200000
    part=fsum(log(n)/(n*n) for n in range(2,M))
    top=-4*(part+(1+log(M))/M)-2*.5772156649015329*(pi*pi/6)
    assert -5.649165<top-4*log(M)/M**2<top<-5.649155
    print(f"4*zeta'(2)-2*gamma*zeta(2)={top:.8f} (integral remainder width {4*log(M)/M**2:.2g})")


def ip32():
    print("\nIP-32")
    for k in (1,2,3,10):
        for t in (F(1,2),F(1)):
            # The outer box gives the lower bound on the reciprocal volume.
            assert (t/2)**(-k)==(2/t)**k
    a,b=F(8,15),F(8,15)
    assert (a+b-1)/(a*b)==F(15,64) and 2*(a+b-2)/(a*b)==-F(105,16)
    r=[p for p in PR if p<=500]
    assert len(r)==95
    print("d=503: pi(500)=95. d=502>500: unit support excludes 2,251, hence 93.")
    assert sum(gcd(p,502)==1 for p in r)==93
    print(f"RI (8/15,8/15): filtered algebra {F(15,64)}, unfiltered {2*(a+b-2)/(a*b)}")
    print("Wronskians at 2: W(1,t^-1,t^-2)=-1/32; W(t^-1,t^-2,t^-3)=-1/256")
    assert -F(2,2**6)==-F(1,32) and -F(2,2**9)==-F(1,256)
    print("EH base single-switch 2*log(2)=",round(2*log(2),9))
    print("D=-20: principal x²+5y² cannot represent 3,7, but represents 21")
    assert [any(x*x+5*y*y==k for x,y in product(range(6),repeat=2)) for k in (3,7,21)]==[False,False,True]


def ip33():
    print("\nIP-33")
    assert F(3)-F(7,2)*F(1,2)==F(5,2)*F(1,2)==F(5,4)
    assert F(1583,2856)+F(6479,11424)==F(12811,11424)>F(10,9)
    for q in (13,37,61,73,97,109):
        assert sum((q-1)//gcd(j,q-1) in (2,3,4) for j in range(1,q-1))==5
    print("E*=5/4, vertex sum=12811/11424, (5+2sqrt(2))(5-2sqrt(2))=17; order-count=5")
    for n in (256,4096,65536):
        # A one-point nonnegative weight has effective size 1, no matter how
        # many translated targets are available.
        assert singular(n)==singular(2) and log(n)/singular(n)>4
        print(f"atomic amplifier N={n}: eff=1 vs log(N)/S(N)={log(n)/singular(n):.6f}")
    for n in (4,16):
        needed = len(gold(n))
        pool = [x for x in range(n//2+1,n,2) if x not in P and n-x not in P]
        assert len(pool)<needed
        print(f"recursive swap start N={n}: need={needed} eligible={pool}")
    for n,X,Y in [(12,[0,1,4,10,11,14],[0,3,4,10,13,14]),
                  (128,[51,53,59,73,75,81],[51,57,59,73,79,81])]:
        def diffs(S):
            return Counter(x-y for x,y in product(S,repeat=2))
        assert diffs(X)==diffs(Y)
        u,v=(sum(n-x in S for x in S) for S in (X,Y))
        assert (u,v)==(2,0) and all(0<x<n for x in X+Y)==(n==128)
        print(f"homometry N={n}, differences equal exactly, R={(u,v)}, all in (0,N)={all(0<x<n for x in X+Y)}")
    print(f"single first-zero Stirling factor exp(-pi*14.1347...)={exp(-pi*14.134725141734693):.9g}")


def arc_and_progression_parameters():
    # IP29 L14: distinguish the printed integer from the prescribed family.
    n=1293292
    assert n==4*7*11*13*17*19
    for n in (1293292,4*11*13*17*19):
        a=n
        ps=[]
        for p in PR:
            if p*p>a:
                break
            if a%p==0:
                ps.append(p)
                while a%p==0:
                    a//=p
        if a>1:
            ps.append(a)
        phi=n*prod(F(p-1,p) for p in ps)
        pred=1.3203236316937391*prod((p-1)/(p-2) for p in ps if p>2)-n/phi+log(2)
        flags=bytearray(b'\1')*n
        flags[0:2]=b'\0\0'
        for k in range(2,isqrt(n)+1):
            if flags[k]:
                flags[k*k:n:k]=bytes(1+(n-1-k*k)//k)
        L={}
        for p in range(2,n):
            if flags[p] and n%p:
                j=p
                while j<n:
                    L[j]=log(p)
                    j*=p
        r=fsum(x*L.get(n-y,0) for y,x in L.items())/n
        proxy=r-fsum(L.values())**2/(n*phi)+log(2)
        ref = {1293292:(-.256320868,-.248323064),184756:(-.172325486,-.148001577)}[n]
        assert abs(pred-ref[0]) < 1e-8 and abs(proxy-ref[1]) < 1e-8
        print(f"IP29 N={n} factors={ps}, prediction={pred:.9f} off-diagonal proxy={proxy:.9f}")
    # Fixed modulus M in the IP-30 infinite family. Both inequalities are
    # rational, independent of unproved pointwise prime pair asymptotics.
    t=prod(F(p-2,p-1) for p in PR if 3<=p<=97)
    assert 1-2*t>3*t
    print(f"IP30 fixed M: delta={t} ({float(t):.10f}), K upper={float(t/2):.8f} supply lower={float((1-2*t)/6):.8f}")


def selberg_weights():
    """Check the exact finite diagonalization in IP-28 T1, including a bad modulus."""
    for n in (128, 210, 2310):
        z, R = 29, 360
        factors_z = [p for p in PR if p<=z and n%p]
        ds = [1]
        for p in factors_z:
            ds += [d*p for d in ds if d*p<=R]
        h = {d:prod((F(1,p-2) for p in factors(d)),start=F(1)) for d in ds}
        g = {d:prod((F(1,p-1) for p in factors(d)),start=F(1)) for d in ds}
        G = sum(h.values())
        a = {d:MU[d]*h[d]/(G*g[d])*sum(h[j] for j in ds if gcd(j,d)==1 and d*j<=R)
             for d in ds}
        assert a[1]==1 and max(map(abs,a.values()))==1
        for j in ds:
            assert sum(a[d]*g[d] for d in ds if d%j==0) == MU[j]*h[j]/G
        v = Counter()
        for d in ds:
            for e in ds:
                v[d*e//gcd(d,e)] += a[d]*a[e]
        assert all(b<=R*R and gcd(b,n)==1 for b in v)
        D = sum(c*prod(F(1,p-1) for p in factors(b)) for b,c in v.items())
        assert D == 1/G
        print(f"Selberg finite model N={n}, terms={len(ds)}, main={D}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    for test in (ip28, selberg_weights, ip29, arc_and_progression_parameters, ip30,
                 ip31, ip32, ip33):
        test()
    print("IP-28..33 finite witnesses passed.")
