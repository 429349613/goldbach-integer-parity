"""Independent finite tests for SV-77 through SV-79.

Run without arguments, with assertions enabled. Fraction and integer identities
are exact. Approximate complex sums, floating samples and mesh tests are
diagnostics, never proofs of a uniform asymptotic estimate.
"""
from __future__ import annotations

import cmath
import itertools as it
import math as m
from collections import Counter
from fractions import Fraction as F
from functools import cache


def emit(tag, **kw):
    print(tag, *[f"{k}={v}" for k, v in kw.items()])


@cache
def factors(n):
    assert n>0
    a=[]
    d=2
    while d*d<=n:
        while n%d==0:
            a.append(d)
            n//=d
        d+=1 if d==2 else 2
    if n>1:
        a.append(n)
    return tuple(a)


def prime(n):
    return n>1 and len(factors(n))==1


@cache
def divs(n):
    return tuple(sorted(m.prod(t) for t in it.product(*[
        [p**j for j in range(b+1)] for p,b in Counter(factors(n)).items()])))


@cache
def mu(n):
    a=factors(n)
    return (-1)**len(a) if len(a)==len(set(a)) else 0


def lam(n):
    return (-1)**len(factors(n))


@cache
def phi(n):
    return m.prod((p-1)*p**(e-1) for p,e in Counter(factors(n)).items())


@cache
def roots(q):
    return [cmath.exp(2j*m.pi*a/q) for a in range(q)]


def e(x,q):
    return roots(q)[x%q]


def triangular(m1,m2,u):
    h=m1+m2-1
    v=m1-u
    return (h-u, max(u-m2,h-u), (5*u-h-1)/2, (3*u-h)/2-F(1,4), 2*u-F(1,2),
            (3*m2-2+u-h)/2, (1-3*v)/2, m2-1)


def d1():
    tested=cap=0
    for i in range(1,100):
        for j in range(1,i+1):
            m1,m2=F(i,100),F(j,100)
            h=m1+m2-1
            if not 0<h<F(1,4):
                continue
            raw=F(2,5)*(F(1,4)-h)
            u=h+min(raw,(1-m1)/2)
            ex=triangular(m1,m2,u)
            assert -max(ex)/2==min((F(5,4)-m1-m2)/5,(1-m1)/4)>0
            if raw>(1-m1)/2:
                assert ex[4]<-3*(u-h)
                cap+=1
            else:
                assert ex[4]==-3*(u-h)
            tested+=1
    assert (tested,cap)==(1044,226)
    a,b=F(99,100),F(11,50)
    raw=F(2,5)*(F(5,4)-a-b)
    old=triangular(a,b,a+b-1+raw)
    delta=(1-a)/2
    new=triangular(a,b,a+b-1+delta)
    assert old[1]==F(3,500) and new[4]==-F(7,100)<-3*delta
    a2,b2=F(9,10),b
    raw2=F(2,5)*(F(5,4)-a2-b2)
    assert -max(triangular(a2,b2,a2+b2-1+raw2))/2==F(3,125)<raw2/2
    assert -max(triangular(a2,b2,a2+b2-1+(1-a2)/2))/2==F(1,40)
    c=F(31,50)
    assert -max(triangular(c,c,F(61,250)))/2==F(1,500)
    assert triangular(c,c,c/2)[2]==F(31,200)
    lower=F(6,25)
    upper=min((1+lower)/5,(1+2*lower)/6)
    assert upper==F(37,150)
    components=(F(21,100),F(21,100),F(1,5))
    assert sum(components)==c and all(not lower<sum(t)<upper
        for k in (1,2) for t in it.combinations(components,k))
    assert -F(1,2)+3*F(1,4)==F(1,4) and F(1,4)-1==-F(3,4)
    assert triangular(F(2,3),F(2,3),F(1,3))[2]==F(1,6)
    emit("77.D1",grid=tested,hol_strict=cap,old_k0=old[1],capped_hol=new[4],
         claimed_equal=-3*delta,old_90_22_saving=F(3,125),capped_90_22_saving=F(1,40),
         sym_saving=F(1,500),balanced_t1=F(31,200),open_u=(lower,upper))
    theta=F(7,64)
    beta=2*theta/(3-4*theta)
    h=lambda s,b:(F(1,4)+s*(F(1,2)-2*theta))/(1+2*b+2*s*(1-4*b))
    assert beta==F(7,82) and 2*beta==F(7,41)
    assert h(0,beta)==h(F(1,4),beta)==F(41,192)
    assert h(F(1,3),F(1,6))>F(41,192)
    # Rigorously sum n^{-5/2} by upward integer rounding and integral tail.
    zhi=sum(m.isqrt(10**28//n**5)+1 for n in range(1,401))*F(1,10**14)+F(2,3*20**3)
    assert zhi*zhi<F(9,5)
    emit("77.D2",beta=beta,gamma=2*beta,h_at_quarter=h(F(1,4),F(1,6)),
         formal_h_at_third=h(F(1,3),F(1,6)),zeta_5_2_square_upper=float(zhi*zhi))


def d1_counts():
    fails=groups=0
    for n,q in it.product([12,30,60,210,420],range(2,50)):
        g=m.gcd(n,q)
        t=q//g
        exact=F(sum(m.gcd(1+k*t,q)==1 for k in range(g)),q)
        corrected=sum(F(mu(d),d*t) for d in divs(g) if m.gcd(d,t)==1)
        assert exact==corrected
        fails+=exact!=F(phi(g),q)
        groups+=1
    assert (groups,fails)==(240,71)
    cut=Counter()
    full=Counter()
    for i,j in it.product(range(1,61),repeat=2):
        g=m.gcd(i,j)
        cut[(i//g)*(j//g)]+=1
        for d in divs(g):
            full[i*j//(d*d)]+=1
    assert (cut[4],full[4])==(30,60)
    assert all(k*v*v <= (120*len(divs(k)))**2 for k,v in full.items())
    assert m.gcd(5,3*5)==5 and m.gcd(7,132*10)==1
    primes=[p for p in range(2,601) if prime(p)]
    exps=[]
    for k in (9,25,50,100):
        ps=primes[:k]
        num=m.fsum(m.log(sum((2+p**(-.25),p**(-.5)*(1+p**.25)*(2+p**(-.25)),
                   p**-1*(1+p**.25)))) for p in ps)
        exps.append(num/(2*m.fsum(m.log(p) for p in ps)))
    assert all(x>y for x,y in it.pairwise(exps)) and exps[-1]<.12
    emit("77.counts",groups=groups,naive_mismatches=fails,hecke4_old=cut[4],hecke4_full=full[4],
         square_primorial_exponents=[round(x,8) for x in exps])


def sr():
    V=[(F(0),F(1)),(F(2,5),F(4,5)),(F(4,9),F(2,3)),(F(1,2),F(4,7)),
       (F(32,61),F(34,61)),(F(8,15),F(8,15))]
    def area(points):
        return sum((t-x)*(y+v-t-x) for (x,y),(t,v) in it.pairwise(points))
    assert area(V)==F(2332,3843)
    assert area([V[0],(F(1,2),F(1))]+V[3:])==F(4822,6405)
    assert sum(V[-1])==F(16,15) and sum(V[-2])==F(66,61)
    a,b,r=F(524,1000),F(555,1000),F(15,1000)
    aa,bb=a/(1-r),(b-r)/(1-r)
    assert 4*a+7*b<6 and aa<bb
    assert 11*a+4*b==F(998,125)<8<11*aa+4*bb==F(7924,985)
    # Exact small-box representation, with no viable subset in the prime case.
    def hb(n,z):
        return [(d,e,n//(d*e)) for d in divs(n) if d<=z and mu(d)
                 for e in divs(n//d) if e<=z and mu(e)]
    def signed(n,z):
        return -sum(mu(d)*mu(e) for d,e,_ in hb(n,z))
    assert all(signed(n,40)==mu(n) for n in range(41,1600))
    assert signed(1,40)!=mu(1)
    assert all(signed(n,40)+2*mu(n)==mu(n) for n in range(1,41))
    triple=hb(1009,m.isqrt(2000))
    assert prime(1009) and triple==[(1,1,1009)] and m.gcd(1009,10**6)==1
    products={m.prod(t) for k in range(4) for t in it.combinations(triple[0],k)}
    assert all(x==1 or x*x>1000 for x in products)
    cases=both=0
    for i in range(2,20):
        for j in range(i+1,22):
            for v,q in it.product(range(2,16),(11,13,17,19,23)):
                if m.gcd(i*j,v)==1:
                    continue
                M=m.lcm(i*v,j*v)
                if m.gcd(M,q)>1:
                    continue
                a1=pow(q,-1,i*v)
                a2=pow(q,-1,j*v)
                assert (a1*(M//(i*v))-a2*(M//(j*v))-(j-i)//m.gcd(i,j)*pow(q,-1,M))%M==0
                cases+=1
                both+=m.gcd(i,j)>1
    assert (cases,both)==(7644,3325)
    maxratio=0
    for M in (2,4,8,16,32,9,27,36,72):
        units=[x for x in range(M) if m.gcd(x,M)==1]
        for j,k in it.product(range(min(12,M)),repeat=2):
            val=sum(e(j*x+k*pow(x,-1,M),M) for x in units)
            maxratio=max(maxratio, abs(val)/(len(divs(M))*m.sqrt(M*m.gcd(j,k,M))))
    assert maxratio<=1+1e-11
    emit("77.SR",frac_regular=area(V),frac_grh=F(4822,6405),before=11*a+4*b,
         after=11*aa+4*bb,after_decimal=float(11*aa+4*bb),hb_triples=triple,
         hb_tested=1559,phase_total=cases,phase_with_shared_u_factor=both,max_est=maxratio)


def selberg(Q,restriction=1,duplicate=False):
    eligible=[d for d in range(1,Q+1) if mu(d) and m.gcd(d,restriction)==1]
    G=sum(F(1,phi(d)) for d in eligible)
    rho={}
    for d in eligible:
        small=sum(F(1,phi(m0)) for m0 in eligible if m0*d<=Q and m.gcd(d,m0)==1)
        rho[d]=F(mu(d)*d,phi(d))*small/G
        if duplicate:
            rho[d]/=phi(d)
    return G, rho


def integer_weights(n,rho):
    z=m.lcm(*(a.denominator for a in rho.values()))
    s=[0]*(n+1)
    for d,a in rho.items():
        v=int(z*a)
        for k in range(d,n+1,d):
            s[k]+=v
    return z,s


def e1e2():
    G,rho=selberg(48)
    old=selberg(48,duplicate=True)[1]
    qf=lambda r:sum(r[i]*r[j]/m.lcm(i,j) for i,j in it.product(r,repeat=2))
    assert qf(rho)==1/G
    rel=abs(qf(old)*G-1)
    assert F(7877,10000)<rel<F(7879,10000)
    def poly(r,signed):
        terms=Counter()
        for i,j in it.product(r,repeat=2):
            k=m.lcm(i,j)
            terms[k]+=r[i]*r[j]
        return max(abs(sum(float(a)*(lam(k) if signed else 1)*k**(-.5-1j*t)
                        for k,a in terms.items()))/48 for t in (0,1.5,7.3,19.1))
    pq=[poly(r,s) for r in (old,rho) for s in (False,True)]
    assert 9.83<pq[-1]/pq[0]<9.84
    assert all(abs(x-y)<1e-7 for x,y in zip(pq,[.02546743,.06681833,.05607767,.25052040]))
    n=20000
    def loss(duplicate):
        z,s=integer_weights(n,selberg(70,duplicate=duplicate)[1])
        return F(sum((min(z*z,s[t]**2)*(lam(t)==-1)-z*z*prime(t))**2
                     for t in range(1,n+1)),z**4)
    ratio=loss(True)/loss(False)
    assert F(22026,1000)<ratio<F(22027,1000)
    # An unconditional pointwise lower bound on all primes cannot hold.
    for p in rho:
        if prime(p):
            assert -1<=rho[p]<0 and (1+rho[p])**2<1
    assert (1+rho[2])**2==F(36756174961,11179767955456)
    emit("77.E2",Q48_qf_relative_error=float(rel),P48_four_cases=[round(v,10) for v in pq],
         ratio_pq=pq[-1]/pq[0],ratio_l2=float(ratio),rho2=rho[2],
         beta2=(1+rho[2])**2,beta2_decimal=float((1+rho[2])**2),prime2=1)
    for n in (20000,30030):
        _,weights=integer_weights(n,selberg(100,n)[1])
        all_mass=unit_mass=0
        for a in range(101,n-100):
            w=(weights[a]*weights[n-a])**2
            all_mass+=w
            if m.gcd(a,n)==1:
                unit_mass+=w
        ratio=F(all_mass,unit_mass)
        lower=F(24348 if n==20000 else 53975,10000)
        assert lower<ratio<lower+F(1,10000)
        emit("77.E1."+str(n),ratio_full_over_coprime=float(ratio),n_over_phi=float(F(n,phi(n))))
    # Direct test of the pointwise algebra on its actual central window.
    n=2310
    G,rho=selberg(120,n)
    assert qf(rho)==1/G
    z,s=integer_weights(n,rho)
    for a in range(121,n-120):
        unit=m.gcd(a,n)==1
        f=unit and prime(a)
        beta=s[a]**2 if unit else 0
        assert abs(4*z*z*f-beta)==beta+2*z*z*f
    emit("77.central",window_size=n-241,tau3_squared_power=3**2,unit_support=True)


def vk_finite_reduction():
    """Verify the exact finite identities preceding the analytic VK estimate."""
    for n in range(1, 2001):
        assert lam(n) == sum(mu(n // (a*a)) for a in range(1, m.isqrt(n) + 1)
                             if n % (a*a) == 0)
    for N, Q in ((100, 2), (1001, 17), (2310, 48), (20000, 70)):
        G, rho = selberg(Q)
        scale, sums = integer_weights(N, rho)
        assert G >= sum(F(1, j) for j in range(1, Q + 1))
        assert all(abs(v) <= 1 for v in rho.values()) and rho[1] == 1
        prefix = [0]
        nprimes = small = raw = corrected = 0
        for n in range(1, N + 1):
            prefix.append(prefix[-1] + lam(n))
            target = scale**2 if prime(n) else 0
            w = min(scale**2, sums[n]**2) if lam(n) == -1 else 0
            nprimes += prime(n)
            if n <= Q and prime(n):
                small += 1
            else:
                corrected += (w - target)**2
            raw += (w - target)**2
            assert n <= Q or target <= w

        unsigned = signed = form = F(0)
        for d, e0 in it.product(rho, repeat=2):
            l = m.lcm(d, e0)
            c = rho[d] * rho[e0]
            form += c / l
            unsigned += c * (N // l)
            signed += c * lam(l) * prefix[N // l]
        assert form == 1 / G and abs(unsigned - N / G) <= Q**2
        assert unsigned == F(sum(x*x for x in sums), scale**2)
        assert signed == F(sum(lam(n)*sums[n]**2 for n in range(1, N + 1)), scale**2)
        assert F(corrected, scale**4) <= F(raw, scale**4) <= (unsigned - signed)/2 - nprimes + 2*small
        assert 0 <= raw - corrected <= small * scale**4
        harmonic = sum(F(1, d) for d in range(1, Q + 1))
        assert sum(F(1, m.lcm(d, e0)) for d, e0 in it.product(rho, repeat=2)) <= harmonic**3
    assert F(5, 3) * F(3, 5) == 1 and F(1, 3) * F(3, 5) - F(1, 5) == 0
    assert -7 + 3 == -4
    emit("77.E2.reduction", square_convolution=2000, exact_windows=4,
         support="R=1", divisor_loss_power=3)


def e3_and_thresholds():
    # Formal log-polynomial test by cancelling each monomial coefficient.
    for n,k in ((30,1),(210,2),(2310,3),(30030,4)):
        fs=factors(n)
        coeff=Counter()
        for d in divs(n):
            if d*d>n:
                continue
            for js in it.product(range(len(fs)),repeat=k):
                coeff[tuple(sorted(js))]+=mu(d)*m.prod(-1 if d%fs[j]==0 else 1 for j in js)
        assert len(coeff)==m.comb(len(fs)+k-1,k) and not any(coeff.values())
    a,b,c,u,t=F(1,3),F(25,128),F(53,768),F(1,3),F(7,32)
    assert 4*b+t==1 and t+u+a+5*b+2*c==2 and a+b+c==F(153,256)
    assert 2*t*(u+c-b)+u+a+5*b+2*c-2==-F(525,4096)
    B=F(41,192)
    th=(1+B)/2
    assert th==F(233,384) and th-F(153,256)==F(7,768) and 2*B>F(9,32)
    tau=F(105,512)
    assert (1+tau)/2-3*tau==F(-13,1024)
    # A positive series for log(53/47) gives rigorous lower bounds.
    z=F(3,50)
    lower=2*sum(z**(2*j+1)/(2*j+1) for j in range(10))
    floors=[4*lower/T for T in (F(153,256),F(233,384))]
    assert floors[0]>F(80410310,10**8)>F(80121,10**5)
    assert floors[1]>F(79202429,10**8)>F(79168,10**5)
    assert 2*B-2*F(1,100)<2*B and 2*B-2*F(1,100)>F(9,32)
    N=10**5
    fermat=[n for n in range(2,N) if len(factors(n))==2 and factors(n)[0]**3>N
            and pow(2,n-1,n)==1]
    assert len(fermat)==22
    emit("77.E3F",H4_monomials=len(coeff),H4_nonzero=0,prop52_conditional=th,
         nominal_level=2*B,rho=tau,rho_gap=(1+tau)/2-3*tau,flat_floors=[float(x) for x in floors],
         fermat_hits=len(fermat),fermat_scale=N**.75*m.log(N)**.25)


@cache
def jac(a,q):
    assert q%2==1
    if m.gcd(a,q)>1:
        return 0
    return m.prod(1 if pow(a,(p-1)//2,p)==1 else -1 for p in factors(q))


def gauss():
    cnt=cnt_k=0
    max_err=0.
    ratios=[]
    for u in sorted(set(range(1,146,2))|{225,1125}):
        s=m.prod(p for p,j in Counter(factors(u)).items() if j%2)
        k=m.isqrt(u//s)
        a=m.prod(p for p in factors(k) if s%p)
        b=k//a
        ga=sum(jac(x,s)*e(x,s) for x in range(s))
        assert abs(abs(ga)-m.sqrt(s))<1e-10
        for C in (range(u) if u<=145 else [0,1,k,k*k,b*b,3*b*b,7*b*b]):
            Ram=sum(t*mu(a*a//t) for t in divs(m.gcd(C,a*a)))
            target=(0 if C%(b*b) else b*b*Ram*ga*jac(C//(b*b),s))
            raw=sum(jac(x,u)*e(C*x,u) for x in range(u))
            err=abs(raw-target)
            max_err=max(max_err,err)
            assert err < 1e-9
            cnt+=1
            if C==(k*k)%u and u in (9,25,45,81,125,225):
                ratios.append(round(abs(raw)/m.sqrt(u)))
            if C==k and u in (81,125):
                assert abs(raw)<1e-9
        for B in (1,3,5) if u<50 else ():
            M=B*u
            for C in range(M):
                raw=sum(jac(x,u)*e(C*pow(x,-1,M),M) for x in range(M) if m.gcd(x,M)==1)
                assert abs(raw)<=m.sqrt(s)*m.gcd(C,k*k*B)+1e-8
                cnt_k+=1
    assert (cnt,cnt_k)==(5343,5625) and ratios==[2,4,2,6,5,8]
    ex=lambda a,d:[2-d,2-a/2,1+2*d-a,F(3,2)+d-a,1+a/2+d,1+3*(a+d)/2]
    a,d=F(1,9),F(5,9)
    assert [j for j,y in enumerate(ex(a,d),1) if y==2]==[3,6]
    assert max(ex(a,d-F(1,1000)))<2<max(ex(a,d+F(1,1000)))
    emit("78.spin",boundary_exponents=[str(x) for x in ex(a,d)],old_ratios=ratios,
         gauss_equation_3=cnt,complete_bound_2=cnt_k,max_error=max_err)


def phase_checks():
    N=1024
    n=nonunit=0
    for d,t in it.product(range(25,50,2),repeat=2):
        g=m.gcd(d,t)
        y=t//g
        g2=m.prod(p for p in factors(g) if y%p==0)
        A=d//g2
        B=y*g2
        assert m.gcd(A,B)==1 and A*B==m.lcm(d,t)
        for u,v in it.permutations(range(21,40,4),2):
            if m.gcd(u,d)*m.gcd(v,t)>1 or (u-v)%g:
                continue
            w=next(w for w in range(A*B) if (u*w-N)%d==(v*w-N)%t==0)
            formula=F(N,u*A*B)+F(N*(u*pow(v,-1,B)-1)*pow(A,-1,u*B),u*B)
            assert (formula-F(w,A*B)).denominator==1
            n+=1
            nonunit+=m.gcd(u,B)>1
    assert (n,nonunit)==(1728,395)
    # Literal h=0 classes and the odd-N counterexample in §2.
    assert (1001-5*15)==2*463 and prime(463) and jac(5,463)==-1
    bias=[]
    for j in range(1,8):
        q=3**j
        units=[u for u in range(q) if u%3!=0]
        good=sum((256*pow(u,-1,q))%3==256%3 for u in units)
        bias.append(F(good,len(units)*(q//3)))
    assert bias==[F(1,2*3**j) for j in range(7)]
    a=1+sum(bias)+bias[-1]/2
    b=1+sum(bias[1::2])+bias[-2]/8
    assert (a,b,a/b)==(F(7,4),F(19,16),F(28,19))
    emit("78.CRT",off_diagonal=n,u_B_not_coprime=nonunit,full=a,even=b,bias=a/b)


def shell():
    raw3=[]
    cnt=0
    for p in range(3,101,2):
        if not prime(p):
            continue
        fx=[F(p*sum((1-q*a)%p!=0 for q in range(1,p)),(p-1)**2) for a in range(p)]
        for k in range(1,6):
            assert sum(f**k/f**(k-1) for f in fx)/p==1
            raw=sum(f**k for f in fx)/p
            if p==3:
                raw3.append(raw)
            cnt+=1
    assert raw3==[1,F(9,8),F(45,32),F(243,128),F(1377,512)]
    # Local calculation of the triple sieve; use three unit residue classes.
    # In the proof N is even and p does not divide N. Any N prime to p has the same count.
    def forbidden(p):
        return {(1-101*pow(q,-1,p))%p for q in (103,107)}-{0}
    assert len(forbidden(7))==2
    g=F(len(forbidden(7)),6)
    assert g/(1-g)==F(1,2) != F(2,7-2)
    # Direct Selberg diagonalization for three columns and 5<z<7.
    R=75
    gp={p:F(len(forbidden(p)),p-1) for p in range(7,R+1) if prime(p)}
    gd=lambda d:m.prod((gp[p] for p in set(factors(d))),start=F(1))
    hd=lambda d:m.prod((gp[p]/(1-gp[p]) for p in set(factors(d))),start=F(1))
    T=[d for d in range(1,R+1) if mu(d) and all(gp.get(p,0)>0 for p in factors(d))]
    G=sum(hd(t) for t in T)
    rho={d:mu(d)*sum(hd(u) for u in T if u*d<=R and m.gcd(u,d)==1)
         /G*m.prod(1/(1-gp[p]) for p in factors(d)) for d in T}
    assert all(abs(v)<=1 for v in rho.values()) and rho[1]==1
    assert sum(rho[d]*rho[j]*gd(m.lcm(d,j)) for d,j in it.product(T,repeat=2))==1/G
    assert all(sum(rho[d]*gd(d) for d in T if d%l==0)==mu(l)*hd(l)/G for l in T)
    assert F(2)/(F(1,2)-F(1,5))==F(20,3)
    assert [m.factorial(k-1)*4**(k-1) for k in (2,3)]==[4,32]
    assert 1/(F(2,3)*2*32)==F(3,128)
    for x,y in it.product(range(13),repeat=2):
        assert 3*min(x,y)*max(x,y)**2<=2*(x**3+y**3)
    assert cnt==120 and 1/G==F(7501093600,21547256539)
    emit("78.moments",weighted=cnt,p3_raw=[str(x) for x in raw3],p7_auxiliary=F(2,5),
         p7_body=g/(1-g),actual_triple_G=G,diagonal=1/G,C2=4,C3=32,overlap=F(3,128))


def branches():
    nvalid=0
    for i,j,vv in it.product(range(49,53),range(43,53),range(1,35)):
        x,y,v=F(i,64),F(j,64),F(vv,64)
        u=x-v
        d=1-y-v
        h=y-u
        w=1-x
        if not(d>0 and h>=0):
            continue
        assert h==w-d
        common=[-d,1-x-y,y-1,(1-3*max(u,v))/2,2*w-F(1,2),-2*d-v]
        phys=[2*w-F(1,2)+d/2,w-F(1,4)+d/2]
        four=[3*w/2+h-F(1,2),w/2+h-F(1,4)]
        assert (max(common+phys)<0)==(h>3*w-F(1,2))
        assert (max(common+four)<0)==(h<F(1,4)-w/2)
        assert (3*w-F(1,2)<F(1,4)-w/2)==(x>F(11,14))
        nvalid+=1
    x=F(13,16)
    assert 2*x==F(13,8) and x+F(3,4)==F(25,16)
    assert F(83,100)>x and 7*F(83,100)<6
    assert 1-F(51,64)-F(1,3)<0
    assert F(5,6)+F(1,6)==1==F(11,12)+F(1,12)
    assert 2*17-14==20 and (20-17)%2
    N=5000
    z=21
    assert z**3<=2*N<(z+1)**3
    bad=0
    for n in range(1,N+1):
        t=m.prod((r+1)*(r+2)//2 for r in Counter(factors(n)).values())
        s1=s2=s3=0
        for a in divs(n):
            if a>z:
                break
            for b in divs(n//a):
                c=n//(a*b)
                s1+=1
                s2+=b<=z
                s3+=b<=z and c<=z
        assert 3*s1-3*s2+s3==t
        bad+=s1!=t
    assert nvalid==520 and bad==4979
    assert sum(len(divs(30//a)) for a in divs(30) if a<=4)==16
    emit("78.branches",margin_points=nvalid,diagonal_gap="13/16<83/100<6/7",
         short_threshold="strict 1/6",tau3_checks=N,naive_failures=bad)


def compression():
    N=50000
    def ramp(n,q):
        return m.fsum(mu(d)*m.log(q/d) for d in divs(n) if d<=q and mu(d))
    # Use the 32 upper-edge cutoffs only to reproduce the historical IP-37 ratio.
    edges=[round(N/2*2**(j/32)) for j in range(33)]
    correct=raw=0.
    for lo,hi in it.pairwise(edges):
        q=m.isqrt(hi)
        for n in range(lo+1,hi+1):
            if lam(n)!=-1:
                continue
            v=ramp(n,q)/m.log(q)
            raw+=(v-prime(n))**2
            correct+=(v*(mu(n)==-1)-prime(n))**2
    assert 28300<raw/correct<28320
    # Actual piecewise construction, lower endpoints and delta=1/20.
    lo=2
    n3=z5=bad4=0
    err=wrong=0.
    while lo<N:
        hi=min(N,max(lo+1,21*lo//20))
        q=m.sqrt(lo)
        for n in range(lo,hi):
            assert lo<=n and 20*n<21*lo
            if lam(n)!=-1:
                continue
            v=ramp(n,q)
            err+=(v/m.log(q)*(mu(n)==-1)-prime(n))**2
            wrong+=(v/m.log(q)-prime(n))**2
            if mu(n)==-1 and not prime(n):
                assert abs(ramp(n,m.sqrt(n)))<1e-10
                assert abs(v)<=len(divs(n))/80+1e-10
                n3+=len(factors(n))==3
            if len(factors(n))==3 and n>512:
                # A step-function max is attained at the left endpoint or a divisor jump.
                vals=[37]+[t for t in divs(n) if 37<t<=64]
                assert max(sum(mu(d) for d in divs(n) if d<=t) for t in vals)<=0
                assert ramp(n,64)-ramp(n,40)<1e-10
                z5+=1
            if n>N//2 and n%4==0 and prime(n//4):
                assert abs(v-m.log(2))<1e-10
                bad4+=1
        lo=hi
    assert n3==9723 and z5==12669 and bad4==680 and wrong>err>0
    assert 3602<wrong/err<3603
    old=ramp(7429,25)/m.log(25)
    assert old>.76 and sum(mu(d) for d in divs(7429) if d<=25)==-2
    emit("79.Z4Z5",old_32_ratio=raw/correct,actual_lower_ratio=wrong/err,
         p3=n3,unweighted=z5,prime4=bad4,ramp7429=old,unweighted7429=-2)


def z6():
    q=343
    s=sum(e(pow(t*(t+1),-1,q)+13*t,q) for t in range(q) if m.gcd(t*(t+1),q)==1)
    assert abs(abs(s)-49)<1e-8
    assert [(13*t*t*(t+1)**2-(2*t+1))%49 for t in range(1,6)]==[0,22,3,46,27]
    gamma=F(5,28)
    M=F(5,14)
    q2=F(4,7)-gamma
    ex=[(M+gamma)/2,M/2+q2/4,M-q2/4]
    assert ex==[F(t,112) for t in (30,31,29)]
    cases=0
    for d,b,h,a in it.product((4,6,8,15),(2,3,4,9,12),(1,3,4),(1,5)):
        Q=d*b
        r0=m.prod(p for p in set(factors(d)) if b%p)
        left=sum(e(a*(pow(x,-1,Q)-pow(x+d*h,-1,Q)),Q) for x in range(2,123)
                 if m.gcd(x*(x+d*h),Q)==1)
        right=0j
        for r in divs(r0):
            c=d*h//r
            for y in range(1,123):
                if 2<=r*y<=122 and m.gcd(y*(y+c),b)==1:
                    right+=mu(r)*e(a*h*pow(r,-1,b)**2*pow(y*(y+c),-1,b),b)
        assert abs(left-right)<1e-9
        cases+=1
    assert cases==120
    emit("79.Z6",complete343=abs(s),exponents112=[int(x*112) for x in ex],mobius_tests=cases)


def integral():
    # Independent quadrature mesh and scale. Integer upper sum, no floating estimates.
    T,s,den=48,8192,10**10
    nums=72*s**6*den**2
    f=s*s//4
    value=0
    for i in range(T*s+1):
        q=i*i
        val=m.isqrt(nums//((q+f)*(q+9*f)*(q+25*f)))+1
        value+=val*(1 if i==0 or i==s*T else 2)
    sqrt2u=F(14142136,10**7)
    def atan(x,n):
        return sum(F((-1)**k,(2*k+1)*x**(2*k+1)) for k in range(n))
    pi_lo=16*atan(5,12)-4*atan(239,5)
    assert sqrt2u**2>2 and pi_lo>F(31415926,10**7)
    poles = [F(j, 2) for j in (1, 3, 5)]
    # g <= 5, |g''| <= 5 (|(log g)'|^2 + |(log g)''|).
    assert 72 < 25 * m.prod(a*a for a in poles)
    assert 5 * (sum(1/(2*a) for a in poles)**2 + sum(1/a**2 for a in poles)) < 40
    up=(F(value,2*s*den)+F(40*T,12*s*s)+3*sqrt2u/T**2)
    c=(up/pi_lo)**2/2
    assert c<F(11149894084,10**10)<F(1115,1000)
    ps=[p for p in range(2,44) if prime(p)]
    primcoeff=F(1115,1000)*m.prod(F(p-1,p) for p in ps)
    assert F(158016,10**6)<primcoeff<F(158018,10**6)
    assert (1-2/F(12,5))/2==F(1,12)
    assert (F(5,6)-F(1,200))*(F(12,5)+F(1,1000))<2
    emit("79.2A",T=T,step=F(1,s),certificate=float(c),slack=float(F(1115,1000)-c),
         primorial43=float(primcoeff),strict_square=F(1,12))


def local_shifts():
    tests=0
    for p in (3,5,7,11,13,17):
        for n in range(p):
            pp=sum(1 for z in range(1,p) for x in range(1,p) if (n+2*z-x)%p)
            sq=sum(1 for z in range(p) for x in range(1,p) if (n+2*z*z-x)%p)
            assert F(pp*p,(p-1)**3)==(1-F(1,(p-1)**2) if n==0 else 1+F(1,(p-1)**3))
            assert F(sq,(p-1)**2)==1+F(jac(-2*n,p),(p-1)**2)
            tests+=1
    for q in range(2,20):
        for a in range(1,q):
            if m.gcd(a,q)==1:
                assert max(abs(sum(e(a*x*x+k*x,q) for x in range(q)))**2 for k in range(q))<=2*q+1e-9
    # Check the power and logarithmic exponents, separating the fixed-constant term.
    assert 2+F(3,2)*2-2*F(5,2)==0
    assert 2+1-4<0 and 1+F(1,2)*(1+F(1,4)-4)<0
    # MR 2016 Thm 1, delta=200 log log H / log H; exceptional power 1/3+2-8.
    assert F(1,3)+2-F(200,25)==-F(17,3)
    assert tests==56
    emit("79.2B",local_tests=tests,minor_arc_log_exponent=-F(1,4),
         MR_exceptional_log_power=-F(17,3),MR_delta_plus_C0=200+20000)


def walsh():
    # Rational upper bounds use pi>3.1415926, gamma<0.5772157 and a positive atanh series.
    def logu(x):
        assert x>=1
        if x>2:
            k=(x.numerator//x.denominator).bit_length()-1
            return k*logu(F(2))+logu(x/(2**k))
        t=(x-1)/(x+1)
        return 2*sum(t**(2*k+1)/(2*k+1) for k in range(20))+2*t**41/(41*(1-t*t))
    pi0=F(31415926,10**7)
    gamma=F(5772157,10**7)
    # H_n - log n - EulerGamma >= 1/(2(n+1)), by integrating the tangent
    # to 1/t at each integer right endpoint and summing the resulting tails.
    n = 8192
    precision = 10**15
    harmonic_hi = F(sum((precision+j-1)//j for j in range(1, n+1)), precision)
    log2_lo = 2*sum(F(1,(2*j+1)*3**(2*j+1)) for j in range(20))
    assert harmonic_hi - 13*log2_lo - F(1,2*(n+1)) < gamma
    for B,c0,r0,missing,mid in [(689,8,3,0,F(51231,10000)),(304,4,12,1,F(41610,10000))]:
        upper=2/pi0*(logu(F(B*c0)/pi0)+gamma)+F(r0,B*B)
        assert upper<mid and mid**4*B**3<(B-missing)**4
        delta={}
        for b in [B-1,B]:
            actual=m.fsum(abs(m.sin(m.pi*(b-missing)*(j+.5)/b)/m.sin(m.pi*(j+.5)/b))
                          for j in range(b))/b
            delta[b]=(b-missing)/b**.75-actual
        assert delta[B-1]<0<delta[B]
        emit("79.B1."+str(B),upper=float(upper),strict=True,prior_midpoint_margin=delta[B-1],
             new_midpoint_margin=delta[B])


def boolean():
    for n,D in ((106,8),(210,12),(2310,20),(30030,30),(44100,30)):
        T=[d for d in range(1,D+1) if mu(d) and m.gcd(n,d)==1]
        psi=lambda k:m.prod(p-2 for p in factors(k))
        G=sum(F(1,psi(k)) for k in T)
        # Independent multiple inversion instead of the direct formula of verify.py.
        rho={d:sum(F(mu(t//d)*mu(t)*phi(d),psi(t)) for t in T if not t%d)/G for d in T}
        assert all(sum(rho[d]/phi(d) for d in T if not d%k)==mu(k)/(G*psi(k)) for k in T)
        assert sum(rho[d]*rho[e0]/phi(m.lcm(d,e0)) for d,e0 in it.product(T,repeat=2))==1/G
        assert phi(n)*sum(F(1,k) for k in range(1,D+1))<=n*G
        emit("79.boolean."+str(n),D=D,G=G,form=1/G)
        if n==30030:
            ps=[p for p in range(2,n//40+1) if prime(p)]
            pairs=[(p,r) for p in ps if 40<p<=m.isqrt(n) for r in ps if p*r<n]
            W=lambda p,r:sum(rho[d] for d in T if (n-p*r)%d==0)**2
            short=[(p,r) for p,r in pairs if r>=p]
            mass=sum(W(p,r) for p,r in short)
            enlarged=sum(W(p,r) for p,r in pairs)
            assert mass==F(377850916334,377952481)<enlarged and len(short)==1222
            assert enlarged==F(603468655008,377952481) and len(pairs)==1936
            emit("79.semi",pairs=len(short),mass=mass,all_r_count=len(pairs),all_r_mass=enlarged)
    # The exponent budget for the two error terms in steps 5 and 6.
    assert F(-21+15,2)==-3 and F(-25+9,2)==-8


def gaussian():
    for p,c in [(97,98),(101,102)]:
        N=200
        ratio=1/m.tanh(m.pi*(c*c-p*p)/(2*N*N))
        assert ratio>100 and prime(p) and not prime(c)
        inside=N//2<p<c<N
        assert inside==(p==101)
        assert (125.44<ratio<125.45) if inside else (130.59<ratio<130.60)
        emit("79.gauss."+str(p),N=N,inside=inside,amplification=ratio)
    # Real-axis ratio with multiplicity. The finite sums are directly computed.
    t=1e-8
    standard=1+2*m.fsum(m.exp(-m.pi*t*n*n) for n in range(1,60001))
    extra=2*m.fsum(m.exp(-m.pi*t*(4**k*n)**2) for k in range(1,9)
                  for n in range(1,60001//4**k+1))
    ratio=m.log1p(extra/standard)
    assert abs(ratio-m.log(4/3))<.001 and abs(extra-standard/3+m.log(1/t)/m.log(16))<1
    assert sorted(x-y for x,y in it.product([2,3,5],repeat=2))==sorted(
        x-y for x,y in it.product([2,4,5],repeat=2))
    emit("79.real",t=t,log_ratio=ratio,additive=extra-standard/3,
         predicted_main=-m.log(1/t)/m.log(16),projection_even=(1,2))


def supplemental():
    # True log-Gaussian endpoint majorization with the stated multiplying factor.
    for L in (10,20,40):
        eta=L**-2
        delta=1/(10*L**2.5)
        t=m.log1p(eta)/delta
        assert t>5*m.sqrt(L)
        assert m.log(2)-t*t/2 < -10*L-m.log(2)
        assert L**3>0 and (L**3)**2/(200*L**5)==L/200
    # Small-prime E2 counterexample using exact arithmetic at the minimal cutoff.
    _,rho=selberg(2)
    assert rho[2]==-1 and (1+rho[2])**2==0
    # The Fermat witness requires two distinct primes, squares are charged separately.
    N=10**5
    n_distinct=n_squares=0
    for n in range(2,N):
        fs=factors(n)
        if len(fs)!=2 or fs[0]**3<=N or pow(2,n-1,n)!=1:
            continue
        p,q=fs
        if p==q:
            n_squares+=1
            continue
        g=m.gcd(p-1,q-1)
        assert pow(2,g,n)==1
        n_distinct+=1
    assert (n_distinct,n_squares)==(22,0)
    # Exact error propagation for natural-log exponent balances.
    assert F(3,4)==3*F(1,4)==1-F(1,4)
    assert 3*F(3,4)-2==1-F(3,4)
    tr = [F(1,3)-max(triangular(F(2,3),F(2,3),u))/2 for u in (F(1,3),F(1,4))]
    assert tr==[F(1,4),F(7,24)]
    emit("77.extra",minimal_Q=2,beta_at_2=0,fermat_distinct=n_distinct,
         fermat_square=n_squares,gaussian_tail_at_L3="exp(-L/200)",TR_smooth_only=tr)


def main():
    for check in (d1, d1_counts, sr, e1e2, vk_finite_reduction, e3_and_thresholds, supplemental,
                  gauss, phase_checks, shell, branches, compression, z6, integral,
                  local_shifts, walsh, boolean, gaussian):
        check()
    print("PASS: SV-77 to SV-79 finite tests and explicit counterexamples.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    main()
