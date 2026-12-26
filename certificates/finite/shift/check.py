"""Independent finite identities and counterexamples for SV-80/82/83/84.

Uses no repository source or logs. Every interval and polygon is rational.
The final resonance diagnostic is a finite complex floating-point sum.
"""
import math
import runpy
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

HERE=Path(__file__).resolve().parent

def envelope_area(families):
    """Twice the half-square area by exact vertical integration, no clipping."""
    lines = {(F(1),F(0)), (F(0),F(1,2))}
    cut = {F(0),F(1,2)}
    forms = []
    for system in families:
        rays = {(F(1), F(0))}
        floorx = F(0)
        for a,b,c in system:
            assert b>=0
            if not b:
                assert a>0
                floorx=max(floorx,F(c,a))
            else:
                rays.add((F(-a,b),F(c,b)))
        lines |= rays
        cut.add(floorx)
        forms.append((floorx,rays))
    for (m,a),(n,b) in combinations(lines,2):
        if m!=n:
            cut.add((b-a)/(m-n))
    coords=sorted(x for x in cut if 0<=x<=F(1,2))
    ans=F()
    for a,b in zip(coords,coords[1:]):
        u=(a+b)/2
        low=min([F(1,2)] + [max(k*u+c for k,c in rays) for edge,rays in forms if u>edge])
        ans+=2*(b-a)*(F(1,2)-low)
    return ans


def polygons():
    H = F(1,2)
    th = F(7,64)
    wing=[(3,2,2),(2,9,5)]
    sym=[(6,1,3),(10,6,7)]
    def ks(t): return [(2,5,3),(14,8,9+4*t),(3,1,1+H+t),(1,6,3)]
    flip=lambda seq:[(b,a,c) for a,b,c in seq]
    c4=[(2,5,3),(10,2,5),(1,6,3),(3,0,1)]
    q4=[(5,2,3),(4,8,5),(6,1,3),(0,3,1)]
    def geom(terms,comp=True):
        hp=[(2,5,3),(1,6,3),(3,0,1)]
        if comp:
            hp+=[(3,2,2)]
        for a,b,c in terms:
            hp+=[(a+1,b+1,1-c)]
            hp+=([(a+1,b+3,2-c),(2*a+2,2*b+1,1+H-2*c)] if comp
                 else [(a+2,b+1,1+H-c)])
        return hp
    A = [(0,0,F(1,4)),(1,0,F(0))]
    J = [(F(1,11),F(1,11),F(2,11)),(1,0,F(0))]
    raw4=[wing,c4,q4,geom([(H,-H,F(1,4))])]
    full4=raw4+[geom([(F(1,3),F(1,3),-2*th/3),(1,0,-th)]),
                     geom([(1,0,-F(1,8)-th/2),(F(2,3),0,-th/3)])]
    cases=[ [[(4,5,4)]],[wing,sym],[wing,ks(th),flip(ks(th))],raw4,full4,
            [wing,ks(0),flip(ks(0))],[geom(A,False),geom(A)],
            [wing,[(2,5,3),(3,2,2),(1,6,3)]],
            [geom(J,False)],[geom(J)],[geom(J,False),geom(J)] ]
    vals=list(map(envelope_area,cases))
    assert vals==[F(x) for x in ("1/144","293/28704","27591049/2510407680",
                   "4243/361284","12119707/1028751360","461/35420","179/13440",
                   "13/924","89/8372","47/3588","431/31668")]
    print("SV-80 exact independent areas, deltas vs 71/58 in percent")
    for v in vals[:8]:
        print(f"  {str(v):23s} {float(v):.8f} {100*float(v/vals[1]-1):+.2f} {100*float(v/vals[0]-1):+.2f}")
    a,b,c = vals[6],vals[-1],vals[7]
    assert (c-a,b-a,c-b,(b-a)/(c-a))==(F(37,49280),F(211,723840),F(40,87087),F(16247,41847))
    print("SV-82 5b/comp/union",list(map(str,vals[-3:])),
          "closure",f"{100*float((b-a)/(c-a)):.6f}%")
    # Explicit half-polygon shoelace. The half-area is half the displayed number.
    v=[(H,H),(F(1,3),H),(F(5,14),F(13,28)),(F(2,5),F(9,20)),
       (F(13,32),F(7,16)),(F(3,7),F(3,7))]
    twice=abs(sum(x*t-y*s for (x,y),(s,t) in zip(v,v[1:]+v[:1])))
    assert twice==a and twice/2==F(179,26880)
    print("SV-80 raw shoelace half area",twice/2,"reflected area",twice)
    # Three-factor countercell on the claimed wing.
    u,v=F(1,3),F(49,100)
    U,V=F(17,100),F(9,100)
    pieces=[F(7,40),F(19,120),F(1,3)]
    intervals=((1-u-v,F(1,4)),(F(3,2)-2*u-v,3*v-1))
    assert F(20,41)<v<H and 1-v<F(21,41)
    assert sum(pieces)==1-u and sum(pieces[:2])==u and pieces[0]>U and pieces[1]>V
    subs=[sum(g) for sz in (1,2) for g in combinations(pieces,sz)]
    assert subs == [F(x) for x in ("7/40","19/120","1/3","1/3","61/120","59/120")]
    assert all(t<l or t>r for t in subs for l,r in intervals)
    assert min(abs(t-b) for t in subs for i in intervals for b in i)==F(1,600)
    assert max(1-u-U,F(3,2)-2*u-V-F(1,4))==F(149,300)
    assert intervals[0][0] > U and intervals[1][0]-V > intervals[0][1]
    print("SV-80 v=49/100, exponent subsets",list(map(str,subs)),"miss",intervals)
    print("  simultaneous two strict conditions require v >",max(1-u-U, F(3,2)-2*u-V-F(1,4)))
    assert F(1,24)*96==4 and F(41,160)*96==F(123,5)
    assert F(1,24)*72==3 and F(41,160)*72==F(369,20)
    print("SV-80 vs 1/96 = 4..24.6, vs 1/72 = 3..18.45")
    s=F(20,23)
    assert (s+2)/11==(5*s-2)/9
    assert (F(6,7)+2)/11==F(20,77) and F(2,7)-F(20,77)==F(2,77)
    assert 1-H-F(11,6)-F(2,3)==-2
    assert F(4,7)-F(1,4)==F(9,28) and 3*F(295,1000)+2*F(49,100)==F(373,200)
    print("SV-82 linear crossover 20/23. For the uncapped line, equality to 1/4 at s=3/4.")

def exponents():
    for k in [4,5,6]:
        b=F(4*k-6,3*k)
        e=[b/2,F(1,2*k),F(1,6),(1-b)/2,b/4]
        assert sum(e)==1 and sum(e[:3])-e[4]==e[3]+2*e[4]==F(1,2)
    for A,B,C,p,q,elbow,val in [(283,27,416,391,632,F(75,79),F(8,13)),
                                (20242,1647,29984,2683,4316,F(1050,1079),F(18595,29984)),
                                (21218,1917,31111,28886,46447,F(45300,46447),F(19301,31111))]:
        assert (A-B*elbow)/C == F(p,q) and F(A-B,C)==val
        ratio=(val-F(153,256))/(F(5,8)-F(153,256))
        print("SV-82",F(p,q),"elbow",elbow,"a=1",val,"gain %.6f%%" % (100*float(ratio)))
    t=F(3,13)
    assert (1+t)/2==F(3,4)-F(7,12)*t==F(8,13)
    assert F(3,4)-F(7,48)==F(29,48)>F(7,6)-F(5,8)==F(13,24)
    assert F(7,6)-F(5,2)*F(5,19)==2-F(17,3)*F(5,19)==F(29,57)
    assert 2-F(17,3)*F(9,34)==F(1,2)
    assert 1+F(7,12)==F(19,12)
    assert F(7,32)*F(1,4)/(1+2*F(7,32))==F(7,184)
    # Independent algebraic pinch and the holomorphic branch.
    nu,q1,q2=F(1,3),F(1,4),F(2,7)
    R,H,U=2*q2,nu+q1+2*q2-1,nu-q1+q2
    assert 2*nu+2*R+max(R,U)+U+2*H-4*nu-6*q2==F(1,84)
    # A grid above the advertised nu<=3/8 does not on its own witness sharpness.
    assert (1-F(3,13)-F(1,1000))/2 == F(9987,26000) > F(3,8)
    print("SV-82 former out-of-domain sample nu",(1-F(3,13)-F(1,1000))/2,"> 3/8")
    # Independent curve, cut-off and moment arithmetic.
    assert F(5,2)*F(1,30)==F(1,12)==6*F(1,72)
    for a0 in range(24,33):
        for b0 in range(a0,33):
            a,b=F(a0,96),F(b0,96)
            x=y=(1-a)/2
            h=1-a-b
            assert min(b-a+y,x,2*y,1-b)/4==(1-a)/8
            assert min(h+b-a,y,h+x,1-b)/2==(1-a)/4
            assert h-(3-2*a-2*b)/6>=F(1,18)
            assert (2-a-b)/4 <= h
    for a,b in [(F(1,3),F(1,3)),(F(1,4),F(1,3)),(F(1,4),F(1,4))]:
        h=1-a-b
        e=[h,(1-a)/2,(1-a)/2,(1-b)/2,(1-b)/2]
        T=sum(e)
        splits=[sum(z) for j in range(1,5) for z in combinations(e,j)]
        best=max(min((T-x)/2,x/4) for x in splits)
        others=[sum(z) for j in range(1,4) for z in combinations(e[1:],j)]
        phys=min(max((1+y)/2,1 if y<=2*h else 1+(h-y/2)/2) for y in others)
        assert len(splits)==30 and len(others)==14 and phys==1 and best<=T/6
        print("SV-84",a,b,"fixed", (1-a)/8,"sum",(1-a)/4,
              "C5 integer, fractional, physical",best,T/6,phys)
        if a==b==F(1,3): assert (best,T/6)==(F(1,4),F(5,18))
    tr,tl,bl=[(F(1,3),F(1,3)),(F(1,4),F(1,3)),(F(1,4),F(1,4))]
    assert [(1+a-3*b)/8 for a,b in (tr,tl,bl)]==[F(1,24),F(1,32),F(1,16)]
    assert sum(bl)+F(1,2)-1==0
    assert sum(bl)+F(1,2)+F(7,64)-1==F(7,64)
    for (a,b),raw,scale in [(tr,F(1,6),F(5,6)),(bl,F(1,8),F(7,8))]:
        assert F(1,2)-min(1-a,1-b)/2==raw
        assert raw+(2-a-b)/2==scale


def rational_log(z):
    # Rigorous lower and upper endpoints for z >= 1 by the atanh series.
    t=(z-1)/(z+1)
    assert 0<=t<1
    lo=2*sum(t**(2*i+1)/(2*i+1) for i in range(24))
    return lo,lo+2*t**49/(49*(1-t*t))


def chen():
    """Implications of displayed outward inputs only, independent of hidden digits."""
    J=F("0.473468915")
    lo,hi=rational_log(F(53,47))
    for tag,K2,L,bal,b,dlo in [
        ("SV-70","6.75734042","5.20572726",".811857",".743110","2.006336"),
        ("mid (assumed)","6.6999738","5.20572726",".804964",".738224","2.033497"),
        ("83 fixed L","6.5653412","5.20572726",".788789",".726555","2.097242"),
        ("82 fixed L","6.4974841","5.20572726",".780636",".720564","2.129370"),
        ("83","6.5653412","5.33903290",".788789",".711952","2.2305479"),
        ("82","6.4974841","5.49149505",".780636",".689559","2.415138")]:
        K2,L,bal,b,dlo=map(F,(K2,L,bal,b,dlo))
        d=L-K2*J
        margin=d-K2*rational_log(1/b)[1]
        assert margin>0
        assert bal-F(".000001")<K2*lo<=K2*hi<=bal
        assert dlo<=d<dlo+F(1,10**(7 if tag=="83" else 6))
        print("Chen",tag,"display-input D",f"{float(d):.12f}",
              "balanced box",f"{float(lo*K2):.12f}","log margin",float(margin))
    # Explicitly reject the old display, even when using its old cap.
    assert F("6.7573404")*lo>F(".811856")
    assert F("5.33903291")-F("6.5653411")*J<F("2.230548")
    ref=F("6.75734042")
    for tag,A,B,E,K2,claim,old in [
        ("81","3.15207943",".89890002",".40891863",ref,".871578",".871578"),
        ("83 coarse","3.189712","1.027723",".347730","6.5653412","1.020505",".987124"),
        ("83 fine","3.18971256","1.02772243",".34772950","6.5653412","1.020508",".987126"),
        ("82","3.196258","1.111720",".318892","6.4974841","1.048540","1.007107")]:
        A,B,E,K2,claim,old=map(F,(A,B,E,K2,claim,old))
        out=A-B-K2*E/2
        before=A-B-ref*E/2
        assert claim<=out<claim+F(".000001")
        assert old<=before<old+F(".000001")
        print("Central",tag,"rounded inputs",float(out),"with SV-70 K",float(before))
    assert F("2.415138")*50==F("120.7569")
    assert F("2.2305479")*50==F("111.527395")
    for th,cap in [(F(3,5),F(".800963")),(F(8,13),F(".780939")),(F(5,8),F(".768924"))]:
        assert 4/th*hi<cap and 4/th*lo>F(".697")
    assert F(8,13)>3*F(1,5) and (1-3*F(1,5))/2==F(1,5)


def single_modulus():
    # q squarefree; m1=u*v coprime to q.  The effective modulus is 1.
    for p,r in [(101,103),(1009,1013),(10007,10009),(100003,100019)]:
        def prime(z): return z>1 and all(z%d for d in range(2,math.isqrt(z)+1))
        assert prime(p) and prime(r)
        q=p*r
        N=2*(p//4)*q
        start=round(N**(1/3))
        while start**3<=N: start+=1
        while (start-1)**3>N: start-=1
        end=2*(start-1)+1
        while end**3<=8*N: end+=1
        while (end-1)**3>8*N: end-=1
        assert start<=p<r<end and N%q==0
        n=sum(math.gcd(a,q)==1 for a in range(start,end))
        assert n==end-start-2
        assert p**3>N and r**3<8*N
        if p==1009:
            assert N==515146968 and n*n==640000
        print("SV-84 p,r,N,q0,unit pairs,ratio",p,r,N,q//math.gcd(q,N),
              n*n, float(F(n*n,(end-start)**2)))
    N=2**16
    # a=17 is in the marked short interval (N^1/4,N^1/3].
    assert 17**4>N>=17**3
    assert -(1-1)==0 and -sum(val for d,val in [(1,1),(2,-1)] if 17%d==0)==-1
    print("SV-84 U=2,a=17: missing e|a gives 0 instead of -1")


def resonance():
    N,h=40014,32
    lo,hi=(round(m*N**(1/3)) for m in (.65,1.3))
    hiM=round(1.7*N**(2/3))
    weights=Counter(x*y for x in range(lo,hi+1) for y in range(lo,hi+1)
                   if math.isqrt(N)<x*y<=hiM)
    z=[0j]*3
    total=energy=0
    for m,w in weights.items():
        for q,b in weights.items():
            if math.gcd(m,q)>1: continue
            q0=q//math.gcd(q,h*N)
            t=2*math.pi*((h*N*pow(m,-1,q))%q)/q
            total+=w*b
            energy+=(w*b)**2
            z[0 if q0==1 else 1 if q0<=6 else 2] += w*b*complex(math.cos(t),math.sin(t))
    amp=math.sqrt(energy)/total
    print("SV-84 total/q0=1/residual q0>1/q0>6/RMS",
          *(f"{abs(v)/total:.8f}" for v in (sum(z),z[0],z[1]+z[2],z[2])),f"{amp:.8f}")
    assert abs(z[0])>abs(sum(z))>abs(z[1]+z[2])>total*amp>abs(z[2])
    for x,y in zip([abs(t)/total for t in (sum(z),z[0],z[1]+z[2],z[2])]+[amp],
                   [0.03381627,0.04647715,0.01357247,0.00691575,0.00809923]):
        assert abs(x-y)<5.1e-9


def in_domain():
    """Pure Selberg k=6 branch, alpha=0. Affine cells at both endpoints."""
    # A whole interval of perturbations is controlled by the affine
    # identities below, including the switch at eps=0 by continuity.
    for eps in (F(0),F(1,100000),F(1,10000)):
        theta=F(8,13)+5*eps
        q=F(3,13)+9*eps
        nu=F(1,3)-eps
        q1=nu-q/2+2*eps
        q3=(1-q)/2-nu-eps
        assert 0<q1<nu<=F(1,3) and q3>0 and 0<q<=2*theta-1
        assert 2*nu+q+2*q3==1-2*eps and q1+q+q3==F(1,2)+eps<theta
        assert 2*nu+q1+3*q+3*q3<=2
        H=nu+q1+2*q3+2*q-1
        assert H==q/2
        # d=s0=df=dk=dp=0, K=q, Y=H+q.
        f=nu-q1
        B,C,R,U,Y=nu+q3,nu+q+q3,2*q,f+q,H+q
        assert f>R/6 and U>R/2 and 2*H<Y and H<R/2
        base=2*B+R-(4*nu+4*q3+6*q)
        a1=R
        a34=min(max(R/2,Y)+min(Y,2*H),R+H)
        a2plain=U+max(R/2,U)
        a26=max(R/6,f)+f+R/3+q
        extra=2*C+R-U-Y-2*R
        assert extra==1-4*q>0 and a34==5*q/2
        assert a2plain-a26==q/3
        score=base+a1+min(a2plain,a26)+a34+extra/2
        assert score==13*q/6-F(1,2)-2*eps==35*eps/2
        if eps:
            assert 0<q<2*theta-1 and score>0
    assert score==F(7,4000)
    print("Selberg model interior countercell: nu=9997/30000, excess",score)

    # Test the discontinuity of the single-mark and the multi-mark branch.
    q=F(1,4)
    right=lambda t:min(F(7,6)-5*t/2,2-17*t/3)
    licht=lambda t:min((1+t)/2,(32-34*t)/39,F(57,64)-3*t/2)
    assert right(q)==F(13,24)<min((1+q)/2,F(3,4)-7*q/12)==F(29,48)
    t=F(13,50)
    assert right(t)>max(F(1,2),licht(t))
    # v_Pasc is concave on [0,1/3] only, with an upward slope jump on extension.
    v=lambda t:max(F(1,2),min((1+t)/2,1-3*t/2))
    assert 2*v(F(1,3))<v(F(1,4))+v(F(5,12))
    for u,vv in [(F(1,4),F(1,2)),(F(1,3),F(49,100)),(F(3,7),F(3,7))]:
        uncapped=(u+vv+2)/11
        assert (min(uncapped,u)>F(1,4))==(u>F(1,4) and u+vv>F(3,4))
    for D in (F(0), F(1,23)):
        net=-D/2-D/3+(2*D)/4
        assert net==-D/3 and (net<0)==(D>0)


def inverse_pairs():
    """Audit the two cases of the effective-modulus argument on small boxes."""
    tested=0
    zero=nonzero=0
    for d in range(1,81):
        if any(d%(p*p)==0 for p in range(2,math.isqrt(d)+1)):
            continue
        for Y in sorted({1,math.isqrt(d),d//3+1,d,d+1}):
            units=[v for v in range(Y+1,2*Y+1) if math.gcd(v,d)==1]
            vals={v:pow(v,-1,d) for v in units}
            pairs=[[] for _ in range(d)]
            for v in units:
                for w in units:
                    pairs[(vals[v]+vals[w])%d].append((v,w))
            assert sum(map(len,pairs))==len(units)**2
            assert sum(len(a)**2 for a in pairs)<=Y*Y*max(map(len,pairs))
            for lam,ps in enumerate(pairs):
                tested+=1
                if Y>d or d==1:
                    assert len(ps)<=Y*(1+Y//d)
                    continue
                A=math.isqrt(d*Y)
                # Nearest residue of a*lambda mod d, with an explicit bound.
                a,b=min(((m,(m*lam+d//2)%d-d//2) for m in range(1,A+1)),key=lambda z:abs(z[1]))
                assert abs(b)*A<=d and (b-a*lam)%d==0
                if b:
                    nonzero+=1
                    for v,w in ps:
                        k,r=divmod(b*v*w-a*(v+w),d)
                        assert r==0 and abs(k)*A*d<=4*Y*Y*d+4*Y*A*A
                        assert (b*v-a)*(b*w-a)==a*a+b*k*d
                        # A zero factor would force d | a, hence a=A=Y=d
                        # and |b*v| >= v > d, a contradiction.
                        assert a*a+b*k*d!=0
                else:
                    zero+=1
                    g=math.gcd(lam,d)
                    e=d//g
                    assert a%e==0 and g*A>=d
                    omega=sum(e%p==0 and all(p%r for r in range(2,math.isqrt(p)+1))
                              for p in range(2,e+1))
                    grouped={}
                    for v,w in ps:
                        j,r=divmod(v+w,g)
                        assert r==0 and 1<=j<=4*Y//g
                        if e>1:
                            assert (v*(j*g-v)-j*pow(lam//g,-1,e))%e==0
                        grouped.setdefault(j,Counter())[v%e]+=1
                    assert all(len(row)<=2**omega and max(row.values())<=1+Y//e
                               for row in grouped.values())
                    assert len(ps)<=4*Y//g * 2**omega * (1+Y//e)
    assert zero>0 and nonzero>0 and tested>5000
    print("Effective-modulus inverse-pair checks",tested,"zero/nonzero b",zero,nonzero)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    polygons()
    exponents()
    in_domain()
    chen()
    single_modulus()
    resonance()
    inverse_pairs()
    for module in ('kkt.py','sieve.py'):
        runpy.run_path(str(HERE/module))['check']()
    print("PASS: shift geometry, finite switches, sieve grids and counterexamples")


if __name__=='__main__':
    main()
