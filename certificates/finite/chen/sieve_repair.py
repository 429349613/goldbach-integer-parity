"""Independent integer enclosures of the SV-87 1- and 2-mark numeric formulas.
No analytic distribution theorem or marked transfer is presumed proved here.
"""
from array import array
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Use a Python interpreter with assertions enabled.")

U=10**13                        # scaled values and density integrals
H=10**8                         # x,y exponents
S=50000                         # sieve-function argument mesh
eps=200                         # 0.000002 safety on L6 curves
sigma=50                        # 0.0000005 safety for 2wf
def up(a,b):
    return -(-a//b)

def grids():
    """e^(-gamma) normalization: sF=2 for s<=3, sf=0 for s<=2.
    Use F nonincreasing, f nondecreasing and (sF)'=f(s-1),(sf)'=F(s-1).
    All integer additions to sF,sf use scale U*S. No end clamping.
    """
    n=13*S
    FL,FH,fL,fH=[array('q',[0])*(n+1) for _ in range(4)]
    A=B=2*U*S
    a=b=0
    for i in range(S,n+1):
        if i>2*S:
            a+=FL[i-S]
            b+=FH[i-1-S]
        if i>3*S:
            A+=fL[i-1-S]
            B+=fH[i-S]
        FL[i],FH[i]=A//i,up(B,i)
        fL[i],fH[i]=a//i,up(b,i)
        assert 0<=fL[i]<=fH[i] and FL[i]<=FH[i]
    return FL,FH,fL,fH

def one_mark(tables):
    FL,FH,fL,fH=tables
    for start in (H//10,H//25):
        lo=hi=0
        # On [0.04,0.20], v=max(T0,(1+x)/2) and both (v-x)/x
        # and (1/2-x)/x are decreasing. Integrate dx/x^2 exactly.
        for a in range(start,H//5,400):
            b=a+400
            nv0=max(329*H//624,(H+b)//2)
            nv1=max(up(329*H,624),up(H+a,2))
            dl=fL[S*(nv0-b)//b]-fH[up(S*(H//2-a),a)]
            dh=fH[up(S*(nv1-a),a)]-fL[S*(H//2-b)//b]
            lo+=max(0,dl)*H*(b-a)//(a*b)
            hi+=up(max(0,dh)*H*(b-a),a*b)
        A,B=8*U-4*hi,8*U-4*lo
        C,D=8*U-2*hi,8*U-2*lo
        print('1mark start',Q(start,H),'literal x4',Q(A,U),Q(B,U),
              'half-normalized x2',Q(C,U),Q(D,U))
        assert 5*U < A <= B < 6*U and 650*U < 100*C <= 100*D < 695*U
        if start == H//10:
            assert 57817 * U <= 10000*A <= 10000*B <= 57829 * U
            assert 68908 * U <= 10000*C <= 10000*D <= 68915 * U
    print('f(11.5) enclosed',Q(fL[23*S//2],U),Q(fH[23*S//2],U))
    assert fL[23*S//2]*100000>56145*U  # 2*ln(10.5)/11.5 < 1/2
    assert FH[-1]*100<57*U and fL[-1]*100>55*U

def v(t,mode):
    """Floor of H v(t), on [0,0.47]."""
    if mode=='sm':
        base=287*H//540 if 1080*t<=253*H else H//2
        raw=min((H+t)//2,(171*H-232*t)//192,(171*H-424*t)//96)
    else:
        base=329*H//624 if 1248*t<=295*H else H//2
        raw=min((H+t)//2,(185*H-288*t)//192,(185*H-480*t)//96)
        if mode=='gen': raw=min(raw,(153*H-160*t)//192)
    return max(H//2,base,raw)

def d0(a,b,mode):
    """Lower bound on H*D0([a/H,b/H]) for the SV-87 two-factor curve."""
    if mode=='sm':
        raw=(171*H+232*a)//424
    else:
        raw=(185*H+288*a)//480
        if mode=='gen':
            raw=max((57*H+96*a)//160,min((153*H+160*a)//352,raw))
    return max(H//2,min(H-b,raw))-sigma

def kcap(a,b,mode):
    return up(2*H*U,d0(a,b,mode))

def t3(z,K,mode,nu=650,nv=220):
    """Upper sum on u in [z,1/3], v in [u,(1-u)/2], w=1-u-v.
    For a<=u and c<=v, u<=v<=w implies uvw >= ac(1-a-c).
    Integrate a covering rectangle per u strip. Its surplus is harmless.
    """
    total=0
    h=up(up(H,3)-z,nu)
    for a in range(z,up(H,3),h):
        b=min(a+h,up(H,3))
        cap=min(K,kcap(a,b,mode))
        vmax=up(H-a,2)
        dv=up(vmax-a,nv)
        for c in range(a,vmax,dv):
            d=min(c+dv,vmax)
            weight=min(cap,kcap(c,d,mode),kcap(H-b-d,H-a-c,mode))
            total+=up(weight*H*(b-a)*(d-c),a*c*(H-a-c))
    return total

def p2(z,end,K,mode):
    total=0
    assert z<end<H//2
    for a in range(z,end,800):
        b=min(a+800,end)
        total+=up(min(K,kcap(a,b,mode))*H*(b-a),a*(H-a))
    return total

def two_mark(tables,mode,T0,pk,z,twok,eta,claim):
    FL,FH,fL,fH=tables
    K=twok*U//(2*10**7)
    T=int(H*T0)
    zc=T//2-10000
    mu=int(H*pk)
    assert 2*zc<T-eps
    base=fL[S*(T-eps)//zc]*H//zc
    g1=g2=sub=0
    # Ignore all unselected nonnegative gains. On each selected bin, v
    # has its minimum at an endpoint. F decreases, f increases.
    for a in range(H//100,zc,500):
        b=min(a+500,zc)
        tn=min(v(a,mode),v(b,mode))-eps
        if tn<=T+1: continue
        i=up(S*(T+1-a),a)
        j=S*(tn-b)//b
        assert S <= j < len(FH) and S <= i < len(FL)
        g1+=max(0,FL[i]-FH[j])*H*(b-a)//(a*b)
    # Strict product marks. x<=peak, so v(x) is nondecreasing.
    # Integrate dx/x >= (b-a)/b and dy/y^2 exactly. Do not use clipped f.
    h=20000
    for a in range(H//20,mu,h):
        b=min(a+h,mu)
        tx=v(b,mode)+eps
        for c in range(H//20,a,h):
            d=c+h
            tn=min(v(a+c,mode),v(b+d,mode))-eps
            if tn<=max(tx,b+3*d): continue
            i=S*(tn-b-d)//d
            j=up(S*(tx-a-c),c)
            assert 0<i<len(fL) and 0<j<len(fH)
            g2+=max(0,fL[i]-fH[j])*H*(b-a)*(d-c)//(b*c*d)
    for a in range(zc,z,500):
        b=min(a+500,z)
        R=min(v(a,mode),v(b,mode))-eps
        assert 2*b<R<=4*a
        sub+=up(2*U*H*(b-a),a*(R-b))
    Slo=base+g1+g2-sub
    T3hi=t3(z,K,mode)
    D27=2*(Slo-T3hi-p2(z,up(2*H,7),K,mode))
    Dt=2*(Slo-T3hi-p2(z,eta,K,mode))
    print(mode,'base,g1,g2,sub,Slo,T3hi',*[str(Q(x,U)) for x in (base,g1,g2,sub,Slo,T3hi)])
    print(mode,'D(2/7)>=',Q(D27,U),'D('+str(Q(eta,H))+')>=',Q(Dt,U))
    assert 10**6*D27>claim*U and Dt>0
    d27_min, eta_min = {
        "gen": (58133, 11954), "sm": (90854, 14789), "aa": (86183, 13457)
    }[mode]
    assert D27 * 10**6 >= d27_min * U and Dt * 10**6 >= eta_min * U
    print(f"{mode} directed floors at 2/7 and target: {d27_min}/10^6, {eta_min}/10^6")

def main():
    tab=grids()
    one_mark(tab)
    for cfg in (
      ('gen',Q(329,624),Q(57,256),27200000,68108962,28710000,46475),
      ('sm',Q(287,540),Q(75,328),27400000,68077177,28800000,78178),
      ('aa',Q(329,624),Q(89,384),27200000,68060285,28790000,72879)):
        two_mark(tab,*cfg)
    print('PASS integer bounds for the numeric integrals, conditional on the displayed caps.')

if __name__=='__main__':
    main()
