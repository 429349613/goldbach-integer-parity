"""Exact finite checks of Abel summation with triangular weights."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import isqrt, log
import json

def diff2(W):
    d=defaultdict(int)
    for n,x in W.items():
        for k,v in ((n-1,x),(n,-2*x),(n+1,x)): d[k]+=v
    return {k:v for k,v in d.items() if v}

def tent(n,H):
    return {n+i:min(i,H-i) for i in range(1,H)}

def norm_test(W,n,H):
    D=diff2(W); v=sum(abs(x) for x in D.values()); mass=sum(W.values())
    parity=H%2
    assert v*(H*H-parity)>=16*abs(mass)
    # scaled quadratic witness P with centered second difference 16:
    P=lambda t:2*(2*(t-n)-H)**2-(H*H+parity)
    assert sum(x*P(k) for k,x in D.items())==16*mass
    assert all(abs(P(k))<=H*H-parity for k in D)
    return v, mass

def window_tests():
    count=0
    for H in range(2,9):
        for w in product((-1,0,1),repeat=H-1):
            norm_test(dict(enumerate(w,501)),500,H); count+=1
    for H in range(2,258):
        v,a=norm_test(tent(700,H),700,H)
        assert v*(H*H-H%2)==16*a
    counter=0
    for h in range(2,33):
        # A nonnegative integer sequence with a hole, indistinguishable
        # from the constant sequence by EVERY translate of this one tent.
        controls=[0,2]+[1]*(h-2)
        for shift in range(2*h):
            W=tent(shift,2*h)
            assert sum(x*controls[k%h] for k,x in W.items())==sum(W.values())
            counter+=1
    return dict(signed_weight_cases=count,sharp_widths=256,translated_hole_cases=counter)

def get_mu(L):
    m=[1]*(L+1);m[0]=0
    candidates=bytearray(b'\1')*(L+1); candidates[:2]=b'\0\0'
    pp=[]
    for p in range(2,L+1):
        if not candidates[p]: continue
        for j in range(p,L+1,p): m[j]=-m[j]
        for j in range(p*p,L+1,p*p):m[j]=0
        for j in range(p*p,L+1,p): candidates[j]=0
        v=p
        while v<=L:
            pp.append((p,v));v*=p
    return m,pp

def primitive_sums(a):
    # B(x)=sum_{u<=x} a[u]*(x-u). Exact second antiderivative.
    c=[0]*len(a); s=0
    for x in range(1,len(a)):
        c[x]=c[x-1]+s;s+=a[x]
    return c

def fixture(n,H,q):
    W=tent(n,H); D=diff2(W); L=n+H
    mu,pp=get_mu(L)
    idxm=list(range(len(mu)))
    C=[primitive_sums([m if j%2==par else 0 for j,m in zip(idxm,mu)]) for par in (0,1)]
    chi=lambda a: 0 if a%q==0 else (1 if pow(a%q,(q-1)//2,q)==1 else -1)
    row=defaultdict(lambda:[0,0]); row2=defaultdict(lambda:[0,0])
    for p,v in pp:
        if not (x:=chi(v)):continue
        # Treat every log(p) as an independent formal symbol, testing
        # parity-restricted and all-target sums with no rounding.
        for t,w in W.items():
            m=t-v
            if m>0:
                z=w*x*mu[m]
                row[p][0]+=z
                if t%2==0:row[p][1]+=z
        for t,d in D.items():
            y=t-v
            if y>0:
                row2[p][0]+=d*x*(C[0][y]+C[1][y])
                row2[p][1]+=d*x*C[v%2][y]
    keys=set(row)|set(row2)
    for k in keys: assert row[k]==row2[k]
    even_mass=sum(w for t,w in W.items() if t%2==0)
    return dict(N=n,H=H,q=q,prime_symbols=len(keys),
                mean=round(sum(row[p][0]*log(p) for p in keys)/sum(W.values()),6),
                even_mean=round(sum(row[p][1]*log(p) for p in keys)/even_mass,6))
if __name__=='__main__':
    print(json.dumps(window_tests(),sort_keys=True))
    for args in [(10004,32,5),(30004,47,7),(100004,64,5),(100002,63,7)]:
        print(json.dumps(fixture(*args),sort_keys=True))
