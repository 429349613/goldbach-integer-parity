"""Exact rational *feasible* fractional profile and fixed-seed conflict-free rounding.
No LP optimality claim; works with Python 3.14 standard library only.
"""
from math import gcd, isqrt
from random import Random
from fractions import Fraction
def run(N):
    R=isqrt(N);p=bytearray([1])*(N+1);p[:2]=b'\0\0'
    for k in range(2,R+1):
        if p[k]: p[k*k::k]=b'\0'*len(range(k*k,N+1,k))
    assert not p[N//2] and not p[N]
    E=[]; gold=[]
    for n in range(1,N//2):
        m=N-n
        if p[n] and p[m]:gold.append((n,m))
        if not p[n] and not p[m]:
            eligible=[a for a in (n,m) if a>30 and gcd(a,30)==1]
            if eligible:E.append(eligible)
    D=len(gold);e=len(E);assert 0<D<e
    den=2*e
    w=[den*z for z in p]
    for n,m in gold:
        if n<=30: w[n]=den;w[m]=0
        else:w[n]=w[m]=e
    for edge in E:
        for n in edge:w[n]=den*D//(e*len(edge))
    assert sum(w)==den*sum(p);assert w[:31]==[z*den for z in p[:31]];z=[0]*(N+1);rng=Random(N+20261210)
    for n in range(1,N//2):
        m=N-n;assert w[n]+w[m]<=den;u=rng.randrange(den)
        if u<w[n]:z[n]=1
        elif u<w[n]+w[m]:z[m]=1
    assert not any(z[n] and z[N-n] for n in range(N+1))
    def profile(arr,d):
        tot=0
        for q in range(1,R+1):
            worst=0
            for a in range(q):
                if gcd(a,q)>1:continue
                val=0;start=a
                for t in [k*N//4 for k in (1,2,3,4)]:
                    for j in range(start,t+1,q): val+=arr[j]-d*p[j]
                    start=t+1+(a-t-1)%q
                    worst=max(worst,abs(val))
            tot+=worst
        return Fraction(tot,d)
    f=profile(w,den);s=profile(z,1)
    print(f"N={N} Q={R} |P|={sum(p)} r_P={2*D} fractionalBV={f} ({float(f):.3f}) roundedBV={s} roundedMass={sum(z)} r_round=0")
if __name__=='__main__':
    for N in (1004,2004):run(N)
