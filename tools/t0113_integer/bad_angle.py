"""Exact rational integral enclosure and tests for notes/sieve/20261213-429349613-非平衡三素数小角的逐偶数上界.md.
Run from the repository root with py -3.14 -B tools/t0113_integer/bad_angle.py
No numerical assertion of the analytic BV estimate or of a Goldbach theorem.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, isqrt


def log_half(n):
    return sum(Q((-1)**(j+1), j*2**j) for j in range(1,n+1))


def bound(k_max, j_max):
    # 20 * integral x^j (x-x^2)^k dx / 6^(k+1), limits 0 and 1/2.
    return 20*sum(
        Q((-1)**(j+1+k+i)*comb(k,i),
          6**(k+1)*j*(j+k+i+1)*2**(j+k+i+1))
        for j in range(1,j_max+1) for k in range(k_max+1)
        for i in range(k+1)
    )


lo,hi=bound(9,24),bound(8,23)
margin=8*log_half(24)-hi
assert Q(3487101,10**7)<lo<hi<Q(348711,10**6)
assert margin>Q(289501,10**5)
print("4I lower,upper (exact):", lo,hi)
print("8log(3/2)-4I lower (exact):",margin)
print("display only:",float(lo),float(hi),float(margin))


def sieve(n):
    spf=list(range(n+1))
    for p in range(2,isqrt(n)+1):
        if spf[p]==p:
            for v in range(p*p,n+1,p):
                if spf[v]==v: spf[v]=p
    return spf


def factors(m,spf):
    fs=[]
    while m>1:
        fs.append(spf[m])
        m//=spf[m]
    return fs


ns=(4000,20000,60000,200000,765432)
spf=sieve(max(ns))
totals=[0]*6
for n in ns:
    a,b=(n+2)//3,2*n//3
    actual,switched=set(),set()
    for m in range(a,b+1):
        fs=factors(m,spf)
        k=len(fs)
        lam=(-1)**k
        mu=lam*(k==len(set(fs)))
        w=lambda q:2*(q*q<m)+(q*q==m)
        v1=sum(w(q) for q in fs)
        v2=sum(w(q*r) for q,r in combinations(fs,2))
        vd=sum(map(w,set(fs)))
        tau=1
        for q in set(fs):
            tau*=1+fs.count(q)
        cor=(len(set(fs))==1)*{2:3,3:2,4:1}.get(k,0)
        assert 6*(k==1)>=6-tau-2*mu-cor
        totals[0]+=1
        for c,d in ((1,4),(13,50),(3,10),(1,5),(6,25)):
            u=fs[0]**d>=n**c
            if 4*c>=d:
                if n**(d-3*c)>=3**d:
                    assert 6*(k==1)==u*(4-vd-2*mu)-(len(set(fs))==1)*(3*(k==2)+2*(k==3))
                    totals[1]+=1
                assert 6*(k==1)==u*(4-v1-2*lam)
                totals[2]+=1
            is_bad=u and k==3 and fs[-1]**2>m
            assert 6*(k==1)==u*(4-v1-2*lam+lam*v2)
            assert 6*(k==1)==u*(4-v1-2*lam+6*(k==4))-2*is_bad
            totals[3]+=1
            if (c,d)==(1,5):
                totals[4]+=is_bad
                totals[5]+=u and k==4
                if is_bad: actual.add(m)
    # Exact independent row construction, including u=v.
    for h in range(2,isqrt(b)+1):
        small=factors(h,spf)
        if len(small)!=2 or small[0]**5<n: continue
        for r in range(max((n+3*h-1)//(3*h),h+1),2*n//(3*h)+1):
            if spf[r]==r:
                assert h*r not in switched
                switched.add(h*r)
    assert switched==actual
    print("N, unsifted bad, reflected-prime bad:",n,len(switched),
          sum(spf[n-m]==n-m for m in switched))
print("tau checks, mu checks, lambda checks, four-term checks, fifth bad, fifth quadruples:",*totals)
assert totals==[349813,1041439,1049439,1749065,1150,205]
