"""Exact standalone replay. Comparisons use integer powers, not floating cutoffs."""
from collections import Counter
from math import isqrt
from itertools import combinations

def table(M):
    spf=list(range(M+1))
    for p in range(2,isqrt(M)+1):
        if spf[p]==p:
            for m in range(p*p,M+1,p):
                if spf[m]==m: spf[m]=p
    return spf

def fac(m,spf):
    f=[]
    while m>1:
        q=spf[m]; f.append(q); m//=q
    return f

def run():
    cases=((39998,13,50),(100000,13,50),(399998,1,4),(500002,6,25),(800006,2,7),(1200002,13,50),(200002,1,5),(1000000,11,50))
    spf=table(max(N for N,a,b in cases))
    for N,a,b in cases:
        z=N**a
        y=isqrt(N) # determine integer ceiling of the cutoff by binary search
        lo,hi=1,y+1
        while lo<hi:
            mid=(lo+hi)//2
            if mid**b>=z: hi=mid
            else: lo=mid+1
        cut=lo; types=Counter(); pairs=Counter()
        for m in range((N+2)//3,2*N//3+1):
            fl=fac(m,spf); un=set(fl); k=len(fl)
            U=int(fl[0]>=cut)
            mob=(-1)**k if k==len(un) else 0
            lam=(-1)**k
            mark=lambda q:2*(q*q<m)+(q*q==m)
            vd=U*sum(map(mark,un)); vm=U*sum(map(mark,fl))
            sq=int(k==2 and len(un)==1); cu=int(k==3 and len(un)==1)
            prime=int(k==1); bad=int(U and k==3 and fl[-1]**2>m)
            if 4*a>=b:
                assert 6*prime==4*U-vd-2*mob*U-3*sq-2*cu,(N,m,fl)
                assert 6*prime==4*U-vm-2*lam*U,(N,m,fl)
            if 5*a>=b:
                v2=U*sum(mark(p*q) for p,q in combinations(fl,2))
                assert 6*prime==4*U-vm-2*lam*U+lam*v2,(N,m,fl)
            assert 6*prime>=4*U-vm-2*lam*U-2*bad,(N,m,fl)
            if U:
                tag=(k,len(un),bad)
                types[tag]+=1
                if spf[N-m]==N-m: pairs[tag]+=1
        print(N, f'theta={a}/{b}',f'cut={cut}',f'central={(2*N//3)-(N+2)//3+1}', 'rough types', sorted(types.items()),'source prime', sorted(pairs.items()))

if __name__=='__main__': run()
