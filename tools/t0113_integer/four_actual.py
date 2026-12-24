"""Held-out scalars: freeze cases and observable before factoring their intervals."""
from collections import Counter
from replay import table, fac
cases=(262144,500004,720720,999982,1081080,1244998)
spf=table(max(cases))
lo_fraction=0.90  # Pre-declared finite target only: L1 / real twin count >= .90 at y=N^(13/50).
for N in cases:
    c=Counter()
    for m in range((N+2)//3,2*N//3+1):
        n=N-m
        s,t=fac(m,spf),fac(n,spf)
        if len(s) not in (1,3) or len(t) not in (1,3): continue
        if s[0]**50<N**13 or t[0]**50<N**13: continue
        if len(set(s))!=len(s) or len(set(t))!=len(t): continue
        j=sum(q**3<=m for q in s); k=sum(q**3<=n for q in t)
        assert (j==0)==(len(s)==1) and (k==0)==(len(t)==1)
        c[j,k]+=1
    P=c[0,0]
    L0=sum((4-4*j-4*k+3*j*k)*v for (j,k),v in c.items())
    L1=L0+sum((4*(int(j==2)+int(k==2))-2*j*k)*v for (j,k),v in c.items())
    assert 4*P-L1==3*c[1,1]+2*(c[1,2]+c[2,1])
    print(N, P, L0/4, L1/4, f'{L1/(4*P):.6f}', 'prediction_pass', 10*L1>=36*P, 'table', sorted(c.items()))
