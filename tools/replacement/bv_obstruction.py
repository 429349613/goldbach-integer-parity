"""Finite endpoint BV discrepancy, no asymptotic/optimality claim."""
from bisect import bisect_left
from math import gcd,isqrt,log
from random import Random

def run(N):
    R=isqrt(N)
    p=bytearray([1])*(N+1);p[:2]=b'\0\0'
    for q in range(2,R+1):
        if p[q]:p[q*q::q]=b'\0'*len(range(q*q,N+1,q))
    gold=[(x,N-x) for x in range(1,N//2) if p[x] and p[N-x]]
    assert not p[N//2] and not p[N]
    prime_q=[q for q in range(2,R+1) if p[q] and N%q]
    omega=[0]*(N+1)
    for q in prime_q:
        for v in range(q,N+1,q):omega[v]+=1
    div=[[] for _ in range(N+1)]
    for q in range(2,R+1):
        if p[q]:
            for n in range(q,N+1,q):
                div[n].append(q)
    pool=[m for m in range(2,N) if not p[m] and not p[N-m] and m*2!=N]
    print(f'N={N} Q={R} prime_mass={sum(p)} r_P={2*len(gold)} pool_Rhalf_rough={sum(N-m>1 and all(q>R//2 for q in div[N-m]) for m in pool)} pool_both5={sum(N-m>1 and all(q>R//2 for q in div[N-m]) and all(q>5 for q in div[m]) for m in pool)} pool_both13={sum(N-m>1 and all(q>R//2 for q in div[N-m]) and all(q>13 for q in div[m]) for m in pool)}')
    masks=[[]]+[[gcd(a,q)==1 for a in range(q)] for q in range(1,R+1)]
    for variant in ('random','local','optimized'):
        rng=Random(20261210+N)
        D=[]
        for a,b in gold:
            D.append(b if a<=5 else (a,b)[rng.randrange(2)])
        d=[[]]+[[0]*q for q in range(1,R+1)]
        def upd(n,sgn):
            for q in range(1,R+1):d[q][n%q]+=sgn
        for n in D:upd(n,-1)
        bins=[[m for m in pool if m%30==a] for a in range(30)]
        A=set()
        def permitted(m):
            return m not in A and N-m not in A
        for n in D:
            cand=bins[n%30]
            if not cand:raise RuntimeError('unexpected unsupported residue')
            if variant=='random':
                ready=[m for m in rng.sample(cand,min(60,len(cand))) if permitted(m)]
            else:
                j=bisect_left(cand,n)
                ready=[m for m in cand[max(0,j-50):j+50] if permitted(m)]
                ready.sort(key=lambda m:abs(m-n))
                ready=ready[:12]
                if variant=='optimized':
                    ready += [m for m in rng.sample(cand,min(18,len(cand))) if permitted(m)]
            if not ready:ready=[m for m in cand if permitted(m)]
            if not ready:ready=[m for m in pool if m%2==n%2 and permitted(m)]
            if not ready:raise RuntimeError('no edge capacity')
            if variant=='optimized':
                def score(m):
                    return 3*omega[N-m]+sum((2*d[q][m%q]+1)/q for q in range(2,R+1) if masks[q][m%q])+abs(m-n)/N
                m=min(ready,key=score)
            else:m=ready[0]
            A.add(m);upd(m,1)
        S=[(bool(p[n]) and n not in D) or n in A for n in range(N+1)]
        assert len(A)==len(D) and sum(S)==sum(p) and not any(S[n] and S[N-n] for n in range(N+1))
        vals=[0]+[max(abs(d[q][a]) for a in range(q) if masks[q][a]) for q in range(1,R+1)]
        jlarge=tuple(q for q in prime_q if q**3>N)
        inc=sum(d[q][N%q] for q in prime_q)
        assert inc==sum(omega[N-m] for m in A)-sum(omega[N-n] for n in D)
        print(f' {variant:9s} B(Q/2)={sum(vals[:R//2+1])} B(Q)={sum(vals)} B(Q)/|P|={sum(vals)/sum(p):.6f} B(Q)log^2/N={sum(vals)*log(N)**2/N:.6f} I={inc} I_large={sum(d[q][N%q] for q in jlarge)}')
if __name__=='__main__':
    for N in (2004,10004,50004):run(N)
