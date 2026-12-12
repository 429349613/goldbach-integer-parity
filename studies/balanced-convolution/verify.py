"""Finite exact tensor-rank and zero-reflection controls; no GEH assumption used."""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, log
from fractions import Fraction
from pathlib import Path
from random import Random
from itertools import combinations
import json

def sieve(n):
    sp=list(range(n+1))
    for p in range(2,isqrt(n)+1):
        if sp[p]==p:
            for j in range(p*p,n+1,p):
                if sp[j]==j: sp[j]=p
    lam=[1]*(n+1)
    for j in range(2,n+1): lam[j]=-lam[j//sp[j]]
    return sp,lam

def rank_and_witness(mat,p):
    # Rank over F_p is a lower bound on rational/real rank. Record original
    # row/column indices of a nonzero minor, and its signed determinant mod p.
    a=[row[:] for row in mat]; labels=list(range(len(a)))
    rows=[]; cols=[]; r=0
    for j in range(len(a[0])):
        t=next((i for i in range(r,len(a)) if a[i][j]%p),None)
        if t is None:continue
        labels[t],labels[r]=labels[r],labels[t]; a[r],a[t]=a[t],a[r]
        c=a[r][j]%p; rows.append(labels[r]);cols.append(j)
        inv=pow(c,-1,p)
        for i in range(r+1,len(a)):
            z=a[i][j]*inv%p
            if z: a[i]=[(x-z*y)%p for x,y in zip(a[i],a[r])]
        r+=1
        if r==len(a):break
    x=[[mat[i][j]%p for j in cols] for i in rows]
    det=1
    for j in range(r):
        t=next(i for i in range(j,r) if x[i][j])
        if t!=j: x[t],x[j]=x[j],x[t];det=-det
        c=x[j][j];det=det*c%p
        for i in range(j+1,r):
            mult=x[i][j]*pow(c,-1,p)%p
            for k in range(j,r): x[i][k]=(x[i][k]-mult*x[j][k])%p
    assert det%p
    return {'rank':r,'rows':rows,'cols':cols,'det_mod_101':det%p}

def largest_independent(n,edges):
    nbr=[0]*n; mask=(1<<n)-1
    for i,j in edges:
        if i==j: mask &= ~(1<<i)
        else: nbr[i]|=1<<j;nbr[j]|=1<<i
    @lru_cache(None)
    def go(mask):
        if not mask: return 0
        v=max((i for i in range(n) if mask>>i&1),key=lambda i:(nbr[i]&mask).bit_count())
        if not (nbr[v]&mask): return mask
        rest=mask & ~(1<<v)
        x=go(rest);y=(1<<v)|go(rest&~nbr[v])
        return y if y.bit_count()>=x.bit_count() else x
    M=go(mask)
    return [i for i in range(n) if M>>i&1],go.cache_info().currsize

def qlimits(n):
    # Exact floors of n^(11/20), n^(6/10), n^(13/20).
    def floorroot(k):
        l,h=0,n+1
        while h-l>1:
            m=(h+l)//2
            if m**20<=n**k:l=m
            else:h=m
        return l
    return [floorroot(k) for k in (11,12,13)]

def discrepancy(s,limits):
    sums=Fraction()
    result={}
    for q in range(1,limits[-1]+1):
        residues=[i for i in range(q) if gcd(i,q)==1]
        c=Counter(n%q for n in s); phi=len(residues)
        mass=sum(c[r] for r in residues)
        dev=max(abs(c[r]*phi-mass) for r in residues)
        sums+=Fraction(dev,phi)
        if q in limits: result[str(q)]=round(float(sums),8)
    return result

def probe(N):
    sp,lam=sieve(N)
    A=[i for i in range(1,1+isqrt(N)) if i%2 and 4*N<=25*i*i<16*N]
    P=[j for j in range(3,2*isqrt(N)+1,2) if 25*j*j>=16*N and 16*j*j<25*N and sp[j]==j]
    prod={a*p:(i,j) for i,a in enumerate(A) for j,p in enumerate(P)}
    assert len(prod)==len(A)*len(P) and min(P)>max(A) and max(prod)<N
    H=[[lam[N-a*p] for p in P] for a in A]
    straight=[[lam[a*p] for p in P] for a in A]
    wit=rank_and_witness(H,101)
    rank0=rank_and_witness(straight,101)['rank']
    assert wit['rank']==min(len(A),len(P)) and rank0==1
    edges={tuple(sorted((prod[n][0],prod[N-n][0]))) for n in prod if N-n in prod}
    chosen,nodes=largest_independent(len(A),edges)
    def select(rows): return set(a*p for a in rows for p in P)
    zero=select([A[i] for i in chosen])
    rng=Random(20261211+N)
    random=select(rng.sample(A,len(chosen)))
    # Independent exact optimum check: complementary minimal vertex cover.
    # If edges consist of few connected components, exhaustive all subsets per component.
    adj={i:set() for i in range(len(A))}
    for i,j in edges: adj[i].add(j);adj[j].add(i)
    def cover_min(nodes,edges):
        if not edges:return 0
        i,j=next(iter(edges))
        return 1+min(cover_min(nodes-{v},{e for e in edges if v not in e}) for v in {i,j})
    allv=set(adj); cost=0
    while allv:
        v=next(iter(allv));comp={v};todo=[v]
        while todo:
            u=todo.pop()
            for w in adj[u]-comp:comp.add(w);todo.append(w)
        allv-=comp;cost+=cover_min(comp,{e for e in edges if e[0] in comp})
    assert len(chosen)+cost==len(A)
    lim=qlimits(N); summaries={}
    for name,s in [('full',set(prod)),('zero',zero),('same_mass',random)]:
        summaries[name]={'mass':len(s),'ordered':sum(N-n in s for n in s),'E_cop':discrepancy(s,lim)}
    assert summaries['full']['ordered']>0 and summaries['zero']['ordered']==0
    return dict(N=N,A=A,P=P,minor=wit,unshifted_rank=rank0,edges=sorted(edges),zero_A=[A[i] for i in chosen],min_rows_to_drop=cost,recurrence_states=nodes,Q=lim,tests=summaries)

if __name__=='__main__':
    allrows=[probe(n) for n in (10004,30004,100004,100002)]
    txt=json.dumps(allrows,ensure_ascii=False,indent=2)+'\n'
    assert json.loads(Path(__file__).with_name('results.json').read_bytes()) == json.loads(txt)
    for row in allrows:
        print(row['N'],len(row['A']),len(row['P']),row['minor']['rank'],row['minor']['det_mod_101'],row['min_rows_to_drop'],row['tests'])
