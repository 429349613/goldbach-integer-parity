from collections import Counter
from math import isqrt
from replay import table, fac

def isprime(x):
    if x<2: return False
    if x%2==0: return x==2
    return all(x%d for d in range(3,isqrt(x)+1,2))

def four(N,theta,ps,good):
    a,b,c,d,e,f=ps
    triples=(a*b*c,d*e*f,a*b*d,c*e*f)
    assert sum(triples[:2])==N and sum(good)==N
    prime_rows=good+(N-triples[2],N-triples[3])
    assert all(map(isprime,ps+prime_rows))
    q0=sorted(ps)
    limit=q0[0]*q0[1]
    a0,b0=theta
    rows=[((good[0],),(good[1],)),((a,b,c),(d,e,f)),((a,b,d),(prime_rows[2],)),((c,e,f),(prime_rows[3],))]
    def prod(fs):
        v=1
        for q in fs:v*=q
        return v
    def divs(fs):
        ds=[1]
        for q in fs: ds+= [x*q for x in ds]
        return ds
    assert all(N<=3*prod(t)<=2*N and len(t)==len(set(t)) and all(q**b0>=N**a0 for q in t) for row in rows for t in row)
    def hist(t):
        counts=Counter()
        for u,v in t:
            for x,y in [(u,v),(v,u)]:
                assert prod(x)+prod(y)==N and len(x)%2==len(y)%2==1
                for i in divs(x):
                    for j in divs(y): counts[i,j]+=1
        return counts
    L=hist(rows[:2]); R=hist(rows[2:])
    mismatches=[(d*e,d,e,L[d,e],R[d,e]) for d,e in L.keys()|R.keys() if L[d,e]!=R[d,e]]
    assert min(mismatches)[0]==limit
    def J(fs):
        return sum(q**3<=prod(fs) for q in fs)
    def moments(t):
        marks=Counter()
        for u,v in t:
            j,k=J(u),J(v)
            assert 4-4*j-4*k+3*j*k<=4*(len(u)==len(v)==1)
            marks['single']+=j+k
            marks['mixed']+=2*j*k
        return marks
    print('cube-root marks:',moments(rows[:2]),moments(rows[2:]))
    print('four signs: N',N,'first bad modulus product',min(mismatches),'ordered target: 2 -> 0')

def source(N):
    # Finite actual-prime-supported model. Both transfers preserve the complete row vector as declared below.
    spf=table(N)
    ms=[m for m in range((N+2)//3,2*N//3+1) if spf[N-m]==N-m]
    fc={m:fac(m,spf) for m in ms}
    D=72
    P=[m for m in ms if len(fc[m])==1]
    S=[m for m in ms if len(fc[m])==2 and len(set(fc[m]))==2 and fc[m][0]>D]
    groups={}
    for m,fs in fc.items():
        if len(fs) in (2,3) and fs[0]**10<N**3 and len(set(fs))==len(fs) and all(q>D for q in fs[1:]):
            groups.setdefault(fs[0],{2:[],3:[]})[len(fs)].append(m)
    B=[(a,b) for q in sorted(groups) for a,b in zip(groups[q][2],[m for m in groups[q][3] for j in range(3)])]
    assert len(B)>=len(P)
    w=Counter({m:1 for m in ms})
    for j,m in enumerate(P):
        w[m]-=1
        w[S[j%len(S)]]+=1
    for u,v in B[:len(P)]:
        w[u]-=1; w[v]+=1
    assert min(w.values())>=0 and all(w[m]==0 for m in P)
    diff={m:w[m]-1 for m in ms if w[m]!=1}
    for d in range(1,D+1):
        assert sum(v for m,v in diff.items() if m%d==0)==0
        assert sum(v for m,v in diff.items() if m%d==0 and len(fc[m])==len(set(fc[m])))==0
    def stats(m):
        fs=fc[m]; la=(-1)**len(fs); sq=len(fs)==len(set(fs)); u=fs[0]**10>=N**3
        v=sum(2*(q*q<m)+(q*q==m) for q in set(fs))
        return (la,la*sq,u,u*sq,la*sq*u,v*u)
    diffs=[sum(z*stats(m)[j] for m,z in diff.items()) for j in range(6)]
    assert diffs==[0,0,0,0,2*len(P),2*len(P)]
    print('source: N',N,'rows',len(ms),'prime mass',len(P),'-> 0, candidate transfers',len(B),'cap',max(w.values()),'differences',diffs)

if __name__=='__main__':
    four(525672,(3,10),(53,67,59,73,61,71),(262819,262853))
    four(16080912327750,(13,40),(20011,20071,20021,20023,20029,20047),(8040456163837,8040456163913))
    source(1000000)
