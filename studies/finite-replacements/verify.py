"""Replay from the actual integer supports and the exact rational numerators; no solver."""
from pathlib import Path
from math import isqrt,prod
import json
D=Path(__file__).resolve().parent
def primes(n):
    a=bytearray(b'\1')*n;a[:2]=b'\0\0'
    for p in range(2,isqrt(n-1)+1):
        if a[p]:a[p*p::p]=b'\0'*len(a[p*p::p])
    return list(a)
Q=[2,3,5,7,11,13,17,19,23,29]
def load(kind,N):return json.loads((D/f'{kind}-{N}.json').read_text(encoding='utf8'))
def verify(N,kind):
    P=primes(N);H=(sum(P[i]*P[N-i] for i in range(1,N))+1)//2
    rec=load(kind,N); assert rec['N']==N and rec['y']==29
    if kind=='fractional':
        d=int(rec['den']);s=[0]*N
        for i in rec['ones']: assert 0<i<N and s[i]==0;s[i]=d
        for i,v in rec['fractional']:
            assert 0<i<N and s[i]==0 and 0<int(v)<d;s[i]=int(v)
    else:
        s=P[:];d=1
        for i in rec['removed']: assert 0<i<N and s[i]==1;s[i]=0
        for i in rec['added']: assert 0<i<N and s[i]==0;s[i]=1
    assert sum(s)==sum(P)*d and s[N//2]==0
    assert all(s[i]+s[N-i]<=d for i in range(1,N))
    assert sum(s[i] for i in range(N) if not P[i])==2*H*d
    assert all(s[q]==d for q in Q) and not s[0] and not s[1]
    for i in range(2,N):
        if s[i] and i not in Q: assert i>isqrt(N) and all(i%q for q in Q)
    e={}
    for q in Q:
        delta=[sum(s[a::q])-sum(P[a::q])*d for a in range(q)]
        assert delta[0]==0
        e[q]=max(map(abs,delta[1:]))
    if kind=='wheelout': assert e[23]==e[29]==0
    elif kind=='fractional':assert max(e.values())==0
    elif kind=='near':assert max(e.values())<=1 and sum(e.values())==9 and rec['delta']=={str(q):v for q,v in e.items()}
    return H,sum(P),len(str(d)),sum(e.values())
if __name__=='__main__':
    assert prod(Q)==6469693230
    for n in (10004,30004,50004,100004,100002):
        res=[verify(n,k) for k in ('fractional','near','wheelout')]
        assert len({x[:2] for x in res})==1
        H,pi,d,_=res[0]; P=primes(n)
        print(n,'pi',pi,'true pairs',2*H,'added=removed',2*H,'extra',H,'denominator digits',d,'endpoint error',res[1][3],'sqrt mass obstruction',H-sum(P[:isqrt(n)+1]))
