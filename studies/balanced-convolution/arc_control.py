"""Independent finite witness for a growing-frequency balanced convolution.
N is an even square so the interval and arc tests use only integer arithmetic.
"""
from math import gcd, isqrt, log, prod, sin, cos, tau, hypot
import json
from pathlib import Path
def primes(n):
    s=bytearray([1])*(n+1);s[:2]=bytes(2)
    for p in range(2,isqrt(n)+1):
        if s[p]:s[p*p:n+1:p]=bytes((n-p*p)//p+1)
    return [p for p in range(2,n+1) if s[p]]
def probe(t):
    N=t*t
    z=int(log(log(N)))
    W=prod(primes(z))
    num=prod(p-1 for p in primes(z))
    K=int(log(N)*num/W)
    assert K>=1
    # y=Kp/(3t); retain fractional part in [1/8,3/8].
    A=[p for p in primes(2*t) if 23*t<=20*p<=37*t and
       3*t<=8*((K*p)%(3*t))<=9*t]
    B=[b for b in range(t//3,t//3+t//(32*K)+3) if
       32*K*t<=96*K*b<=32*K*t+3*t and gcd(b,W)==1]
    S={p*b for p in A for b in B}
    assert len(A)*len(B)==len(S)>0 and max(B)<min(A)
    assert all(8*((K*n)%N)>=N and 2*((K*n)%N)<N for n in S)
    assert all(gcd(n,W)==1 for n in S)
    pairs=sum(N-n in S for n in S)
    assert pairs==0 and min(S)<N/2<max(S)
    F=hypot(sum(cos(tau*K*n/N) for n in S),sum(sin(tau*K*n/N) for n in S))/len(S)
    assert F>0.55
    return dict(N=N,z=z,W=W,K=K,number_rows=len(A),number_cols=len(B),mass=len(S),ordered_pairs=pairs,below_mid=sum(2*n<N for n in S),above_mid=sum(2*n>N for n in S),normalized_fourier=round(F,8))
if __name__=='__main__':
    rows=[probe(t) for t in (10000,60000,100000)]
    txt=json.dumps(rows,indent=2)+'\n'
    print(txt)
    target=Path(__file__).with_name('arc_results.json')
    assert json.loads(target.read_bytes())==rows
