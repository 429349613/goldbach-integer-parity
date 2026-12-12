"""Exact finite checks for the shrinking Bohr set."""
import json
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path

SCALES = (256, 1024, 4096, 16384)

def primes(n):
    a = bytearray(b'\x01') * (n+1)
    a[0:2] = b'\x00\x00'
    for p in range(2,isqrt(n)+1):
        if a[p]:
            a[p*p:n+1:p] = bytes((n-p*p)//p+1)
    return [i for i in range(n+1) if a[i]]

def approx_ln_ratio(b, y, terms):
    v = F(b-y, b+y)
    return 2*sum((v**(2*i+1)/(2*i+1) for i in range(terms)), F(0))

def model(X):
    ss=set()
    for j in range(1,X.bit_length()):
        Y=1<<j
        cutoff=1<<max(1,j.bit_length()**2//32)
        ps=primes(cutoff)
        V=prod((F(p-1,p) for p in ps),start=F(1))
        h=1<<(j-isqrt(j))
        base=j*approx_ln_ratio(2,1,j+10)
        for b in range(Y,min(2*Y,X+1),h):
            w=min(F(1,4),F((Y**2/(V*(base+approx_ln_ratio(b,Y,j+10))))//1,Y**2))
            for n in range(b,min(b+h,X+1)):
                if any(n%p==0 for p in ps):
                    continue
                m=isqrt(2*n*n)
                if (w.denominator*m+w.numerator)**2>2*(w.denominator*n)**2:
                    ss.add(n)
    return ss

def check(X):
    P=set(primes(X)); S=model(X)
    bit=sum(1<<n for n in S)
    sums=0
    for n in S:
        sums |= bit<<n
    zeros=[n for n in range(X//2,X+1,2) if not ((sums>>n)&1)]
    assert len(zeros)>=6
    # Six first missing even targets, selected by the same rule at all four held-out X.
    targets=zeros[:6]
    A=[{p for p in P if n-p in P} for n in targets]
    D=P-S
    deleted=[sorted(a&D) for a in A]
    t=min((len(a)+1)//2 for a in A)
    assert all(len(c)>=t for c in deleted)
    clipped=[set(c[:t]) for c in deleted]
    J=max(len(a&b) for a,b in combinations(A,2))
    Du=len(set.union(*clipped))
    assert 6*t*t <= Du*(t+5*J)
    # Direct endpoint relative-BV diagnostic, no frozen constants and no claim about its rate.
    delta=0
    for q in range(1,isqrt(X)+1):
        bins=[0]*q
        for p in S-P: bins[p%q]+=1
        for p in D: bins[p%q]-=1
        delta+=max(abs(bins[a]) for a in range(q) if gcd(a,q)==1)
    return dict(X=X,prime_count=len(P),model_count=len(S),dyadic_even_count=X//4+1,
                missing_even=len(zeros),targets=targets,prime_reps=[len(a) for a in A],
                all_deleted=len(D),t=t,J=J,clipped_union=Du,relative_BV_endpoint=delta)

def main():
    ans=[check(x) for x in SCALES]
    s=json.dumps(ans,indent=2)+'\n'
    dst=Path(__file__).with_name('finite-checks.json')
    assert dst.read_text(encoding='utf-8') == s
    print(s)
if __name__=='__main__':
    main()
