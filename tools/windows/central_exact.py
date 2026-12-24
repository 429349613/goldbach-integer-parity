"""Exact central ordered Goldbach minimum. Run from repo root with Python 3.14 + NumPy."""
import numpy as np, math
from hashlib import sha256
from double_semiprime_interval import LEFT,RIGHT,MOD,root_powers,transform
B=16384
def run():
    assert 2*B < LEFT and RIGHT < MOD and 2*B*2*(RIGHT//(2*B)+1)<MOD
    z=np.ones(RIGHT+1,dtype=np.bool_);z[:2]=False
    for p in range(2,math.isqrt(RIGHT)+1):
        if z[p]: z[p*p::p]=False
    odd=z[1::2]
    roots=root_powers(2*B)
    inv=np.r_[1, MOD-roots[:0:-1]]
    spectra={}
    first=(LEFT//3//2)//B
    last=(2*RIGHT//3//2)//B
    for i in range(first,last+1):
        x=np.zeros(2*B,dtype=np.int64)
        x[:B]=odd[i*B:(i+1)*B]
        transform(x,roots)
        spectra[i]=x
    lower=np.zeros((RIGHT-LEFT)//2+1,dtype=np.int64)
    start,end=LEFT//2-1,RIGHT//2-1
    for k in range(start//B-1,end//B+1):
        series=np.zeros(2*B,dtype=np.int64)
        for i,x in spectra.items():
            j=k-i
            if j<i or j not in spectra: continue
            if 2*(j+1)*B-1>=2*(2*i*B+1):continue
            series+=((x*spectra[j])%MOD)*(1 if i==j else 2)
        series%=MOD
        transform(series,inv,inverse=True)
        a=k*B
        lo,hi=max(start,a),min(end+1,a+2*B)
        lower[lo-start:hi-start]+=series[lo-a:hi-a]
    print('lower',int(lower.min()),LEFT+2*int(lower.argmin()),'hash',sha256(lower.astype('<u4').tobytes()).hexdigest(),flush=True)
    indices=np.argsort(lower,kind="stable")
    best=RIGHT+1;where=[];checks=0
    for i in indices:
        if lower[i]>best:break
        n=LEFT+2*int(i);lo=n//3+1;hi=n-lo
        exact=int(np.count_nonzero(z[lo:hi+1]&z[lo:hi+1][::-1]))
        checks+=1
        assert exact>=lower[i]
        if exact<best:best=exact;where=[n]
        elif exact==best:where.append(n)
    print("checked",checks,"minimum",best,"witnesses",sorted(where),"smallest remaining LB",int(lower[indices[checks]]),flush=True)
    assert best == 18_166 and where == [10_004_804]
    # Completely independent trial-division prime set by first-factor marking
    # with all integers from 2 to sqrt and floor-balanced interval endpoints.
    for n in where:
        a=(n//3+1)|1; b=n-a
        x=np.arange(a,b+1,2,dtype=np.int64); keep=np.ones(len(x),dtype=np.bool_)
        for d in range(3,math.isqrt(b)+1,2):
            i=(-a*pow(2,-1,d))%d
            keep[i::d]=False
        assert int(np.count_nonzero(keep&keep[::-1]))==best
        pairs=x[keep&keep[::-1]]
        print(n, best, "unordered",int(np.sum(2*pairs<=n)), "first",pairs[0],n-pairs[0],sha256(pairs.astype('<u4').tobytes()).hexdigest(),flush=True)
if __name__=="__main__":run()
