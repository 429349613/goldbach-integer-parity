"""An explicit rational wheel donation. Bound only the endpoint fractional LP."""
import argparse, math
from fractions import Fraction as F
from collections import Counter

def sieve(n):
    p=bytearray([1])*n; p[:2]=bytes(2)
    for k in range(2,math.isqrt(n-1)+1):
        if p[k]: p[k*k::k]=bytes(len(range(k*k,n,k)))
    return p

def sets(n,w):
    p=sieve(n)
    gold=[m for m in range(2,n) if p[m] and p[n-m]]
    # Keep primes dividing the wheel; both cannot divide it in the cases considered.
    assert n%4==0 and all(not (w%m==0 and w%(n-m)==0) for m in gold)
    loss={m:(F(0) if w%m==0 else F(1) if w%(n-m)==0 else F(1,2)) for m in gold}
    donor=[m for m in range(3,n,2) if p[m] and not p[n-m] and n-m>1 and math.gcd(m*(n-m),w)==1]
    empty=[m for m in range(3,n,2) if m!=n//2 and n-m>1 and not p[m] and not p[n-m] and math.gcd(m,w)==1]
    return p,loss,donor,empty

def profile(n,w):
    p,loss,donor,empty=sets(n,w); h=sum(loss.values(),F())
    L=[F() for a in range(w)]; b=Counter(m%w for m in empty)
    D=Counter(m%w for m in donor)
    balanced=[min(D[a],D[(n-a)%w]) for a in range(w)]
    total=sum(balanced); t=min(h,F(total))
    beta=[t*balanced[a]/(total*D[a]) if total and D[a] else F() for a in range(w)]
    for m,v in loss.items():L[m%w]+=v
    assert all(2*v<=b[a] for a,v in enumerate(L)),(n,w,[(a,v,b[a]) for a,v in enumerate(L) if 2*v>b[a]])
    add=[L[a]/b[a] if b[a] else F(0) for a in range(w)]
    d=[F(0)]*n
    for m,v in loss.items():d[m]=-v
    for m in donor:d[m]=-beta[m%w]; d[n-m]=beta[m%w]
    for m in empty:d[m]=add[m%w]
    return p,d,h,t

def audit(n,p,d,w,require_wheel):
    den=math.lcm(*(x.denominator for x in set(d)))
    D=[int(x*den) for x in d]; X=[int(p[m])*den+D[m] for m in range(n)]
    assert sum(D)==0 and min(X)>=0 and max(X)<=den and X[2]==den and X[n//2]==0
    assert all(X[m]+X[n-m]<=den for m in range(1,n))
    Q=math.isqrt(n); rows=[]; special=[]; peak=[]
    for q in range(1,Q+1):
        row=[sum(D[a::q]) if math.gcd(a,q)==1 else None for a in range(q)]
        t=max(abs(v) for v in row if v is not None);rows.append(t)
        if require_wheel and w%q==0: assert t==0
        if math.gcd(n,q)==1:special.append(abs(row[n%q]))
        peak.append(row.index(t) if t in row else row.index(-t))
    return F(sum(rows),den),F(sum(special),den),rows,den,peak

def layer(n,w,p,base,h,steps,save):
    """Exact primal and dual bounds for the FULL free endpoint LP; no row subsampling."""
    import numpy as np
    Q=math.isqrt(n); mass=sum(p); k=mass-1
    left=np.r_[np.arange(3,n//2,2),n-1]; right=n-left
    right[-1]=left[-1]  # singleton n-1 (the point 1 is excluded).
    rng=np.random.default_rng(1000+n); perm=rng.permutation(len(left))
    left=left[perm];right=right[perm]
    costs=np.zeros(n,dtype=np.int64)
    prevcost=np.zeros_like(costs); avg=np.zeros_like(costs)
    P=np.where(np.asarray(p,dtype='B')!=0)[0]; carry=np.r_[2,left[:k]]
    Y=np.zeros(Q*(Q+1)//2,dtype=np.int64); Ybest=Y.copy(); Xbest=None
    S=[]; allowed=[]; true=[]
    for q in range(1,Q+1):
        mask=np.array([math.gcd(a,q)==1 for a in range(q)])
        true.append(np.bincount(P%q,minlength=q))
        S.append(np.zeros(q,dtype=np.int64));allowed.append(mask)
    bestlo=F(0); besthi=F(n*Q); hist={}
    flo,fhi=0,0
    for it in range(1,steps+1):
        # Optimistic best response to cumulative primal; each choice is a legal dual point.
        prevcost.fill(0); offset=0
        for q in range(1,Q+1):
            j=q-1
            look=S[j]+(np.bincount(carry%q,minlength=q)-true[j])
            scores=np.where(allowed[j],abs(look),-1)
            a=int(scores.argmax()); sign=int(np.sign(look[a]))
            if sign: prevcost[a::q]+=sign; Y[offset+a]+=sign
            offset+=q
        costs+=prevcost
        # Exact full best response to accumulated prices (without extrapolation) gives dual LB.
        def pick(c):
            le=c[left];ri=c[right];price=np.minimum(le,ri)
            idx=np.argpartition(price,k-1)[:k]
            return np.r_[2,np.where(le[idx]<=ri[idx],left[idx],right[idx])]
        opt=pick(costs)
        lower=F(int(costs[opt].sum()-costs[P].sum()),it)
        if lower>bestlo:bestlo=lower; flo=it; Ybest=Y.copy()
        carry=pick(costs+prevcost)
        # Integer incidence vector: exact mass and no reflection collision on EVERY update.
        assert len(carry)==mass and len(set(carry))==mass and 2 in carry
        avg[carry]+=1
        for q in range(1,Q+1):
            j=q-1;S[j]+=np.bincount(carry%q,minlength=q)-true[j]
        upper=F(sum(int(np.max(abs(row[mask]))) for row,mask in zip(S,allowed)),it)
        if upper<besthi:
            besthi=upper;fhi=it;Xbest=avg.copy()
            # Check the incidence invariant separately from row bookkeeping.
            assert avg.sum()==it*mass and np.all(avg[1:]+avg[:0:-1]<=it)
        if it in (32,128,512,steps):
            hist[it]=(round(float(bestlo),5),round(float(besthi),5))
    assert F(0)<=bestlo<=besthi
    if save:
        np.savez_compressed(certpath(n),N=n,den=[fhi,max(1,flo)],x=Xbest.astype(np.int32),y=Ybest.astype(np.int32))
        assert verify(n)==(bestlo,besthi)
    print(f'full-bracket N={n} Q={Q} updates={steps} lower={bestlo} lower_it={flo} upper={besthi} upper_it={fhi} low/pi={float(bestlo/mass):.10f} up/pi={float(besthi/mass):.10f} progress={hist}',flush=True)

def certpath(n):
    from pathlib import Path
    return Path(f'wheel_cert_{n}.npz')

def verify(n):
    """Independent replay of signed residue functionals and edge capacities."""
    import numpy as np
    p=sieve(n); Q=math.isqrt(n); pi=sum(p)
    with np.load(certpath(n),allow_pickle=False) as data:
        assert int(data['N'])==n
        x=data['x'].astype(np.int64); y=data['y'].astype(np.int64)
        t,u=map(int,data['den'])
    assert t>0 and u>0 and len(x)==n and len(y)==Q*(Q+1)//2
    assert x[0]==x[1]==0 and x[2]==t and np.all(x[4::2]==0)
    assert np.all((x>=0)&(x<=t)) and int(x.sum())==pi*t
    assert np.all(x[1:]+x[:0:-1]<=t)
    c=np.zeros(n,dtype=np.int64); upper=0; idx=0
    delta=x-np.asarray(p,dtype='B').astype(np.int64)*t
    for q in range(1,Q+1):
        yy=y[idx:idx+q]; idx+=q; assert abs(yy).sum()<=u
        maxima=0
        for a in range(q):
            if math.gcd(q,a)>1: assert yy[a]==0
            else: maxima=max(maxima,abs(int(delta[a::q].sum())))
            if yy[a]: c[a::q]+=yy[a]
        upper+=maxima
    edge=[min(c[m],c[n-m]) for m in range(3,n//2,2)]+[c[n-1]]
    lower=int(c[2])+sum(map(int,sorted(edge)[:pi-1]))-sum(int(c[m]) for m in range(n) if p[m])
    lo=max(F(0),F(lower,u)); hi=F(upper,t); assert lo<=hi
    print(f'certificate N={n} bounds=[{lo},{hi}] normalized=[{float(lo/pi):.10f},{float(hi/pi):.10f}]',flush=True)
    return lo,hi

def main():
    a=argparse.ArgumentParser()
    a.add_argument('--N',type=int,nargs='+',default=[2004,10004,50004,100004]);a.add_argument('--wheel',type=int,default=6)
    a.add_argument('--layered',action='store_true');a.add_argument('--steps',type=int,default=128);a.add_argument('--save-cert',action='store_true');a.add_argument('--verify-cert',action='store_true');a=a.parse_args()
    for n in a.N:
        if a.verify_cert: verify(n);continue
        p,d,h,t=profile(n,a.wheel); pi=sum(p); B,sp,row,den,peak=audit(n,p,d,a.wheel,True)
        ell=next(k for k in range(2,len(p)) if p[k] and a.wheel%k)
        print(f'closed N={n} Q={math.isqrt(n)} W={a.wheel} pi={pi} pairloss={h} extra={t} BV={B} BV/pi={float(B/pi):.10f} special_abs_sum={float(sp):.7f} ell={ell} rowmax={F(row[ell-1],den)} maximizing_residue={peak[ell-1]}',flush=True)
        if a.layered: layer(n,a.wheel,p,d,h,a.steps,a.save_cert)
if __name__=='__main__':main()
