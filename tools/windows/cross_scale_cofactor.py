"""Cross-scale records, using a single low factor and a sieve on its cofactor."""
from hashlib import sha256
import numpy as np
from quarter_semiprime_residual import LEFT, RIGHT, MOD, bounds, masks, root_powers, shared_factor_cost, transform

LOWER = RIGHT//3+1
UPPER = (2*LEFT-1)//3


def large_center():
    from sympy import factorint, integer_nthroot, isprime, nextprime, prevprime, primerange
    n = 10**14
    x = int(integer_nthroot(n,3)[0])
    ps = list(map(int,primerange(2,x+1)))
    high = int(nextprime(x))
    values = set()
    for c in (ps[-1],int(prevprime(ps[-1]))):
        for a in (high,int(nextprime(high))):
            lo = n//(3*a)+1
            hi = (2*n-1)//(3*a)
            b0 = lo+(n*pow(a,-1,c)-lo)%c
            d0 = (n-a*b0)//c
            count = (hi-b0)//c+1
            keep = np.ones(count,dtype=bool)
            for p in ps:
                for first,step in ((b0,c),(d0,-a)):
                    if step%p:
                        begin = -first*pow(step,-1,p)%p
                        keep[begin::p] = False
                    elif first%p==0:
                        keep[:]=False
            assert max(hi,d0)<(x+1)**2 and min(b0,d0-a*(count-1))>x
            via_prime = set()
            for j in range(count):
                b,d=b0+c*j,d0-a*j
                if isprime(b) and isprime(d):
                    assert a<b and c<d and a**3>n>=c**3 and c**4>n
                    assert np.gcd(a*b,n)==1 and n<3*a*b<2*n and a*b+c*d==n
                    via_prime.add(j)
            assert via_prime==set(np.flatnonzero(keep))
            receipts={a*(b0+c*j) for j in via_prime}
            assert not values.intersection(receipts)
            values.update(receipts)
            print('large center row',n,c,a,len(receipts),flush=True)
    print('large center one-way',len(values),flush=True)
    # At the midpoint s=N/2, u,v near the cube root put c near x/2.
    c=int(prevprime(x//2+1))
    u=high
    vmin=max(u+1,n//(3*c*u)+1)
    vmax=(2*n-1)//(3*c*u)
    survive=np.ones(vmax-vmin+1,dtype=bool)
    for p in ps:
        survive[(-vmin)%p::p]=False
        if (c*u)%p:
            start=(n*pow(c*u,-1,p)-vmin)%p
            survive[start::p]=False
    primes=0
    triples=[]
    for i in np.flatnonzero(survive):
        v=vmin+int(i)
        if not isprime(v): continue
        t=n-c*u*v
        if isprime(t):
            primes+=1
            continue
        factors=factorint(t)
        assert all(p**3>n for p in factors) and sum(factors.values())==2
        if len(factors)==2 and np.gcd(t,n)==1:
            a,b=sorted(map(int,factors))
            assert len({a,b,c,u,v})==5 and all(isprime(p) for p in (a,b,c,u,v))
            assert a*b+c*u*v==n and c**4>n and n<3*t<2*n
            triples.append((a,b,c,u,v))
    print('large center triple source: prime partners, semiprime partners, first certificate',
          primes,len(triples),triples[0],flush=True)
    assert (len(values),primes,len(triples))==(258,75,52)
    return len(values),len(triples)


def convolution(h, s):
    first = LOWER//2  # first odd integer at least LOWER
    stop = (UPPER+1)//2
    length = stop-first
    size = 1 << (2*length-2).bit_length()
    roots = root_powers(size)
    inverse = np.r_[1, MOD-roots[:0:-1]]
    def spectrum(mask):
        arr = np.zeros(size,dtype=np.int64)
        arr[:length] = mask[first:stop]
        transform(arr,roots)
        return arr
    high = spectrum(h)
    values = []
    for low in s:
        arr = high*spectrum(low) % MOD
        transform(arr,inverse,inverse=True)
        start = LEFT//2-1-2*first
        count = (RIGHT-LEFT)//2+1
        values.append(arr[start:start+count].copy())
    assert length < MOD
    return values


def exempt_shared(low_values, h, quotient_factors):
    """In the central window sharing two high factors would force h to divide s."""
    loss = np.zeros((RIGHT-LEFT)//2+1,dtype=np.int64)
    for s,factors in zip(low_values,quotient_factors,strict=True):
        s=int(s)
        for p in factors:
            p=int(p)
            first=max(LOWER,LEFT-s)
            last=min(UPPER,RIGHT-s)
            start=(first+p-1)//p
            if start%2==0: start+=1
            cof=np.arange(start,last//p+1,2,dtype=np.int64)
            high=cof*p
            high=high[h[(high-1)//2]]
            loss[(s+high-LEFT)//2]+=1
    return loss


def local(n, data, spf):
    # Read no primality labels on the quotient when forming row degrees.
    h=data['Hsure']
    cgrid=np.arange(59,212)
    cs=cgrid[cgrid==spf[cgrid]]
    d=np.arange(LOWER//211,UPPER//59+1)
    d=d[(spf[d]>=229)&(np.gcd(d,n)==1)]
    deg=np.zeros(len(d),dtype=np.int32)
    for c in cs:
        if n%c==0: continue
        s=c*d
        t=n-s
        sel=(s>=LOWER)&(s<=UPPER)&(t>=LOWER)&(t<=UPPER)
        deg[sel]+=h[(t[sel]-1)//2]
    assert np.all(d<229**3)
    # The histogram sees only how many nonprime quotients there are, not their positions.
    bad=np.count_nonzero(d!=spf[d])
    penalty=np.sort(deg)[len(deg)-bad:].sum()
    return int(deg.sum()-penalty),int(deg.sum()),int(bad),int(deg[d!=spf[d]].sum())


def run():
    data,spf=masks()
    h=data['Hsure']
    odd=np.arange(1,2*len(h),2,dtype=np.int32)
    c=spf[odd]
    d=odd//c
    band=(c>=59)&(c<=211)&(spf[d]>=229)
    # Below the first possible square every presieved cofactor is prime.
    auto=band&(d<229**2)
    triple=band&(d!=spf[d])&(spf[d]<d//spf[d])
    inside=(odd>=LOWER)&(odd<=UPPER)
    low_auto=odd[auto&inside]
    low_triple=odd[triple&inside]
    # The published conservative masks omitted 223 and 227 as low factors
    # when both ends pass 223, even after the actual cube root passes them.
    crossings = (223,227)
    switch_masks = [(c==p)&(spf[d]>=229)&(d<229**2) for p in crossings]
    pure,extra,*switch_counts=convolution(h,[auto,triple,*switch_masks])
    # All high divisors of a low product are listed once. No two can divide the same h.
    div_auto=( (int(v//spf[v]),) for v in low_auto )
    def large_factors():
        for v in low_triple:
            rem=v//spf[v]
            yield spf[rem],rem//spf[rem]
    pure-=exempt_shared(low_auto,h,div_auto)
    extra-=exempt_shared(low_triple,h,large_factors())
    centers=np.arange(LEFT,RIGHT+1,2,dtype=np.int64)
    switched=np.zeros_like(centers)
    eligible=np.zeros_like(centers,dtype=bool)
    for p,mask,count in zip(crossings,switch_masks,switch_counts,strict=True):
        vals=odd[mask&inside]
        count-=exempt_shared(vals,h,((int(s//p),) for s in vals))
        gate=(centers>=p**3)&(centers%p!=0)
        switched[gate]+=count[gate]
        eligible|=gate
    print('additional pure one-way eligible centers, minimum and center',
          np.count_nonzero(eligible),int(switched[eligible].min()),
          int(centers[eligible][switched[eligible].argmin()]),flush=True)
    assert np.count_nonzero(eligible)==453852 and np.min(switched[eligible])>=18
    assert np.all(switched[~eligible]==0)
    u,m,r1,r2,v=bounds(data)
    shared,shared_high=shared_factor_cost(spf)
    old=np.maximum(np.maximum(r1-shared_high,0)+np.maximum(r2-shared,0),r1+r2-shared)
    signed=2*(u-old-extra-2*switched)-m
    prime=m-(u-old-extra-2*switched)-(v-extra)
    eta=(10000*(2*m-5*signed))//(5*m)
    for name,a in [('one direction cross',pure),('new triples',extra),('new eta in 1/10000',eta),('prime lower',prime)]:
        i=int(a.argmin())
        print(name,int(a[i]),LEFT+2*i,sha256(a.astype('<u4').tobytes()).hexdigest(),flush=True)
    for n in sorted({LEFT,RIGHT,10_749_542,LEFT+2*int(pure.argmin()),LEFT+2*int(extra.argmin()),
                     int(centers[eligible][switched[eligible].argmin()]),int(centers[eta.argmin()]),int(centers[prime.argmin()])}):
        t=np.arange(LOWER,UPPER+1,2)
        s=n-t
        keep=(s>=LOWER)&(s<=UPPER)&(np.gcd(t,n)==1)&h[(t-1)//2]
        low=(s[keep]-1)//2
        i=(n-LEFT)//2
        assert np.count_nonzero(auto[low])==pure[i]
        assert np.count_nonzero(triple[low])==extra[i]
        assert sum(np.count_nonzero(mask[low]) for p,mask in zip(crossings,switch_masks,strict=True) if n>=p**3)==switched[i]
        print('point',n,'pure,extra,switch',int(pure[i]),int(extra[i]),int(switched[i]),'hist lower,total,bad slots,actual lost',*local(n,data,spf),flush=True)
    assert pure.min()>=622 and extra.min()>=25 and np.all(prime>=7296) and eta.min()>=406
    return pure.min(),extra.min()


if __name__=='__main__':
    run()
    large_center()
