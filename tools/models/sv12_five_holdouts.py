"""Fixed holdouts; external prime factors versus reweighting every prime slot."""
from functools import lru_cache
from math import gcd, log, prod, isqrt
import json
import numpy as np

HOLDOUTS = (9_999_910, 9_999_962, 10_000_000, 10_000_042, 10_000_110)
SEED = 1205


def experiment():
    limit = max(HOLDOUTS)
    spf = np.zeros(limit+1,dtype=np.int32)
    for p in range(2,isqrt(limit)+1):
        if not spf[p]:
            a = spf[p*p::p]
            a[a == 0] = p
    prime = spf == 0
    prime[:2] = False
    primes = np.flatnonzero(prime)
    spf[primes] = primes
    rng = np.random.default_rng(SEED)
    af = rng.choice([-1,1],size=len(primes)).astype(np.int8)
    prime_sign = np.zeros(limit+1,dtype=np.int8)
    prime_sign[primes] = af
    ar = rng.integers(0,2,size=limit+1,dtype=np.int8)*2-1

    @lru_cache(maxsize=120000)
    def factors(v):
        out = []
        while v > 1:
            p = int(spf[v])
            out.append(p)
            v //= p
        return tuple(out)

    for n in HOLDOUTS:
        # Same pair orientation and middle convention as e1_adversaries.py.
        p = primes[primes < n//2]
        half = p[prime[n-p]]
        orient = np.random.default_rng(SEED).choice([-1,1],size=len(half))
        direction = dict(zip(half,orient))
        direction.update(zip(n-half,-orient))
        modes = ('real','nu','rough','R','Af','Ar')

        def weights(p):
            m = n-p
            fs = factors(m)
            lam = (-1)**len(fs)
            return (1,1+lam,1+lam*(fs[0]**3>n),1+int(direction.get(p,0)),
                    1+prod(int(prime_sign[k]) for k in fs),1+int(ar[m]))

        ms = np.arange(n//4+1,n//2+1)
        # Fifth-root comparisons via the integer prime cutoff.
        cut = next(int(p) for p in primes if int(p)**5 > n)
        candidates = ms[(spf[ms] >= cut)]
        ix = primes[(primes > n//4) & (primes <= n//2)]
        wheel = prod(int(p) for p in primes[:12] if log(int(p))**3 <= log(n/2))
        inv_v = prod(p/(p-1) for p in factors(wheel))
        W = inv_v*int(np.sum(np.gcd(n-ix,wheel)==1))
        sums = np.zeros((6,3)); count2 = np.zeros(6,dtype=int)
        self_credit = np.zeros(6); self_count = np.zeros(6,dtype=int)
        masses = [0.,0.,0.]; surv = d22 = 0; survlog = dlog = 0.
        # S2 is fifth rough. Scan all original-window integers for the low S3.
        s3 = []
        for u0 in primes[:12]:
            u = int(u0)
            if not (n//4)**13 < u**100 < (n//2)**14: continue
            for v0 in primes[(primes>u)&(primes<300)]:
                v = int(v0)
                for q0 in primes[(primes>n//(4*u*v))&(primes<=n//(2*u*v))]:
                    q = int(q0); m = u*v*q
                    if m**13<u**100<m**14 and m**33<v**100<m**34 and m**52<q**100<m**54:
                        s3.append(m)
        s2 = []
        rough_s3 = []
        for m0 in candidates:
            m = int(m0); a = int(spf[m]); b = m//a
            if prime[b] and m**52<b**100<m**54: s2.append(m)
            if b > 1 and not prime[b]:
                v = int(spf[b])
                q = b // v
                if a < v < q and prime[q] and m**52 < q**100 < m**54:
                    rough_s3.append(m)
        for i, block in enumerate((s2,s3,rough_s3)):
            for m in block:
                if gcd(n,m)>1: continue
                t=n-m
                if gcd(t,wheel)==1: masses[i]+=inv_v
                if i==0 and spf[t]>=cut:
                    surv+=1; survlog+=log(t)
                    fs=factors(t)
                    if len(fs)==2 and fs[0]!=fs[1] and fs[0]**4>n:
                        d22+=1; dlog+=log(t)
                        w=np.prod([weights(k) for k in factors(m)+fs],axis=0)
                        self_credit+=w*log(t); self_count+=w
                if prime[t]:
                    w=np.array(weights(t)); sums[:,i]+=w*log(t)
                    if i==0: count2+=w
        assert count2[1]==count2[2]==2*count2[0] and d22==self_count[0]
        assert np.all(sums[1,1:]==0) and np.all(sums[2,1:]==sums[0,1:])
        assert np.all(sums[3]==sums[0])
        assert count2[0]+d22<=surv
        base=masses[0]-masses[1]
        print(json.dumps(dict(N=n,W=round(W,5),B2_B3_over_W=np.round(np.array(masses[:2])/W,6).tolist(),
            S=surv,D=d22,credit=round(dlog/W,6),lhs_cap=round((survlog-dlog)/W,6),
            rough_s3_size=sum(gcd(n,m)==1 for m in rough_s3),
            Brough3_over_W=round(masses[2]/W,6),
            capacity_gain_over_W=round((min(2*sums[0,0],survlog)-
                                        min(2*sums[0,0],survlog-dlog))/W,6),
            modes={mode:dict(P2=int(count2[j]),A2_A3_over_W=np.round(sums[j,:2]/W,6).tolist(),
                Arough3_over_W=round(sums[j,2]/W,6),
                Erough_over_W=round((sums[j,0]-sums[j,2]-masses[0]+masses[2])/W,6),
                            E=round((sums[j,0]-sums[j,1]-base)/W,6),
                            self_D=int(self_count[j]),self_credit=round(self_credit[j]/W,6))
                   for j,mode in enumerate(modes)})))


if __name__=='__main__':
    experiment()
