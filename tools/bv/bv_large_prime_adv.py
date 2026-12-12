# 大素数模 BV 检测 nu_rough 与重新优化对手 nu_k 的数值校准
# Fixed test cases.
HELD_OUT = [3000002, 6000010, 9699690, 11111112]
import numpy as np, math, json, sys
NMAX = max(HELD_OUT)+2
def spf_sieve(n):
    spf = np.zeros(n+1, dtype=np.int32)
    spf[2::2] = 2
    for p in range(3, int(n**0.5)+1, 2):
        if spf[p]==0:
            sl = spf[p*p::2*p]
            sl[sl==0] = p
    idx = np.nonzero(spf==0)[0]
    spf[idx] = idx
    spf[0]=0; spf[1]=1
    return spf
spf = spf_sieve(NMAX)
isprime = (spf == np.arange(NMAX+1)); isprime[:2]=False
C2 = 0.6601618158468696
rng = np.random.default_rng(20261208)
# 随机完全积性 f 在素数上的值
fp = rng.choice(np.array([-1,1],dtype=np.int8), size=NMAX+1)
def analyse(N):
    ps = np.nonzero(isprime[3:N-1])[0]+3
    n = (N - ps).astype(np.int64)
    m = len(n)
    cur = n.copy(); Om = np.zeros(m, np.int32); sqf = np.ones(m, bool); fval = np.ones(m, np.int64)
    last = np.zeros(m, np.int64); P1 = spf[n].astype(np.int64)
    qs=[]; ids=[]
    active = cur>1
    while active.any():
        a = np.nonzero(active)[0]
        p = spf[cur[a]].astype(np.int64)
        rep = (p==last[a]); sqf[a[rep]] = False
        new = ~rep; qs.append(p[new]); ids.append(a[new])
        Om[a]+=1; fval[a]*=fp[p]; last[a]=p; cur[a]//=p
        active = cur>1
    qs=np.concatenate(qs); ids=np.concatenate(ids)
    lam = np.where(Om%2==0,1,-1).astype(np.float64)
    mu = np.where(sqf, lam, 0.0)
    nprime = (Om==1)
    S = 2*C2
    for p in range(3, int(N**0.5)+2):
        if N%p==0 and isprime[p]: S *= (p-1)/(p-2)
    # 完整处理大于根号的素因子
    tmp=N
    for p in [2]+list(range(3,int(N**0.5)+2,2)):
        while tmp%p==0: tmp//=p
    if tmp>2 and isprime[tmp] and tmp>int(N**0.5)+1: S *= (tmp-1)/(tmp-2)
    L = math.log(N); U = S*N/L**2; piN = m
    r_true = nprime.sum()
    def rough(k): return P1 > N**(1.0/k)
    ar = rng.choice(np.array([-1.,1.]), size=m)
    advs = {}
    advs['nu'] = lam.copy()
    for k in [3,4,5,6,8,10,14,20]:
        advs[f'nu_k{k}'] = lam*rough(k)
    r3 = rough(3)
    advs['w_bal'] = np.where(r3 & nprime, -1.0, 0.0) + np.where(r3 & (Om==2), 1/math.log(2), 0.0)
    for k in [3,5,10]:
        advs[f'Af_k{k}'] = fval.astype(float)*rough(k)
        advs[f'Ar_k{k}'] = ar*rough(k)
    sq = math.sqrt(N); t3 = N**(1/3); t10 = N**0.1
    bandL = (qs>t3)&(qs<=sq); bandM=(qs>t10)&(qs<=t3); bandS=(qs<=t10)
    out = dict(N=N, U=U, pi=piN, r_over_U=r_true/U)
    for name,g in advs.items():
        w = 1+g
        res = {}
        res['r_w/U'] = float((w*nprime).sum()/U)
        res['D1/U'] = float(g.sum()/U)
        res['Dmu/pi'] = float((g*mu).sum()/piN)
        res['Kern3/U'] = float(((w*lam)*r3).sum()/U)
        for bn,bm in [('L',bandL),('M',bandM),('S',bandS)]:
            qq = qs[bm]; vv = g[ids[bm]]
            uq, inv = np.unique(qq, return_inverse=True)
            T = np.bincount(inv, weights=vv, minlength=len(uq))
            res[f'BV{bn}_signed/U'] = float(T.sum()/U)
            res[f'BV{bn}_abs/U'] = float(np.abs(T).sum()/U)
        out[name]=res
    return out
allres=[]
for N in HELD_OUT:
    o=analyse(N); allres.append(o)
    print('N=',N,'U=%.1f'%o['U'],'r/U=%.3f'%o['r_over_U'], flush=True)
json.dump(allres, open(sys.argv[1] if len(sys.argv)>1 else 'bv_large_prime_out.json','w'), indent=1)
