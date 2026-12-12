# E1: 随机定向对手 vs ν 对手：各类统计量偏差（numpy, int64 安全：只用 float64 权重）
import numpy as np, sys, json, time
t0=time.time()
N=int(sys.argv[1]) if len(sys.argv)>1 else 2_000_000
rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 1)
M=N+200
# 最小素因子筛 -> Omega 奇偶 -> lambda
spf=np.zeros(M+1,dtype=np.int64)
for p in range(2,int(M**0.5)+1):
    if spf[p]==0:
        blk=spf[p*p::p]; blk[blk==0]=p
isP=(spf==0); isP[:2]=False
spf[isP]=np.arange(M+1)[isP]
Om=np.zeros(M+1,dtype=np.int64)
n=np.arange(M+1)
# Omega 用迭代除 spf
rem=n.copy(); rem[0]=1
cnt=np.zeros(M+1,dtype=np.int64)
active=rem>1
while active.any():
    idx=np.nonzero(active)[0]
    rem[idx]//=spf[rem[idx]]
    cnt[idx]+=1
    active=rem>1
lam=np.where(cnt%2==0,1.0,-1.0); lam[0]=0
L=np.where(isP,np.log(np.maximum(n,2)),0.0)  # Λ 只取素数（此处不计高次素数幂）
Lt=L[:N+1].copy()
refl=Lt[::-1]           # refl[n]=L[N-n]
G=(Lt>0)&(refl>0)
# 对手
nu=Lt*(1+lam[:N+1][::-1])          # Λ(n)(1+λ(N-n))
eps=np.zeros(N+1)
idxG=np.nonzero(G)[0]; half=idxG[idxG<N//2]
s=rng.choice([-1.0,1.0],size=half.size)
eps[half]=s; eps[N-half]=-s
if N%2==0 and G[N//2]: eps[N//2]=0  # N/2 素数时该点无法定向（N=2p，只有 p=N/2）
rnd=Lt*(1+eps)
advs={'true':Lt,'nu':nu,'rand':rnd}
out={'N':N}
def r_of(a,K): return float(np.dot(a[1:K],a[1:K][::-1])) if K<=N else None
for k,a in advs.items(): out['r(N)_'+k]=float(np.dot(a,a[::-1]))
# 1 Type I（p 侧）：模 q<=100 剩余类；（反射侧）d|N-n, d<=sqrt N
def typeI(a):
    zmax=0;relmax=0
    for q in range(2,101):
        for b in range(q):
            t=Lt[b::q].sum()
            if t<1e3: continue
            dv=a[b::q].sum()-t; z=abs(dv)/np.sqrt((Lt[b::q]**2).sum()); zmax=max(zmax,z); relmax=max(relmax,abs(dv)/t)
    zr=0;rr=0
    for d in range(2,int(N**0.5)+1):
        sl=slice(N%d,N+1,d); t=Lt[sl].sum()
        if t<1e3: continue
        dv=a[sl].sum()-t; zr=max(zr,abs(dv)/np.sqrt((Lt[sl]**2).sum())); rr=max(rr,abs(dv)/t)
    return dict(AP_zmax=zmax,AP_relmax=relmax,refl_zmax=zr,refl_relmax=rr)
for k in ['nu','rand']: out['typeI_'+k]=typeI(advs[k])
# 2 指数和（全频点 FFT）
F=1<<int(np.ceil(np.log2(N+1)))
St=np.fft.rfft(Lt,F)
for k in ['nu','rand']:
    Sa=np.fft.rfft(advs[k],F); out['expsum_maxdev/N_'+k]=float(np.abs(Sa-St).max()/N)
# 3 r(N') 多 N
for k in ['nu','rand']:
    devs=[]
    for h in range(-40,41,2):
        if h==0: continue
        Np=N+h; a=advs[k];
        # 截到 [1,Np-1] 且 Np-n<=N
        lo=max(1,Np-N); hi=min(N,Np-1)
        x=np.arange(lo,hi+1)
        rt=float(np.dot(Lt[x],Lt[Np-x])); ra=float(np.dot(a[x],a[Np-x]))
        devs.append(ra/rt-1)
    out['multiN_rel_'+k]=[float(np.min(devs)),float(np.max(devs))]
# 4 对角：Σa^2/ΣΛ^2
for k in ['nu','rand']: out['diag_ratio_'+k]=float((advs[k]**2).sum()/(Lt**2).sum())
out['|G|/pi']=float(G.sum()/isP[:N+1].sum())
# 5 Chen 型：外部系数版 Σ_{p1p2} a(N-p1p2) 与自洽版 Σ a(p1)a(p2)a(N-p1p2)/(log p1 log p2)
z=N**0.25
ps=np.nonzero(isP[:N+1])[0]
p1s=ps[(ps>z)&(ps<=N**0.5)]
def chen(a,selfc):
    tot=0.0
    for p1 in p1s:
        p2=ps[(ps>=p1)&(ps<=N//p1)]
        m=p1*p2; m=m[m<N]; p2=p2[:m.size]
        v=a[N-m]
        if selfc: v=v*(a[p1]/np.log(p1))*(a[p2]/np.log(p2))
        tot+=v.sum()
    return tot
for selfc in [False,True]:
    ct=chen(Lt,selfc)
    for k in ['nu','rand']: out[('chen_self_' if selfc else 'chen_ext_')+k]=float(chen(advs[k],selfc)/ct)
# 6 λ⊗λ 双线性（反射序列）：m~M,k~K, M=K=sqrt N 附近
def bil(a,al,be,Mlo,Mhi):
    tot=0.0
    for m in range(Mlo,Mhi):
        k=np.arange(max(1,(N//2)//m),N//m+1); x=N-m*k; ok=x>=1
        tot+=al[m]*(be[k[ok]]*a[x[ok]]).sum()
    return tot
lo,hi=int(N**0.5/2),int(N**0.5)
one=np.ones(M+1)
for nm,(al,be) in {'1x1':(one,one),'lamxlam':(lam,lam),'LamxLam':(np.where(isP,1.0,0),np.where(isP,1.0,0))}.items():
    bt=bil(Lt,al,be,lo,hi); main=bil(Lt,one,one,lo,hi)
    for k in ['nu','rand']: out['bil_'+nm+'_'+k]=float((bil(advs[k],al,be,lo,hi)-bt)/main)
out['sec']=time.time()-t0
print(json.dumps(out,indent=1))
