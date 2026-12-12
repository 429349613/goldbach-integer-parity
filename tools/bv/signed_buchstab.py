import numpy as np, math
h=1e-4; U=40.0; n=int(U/h)+1
u=np.linspace(0,U,n)
sig=np.zeros(n); om=np.zeros(n)
i1=int(round(1/h)); i2=int(round(2/h))
sig[i1+1:i2+1]=-1/u[i1+1:i2+1]; om[i1+1:i2+1]=1/u[i1+1:i2+1]
cs=np.zeros(n); co=np.zeros(n)  # cumulative integrals from 1
for i in range(i1+1,n):
    cs[i]=cs[i-1]+0.5*h*(sig[i]+sig[i-1]); co[i]=co[i-1]+0.5*h*(om[i]+om[i-1])
    if i>i2:
        j=i-i1
        sig[i]=(-1-cs[j])/u[i]; om[i]=(1+co[j])/u[i]
        cs[i]=cs[i-1]+0.5*h*(sig[i]+sig[i-1]); co[i]=co[i-1]+0.5*h*(om[i]+om[i-1])
def S(x): return np.interp(x,u,sig)
def O(x): return np.interp(x,u,om)
print("k  D1=k*sig(k)  BV_L=k*int_{1/3}^{1/2}-sig(k(1-t))dt/t  BV_all(q>z)  mean_lambda_rough(k)=sig/om")
for k in [3,4,5,6,8,10,12,15,20,25,30]:
    t=np.linspace(1/3,0.5,20001); BVL=k*np.trapezoid(-S(k*(1-t))/t,t)
    t2=np.linspace(1/k,0.5,40001); BVA=k*np.trapezoid(-S(k*(1-t2))/t2,t2)
    print(k, "%.3e"%(k*S(k)), "%.3e"%BVL, "%.3e"%BVA, "%.3e"%(S(k)/O(k)))
