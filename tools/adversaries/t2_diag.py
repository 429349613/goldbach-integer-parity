import numpy as np
from adv_gate import Ctx
from adv_gate_t2 import T2Data
ctx=Ctx(100004); td=T2Data(ctx,0.1); bands=td.t2g_bands(0.01)
touched=np.zeros(ctx.m,bool)
for b in bands: touched[b['ti']]=True
comp=~ctx.isG
print('G',ctx.G_true,'pi',ctx.m,'composite',comp.sum(),'touched',touched.sum(),'G touched',(touched&ctx.isG).sum())
U=comp&~touched
print('untouched composites',U.sum())
# 类型统计：n/P+(n)
from collections import Counter
c=Counter()
for i in np.nonzero(U)[0]:
    n=int(ctx.n[i]); q=max(ctx.fac[i]); c[n//q]+=1
print('untouched n = s*q, s 分布', sorted(c.items())[:15])
