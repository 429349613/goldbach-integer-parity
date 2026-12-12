# 中段充分条件在奇端点模型中的违背：有理证书与高精度数值
# 模型体积元 da db/(a b c)，c=1-a-b，1/5<=a<=b<=c；u=a+b 对应 log_N(rs)。
from fractions import Fraction as F
from mpmath import mp, mpf, log, quad

# 1) 严格有理部分（I 的区间取自 TripleOddEndpoint.lean 已核的级数界）
I_lo, I_hi = F(40609163349502, 10**14), F(40609163349503, 10**14)
# 低外带 L: a+b<=43/100。a in [1/5,43/200]，面积 = ∫(43/100-2a)da；被积函数 <= 1/((1/5)^2*(57/100))
a0, a1 = F(1,5), F(43,200)
areaL = (F(43,100)*a1 - a1**2) - (F(43,100)*a0 - a0**2)
supL = 1/(F(1,5)**2*F(57,100))
# 高外带 H: a+b>=13/20，b<=(1-a)/2 迫使 a>=3/10；a,b,c 均 >=3/10
areaH = F(1,2)*F(1,40)*F(1,80) + F(1,2)*(F(1,3)-F(13,40))*F(1,80)
supH = 1/F(3,10)**3
outer_hi = areaL*supL + areaH*supH
mid_lo = (I_lo - outer_hi)/(1+I_hi)
budget = F(257316,10**6)
print("areaL =",areaL,"areaH =",areaH)
print("outer volume <=",outer_hi,"=",float(outer_hi))
print("odd-model middle share >=",float(mid_lo)," budget",float(budget)," violated:",mid_lo>budget)
assert areaL == F(9,40000) and areaH == F(5,24000)
assert mid_lo > budget

# 2) 高精度数值（参考，非证书）
mp.dps = 30
A0 = mpf(1)/5
def inner(a, blo, bhi):
    if bhi <= blo: return mpf(0)
    L = 1-a
    return (log(bhi/(L-bhi)) - log(blo/(L-blo)))/(a*L)
def vol3(ulo, uhi):
    return quad(lambda a: inner(a, max(a, ulo-a), min((1-a)/2, uhi-a)), [A0, mpf(1)/3])
def vol4():
    def fa(a):
        def fb(b):
            L = 1-a-b
            return inner_c(a, b, L)
        return quad(fb, [a, (1-a)/3])
    return quad(fa, [A0, mpf(1)/4])
def inner_c(a, b, L):
    clo, chi = b, L/2
    if chi <= clo: return mpf(0)
    return (log(chi/(L-chi)) - log(clo/(L-clo)))/(a*b*L)
I1, I2, I3, I4 = mpf(1), log(4), vol3(0, 1), vol4()
Im = vol3(mpf('0.43'), mpf('0.65'))
print("I3 =", I3, " middle =", Im, " I4 =", I4)
print("真实模型: T3/M =", I3/(1+I2+I3+I4), " 中段 =", Im/(1+I2+I3+I4))
print("奇端点:   T3/M =", I3/(1+I3), " 中段 =", Im/(1+I3), " 两端 =", (I3-Im)/(1+I3))

# 3) 混合族 a(n)=1+c*lambda(n)：中段比 = (1-c)Im / [(1-c)(1+I3) + (1+c)(I2+I4)]
E = I2 + I4
B = mpf('0.257316')
# (1-c)Im = B[(1-c)(1+I3)+(1+c)E]  =>  (1-c)(Im - B(1+I3)) = B(1+c)E
k = (Im - B*(1+I3))/(B*E)        # (1+c)/(1-c) = k
cstar = (k-1)/(k+1)
lam = lambda c: ((1+c)*E - (1-c)*(1+I3))/((1+c)*E + (1-c)*(1+I3))
print("混合族临界 c* =", cstar, "；须 c>c*，即候选上 λ(N-p) 的平均 >", lam(cstar), "（真实模型平均", lam(0), "）")
# 4) 换筛线性上筛在水平 theta 的必要条件：3(1+I) >= 10 I/theta
print("单独换筛上筛所需水平 theta >=", 10*I3/(3*(1+I3)))
