# 不破奇偶路线的水平需求：分别估计 M 下界（线性下筛，z=N^{1/5}）与换筛 T3 上界（F(2θ)）
from mpmath import mp, mpf, log, quad, euler, exp
mp.dps = 25
eg = exp(euler)
def f(s):
    s = mpf(s)
    if s <= 2: return mpf(0)
    if s <= 4: return 2*eg*log(s-1)/s
    if s <= 6:
        inner = lambda t: quad(lambda u: log(u-1)/u, [2, t-1])/t
        return 2*eg/s*(log(s-1) + quad(inner, [3, s-1]))
    raise ValueError
r_true = mpf('0.144657013683557')   # 真实模型 T3/M
Mtrue = mpf('1.87151489422819')     # 真实模型 M/U
print("theta  M_low/U  T3_up/U  ratio")
for th in ['0.5','0.5708','0.5833','0.598','0.617','0.7','0.8','0.9','0.95','1.0']:
    th = mpf(th)
    fl = f(5*th)
    ratio = (2/th)*r_true/fl
    print(f"{float(th):.4f}  {float(fl*Mtrue):.4f}  {float((2/th)*r_true*Mtrue):.4f}  {float(ratio):.4f}")
# 所需 theta：ratio=0.3
lo, hi = mpf('0.9'), mpf('1.0')
for _ in range(60):
    mid = (lo+hi)/2
    if (2/mid)*r_true/f(5*mid) > mpf('0.3'): lo = mid
    else: hi = mid
print("ratio<=0.3 需 theta >=", float(hi), " ; f(5)=", float(f(5)))
