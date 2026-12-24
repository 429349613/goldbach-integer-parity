# 固定偶数上的整片双标记相消

2026-12-24 · [半程权](../halfmark/README.md) · [四次矩](../reciprocal-moment/README.md) · [为什么尚缺正性](../whole-window/README.md)

设 \(X\) 为充分大的偶数，\(L=\log X,\ n=X-m,\ m\in I'\subset I=(X/3,2X/3)\)。记
\[
 Z(m)=\mu(m)U(m)=\mu^2(m)\sum_{q\mid m}\mu(q)\log_X^+(q/\sqrt m).
\]
把 \([Z,Z]\) 按 \(q\mid m,\ C\mid n,\ e=m/q,\ j=n/C\) 展开。令
\[
 v=1-\log_X q,\qquad u=1-\log_X C.
\]
它们与实际的 \(\log_X e,\log_X j\) 相差 \(O(1/L)\)。**长方体直接截取的是 \(v,u\)**，不以小量为由偷换硬端点。

## 主张

对任意固定紧含于
\[
 0<u,v<1/2,\qquad 4\min(u,v)+5\max(u,v)>4
\]
的闭矩形 \(\mathcal R\)，任意三个可移动的区间 \(I',\mathcal E,\mathcal J\)，以及任意 \(D_0>0\)，逐 \(X\) 有
\[
 \left|
 \sum_{\substack{m\in I'\cap\mathbb Z\\n=X-m}}\mu^2(m)\mu^2(n)
 \sum_{\substack{q\mid m,\ C\mid n\\(u,v)\in\mathcal R\\
               m/q\in\mathcal E,\ n/C\in\mathcal J}}
 \mu(q)\mu(C)\log_X^+(q/\sqrt m)\log_X^+(C/\sqrt n)
 \right|\ll_{\mathcal R,D_0} X L^{-D_0}.
\]
两端余因子的全部分解都包含在内。对全中央窗、无附加标记区间、两边均有正长度时，将每条路径分别取绝对值的总量为 \(\asymp_\mathcal R X L^2 X/\varphi(X)\)。这一正权对照没有按整数点合并路径。上述区域中每端都是合数。这条估计没有直接数到任何一对素数。

## 证明

1. [主项与原支撑](density.md)保留 \(q,C\)，精确处理平方筛、非单位目标、移动端点、共同因子与零频。零频对 \(\mu(q)\gamma(C)\) 由 PNT 支付，控制所需的是 \(\gamma\) 的原始除数幂界。
2. [全局分解](assembly.md)第 1 节选 \(\lambda\)，在原和拆出含自由因子的 \(W(C)\)。这是本页的短除数权，与全窗碰撞权无关。[剩余类型](split.md)按最短前缀和最大素因子分三支，每个非零项只计一次。有限 Fourier 展开只给出系数绝对值总和的对数次损失，不能把总频数当作对数次。
3. [自由因子](assembly.md)第 2、3 节用完整逆元和。[其余因子的非零频与坏整数](frequencies.md)用缓降粗糙度的四次矩，按原始质量支付异常光滑部。任意 \(X^{o(1)}\) 振幅只在有固定幂余量处可用。
4. [最后合并](assembly.md)第 4 节按矩形细分和反射归属闭合。沿对角线 \(u=v=4/9\) 两个剥离阈值相等，不能把这个等号放进本定理。原始两个特殊分项可延至本区域外，须保留[各自的大素因子条件](../reciprocal-moment/component.md)。

## 验证与用途

从仓根运行 `py -3.14 -I -B studies/double-mark/verify.py`。[标准库脚本](verify.py) · [输出](replay.txt)。用整数 \(170\le C\le500000\) 的缩放参数核对分解，21 组硬窗核对原支撑，28,986 次重排核对自由因子的相位。留出 \(C=2310,3003\) 的残差为 \(-2,-6\)，改动短除数端点使后者变为 \(-4\)。另核非对称点 \((u,v)=(.39,.49)\)。脚本验证有限代数，书面估计经本地独立反审，未形式化。

**保留的障碍。** 其余部分仍可能抵消 \(B_I\)。[置换反测](../whole-window/permutations.md)说明固定正比例未观察长度留下的自由度。[整数近反射表](../whole-window/joint.md)保留真实的素数指示及局部整除型，但允许改配。两者都不能代替 \(m+n=X\) 上的点态证明。
