# Reichardt 的双阈值构造与反射行的补偿容量

2026-12-12。核读 [Hexagon 2612.01296v1](https://hexagonmath.org/2612.01296v1) 全部九页，包括附录。关联 SV-06、SV-42、ML-26、OT-22、[IP-18](2026-12-12-signed-divisors.md)。下文将外部预印本、纸面复核和本地有限计算分开。

## 对固定偶数可直接做的检验

固定充分大偶数 $N$，在 $N/4\le m\le3N/4$、$N-m$ 为素数、$m$ 平方自由的集合上取非负权 $a_m$。设
\[
 C_d=\sum_{d\mid m}a_m,\qquad H_d=\sum_{d\mid m}a_m\mu(m),\qquad O_d=(C_d-H_d)/2.
\]
这里 $O_d$ 只数奇数个因子的项。令 $R=\{m:P^-(m)>N^{1/5}\}$。在 $R$ 内奇数层只有素数和三因子数，原质量分别记作 $G,T$，三因子中最大因子 $\le\sqrt N$ 的原质量记作 $T_*$。

**有限容量判据。** 只允许在 $R$ 内重配，要求 $0\le b_m\le K a_m$，$K\ge1$，$C_1,H_1$ 保持不变，且删尽素数质量。可行当且仅当
\[
 G\le(K-1)T.
\]
必要性来自 $O_1$ 守恒。充分性可将三因子项全乘 $1+G/T$，其余合数不动，素数清零。$T=0$ 时只能有 $G=0$。所有含不超过 $N^{1/5}$ 的素因子的模数上，两类整除行都自动保持。

**扩大标记范围时的代价。** 记 $\Delta$ 为新值减旧值。无论偶数层如何在允许范围内调整，每个三因子数恰有两个或三个不超过 $\sqrt N$ 的素因子，中央素数均大于 $\sqrt N$。因此
\[
 \sum_{r\le\sqrt N,\ r\text{ 素}}\Delta O_r=2G+\Delta T_*\ge2G-T_*,
 \qquad
 \sum_{r\le\sqrt N,\ r\text{ 素}}(|\Delta C_r|+|\Delta H_r|)
 \ge 2\max(0,2G-T_*).
\]
这给出了检查某个补偿模型时可直接复算的必要条件。它比较同一支撑上的两行，含真实 $G$，不能倒推 $G>0$。允许改动非粗糙层、添加新支撑、只测更小范围的带符号行都会改变问题。IP-18 使用两个子集，未要求重配权相对某一个子集有界。

以中央全体候选、单位权及 $N=20136$ 为例，$G=328,\ T=T_*=32$。相对上限至少为 $45/4$ 才能在限定范围内删尽素数并保住两项总量，标记行代价至少为 1248。这个例子只演示公式。已用最小素因子筛与逐个试除核对 $G,T$，试除另核对 $T_*$。以下为可复算的独立整数枚举，无拟合及外推。

```python
from math import isqrt

def factors(m):
    out = []
    for d in range(2, isqrt(m)+1):
        while m % d == 0:
            out.append(d)
            m //= d
        if m == 1:
            break
    if m > 1:
        out.append(m)
    return out

n = 20136
rows = [factors(i) for i in range(n//4, 3*n//4+1) if len(factors(n-i)) == 1]
rough = [p for p in rows if len(set(p)) == len(p) and p[0]**5 > n]
triples = [p for p in rough if len(p) == 3]
assert (sum(len(p) == 1 for p in rough), len(triples),
        sum(p[-1]**2 <= n for p in triples)) == (328, 32, 32)
```

## 论文复核

[Ford 2005，arXiv math/0401215v1，第 3–4 页](https://arxiv.org/pdf/math/0401215#page=3) 区分全局偏差和 Hooley 的模数绝对和。原文关于定理 1 序列的两处说法若包含 $d=1$ 确有冲突，Reichardt 不依赖该处。令 $x$ 为截断，$a_m$ 为一个固定无限序列。文中 $R(\nu)$ 要求所有 $B>0$ 下
\[
 \sum_{d\le x^\nu}|C_d-x/d|\ll_{\nu,B} x(\log x)^{-B},
 \qquad H(D,\eta)\ \text{指}\ \sum_{d\le D}|H_d|\le\eta(x).
\]
此处 $C_d,H_d$ 改为全前缀 $m\le x$，允许非平方自由项。

- [A、A′，第 2–5 页](https://hexagonmath.org/pdf/2612.01296v1#page=2)。在倍增块 $(X,2X]$ 上写 $\ell=\log\log X$，$R_i$ 为最小素因子超过 $y_i$ 的集合，$y_1=X^{1/\ell}$、$y_2=X^{1/(3\ell)}$。A′ 取 $1+\lambda(1_{R_1}-\beta 1_{R_2\setminus R_1})$，其中 $V(y)=\prod_{p\le y}(1-1/p)$，$\beta=V(y_1)/(V(y_2)-V(y_1))$。Mertens 给出 $\beta\to1/2$。$\mu\lambda=\mu^2$ 使两个平方自由主项相消。$X>\sqrt x$ 时 $1<d\le x^{1/(7\log\log x)}$ 的倍数看不到扰动，小块总成本为 $O(\sqrt{x}\log x)$。对基准 $\mu$ 用互素卷积及 Rankin 截尾。A 的单阈值没有这种保护，$d=2$ 即可看出。两者均宣称一个有界非负序列同时满足所有固定 $\nu<1$ 的 $R(\nu)$ 且在充分大素数处为零。
- [A″，第 7 页](https://hexagonmath.org/pdf/2612.01296v1#page=7)。$\ell$ 改为 $u(X)$，要求 $u$ 非减、$u(x^{1/4})\ge u(x)/2$、$u(x)\le(\log\log x)^2$ 及 $u\log u/\log\log x\to\infty$。带号范围为 $x^{1/(7u(x))}$，误差允许任意固定对数幂节省。核对 [Ford 2023 讲义，定理 3.6(a)(b)](https://ford126.web.illinois.edu/sieve2023.pdf#page=38)，误差指数的首项为 $-s\log s$，在 $s\gg_\nu u$ 足够。只用 $e^{-s}$ 不足。未见此处需要统一于趋近 1 的 $\nu$。
- [B，第 5–7 页](https://hexagonmath.org/pdf/2612.01296v1#page=5)。在 $0\le a_m\le2$ 和所有固定 $\nu<1$ 的 $R(\nu)$ 下，再有某个固定 $0<\alpha<1$ 的 $H(x^\alpha,o(x/\log x))$，得到 $\sum a_m\Lambda(m)\sim x$。[Tao 2016，§2 定理 1 后的单纯形推论与备注 4](https://terrytao.wordpress.com/2016/07/17/notes-on-the-bombieri-asymptotic-sieve/) 确实需要全范围分布。第 $r$ 层相对基准的系数为奇数层 $\delta_x-1$、偶数层 $1-\delta_x$，乘 $(-1)^r$ 后同号。固定 $U>1$ 应比较 $\sum_{P^-(m)>x^{1/U}}\mu(m)(a_m-1)$，不能丢掉基准。取边界薄层时只需在 $t_1\ge1/(2U)$ 上截取相等坐标附近，避免单纯形靠零处的奇异测度。$m=1$ 的例外贡献有界。
- [B′，第 8 页](https://hexagonmath.org/pdf/2612.01296v1#page=8)。结论仅为依赖序列的慢增长函数 $u_a$ 存在。逐层最大误差相加可能多一个 $U$。可把固定整数 $U$ 下各层最终比较式的最大归一化余项记作 $\epsilon_U$，对角选取 $U_a\to\infty$，使 $U_a\le\log x$ 且 $\max_{2\le U\le U_a}\epsilon_U\le U_a^{-2}$。再选整数 $u_a$ 满足 $U=u_a\lceil2\log u_a\rceil\le U_a$，总误差至多 $1/U_a$。这样可补足文中简写，无法得到统一有效速率。附录仅报告构造恒等式的 Lean 形式化，没有覆盖分析估计。

## 能带回反射序列的一步

对任意非负有限行，取逐点上下筛 $S^\pm(m)=\sum_{d\mid m}w_d^\pm$ 夹住粗糙指示 $1_R$，$|w_d^\pm|\le1$，支撑 $d\le D$。置 $\Delta_S=\sum a_m(S^+-S^-)$。对任意实数 $\rho$，用两权中点即得
\[
 \left|\sum a_m(\mu(m)-\rho)1_R(m)\right|
 \le \sum_{d\le D}|H_d-\rho C_d|+\tfrac{1+|\rho|}{2}\Delta_S.
\]
若论文式输入以局部密度 $g_N(d)$ 为中心，取 $\rho=H_1/C_1$（$C_1>0$），右边第一项至多
$\sum|H_d-g_N(d)H_1|+|\rho|\sum|C_d-g_N(d)C_1|$。
这一步无需全范围分布。真实素数来源在互素模数上的自然密度为 $1/\varphi(d)$，加平方自由限制还须重算局部因子。带 $\log p$ 权的行无统一上界 2，且随 $N$ 改变。仅有普通半水平无法引用 B 的单参数形状律；若取 $D=N^{1/2}$、筛到 $N^{1/3}$，$s=3/2$ 也不满足上述基本引理的参数要求。

核对日期 2026-12-12。已检索 Hexagon 与 arXiv 的相关工作、修订与撤回，Reichardt 版本页当时仅列 v1，未见勘误。未重放外部 Lean。AI4S 与[研究台下界筛权障碍](https://www.goldbach.tech/api/v1/tasks/L-goldbach-explore-parity-adversary-goldbach-weighted-obstruction) 已只读对照，主站 proved，列一项依赖、无导入，与本地快照一致。该题约束合数上非正的筛权；这里的容量比较使用非负行，不能以该题代替所需分布估计。
