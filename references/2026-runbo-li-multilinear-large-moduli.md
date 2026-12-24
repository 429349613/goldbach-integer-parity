# Runbo Li（Hexagon:2612.01824v1）：多线性权大模算术级数素数分布

2026-12-15。核读 Runbo Li，[Hexagon:2612.01824v1](https://hexagonmath.org/2612.01824)（2026-12-13，39 页 [PDF](https://hexagonmath.org/pdf/2612.01824v1)），*Primes in arithmetic progressions to large moduli with multilinear weights*。核读了第 1–4 页（摘要、Theorem 1.1、Corollary 1.2、§1.3 与 Table 1 历史对照表）。无形式化声明，属无条件色散方法 + Kloosterman 和 / Harman 筛 / Heath-Brown 恒等式结果。

## 1. 主结果（对固定非零剩余类 $a$ 的因式分解大模平均分布）

对除数有界序列 $|\lambda_i(q)|\le\tau(q)^{B_0}$ 与因子模 $q=q_1\cdots q_n$（$q_i\le Q_i=x^{\theta_i}$），作者显著刷新了超越 $\sqrt{x}$ 的无条件平均分布水平（Theorem 1.1 及 §§10–14，Table 1，p. 4）：

| 权类型 | 旧记录 | 本文新指数 $\sup(\sum \theta_i)$ | 区域条件摘要 |
|---|---|---|---|
| 绝对值（任意权，$q_1q_2$） | $11/21\approx 0.5238$（Maynard） | **$10/19\approx 0.5263$**（Thm 1.1(I)） | $2\theta_1+\theta_2<1,\ 7\theta_1+12\theta_2<4,\ 17\theta_1+18\theta_2<9$ |
| 双线性权（非平衡 $q_1,q_2$） | $9/17\approx 0.5294$（Li 2026） | **$8/15\approx 0.5333$**（Thm 1.1(II)） | $2\theta_1+\theta_2<1,\ 16\theta_1+107\theta_2<41/2,\ \theta_1+\theta_2<8/15$ |
| 双线性权（B–H 平衡区） | $29/56\approx 0.5179$（BFI / Fouvry / BH） | **$473/896\approx 0.5279$**（Thm 1.1(III)） | $\theta_1<1/3,\ \theta_2<1/5,\ \theta_1+\theta_2<473/896$ |
| 双线性权（宽平衡区） | — | **$13/24\approx 0.5416$**（Thm 1.1(IV)） | $\theta_2<1/4,\ 6\theta_1+\theta_2<2$ |
| 三线性 / 四线性 / 五线性权 | $17/32\approx 0.5312$（Lichtman / Li） | **$73/127\approx 0.5748$ / $8693/14627\approx 0.5943$ / $872/1433\approx 0.6085$**（Thm 14.1） | 随 $k\to\infty$：Harman 仅双线性 $\to 4/7$，Harman 全 Type II $\to 7/12$，Heath-Brown $\to 5/8$ |

核心新技术输入：
- 利用 Lichtman 改进的显式谱指数 Deshouillers–Iwaniec 界（接 Kim–Sarnak $\vartheta=7/32$）优化 Fouvry、Iwaniec–Pomykała 与 Maynard 的 Type II 区间；
- 证明一条针对两因子均接近 $x^{1/2}$ 的新双线性 Type II 估计（§1.3，移除原先 Maynard 的 $Q^7R^{12}<x^4$ 瓶颈）及对应三线性 Type II 估计。

## 2. 对本地研究的适用范围与边界

- **直接可用方向**：可用于刷新需要“超过 $1/2$ 的因子模分布水平”的**陈氏筛 / 权筛 / 几乎素数下界常数**（例如双线性与三线性模权上的切分，对应本库 [2025-2026 双线性模权与均衡两素数模数](2025-2026-双线性模权与均衡两素数模数.md) 与 [Runbo Li Chen II](2026-runbo-li-chen-ii.md)）。
- **严格边界**：
  1. 全部定理均为**固定非零剩余类 $a$**（例如孪生素数固定移位 $a=2$）；应用于**随 $N$ 变化的 Goldbach 剩余类 $a=N$** 时，隐含常数对 $a$ 的依赖（特别是 $(q,N)=1$ 与 Kloosterman 和里 $N$ 的素因子）必须逐项重查，不能照搬。
  2. 即便将多线性分布推向 $5/8$，其本质仍是**无符号的素数算术级数分布**，本身不打破 Selberg 奇偶壁垒（无法由普通分布水平 $<1$ 直接推导出逐偶数 $1+1$）。
