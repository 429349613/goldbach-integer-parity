# yong Li（Hexagon:2612.02050v1）：固定偶数目标的余因子投影与加权 Vaughan 下界

2026-12-15。核读 yong Li，[Hexagon:2612.02050v1](https://hexagonmath.org/2612.02050)（2026-12-14，13 页 [PDF](https://hexagonmath.org/pdf/2612.02050v1)），*Cofactor projections for correlations of primes with almost primes*。核读了全文第 1–4 页（引言、Theorem 1、Theorem 2、Lemma 3、Lemma 4）。无形式化声明，无 GRH 假设（无条件结果）。

## 1. 精确设定与主定理

固定充分大偶数 $N$，$L=\log N$，$w(n)=\mathbf{1}_{n\text{ 素}}\log n$，$\mathfrak S=\mathfrak S(N)$ 为 Goldbach 奇异级数。对 $0<t<1/3$ 与 $j\in\{2,3\}$，取支集避开 $[0,t]$ 的 Lipschitz 函数 $f$，定义 2 或 3 个素因子（计重数、最小因子 $>N^t$）的加权 $B_{j,f}(n)$ 及其线性组合 $B$，主项密度为单形积分 $h(B)$。研究固定偶数偏差
\[
 E = E_N(B) = \frac{1}{N\mathfrak S}\sum_{1<n<N} B(n)w(N-n) - h(B).
\]
取 $0<v<1/2$，$U=N^v$，$X=N^{1-v}$。对每个非平凡余因子 $1\le r\le X$ 定义行相关与中心化残差（注意显式排除 $r=1$）：
\[
 Y(r) = \frac{r}{N\mathfrak S}\sum_{U<s<N/r}\Lambda(s)B(N-rs),\qquad
 b^*(r) = \frac{W(r)}{N}\sum_{1<n<N-rU}B(n),\qquad
 Z(r) = Y(r)-b^*(r),
\]
其中 $W(r)=\mathbf{1}_{(r,N)=1}\prod_{p\mid r,\,p>2}\frac{p-1}{p-2}$。令无 $L$ 归一化的调和平方和为 $V(\alpha,\beta)=\sum_{N^\alpha<r\le N^\beta}|Z(r)|^2/r$。

- **Theorem 1（局部化，p. 2）**：对任意固定 $0<a<b<1/2-v$，沿偶数 $N\to\infty$，
  \[
   V(a, 1/2+b) \ge 2(b-a)|E|^2 - o(1),\qquad
   V(a, 1-v) \ge (1-2v-2a)|E|^2 - o(1).
  \]
  在作者指定的加权 Vaughan 检验族中，若所有检验共用同一上截断 $N^{1/2+b}$，Cauchy–Schwarz 线性组合的最优系数为 $\log(1+2(b-a))$；允许不同检验停在不同上截断则升至最优系数 $2(b-a)$（Proposition 8）。
- **Theorem 2（素因子交换改进，p. 2）**：当 $0<a<v<1/4$，记 $\Delta=v-a$、$j_0=1/2-2v$、$K_0=2(\Delta+j_0)=1-2v-2a$、$R=4(\Delta^2 j_0+\Delta^3/3)$，在长区间上交换 $rs$ 中两个素因子构造与中心化行渐近正交的新检验，将下界系数严格提高到
  \[
   V(a, 1-v) \ge K_{\mathrm{split}}|E|^2 - o(1),\qquad K_{\mathrm{split}} = 2j_0 + \frac{(2\Delta)^2}{2\Delta - R} > K_0.
  \]
- **基础分布与行容量（pp. 3–4）**：Lemma 3 无条件证明 $B(n)$ 在算术级数中达到水平 $Q=\sqrt{N}L^{-C}$ 的 Bombieri–Vinogradov 型分布（误差 $O_A(NL^{-A})$，支持依赖模数的滑动截断 $y$）；Lemma 4 给出行容量上界 $\sum_{R_1<r\le R_2}(Y(r)^2+Z(r)^2)/r \ll 1+\log(R_2/R_1)$。

## 2. 与本地研究的关联及严格边界

- **高度贴合**：这是近期唯一一篇直接围绕**单个固定偶数 $N$**、将“$N=p+P_2/P_3$ 加权偏差 $|E|$”定量压成“非平凡余因子 $r\in(N^a, N^{1/2+b}]$ 上中心化行残差调和平方和 $V(\alpha,\beta)$ 下界”的短小精悍文章。其 $B_{2,f}-B_{2,g}+B_{3,f}$ 例子（剔除平衡半素数、保留 $2,3$ 因子组合）和本库 Z0002 / 反射分层直接呼应。
- **核心边界（作者 p. 1、p. 3 明确声明）**：Theorem 1 与 Theorem 2 给出的是**大偏差的必要条件**（若 $|E|$ 不趋零，则 $V(\alpha,\beta)$ 必须有正下界），**并未给出 $V(\alpha,\beta)=o(1)$ 的上界**，因而既不证明 $|E|\to 0$，也不证明二元哥德巴赫。要真正把 $|E|$ 压向零，仍须对 $r>N^{1/2}$ 一侧的 $Z(r)$ 均方建立独立上界——这正是固定目标 $N$ 上缺失的双线性/分散估计。
- **可直接复用的工具**：Lemma 3 带滑动端点 $y$ 的 $B_{j,f}$ 级数分布与可变截断加权 Vaughan 投影，可直接用于检视本库对 $B$、$D$ 层的对偶残差下界测试。
