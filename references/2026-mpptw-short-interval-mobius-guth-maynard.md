# Higher order uniformity of the primes and cancellation of the Möbius function in shorter intervals（含姊妹篇 Pliego–Wang 2610.11487 短区间线性相位 Möbius 相消）

Kaisa Matomäki, Mayank Pandey, Javier Pliego, Joni Teräväinen, Mengdi Wang（姊妹篇：Javier Pliego, Mengdi Wang）

arXiv:2610.09567v1（2026-10-07，预印本，未审）；姊妹篇 arXiv:2610.11487v1（2026-10-08，预印本，未审）

https://arxiv.org/abs/2610.09567 ; https://arxiv.org/abs/2610.11487

原文全读（HTML 完整文本核对全部定理编号、指数与证明链）

## 结论（原文精确陈述）

### 1. Matomäki–Pandey–Pliego–Teräväinen–Wang（`arXiv:2610.09567v1`）
- **Theorem 1.1（$\Lambda$ 的高阶 Gowers 一致性）**：对任意整数 $s\ge 1$、$\varepsilon>0$，一致于 $X\ge 3$ 与 **$X^{3/5+\varepsilon}\le H\le X$**，有 $\|\Lambda-\Lambda_X^\sharp\|_{U^s(X,X+H]}=o_{s,\varepsilon}(1)$（将 MSTT `2204.03754` 的 $5/8$ 推进至 $3/5$）。
- **Theorem 1.2（幂零序列不相消）**：对固定阶 $d$、维数 $D$、复杂度 $\le 1/\delta$ 的滤波幂零流形 $G/\Gamma$ 及 Lipschitz 范数 $\le 1/\delta$ 的 $F$，在 $X^{3/5+\varepsilon}\le H\le X^{1-\varepsilon}$ 上，对任意 $A>0$ 有 $\sup_g |\sum_{X<n\le X+H} f(n)\overline{F(g(n)\Gamma)}|^* \ll_{A,\varepsilon,d,D} \delta^{-O_{d,D}(1)} H (\log X)^{-A}$（$f\in\{\mu,\Lambda-\Lambda_X^\sharp\}$）。
- **Corollary 1.3（多项式相位）**：在 $X^{3/5+\varepsilon}\le H\le X^{1-\varepsilon}$ 上，$\deg P\le d$ 时 $|\sum_{X<n\le X+H}\mu(n)e(P(n))|\ll_{A,d,\varepsilon} H(\log X)^{-A}$，且 $\Lambda$ 在非主弧条件下同理。
- **Theorem 1.4（无扭短区间 Möbius 和）**：一致于 **$X^{19/35+\varepsilon}\le H\le X$**（$19/35\approx 0.54286$，将 Matomäki–Teräväinen `1911.09076` 的 $11/20=0.55$ 推进至 $19/35$），有
  $$\left|\sum_{X<n\le X+H}\mu(n)\right|\ll_\varepsilon \frac{H}{\log^{1/3-\varepsilon}X}.$$
- **Theorems 1.5–1.7（乘性函数与几乎素数）**：在同样范围 $X^{19/35+\varepsilon}\le H\le X$ 下，给出两平方和计数 $N_0(X+H)-N_0(X)$（误差 $H(\log X)^{-2/3+\varepsilon}$）、$k\ge 5$ 阶除数函数 $d_k$ 渐近式，以及 $E_2$ 几乎素数（$n=p_1p_2$）计数 $\frac{H\log\log X}{\log X}+O(\frac{H\log\log\log X}{\log X})$。
- **Theorem 1.8（短区间线性素数方程）**：在 $X^{3/5+\varepsilon}\le H\le X^{1-\varepsilon}$ 上，对两两线性无关仿射型系统 $\Psi=(\psi_1,\dots,\psi_t)$，给出局部到整体渐近公式 $\sum_{\mathbf{n}\in K\cap\mathbb{Z}^d}\prod_{i=1}^t\Lambda(\psi_i(\mathbf{n}))=\beta_\infty\prod_p\beta_p+o(H^d)$。

### 2. Pliego–Wang（`arXiv:2610.11487v1`）
- **Theorem 1.1（短区间线性相位 Möbius 一致相消）**：当 **$x^{0.58+\varepsilon}\le H\le x$**（$0.58=29/50$）时，一致于一切 $\alpha\in\mathbb{R}$，有
  $$\left|\sum_{x<n\le x+H}\mu(n)e(n\alpha)\right|\ll H(\log x)^{-1/3+\varepsilon}$$
  （打破 Matomäki–Teräväinen 2023 与 Zhan 1991 的 $3/5$ 障碍）。
- **Theorem 1.2（高度无理频率的任意多对数省）**：在 $x^{0.58+\varepsilon}\le H\le x$ 上，对任意 $A\ge 1$，除非存在 $1\le q\ll(\log x)^{O_A(1)}$ 使 $\|q\alpha\|\ll x(\log x)^{O_A(1)}/H^2$，否则 $\Lambda$ 与 $\mu$ 的短区间线性相位和均 $\le H(\log x)^{-A}$。
- **Theorem 1.3 & Corollary 1.4（条件短区间三元哥德巴赫）**：假设 $q'\le(\log T)^{O(1)}$ 下短区间一阶矩 $\sum_{\chi\bmod q'}\int_T^{T+T^{25/42}}|L(\frac12+it,\chi)|dt\ll T^{25/42+\varepsilon}$，则对大奇数 $N$ 与 $H\ge N^{0.58+\varepsilon}$，三素数表示数 $\mathcal{R}(N,H)=3\mathfrak{S}(N)H^2(\log N)^{-3}+O(H^2(\log N)^{-4})$。

## 机制（借了什么结构 / 用了什么非筛信息）

两文共享并发展了**“组合分解 → 三线性 Dirichlet 多项式均值 → 分段线性正性检验＋Guth–Maynard 大值估计”**通用引擎：
1. **大值估计库（MPPTW Def 2.2 & Lemma 2.3；PW Theorem 2.4）**：将 Halász–Montgomery–Huxley、**Guth–Maynard**（Ann. Math. 2026，`2405.20552`）及其带特征推广 **Chen–Gupta–Li**（`2507.08296`）合并为统一分段线性指数函数 $\mathcal{K}(\beta,\nu;\tau)$，辅以高次幂提升 $A(s)^k$ 及光滑区间因子的四阶矩（MPPTW Lemma 2.3(ii)）与 Jutila–Motohashi＋Kim–Sarnak 谱四阶矩（PW Lemma 2.3，$q^{71/96}T^{2/3}$）。
2. **一维分段线性正性归约（MPPTW Lemma 3.1 & Prop 3.2）**：在 $T=X^\tau$（**严格要求 $\tau\in(0,1/2)$**）、$J\ge 3$ 个长度和为 $\sum_{j=1}^J\beta_j=1$ 的因子且存在至少一个逐点省多对数因子 $A_{j_0}$ 的前提下，将 $\int_{\mathcal{T}}|A_1\cdots A_J(\frac12+it)|dt\ll X^{1/2}(\log X)^{-A}$ 严格归约为一维分段线性函数正性 $\sum_{j=1}^J P_j(t)>t+\varepsilon^{10}$（$\forall t\in[0,\tau]$），其中 $P_j(t)=\inf\{\beta_j\nu:H_j(\nu)\ge t\}$。
3. **两类核心三线性估计与极限点**：
   - **Heath-Brown–Iwaniec 型（MPPTW Lemma 4.1–4.2）**：$\tau_1=16/35-\varepsilon$（$H=X^{19/35+\varepsilon}$），要求 $a_1$ 为光滑区间特征因子；极限点为 $(\frac15,\frac25,\frac25)$（5 个 $X^{1/5}$ 因子在 $5/7$-线，Remark 4.3）。外层依赖 **Ramaré 身份**（式 (7.2)）抽小素因子 $p\in(\exp(\log^{2/3+\eta_0}X), X^{1/(\log\log X)^2}]$。
   - **Baker–Harman–Pintz 型（MPPTW Lemma 5.1–5.2）**：$\tau\le 2/5-\varepsilon$（$H=X^{3/5+\varepsilon}$），覆盖三角形 $\mathfrak{T}_\triangle=\operatorname{conv}\{(\frac{7}{15},\frac{4}{15},\frac{4}{15}),(\frac12,\frac14,\frac14),(\frac12,\frac15,\frac{3}{10})\}$；极限点为 $(\frac12,\frac14,\frac14)$（4 个 $X^{1/4}$ 因子在 $7/10$-线，Remark 5.4）。
   - **Pliego–Wang Type III（PW Sec 5, 8, 9）**：先做 Heath-Brown 分解再按因子长度选 Dirichlet 逼近 $Q$，结合分体制平稳相积分（Prop 5.1 & 5.4）将 $e(n\alpha)$ 化为带特征的 Dirichlet 多项式均值，靠 Type III（Lemma 8.1，用 PW Thm 2.4 带特征 Guth–Maynard 界，要求 $q\le N^{6/5}$）突破 $(\frac15,\frac15,\frac15,\frac15,\frac15)$ 障碍至 $2\theta-1>4/25\iff\theta>29/50=0.58$。

## 对我们的意义（哪条路线、哪道闸门、能否迁移到 $N-p$）

- **结论：无法迁移至单固定偶数 $N$ 强哥德巴赫破奇偶**（详见 N6 报告）：
  1. **频带维数与 $\tau<1/2$ 前提彻底失配**：短区间 Perron 积分对应连续 $t$-侧长度 $T=X/H\ll X^{16/35}<X^{1/2}$（Prop 3.2 显式要求 $\tau<1/2$）；而单 $N$ 反射 $\sum_{p<N}\Lambda(p)\mu(N-p)$ 在乘性特征侧为模 $q=N$ 的离散平均（族规模 $\varphi(N)\asymp N^{1-o(1)}$，等效 $\tau=1$），不仅全面超出 PW Theorem 2.4 的 $q\le M^{6/5}$ 与 $M\ge (qU)^{2/3}$ 适用区间，更因典型 90% 特征呈圆高斯分布（对照 `DEAD-f3a-magnitude-and-vaughan-block`）而无稀疏大值可省。
  2. **$L^\infty$ 线性相位相消救不了二元次弧**：全区间上 Davenport（1937）早已给出 $\sup_\alpha|\sum_{n\le N}\mu(n)e(n\alpha)|\ll_A N(\log N)^{-A}$，但二元积分 $\int_{\mathfrak{m}}S_\Lambda(\alpha)S_\mu(\alpha)e(-N\alpha)d\alpha$ 只有两项（PW Corollary 1.4 能用上 $\sup_\alpha$ 仅因三元有三项 $\sup|S_1|\cdot\|S_2\|_2\|S_3\|_2$），对二元丢弃相位 $e(-N\alpha)$ 后无论 $L^2\times L^2$ 还是 $L^\infty\times L^1$（即便白送幂省 $\sup|S_\mu|\ll N^{1/2+\varepsilon}$）都被 $\int_{\mathfrak{m}}|S_\Lambda||S_\mu|d\alpha\gg N\sqrt{\log N}$ 锁死，远超主项 $N/\log N$。
  3. **纯双因子平衡半素数 `II_roughP2` 结构上不可入三线性域**：`nu_rough_bal` 的 100% 奇偶偏置落于 $N^{1/3}$-粗糙 $P_2$（$p_1\asymp p_2\asymp N^{1/2}$，无第三因子、无 Ramaré 小素因子）。代入 MPPTW 分段线性函数 $J=2,(\frac12,\frac12,0)$，由式 (8.5) 得 $P_{1/2,\tau}(t)+P_{1/2,\tau}(t)-t\equiv 0$（正性余量恒零）；若强行在模 $N$ 特征侧作三线性模长界，则落入 **K2 符号对称**与 `F3a-B3` 的单块 $\Theta(N/\sqrt{\log N})$ 锁死。

## 我们的评估与证据等级

- **原文定理、参数与极限点**：文献（预印本未审，原文 HTML 全读逐项校对）。
- **不可迁移至单 $N$ 强哥猜与 `II_roughP2` 退化**：纸面严格＋留出集 $N\in\{1002,2310,10002,30030\}$ 全 8 模型数值验证（`n6_mpptw_sawin_rstar_check.py`）。

- [N6-2026前沿GuthMaynard三线性正性与SawinShusterman短迹假设R星边界-20261206.md](<../notes/methods/N6-2026前沿GuthMaynard三线性正性与SawinShusterman短迹假设R星边界.md>)

## 变更

- 2026-12-06：首次建卡（N6 方向拉取 `2610.09567v1` 与 `2610.11487v1` 原文 HTML 精读后撰写）。
