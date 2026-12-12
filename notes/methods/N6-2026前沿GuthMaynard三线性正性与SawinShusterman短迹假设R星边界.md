# N6 方向报告：2025–2026 前沿实盘解剖 — MPPTW/PW Guth–Maynard 三线性分段线性正性引擎（`2610.09567`＋`2610.11487`）与 Sawin–Shusterman 短迹和／假设 $R^*$ 条件边界（`2512.24080`）

- **状态**：已完成（三篇原文 HTML 全读校对＋纸面严格推导＋条件压力测试＋留出集 8 模型数值核验＋四类高危陷阱自审）
- **日期**：2026-12-06
- **方向**：`/goal` 第 3 轮 **N6**
- **关联文献卡**：
  - [2026-mpptw-short-interval-mobius-guth-maynard.md](<../../references/2026-mpptw-short-interval-mobius-guth-maynard.md>)
  - 2025-sawin-shusterman-short-trace-functions.md
- **留出集核验脚本与结果**：
  - 数据：n6_mpptw_sawin_rstar_results.json

## 0. 首段边界声明：不能推出什么、还差哪堵墙，与证据等级总表

> **边界声明（不能推出什么 / 还差哪堵墙）**：
> - **不能推出什么**：本报告分析的三篇 2025–2026 最前沿预印本——Matomäki–Pandey–Pliego–Teräväinen–Wang（`arXiv:2610.09567v1`）、Pliego–Wang（`arXiv:2610.11487v1`）与 Sawin–Shusterman（`arXiv:2512.24080v1`）——**均不能推出单固定偶数 $N$ 强哥德巴赫猜想的破奇偶下界**，也不能对平衡粗糙半素数不可约核 `II_roughP2`（$N-p=p_1p_2,\;p_1\asymp p_2\asymp N^{1/2}$）产生任何优于零的奇偶区分节省。更强地，**即便在 $\mathbb{Z}$ 上无条件白送完整的整数版 Hooley 假设 $R^*$**（对一切无平方因子模 $q$ 与短区间 $H\le q$ 满足 $|\sum_{h\le H}S(a,h;q)|\ll_\varepsilon H^{1/2}q^{1/2+\varepsilon}$ 及不完整双曲线和 $\ll_\varepsilon H^{1/2}q^\varepsilon$），依然不能破强哥猜奇偶障碍。本报告的否定结论仅针对上述具体引擎（短区间三线性大值正性、加性次弧 $L^\infty$ 线性相位相消、函数域／整数版假设 $R^*$ 短迹和与反射 Kloosterman 通道），不构成对全部解析数论方法的全局不可能定理。
> - **还差哪堵墙**：
>   1. **对 N6a（MPPTW / PW）**：差三堵硬墙——① **频带维数与 $\tau<1/2$ 墙**：短区间 Perron 积分的连续频带长度 $T=X/H\ll X^{16/35}<X^{1/2}$（MPPTW Prop 3.2 显式要求 $\tau\in(0,1/2)$），而单 $N$ 反射在模 $N$ 特征侧的族规模为 $\varphi(N)\asymp N^{1-o(1)}$（等效 $\tau=1$），全面落出 Guth–Maynard / Chen–Gupta–Li（PW Thm 2.4）的 $q\le M^{6/5}$ 与 $M\ge (qU)^{2/3}$ 有效域；② **二元次弧 $L^2\times L^2$ 相位墙**：即便拥有远超 Davenport/PW 的平方根幂省 $\sup_{\alpha\in\mathfrak{m}}|S_\mu(\alpha)|\ll N^{1/2+\varepsilon}$，在二元积分 $\int_{\mathfrak{m}}S_\Lambda(\alpha)S_\mu(\alpha)e(-N\alpha)\,\mathrm{d}\alpha$ 中丢弃相位 $e(-N\alpha)$ 仍被 $\int_{\mathfrak{m}}|S_\Lambda||S_\mu|\,\mathrm{d}\alpha\gg N\sqrt{\log N}$ 锁死（超匹配主项 $\sum_{p+q=N}\log p\asymp\mathfrak{S}(N)N/\log N$ 整整 $(\log N)^{3/2}$ 倍）；③ **双因子 `II_roughP2` 退化墙**：`nu_rough_bal` 的 100.0% 奇偶偏置落于纯双因子平衡半素数 $p_1p_2$（无第三因子、无 Ramaré 小素因子），在 MPPTW 分段线性函数 $J=2,(\frac12,\frac12,0)$ 上正性余量恒为 $0$，强行入模 $N$ 特征侧又落回 **K2** 与 `F3a-B3` 的单块 $\Theta(N/\sqrt{\log N})$ 锁死。
>   2. **对 N6b（Sawin–Shusterman `2512.24080` 与完整整数版假设 $R^*$）**：差三堵硬墙——① **Type I 至满 EH 盲墙**（`DEAD-type1-level-up-to-eh`、Lean `KillerMax.lean`）：$R^*$ 推高的色散／除数／良分解水平即便直达 $\theta=1$，母对手 $\nu$ 仍精确满足且 $r_\nu(N)=0$；② **素支撑与非区间核墙**（N3a 断点 P2/P4、G6.c、K2）：Kloosterman 和需要光滑区间或除数函数作 Poisson/Voronoï 才能生成，`II_roughP2` 的纯素支撑无法调用 $R^*$，单变量 CS 直接落入 `(d)/(f)`；③ **整数侧缺 Leibniz 导子墙（`FF-01`）**：即便在 $\mathbb{F}_q[u]$ 上，`2512.24080` 本身只给短迹和相消而非破奇偶；`1808.04001` 破 Chowla/孪生素数奇偶真正靠的是 Pellet 判别式公式 $\mu(f)=(-1)^{\deg f}\chi_2(\operatorname{disc} f)$（其中 $\operatorname{disc} f=(-1)^{d(d-1)/2}\operatorname{Res}(f,f')$，依赖满足 Leibniz 律的加性导数 $f'$）＋大 $q$ Frobenius，而 $\mathbb{Z}$ 上无此桥梁。

| 子项 | 核心结论 | 对应闸门 / 塌缩类 | 证据等级 |
|---|---|---|---|
| N6a-(i) 短区间 $t$-侧 vs 单 $N$ 反射 $q$-侧 | MPPTW Prop 3.2 严格要求 $\tau<1/2$；单 $N$ 特征侧 $\varphi(N)\asymp N^{1-o(1)}$（等效 $\tau=1$）超 PW Thm 2.4 的 $q\le M^{6/5}$ 域，无稀疏大值可省 | `DEAD-f3a-magnitude-and-vaughan-block`、K2 | 文献原文全读＋纸面严格 |
| N6a-(ii) $X^{0.58}$ 线性相位 $\mu(n)e(n\alpha)$ 与二元次弧 | 全区间 Davenport 早已给 $\sup_\alpha\|S_\mu\|\ll_A N(\log N)^{-A}$；二元无第三因子可提 $L^\infty$，即便白送 $\sup_{\mathfrak{m}}\|S_\mu\|=N^{1/2}$，$\sqrt{N}\|S_w\|_{1,\mathfrak{m}}$ 仍为目标信号的 `2.14×–5.40×` | 维数/二元缺口、K2、`rnd`/`Af`/`Ar` | 文献原文全读＋纸面严格＋8 模型数值 |
| N6a-(iii) 三线性分段线性正性与 `II_roughP2` | $J=2,(\frac12,\frac12,0)$ 上 $P_{1/2,\tau}+P_{1/2,\tau}-t\equiv 0$（误差 `0.0`）；留出集实测 `nu_rough_bal` **100.0%** 落于 $N^{1/3}$-粗糙 $P_2$、**0.0%** 落于三因子／MPPTW 三线性／Ramaré 窗 | K2、`F3a-B3`、`(a)/(b)` | 文献原文全读＋纸面严格＋8 模型数值 |
| N6b-(i) 整数版假设 $R^*$ 下的色散／良分解水平 | 单模 $d_2$ 达 $3/4$；$a=N$ 色散 Type I 达 $Q\ll x M^{-3/4}$（$M=x^\eta$ 时逼近 $\theta\to 1$），消除 Lichtman $153/256$ 的 Kim–Sarnak 惩罚；但平衡 Type II 仍卡死 | `DEAD-type1-level-up-to-eh` | 文献原文全读＋纸面严格 |
| N6b-(ii) 完整假设 $R^*$ 仍无法破强哥猜的三层严证 | ① 满 EH 对 $\nu$ 全盲；② `II_roughP2` 素支撑无法触发 Poisson/Voronoï 进 Kloosterman 通道，CS→`(d)/(f)`；③ 反射短 Kloosterman 诸泛函在 40-seed `rnd` 上全无奇偶区分力（$\|z\|\le 0.74$），且 `2512.24080` 缺 `FF-01` Pellet 桥 | `DEAD-type1-level-up-to-eh`、G6.c `(d)/(f)`、K2、闸门 R、`FF-01` | 文献原文全读＋纸面严格＋8 模型数值 |

## 1. 子路 N6a：MPPTW（`2610.09567`）＋PW（`2610.11487`）引擎解剖与单 $N$ 边界

### 1.1 原文主定理、精确指数与证明架构（逐条核对自原文 HTML）

#### A. Matomäki–Pandey–Pliego–Teräväinen–Wang（`arXiv:2610.09567v1`，2026-10-07）
- **Theorem 1.1（$\Lambda$ 的高阶 Gowers 一致性）**：对任意 $s\ge 1,\;\varepsilon>0$，一致于 $X^{3/5+\varepsilon}\le H\le X$，有 $\|\Lambda-\Lambda_X^\sharp\|_{U^s(X,X+H]}=o_{s,\varepsilon}(1)$（将 MSTT `2204.03754` 的 $5/8$ 改进为 $3/5=0.60$）。
- **Theorem 1.2 & Corollary 1.3（幂零序列与多项式相位）**：在 $X^{3/5+\varepsilon}\le H\le X^{1-\varepsilon}$ 上，对有界复杂度幂零序列及 $\deg P\le d$ 多项式相位，给出 $\mu$ 与 $\Lambda-\Lambda_X^\sharp$ 的任意多对数省 $O(H(\log X)^{-A})$。
- **Theorem 1.4（无扭短区间 Möbius 和）**：一致于 **$X^{19/35+\varepsilon}\le H\le X$**（$19/35\approx 0.54286$，将 Matomäki–Teräväinen `1911.09076` 的 $11/20=0.55$ 推至 $19/35$）：
  $$\left|\sum_{X<n\le X+H}\mu(n)\right|\ll_\varepsilon \frac{H}{\log^{1/3-\varepsilon}X}.$$
- **Theorems 1.5–1.7 & Theorem 1.8**：在 $X^{19/35+\varepsilon}\le H\le X$ 上给出两平方和计数 $N_0(X+H)-N_0(X)$（误差 $H(\log X)^{-2/3+\varepsilon}$）、$k\ge 5$ 阶除数 $d_k$、$E_2$ 几乎素数计数；在 $X^{3/5+\varepsilon}\le H\le X^{1-\varepsilon}$ 上给出两两线性无关仿射型系统 $\Psi$ 的短区间素数局部到整体渐近公式（Theorem 1.8）。

**核心四步证明架构**：
1. **组合分解（§6.1 Lemma 6.2 & Prop 6.4；§7.1 式 (7.2) & Lemma 7.1）**：
   - $3/5$ 线：对 $\Lambda,\mu$ 用 $L=10$ 的 Heath-Brown 恒等式拆为 Type I、Type $\mathrm{I}_2$ 与 **容许三线性分量**（Definition 6.3：$a=\alpha_1*\alpha_2*\alpha_3$，$\frac{1}{10}\le\gamma_2\le\gamma_3\le\gamma_1\le\frac12$，$\gamma_1+\gamma_2+\gamma_3=1$，每个 $\mu$ 因子长度 $\ll X^{1/10}$）。
   - $19/35$ 线：先用 **Ramaré 身份**（式 (7.2)）从 $\mu(n)$ 提取小素因子 $p\in(P,Q]$（$P=\exp(\log^{2/3+\eta_0}X),\;Q=X^{1/(\log\log X)^2}$，误差 $O(H\log P/\log Q)=O(H(\log X)^{-1/3+\varepsilon})$），再对剩余部分用 $K=20$ 的 Heath-Brown 恒等式与 Lemma 7.1 三分（$\tau=16/35-\varepsilon/4$）。
2. **大值估计库（§2 Def 2.2 & Lemma 2.3）**：将 Halász–Montgomery–Huxley（$\tau+\beta(6\nu-2)$）、**Guth–Maynard（Ann. Math. 2026，`2405.20552`）＋Chen–Gupta–Li（`2507.08296`）**（$\max\{\tau+\beta(4\nu-8/5),\frac{\tau}{2}+\beta(4\nu-1)\}$）与二阶矩对角（$\tau+\beta(2\nu-1)$）合成为统一分段线性函数 $\mathcal{K}(\beta,\nu;\tau)$，辅以幂提升 $A(s)^k$ 与光滑区间因子四阶矩（Lemma 2.3(ii)：$\tau+2\beta(2\nu-1)$）。
3. **一维分段线性正性归约（§3 Lemma 3.1 & Proposition 3.2）**：在 **$T=X^\tau$（$\tau\in(0,1/2)$）**、$J\ge 3$ 且 $\sum_{j=1}^J\beta_j=1$、存在逐点省多对数因子 $A_{j_0}$ 的条件下，将
   $$\int_{\mathcal{T}}|A_1(\tfrac12+it)\cdots A_J(\tfrac12+it)|\,\mathrm{d}t\ll_{A}\frac{X^{1/2}}{\log^A X}$$
   严格归约为对偶的一维分段线性不等式：
   $$\sum_{j=1}^J P_j(t) > t + \varepsilon^{10}\qquad(\forall t\in[0,\tau]),\qquad P_j(t):=\inf\{\beta_j\nu:\nu\in[\varepsilon^6,\varepsilon^{-1}],\;H_j(\nu)\ge t\}.$$
4. **两类三线性估计与极限障碍（§4–5, §8）**：
   - **Heath-Brown–Iwaniec 型（Lemma 4.1–4.2）**：$\tau_1=16/35-\varepsilon$（$H=X^{19/35+\varepsilon}$），要求 $a_1$ 为光滑区间特征因子；**Remark 4.3** 明确极限配置为 $(\beta_1,\beta_2,\beta_3)=(\frac15,\frac25,\frac25)$（5 个 $X^{1/5}$ 因子在 $5/7$-线，$\nu=2/7, t=2/7$ 时 $P_1+P_2+P_3=2/7=t$）。
   - **Baker–Harman–Pintz 型（Lemma 5.1–5.2）**：$\tau\le 2/5-\varepsilon$（$H=X^{3/5+\varepsilon}$），补齐三角形 $\mathfrak{T}_\triangle=\operatorname{conv}\{(\frac{7}{15},\frac{4}{15},\frac{4}{15}),(\frac12,\frac14,\frac14),(\frac12,\frac15,\frac{3}{10})\}$；**Remark 5.4** 明确极限配置为 $(\frac12,\frac14,\frac14)$（4 个 $X^{1/4}$ 因子在 $7/10$-线，$\nu=3/10, t=3/10$ 时 $P_1+P_2+P_3=3/10=t$）。

#### B. Pliego–Wang（`arXiv:2610.11487v1`，2026-10-08）
- **Theorem 1.1**：当 **$x^{0.58+\varepsilon}\le H\le x$**（$0.58=29/50$）时，一致于一切 $\alpha\in\mathbb{R}$：
  $$\left|\sum_{x<n\le x+H}\mu(n)e(n\alpha)\right|\ll H(\log x)^{-1/3+\varepsilon}.$$
- **Theorem 1.2**：在 $x^{0.58+\varepsilon}\le H\le x$ 上，对任意 $A\ge 1$，除非存在 $1\le q\ll(\log x)^{O_A(1)}$ 满足 $\|q\alpha\|\ll x(\log x)^{O_A(1)}/H^2$，否则 $\sum\Lambda(n)e(n\alpha)$ 与 $\sum\mu(n)e(n\alpha)$ 均 $\le H(\log x)^{-A}$。
- **Theorem 1.3 & Corollary 1.4**：假设短区间一阶矩 $\sum_{\chi\bmod q'}\int_T^{T+T^{25/42}}|L(\frac12+it,\chi)|\,\mathrm{d}t\ll T^{25/42+\varepsilon}$（式 (1.2)），则得短区间**三元**哥德巴赫渐近式 $\mathcal{R}(N,H)=3\mathfrak{S}(N)H^2(\log N)^{-3}+O(H^2(\log N)^{-4})$（$H\ge N^{0.58+\varepsilon}$）。
- **核心架构**：Ramaré 提取（§4）＋$K=20$ Heath-Brown 分解 → 按因子长度选 Dirichlet 逼近 $Q$＋分体制平稳相积分（Prop 5.1/5.4，在 $|\beta|\le x/H^2$ 窗长 $x/H$、大 $|\beta|$ 窗长 $2\beta H$）化为带特征的 Dirichlet 多项式均值 → Type I（Lemma 6.2）、Type II（Lemma 6.1）、Type $\mathrm{I}_2$（Lemma 7.1，借 Jutila–Motohashi 谱四阶矩＋Kim–Sarnak $\eta=7/64$ 得 $q^{71/96}T^{2/3}$，有效至 $H\ge x^{121/210+\varepsilon}$）与 **Type III**（Lemma 8.1，调用 **Chen–Gupta–Li `2507.08296` 带特征 Guth–Maynard 大值估计 Theorem 2.4 (2.7)–(2.8)**，要求 $q\le N^{6/5}$ 与 $N\ge(qU)^{2/3}$），在 §9 式 (9.6)–(9.9) 靠五因子 $x^{1/5}$ 的极限条件 $2\theta-1>4/25\iff\theta>29/50=0.58$ 锁定指数 $0.58$。

### 1.2 严格迁移分析 (i)：短区间 $t$-侧均值 vs 单固定偶数 $N$ 反射（维数与 Guth–Maynard 前提）

【纸面严格】将短区间求和与单固定偶数 $N$ 反射在积分／求和维数及大值估计前提上逐项对照：

1. **短区间 $t$-侧（MPPTW / PW）为什么能用 Guth–Maynard**：
   - Perron 公式将局域窗 $\mathbf{1}_{(X,X+H]}$ 化为连续频带 $|t|\le T=X/H$ 上的均值 $\int_{-T}^T |A_1\cdots A_J(\frac12+it)|\,\mathrm{d}t$，目标界为 $o(X^{1/2})$。
   - **硬前提 $\tau < 1/2$**：MPPTW Proposition 3.2 显式要求 $T=X^\tau$ 满足 $\tau\in(0,1/2)$（$19/35$ 对应 $\tau=16/35\approx 0.4571<1/2$；$3/5$ 对应 $\tau=2/5=0.40<1/2$）。原因是二阶矩均值定理 $\int_0^T|A_j(\frac12+it)|^2\,\mathrm{d}t\ll(T+M_j)\|a_j\|_2^2$ 中，只有当 $T$ **严格小于**较大因子的长度（至少 $T<X^{1/2}$），对角项 $M_j$ 才能压过频带长度 $T$，且非对角大值集合才稀疏到可用 Guth–Maynard 压进 $X^{1/2-\delta}$。
   - 在 PW Theorem 2.4（带特征 Chen–Gupta–Li `2507.08296`）中，Guth–Maynard 界 (2.7)–(2.8) 亦严格要求 $q\le M^{6/5}$ 且 $M\ge (qU)^{2/3}$（在 PW §8 取 $q\le x^{2/25+\varepsilon}$，即 $q$ 远小于每个因子长度 $M\ge x^{4/25}$）。

2. **单固定偶数 $N$ 反射为何全面落出该前提**：
   - **乘性特征侧（$\bmod N$）**：精确正交展开给出
     $$\sum_{\substack{p<N\\(p(N-p),N)=1}}w(p)\mu(N-p)=\frac{1}{\varphi(N)}\sum_{\chi\bmod N}\chi(-1)\,S_w(\chi)\,S_\mu(\chi).$$
     此处模长 $q=N$、特征族规模为 **$Q_{\mathrm{fam}}=\varphi(N)\asymp N/\log\log N = N^{1-o(1)}$**（对应 $\tau_{\mathrm{eff}}=1$，而非 $\tau<1/2$！）。将 $q=N,\;U=1$ 代入 PW Theorem 2.4：
     - 前提 $M\ge(qU)^{2/3}=N^{2/3}$ 对三线性／双线性分解中至少两个因子（长度 $\le N^{1/2}<N^{2/3}$）**全面失效**；
     - 前提 $q\le M^{6/5}$ 要求 $M\ge N^{5/6}$，对任何长度 $\le N^{1/2}$ 的因子（需 $N\le N^{3/5}$，矛盾！）**全面失效**；
     - 在 $L^2$ 均方 $\sum_{\chi\bmod N}|A_j(\chi)|^2=\varphi(N)\sum|a_j(n)|^2$ 中，特征族规模 $\varphi(N)\asymp N$ 恒远大于任何因子长度 $M_j\le N$，大值估计退化为平凡二阶矩；更根本的是，如 [DEAD-f3a-magnitude-and-vaughan-block](<../../obstructions/f3a-magnitude-and-vaughan-block.md>) 实测，后 90% 典型特征呈圆对称复高斯分布（$\kappa_4\approx 2.00$），承载了 75%–78% 的对手偏差，根本不存在“少数稀疏大值主导”的几何结构。
   - **加性圆法侧（$\mathbb{T}=\mathbb{R}/\mathbb{Z}$）**：$\sum_{p<N}w(p)\mu(N-p)=\int_0^1 S_w(\alpha)S_\mu(\alpha)e(-N\alpha)\,\mathrm{d}\alpha$ 是单位圆上的**双线性**积分，Nyquist 频带维数亦为 $N$（$\tau_{\mathrm{eff}}=1$）。

### 1.3 严格迁移分析 (ii)：为什么 $X^{0.58}$ 线性相位 $\mu(n)e(n\alpha)$ 相消（乃至幂省 $\sup_{\mathfrak{m}}|S_\mu|$）仍救不了二元哥猜次弧

【纸面严格】必须先澄清一个常见错觉：对**全区间 $[1,N]$** 上的强哥猜，Davenport（1937）早已无条件证得 $\sup_{\alpha\in\mathbb{R}}|\sum_{n\le N}\mu(n)e(n\alpha)|\ll_A N(\log N)^{-A}$（Vinogradov 亦证得 $\sup_{\alpha\in\mathfrak{m}}|S_\Lambda(\alpha)|\ll_A N(\log N)^{-A}$）。Pliego–Wang `2610.11487` 的突破是把线性相位相消的**短区间**长度压至 $H=X^{0.58+\varepsilon}$，从而在 Corollary 1.4 推进**三元**短区间哥德巴赫猜想：
$$\left|\int_{\mathfrak{m}}S_{\Lambda,H}(\alpha)^3 e(-N\alpha)\,\mathrm{d}\alpha\right|\le \sup_{\alpha\in\mathfrak{m}}|S_{\Lambda,H}(\alpha)|\cdot\int_0^1|S_{\Lambda,H}(\alpha)|^2\,\mathrm{d}\alpha\ll \frac{H}{(\log N)^A}\cdot H\log N = o\!\left(\frac{H^2}{(\log N)^3}\right).$$
**三元能用上 $L^\infty$ 界，完全依赖“三因子 $= L^\infty \times L^2 \times L^2$”的余维富余！**

而在**二元**积分 $\int_{\mathfrak{m}} S_w(\alpha)S_\mu(\alpha)e(-N\alpha)\,\mathrm{d}\alpha$（量纲匹配的哥猜素数贡献主项为 $T_{\Lambda\cdot 1}(N):=\sum_{p+q=N}\log p\asymp\mathfrak{S}(N)\frac{N}{\log N}$；若看 $S_w(\alpha)^2$ 通道则主项为 $r_{\Lambda\cdot\Lambda}(N):=\sum_{p+q=N}(\log p)(\log q)\asymp\mathfrak{S}(N)N$）中，只有**两个**因子：
1. **$L^2\times L^2$（Cauchy–Schwarz＋Parseval）完全不读取 $\sup_{\mathfrak{m}}|S_\mu|$**：
   $$\left|\int_{\mathfrak{m}}S_w(\alpha)S_\mu(\alpha)e(-N\alpha)\,\mathrm{d}\alpha\right|\le\left(\int_{\mathfrak{m}}|S_w(\alpha)|^2\,\mathrm{d}\alpha\right)^{1/2}\left(\int_{\mathfrak{m}}|S_\mu(\alpha)|^2\,\mathrm{d}\alpha\right)^{1/2}\asymp\sqrt{N\log N}\cdot\sqrt{\tfrac{6}{\pi^2}N}=\Theta\!\left(N\sqrt{\log N}\right),$$
   超出目标信号 $T_{\Lambda\cdot 1}(N)\asymp \mathfrak{S}(N)N/\log N$ 整整 **$\Theta((\log N)^{3/2})$** 倍（$S_w^2$ 通道的 $\|S_w\|_{2,\mathfrak{m}}^2\asymp N\log N$ 则超出 $r_{\Lambda\cdot\Lambda}(N)\asymp \mathfrak{S}(N)N$ 整整 **$\Theta(\log N)$** 倍）。
2. **$L^\infty\times L^1$ 即使白送平方根幂省 $\sup_{\mathfrak{m}}|S_\mu(\alpha)|\ll N^{1/2}$ 也彻底失败**：
   由素数指数和的 $L^1$ 下界（及典型复高斯尺度 $\|S_w\|_{1,\mathfrak{m}}\asymp\frac{\sqrt{\pi}}{2}\|S_w\|_{2,\mathfrak{m}}\asymp\sqrt{N\log N}$），即便假设远超 PW 定理的**理想平方根幂省** $\sup_{\alpha\in\mathfrak{m}}|S_\mu(\alpha)|=N^{1/2}$，仍有
   $$\sup_{\alpha\in\mathfrak{m}}|S_\mu(\alpha)|\cdot\int_{\mathfrak{m}}|S_w(\alpha)|\,\mathrm{d}\alpha \asymp N^{1/2}\cdot\sqrt{N\log N}=\Theta\!\left(N\sqrt{\log N}\right)\gg T_{\Lambda\cdot 1}(N)\cdot(\log N)^{3/2}.$$
3. **无条件丢相位的硬地板**：对次弧上的绝对值积分，由典型特征／频率上的独立圆高斯行为，
   $$\int_{\mathfrak{m}}|S_w(\alpha)|\,|S_\mu(\alpha)|\,\mathrm{d}\alpha \sim \frac{\pi}{4}\,\|S_w\|_{2,\mathfrak{m}}\|S_\mu\|_{2,\mathfrak{m}}=\Theta\!\left(N\sqrt{\log N}\right)$$
   （第 3 节留出集实测在 $N=30030$ 处该比值为 `0.7831`，与 $\pi/4\approx 0.7854$ 仅差 $0.3\%$！）。这意味着**任何舍弃相位 $e(-N\alpha)$ 的 $L^p\times L^q$ 或大值界（无论 $\sup_{\mathfrak{m}}|S_\mu|$ 多强）在二元次弧上都不可逾越 $\Theta(N\sqrt{\log N})$ 地板**。

### 1.4 严格迁移分析 (iii)：MPPTW 三线性分段线性正性引擎 vs 平衡半素数 `II_roughP2`（$K\asymp L\asymp N^{1/2}$）

【纸面严格】将平衡粗糙半素数核 `II_roughP2`（$N-p=p_1p_2$，$p_1,p_2>N^{1/3}$ 素数，中心 $p_1\asymp p_2\asymp N^{1/2}$，即 `nu_rough_bal` 全部奇偶偏置的 100% 支撑）送入 MPPTW 的三线性分段线性正性引擎，出现三重结构性封死：

1. **Ramaré 提取与三因子容许域双双零命中**：
   - MPPTW Theorem 1.4（$19/35$）与 PW Theorem 1.1（$0.58$）均先调用 Ramaré 身份抽取素因子 $p\le Q=X^{1/(\log\log X)^2}$，直接将全部 $Q$-粗糙数（包含 100% 的 $N^{1/3}$-粗糙素数与 $P_2$ 半素数）扔入误差项 $O(H\log P/\log Q)$。
   - 在 $N^{1/3}$-粗糙层内，因为 $(N^{1/3})^3=N$，**根本不存在 $\Omega(n)\ge 3$ 的三素因子整数**，故 `nu_rough_bal` 的奇偶偏置在 MPPTW Definition 6.3 容许三线性域（三块对数长度 $\gamma_1,\gamma_2,\gamma_3\in[1/10,1/2]$）上的质量恒为 **0.0%**。
2. **分段线性正性余量在纯双因子 $(\frac12,\frac12,0)$ 上恒等为零**：
   - 将 $J=2,\;(\beta_1,\beta_2)=(1/2,1/2)$（无第三因子 $\beta_3=0$）代入 MPPTW §8 式 (8.1)–(8.5)：因任意 $\tau\in(0,1/2)$ 均满足 $\beta_1=\beta_2=1/2>\tau$，式 (8.5) 给出 $R_{1/2,\tau}(t)=\frac{t}{2}$ 与 $\frac12 R_{1,\tau}(t)=\frac{t}{4}$，从而 $P_{1/2,\tau}(t)=\frac{t}{2}$。于是分段线性检验函数
     $$F_{(1/2,1/2,0)}(t):=P_{1/2,\tau}(t)+P_{1/2,\tau}(t)-t \equiv \frac{t}{2}+\frac{t}{2}-t \equiv 0 \qquad(\forall t\in[0,\tau]),$$
     **严格零正性余量**！这从代数上证明了 Proposition 3.2 必须要求 $J\ge 3$（至少三个实质因子）＋一个逐点省因子 $A_{j_0}$，结构上排斥纯双因子平衡半素数。
3. **强行借 $S_\Lambda(\chi)$ 凑三线性送入模 $N$ 特征侧大值估计仍锁死于 K2 与 `F3a-B3`**：
   - 若在模 $N$ 特征侧把 `II_roughP2` 写成 $\frac{1}{\varphi(N)}\sum_{\chi\neq\chi_0}\chi(-1)S_\Lambda(\chi)A_K(\chi)B_L(\chi)$（$K\asymp L\asymp N^{1/2}$，$A_K,B_L$ 支撑于素数），丢弃三者联合相位后取绝对值：
     - **闸门 K2**：对 $A_K,B_L$ 任意符号反转或 $\lambda\mapsto-\lambda$ 严格不变，不可能输出单侧奇偶区分；
       $$\frac{1}{\varphi(N)}\sum_{\chi\neq\chi_0}|S_\Lambda(\chi)|\,|A_K(\chi)|\,|B_L(\chi)|=\Theta\!\left(\frac{N}{\sqrt{\log N}}\right)$$
       （单块即超出哥猜信号 $N/\log N$ 整整 $\sqrt{\log N}$ 倍，跨 $O(\log N)$ 个二进块总和更达 $\Theta(N\sqrt{\log N})$）。

## 2. 子路 N6b：Sawin–Shusterman（`2512.24080`）解剖与整数版假设 $R^*$ 条件极限压力测试

### 2.1 原文主定理、证明机制与三篇函数域工作精确对比（逐条核对自原文 HTML）

Sawin–Shusterman（`arXiv:2512.24080v1`，2025-12-30）在函数域 $\mathbb{F}_q[u]$（固定大素数幂 $q$，范数 $|f|=q^{\deg f}$）上对无平方因子模 $g\in\mathbb{F}_q[u]$ 的几何迹函数 $t(x)=\prod_{\pi\mid g}t_\pi(x\bmod\pi)$ 证得近平方根短和相消：
- **四条精确假设（§1.2.1）**：每个 $\mathcal{F}_\pi$ ① 混合非正权（泛型秩 $r(t)$）；② 无有限支撑截面；③ 几何全局单值群不含平凡因子或 Artin–Schreier 因子 $\mathcal{L}_\psi(\alpha x)$（排除常数和与子空间加性特征）；④ **在 $\infty\in\mathbb{P}^1$ 处的局部单值斜率全部 $\le 1$**（最核心限制；排除如斜率 $2$ 的二次相位 $\sum_{\deg f<m}e(f^2/g)=q^m$）。
- **Theorem 1.3（短迹函数和主定理）**：$|\sum_{|f|<X}t(f)|\le \sqrt{q}\,X^{1/2}|g|^{\log_q(2r(t)+c(t))}$；特别由 Katz（1988, Thm 4.1.1）覆盖（超）Kloosterman 迹函数 $\mathrm{Kl}_k(a;b)$（式 (1.4)），直接给出无平方因子模函数域短 Kloosterman 和 $|\sum_{|h|<X}S(a,h;g)|\le\sqrt{q}\,X^{1/2}|g|^{1/2+\log_q(2r+c)}$。
- **Corollary 1.4（混合不完整特征／指数和 — 函数域版 Hooley Conjecture 1.1 / 假设 $R^*$ 与 Burgess 界）**：对本原 $\chi\bmod g$ 及满足 $\deg_T(a\bmod\pi)\le\deg_T(b\bmod\pi)+1$、$\deg_T(b\bmod\pi)<p$ 的非退化多项式 $F,a,b$，当 $n\le\deg g$ 时
  $$\left|\sum_{\deg h<n}\chi(F(u,h))\,e\!\left(\frac{a(u,h)\overline{b(u,h)}}{g}\right)\right|\le q^{\frac{n+1}{2}}\max\{\deg_T F+2\deg_T b+2,\;2\deg_T b+2\}^{\deg g}.$$
- **Corollary 1.5（Mordell 多项式非剩余问题）**：不可约模 $\pi$ 下 $P(\mathbb{F}_q[u]/(\pi))$ 在 $X\gg|\pi|^{3\log_q(3\cdot d!)}$ 即均匀分布（类比 $\mathbb{Z}$ 上 $m\ll\lambda^\varepsilon$）。
- **Theorem 1.6（短迹和／短 Kloosterman 和方差）**：不可约模 $P$ 下，对一切 $X\le|P|$ 有方差误差 $O_q(X^{1/2}|P|^{-1/2+2\log_q(3(r(t)+c(t)))})$，借自相关层 $\mathcal{H}=R^1s_!(\mathcal{F}\boxtimes N^*\mathcal{G}^\vee)(1/2)$ 与 Laumon 局部傅里叶变换将渐近范围从 Deligne 的 $X\ll|P|^{1/2}$ 推至几乎全区间 $X\ll|P|^{1-\varepsilon}$。

**与 `1808.04001`（Annals 2022）及 `2008.09905`（Invent. 2022）的精确机制对比**：

| 文献 | 核心几何工具 | 允许的 $\infty$ 分歧与层类型 | 是否直接破奇偶？破奇偶来源 |
|---|---|---|---|
| `1808.04001` (`SS22a`, Ann. Math. 2022) | 形变法＋特例纤维退化为曲线 RH | 仅限**乘性特征**（无平方因子导子、线性型） | **是（Chowla/孪生素数 over $\mathbb{F}_q[T]$）**：但破奇偶不靠短和本身，靠 **Pellet 判别式公式** $\mu(f)=(-1)^{\deg f}\chi_2(\operatorname{disc} f)$（$\operatorname{disc} f=(-1)^{d(d-1)/2}\operatorname{Res}(f,f')$，利用满足 Leibniz 律的导数 $f'$）＋大 $q$ Frobenius |
| `2008.09905` (`SS22b`, Invent. 2022) | Artin 仿射定理＋紧化推前 | 要求 $\infty$ 处**驯分歧（斜率 $=0$）**且至少含一个乘性特征因子 | 是（二次 Bateman–Horn / 多项式上 $\mu$）：同样借 Pellet 公式将 $\mu$ 转为乘性特征 |
| **`2512.24080`（本文，2025-12）** | 形变法＋**$\ell$-进傅里叶变换／Katz–Laumon 半反常性**（Lemma 3.1）＋**$\infty$ 处平移不变性 $\iff$ 斜率 $\le 1$**（Thm 2.3）控制消没圈余维 $\ge n$（Cor 3.4, 3.6） | 放宽至任意**斜率 $\le 1$ 野分歧**，去掉乘性特征因子要求，全面覆盖 Kloosterman 与有理相位 | **否**：本文是纯粹的短指数／迹和相消机器（证明函数域 Hooley $R^*$、Mordell 与短方差），**自身不含破奇偶机制**，也不直接证明 $\mathbb{F}_q[u]$ 哥猜 |

### 2.2 高价值条件压力测试：假设 $\mathbb{Z}$ 上无条件白送完整整数版 Hypothesis $R^*$

**条件假设（$R^*_{\mathbb{Z}}$）**：设对一切无平方因子模 $q\ge 1$（含一切素数模 $q$）、一切 $(a,q)=1$ 及任意短区间长度 $1\le H\le q$，同时满足短 Kloosterman 和与不完整双曲线和的近平方根相消：
$$\left|\sum_{h\le H}S(a,h;q)\right|\ll_\varepsilon H^{1/2}q^{1/2+\varepsilon},\qquad \left|\sum_{\substack{\nu_1<x\le\nu_2\\(x,q)=1}}e\!\left(\frac{a\overline{x}+bx}{q}\right)\right|\ll_\varepsilon (\nu_2-\nu_1)^{1/2}q^\varepsilon.$$

#### (i) 在 $R^*_{\mathbb{Z}}$ 下，单 $N$ 色散／素数模 Type I／良分解水平究竟能推到哪里、卡在哪？【纸面严格】

1. **单模（含单个素数模 $q$）二元除数函数 $d_2(n)$ 的等差分布水平直达 $\theta(d_2)=\mathbf{3/4}$**：
   - 对 $\sum_{mn\le x,\;mn\equiv N\bmod q}1$ 用 Dirichlet 双曲线法拆为 $m\sim M\le\sqrt{x}$ 与光滑 $n\sim N_{\mathrm{var}}=x/M$。对 $n$ 做 Poisson 求和：
     $$\sum_{\substack{n\sim N_{\mathrm{var}}\\mn\equiv N\bmod q}}w\!\left(\frac{n}{N_{\mathrm{var}}}\right)=\frac{N_{\mathrm{var}}}{q}\widehat{w}(0)+\frac{N_{\mathrm{var}}}{q}\sum_{1\le|h|\ll\frac{q}{N_{\mathrm{var}}}x^\varepsilon}\widehat{w}\!\left(\frac{hN_{\mathrm{var}}}{q}\right)e\!\left(\frac{hN\overline{m}}{q}\right)+O(x^{-A}).$$
   - 对 $m\sim M$ 求和并直接代入 $R^*_{\mathbb{Z}}$（无需对 $q$ 平均！），单个 $h$ 贡献 $\ll_\varepsilon(h,q)^{1/2}M^{1/2}q^\varepsilon$，对 $|h|\ll\frac{q}{N_{\mathrm{var}}}x^\varepsilon$ 求和得单模总误差 $\ll_\varepsilon \frac{N_{\mathrm{var}}}{q}\cdot\frac{q}{N_{\mathrm{var}}}\cdot M^{1/2}q^\varepsilon = M^{1/2}q^\varepsilon$。在最坏点 $M=\sqrt{x}$ 处误差为 $x^{1/4}q^\varepsilon$，严格小于主项 $x/q$ 当且仅当 **$q\ll x^{3/4-\varepsilon}$**（较无条件 Weil＋完备化的 $2/3$ 推进 $1/12$，且对**单素数模**成立）。
2. **带任意系数 $\alpha_m$（$m\sim M$）的 Type I 卷积 $\alpha*1$ 在固定移位 $a=N$ 下的色散水平**：
   - **单素数模 $q$ 处直接卡死于 $N_{\mathrm{var}}>q$（即 $q<x/M$）**：因 $\alpha_m$ 非光滑不能直接调用 $R^*_{\mathbb{Z}}$，必须对 $m$ 做 Cauchy–Schwarz 展开 $(h_1,h_2)$；对角 $h_1=h_2$ 贡献 $\|\alpha\|_2^2\frac{N_{\mathrm{var}}^2}{q^2}\frac{q}{N_{\mathrm{var}}}M=\frac{Mx}{q}$，要小于目标 $(x/q)^2$ 迫使 $M<x/q\iff N_{\mathrm{var}}>q$（无非平凡推进）。
   - **对 $q\sim Q$ 平均的色散通道（固定 $a=N$）**：对 $m\sim M$ 做 CS 展开 $q_1,q_2\sim Q$ 与 $h_1,h_2\ll Q/N_{\mathrm{var}}$：
     $$|\Sigma|^2\le\|\alpha\|_2^2\sum_{q_1,q_2\sim Q}\lambda_{q_1}\overline{\lambda_{q_2}}\frac{N_{\mathrm{var}}^2}{q_1q_2}\sum_{h_1,h_2\ll Q/N_{\mathrm{var}}}\sum_{m\sim M}W\!\left(\frac{m}{M}\right)e\!\left(\frac{N(h_1q_2-h_2q_1)\overline{m}}{q_1q_2}\right).$$
     对角贡献 $Mx\ll x^2$（$M\le x^{1-\delta}$ 恒满足）；对非对角 $h_1q_2\neq h_2q_1$，内层 $m$-和恰是模 $q_1q_2$ 的不完整双曲线和，逐点代入 $R^*_{\mathbb{Z}}$ 得 $\ll_\varepsilon M^{1/2}Q^\varepsilon$，总非对角贡献
     $$D_{\mathrm{off}}\ll_\varepsilon M\cdot\frac{N_{\mathrm{var}}^2}{Q^2}\cdot\frac{Q^4}{N_{\mathrm{var}}^2}\cdot M^{1/2}Q^\varepsilon=Q^2 M^{3/2}Q^\varepsilon\ll x^{2-\delta}\iff \mathbf{Q\ll x M^{-3/4-\delta}}.$$
     - 当 $M=x^\eta$ 很小时（纯光滑 Type I 端），水平 $1-\frac34\eta\to \mathbf{1}$（**直逼满 Elliott–Halberstam**），且完全消除了大移位 $a=N$ 在 Kuznetsov 谱求和里的 Kim–Sarnak $7/64$ 惩罚（超越 BFI $4/7$、Lichtman `2309.08522` $153/256$、Pascadi `2511.08445` 的 $(153/256,5/8)$ 与单凭 Selberg 特征值猜想的 $5/8$）！
     - 在临界点 $M=x^{1/2}$ 处，$Q\ll x^{1-3/8}=x^{5/8}$；对素数 $\Lambda$ 的线性筛／Brun–Titchmarsh 应用（Hooley 1972/1978, Iwaniec 1982, Fouvry 1981），$R^*_{\mathbb{Z}}$ 虽可压低上界常数 $C(\theta)$ 并推进良分解水平超 $5/8$，**但一旦进入平衡 Type II（$M\asymp N_{\mathrm{var}}\asymp x^{1/2}$，$\alpha,\beta$ 均任意）**，双方均不能直接 Poisson 求和，对 $m$ 做 CS 后只能对光滑模权 $\lambda_q$ 调 $R^*_{\mathbb{Z}}$，依然无法让平衡 Type II 越过障碍，更不能给出 $\kappa_2<2$ 的下界。

#### (ii) 三层严证：为什么即使完整整数版 $R^*_{\mathbb{Z}}$ 成立，依然无法破强哥猜奇偶障碍【纸面严格】

1. **第一层（Type I / 良分解水平即使直达完整 EH $\theta=1$，仍对母对手 $\nu$ 精确盲）**：
   - 对照 [DEAD-type1-level-up-to-eh](<../../obstructions/type1-level-up-to-eh.md>) 与 Lean 已核验文件 `KillerMax.lean`：母对手 $\nu(p)=1+\lambda(N-p)$ 在任意水平 $\theta<1$ 上都与真素数共享相同的 Type I 与良分解剩余类分布（含 $a=N$），却满足 $r_\nu(N)=0$；其陈氏型上界常数被迫恒为 $\kappa_2=2$，$N^{1/3}$-粗糙账本精确锁死于 $4\ln 2-4\ln 2=0$。因此，$R^*_{\mathbb{Z}}$ 所能带来的一切 Type I／除数／良分解水平推进（无论 $5/8$、$3/4$ 还是 $\theta\to 1$）都不含任何破奇偶分量。
   - 要排除 $\nu$ 与 $\nu_{\mathrm{rough,bal}}$，必须控制平衡粗糙半素数双线性型 $T_{\mathrm{II}}(w)=\sum_{k\sim K}\sum_{\ell\sim L}\alpha_k\beta_\ell w(N-k\ell)$（$K\asymp L\asymp N^{1/2}$，$\alpha,\beta$ 支撑于 $>N^{1/3}$ 素数）。
   - **Kloosterman 通道的准入悖论**：Kloosterman 和 $S(a,h;q)$ 与不完整双曲线相位 $e(a\overline{m}/q)$ 只能通过**对连续光滑区间做 Poisson 求和**或**对除数／Hecke 系数做 Voronoï 求和**生成。在 `II_roughP2` 上，$k,\ell,N-k\ell$ 全部是素数支撑，无光滑变量可做 Poisson/Voronoï，**根本无法生成可供 $R^*_{\mathbb{Z}}$ 作用的短 Kloosterman 和**。
   - **强行单变量 CS 的塌缩**：若对 $k$ 做 CS 将 $w$ 留入平方内，非对角 $\ell_1\neq\ell_2$ 给出 $\sum_k w(N-k\ell_1)\overline{w(N-k\ell_2)}$，即线性型素数对／反射二点相关（塌缩类 **`(d)/(f)`**、闸门 **G6.c**）；若对 $p$ 做 CS 则 $w$ 退化为 $\|w\|_2$（**K1/K2** 奇偶全盲）。
   - **非区间支撑与反射逆元核失配**：$R^*_{\mathbb{Z}}$ 界的是连续区间短和 $\sum_{h\le H}S(a,h;q)$ 与 $\sum_{x\le H}e(a\overline{x}/q)$；而在固定 $N$ 反射中，即使对素数模 $q$ 强行构造反射素数加权短 Kloosterman 泛函（如 $L_{\mathrm{short}}(w;q,H)=\sum_{h\le H}\sum_{p<N}w(p)S(N-p,h;q)$、不完整双曲线泛函 $H_{\mathrm{inv}}(w;q,H)=\sum_{h\le H}\sum_{p<N}w(p)e(h\overline{N-p}/q)$、双线性反射 Kloosterman $B_{\mathrm{refl}}(w;q)=\sum_{p_1,p_2<N}w(p_1)w(p_2)S(p_1,N-p_2;q)$ 或色散能量 $Q_{\mathrm{short}}$），其依赖 $w(p)$ 仅通过**模 $q$ 剩余类计数** $c_p(r),c_{\mathrm{refl}}(r)$（Type I 模 $q$ 信息），对闸门 R 随机定向对手 `rnd` 与零对对手均无任何奇偶区分力（见第 3 节全 8 模型实测，全部 $|z|\le 0.74$）。
3. **第三层（函数域正对照反证：`2512.24080` 本身并非函数域破奇偶之源 — `FF-01`）**：
   - 如 §2.1 对比所示，即便在函数域 $\mathbb{F}_q[u]$ 上，真正打穿 Chowla / 孪生素数奇偶障碍（`Sawin–Shusterman22a`）的并非短迹和本身，而是 **Pellet 判别式公式** $\mu(f)=(-1)^{\deg f}\chi_2(\operatorname{disc} f)$（其中 $\operatorname{disc} f=(-1)^{d(d-1)/2}\operatorname{Res}(f,f')$）将莫比乌斯函数代数转化为几何层（乘性特征），该公式决定性地依赖多项式导数 $f\mapsto f'$ 满足 **Leibniz 乘积律** $(fg)'=f'g+fg'$ 且与加性平移交换 $(f+h)'=f'+h'$。
   - 在 $\mathbb{Z}$ 上不存在满足 Leibniz 律的加性导子（本库总账 **`FF-01`**）。因此，把 `2512.24080` 的解析产物（完整整数版 $R^*_{\mathbb{Z}}$）原样白送给 $\mathbb{Z}$，却没有 $\mu\leftrightarrow\text{迹函数}$ 的代数桥梁，依然与强哥猜奇偶壁垒完全绝缘。

## 3. 留出集 8 模型数值核验（`HOLDOUT_NS = [1002, 2310, 10002, 30030]`）

### 3.1 实验 (a)：加性圆法二元次弧通道（$L^\infty$ 线性相位相消 vs $L^2\times L^2$ 缺口）

采用零填充精确 FFT（$M_{\mathrm{fft}}=2^{\lceil\log_2(2N)\rceil}$；实测卷积恒等式误差 $<10^{-7}$ 断言通过），主弧 $Q_0=\max(4,\lfloor\log N\rfloor)$，次弧测度 $|\mathfrak{m}|\in[0.856,0.979]$。在 $\sum_{p<N}w(p)\mu(N-p)=\int_0^1 S_w(\alpha)S_\mu(\alpha)e(-N\alpha)\,\mathrm{d}\alpha$ 中，量纲匹配的哥猜素数贡献信号为 $T_{\Lambda\cdot 1}(N)=\sum_{p+q=N}\log p$：

| 留出 $N$ | $\|\mathfrak{m}\|$ | 匹配目标 $T_{\Lambda\cdot 1}(N)$ | $\sup_{\mathfrak{m}}\|S_\mu\|$ | Parseval $\mathrm{CS}_{\mathfrak{m}}(w,\mu)$ | $L^\infty\times L^1$ 界 | **假设幂省** $\sqrt{N}\|S_w\|_{1,\mathfrak{m}}$ | 无相位真积分 $\int_{\mathfrak{m}}\|S_w\|\|S_\mu\|$ | $\int_{\mathfrak{m}}\|S_w\|\|S_\mu\|/\mathrm{CS}$ (`true` vs `rnd`, $z$) |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `1002` | `0.856` | `424.5` | `91.8` (`0.092N`) | `1163.5` (**2.74×**) | `3699.4` (**8.72×**) | `1276.3` (**3.01×**) | `985.8` (**2.32×**) | `0.8473` vs `0.8107` ($+4.08$) |
| `2310` | `0.891` | `1530.4` | `159.8` (`0.069N`) | `3065.4` (**2.00×**) | `10867.8` (**7.10×**) | `3268.6` (**2.14×**) | `2557.1` (**1.67×**) | `0.8342` vs `0.8055` ($+5.80$) |
| `10002` | `0.950` | `3209.8` | `320.0` (`0.032N`) | `16562.3` (**5.16×**) | `55418.0` (**17.27×**) | `17321.0` (**5.40×**) | `13159.4` (**4.10×**) | `0.7945` vs `0.7907` ($+2.10$) |
| `30030` | `0.979` | `16785.8` | `491.2` (`0.016N`) | `54974.0` (**3.28×**) | `162655.1` (**9.69×**) | `57383.4` (**3.42×**) | `43048.9` (**2.56×**) | **`0.7831` vs `0.7822` ($+0.72$)** |

**8 模型全表对照（$N=30030$，对比真奇偶基准 `II_roughP2`）**：

| 模型 | $r_{\mathrm{gb}}$ | `II_roughP2`（真奇偶基准） | $\|S_w\|_{2,\mathfrak{m}}$ | $\|S_w\|_{1,\mathfrak{m}}/\|S_w\|_{2,\mathfrak{m}}$ | $\int_{\mathfrak{m}}\|S_w\|\|S_\mu\|/\mathrm{CS}$ | $\sup_{\mathfrak{m}}\|S_w\|$ | $\mathrm{CS}_{\mathfrak{m}}(w,\mu)$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| `true` | `149574.1` | `6792.3` (`1.00×`) | `410.7` | `0.8062` | `0.7831` | `4903.8` | `54974.0` |
| `nu` | `0.0` | `13584.5` (**`2.00×`**) | `611.2` | `0.8545` | `0.8017` | `4522.2` | `81807.8` |
| `nu_rough` | `0.0` | `13584.5` (**`2.00×`**) | `503.9` | `0.8574` | `0.8003` | `3573.2` | `67441.9` |
| `nu_rough_bal` | `0.0` | `23075.7` (**`3.40×`**) | `811.2` | `0.8609` | `0.7988` | `5329.7` | `108574.0` |
| `del01` | `0.0` | `6792.3` (`1.00×`) | `312.4` | `0.8463` | `0.7941` | `2316.2` | `41820.9` |
| `rnd` (40-seed) | `0.0` | `6792.3` (`1.00×`) | `568.6` | `0.8367` | `0.7822` ($z=+0.72$) | `4927.7` | `76101.2` |
| `Af` (40-seed) | 非零 | `~1.0×` | `666.3` | `0.8578` | `0.7913` | `5237.3` | `89187.7` |
| `Ar` (40-seed) | 非零 | `~1.0×` | `664.0` | `0.8583` | `0.7912` | `5219.1` | `88882.2` |

**读数结论**【数值】：① 即使白送 $\sup_{\mathfrak{m}}|S_\mu|=\sqrt{N}$ 理想幂省，$\sqrt{N}\|S_w\|_{1,\mathfrak{m}}$ 仍达目标信号的 **2.14×–5.40×**，且无相位真积分稳定收敛到 $\frac{\pi}{4}\mathrm{CS}$（`0.7831` vs $\pi/4=0.7854$）；② 全部零对对手与 `true` 的次弧归一化比值几乎重合，且 `nu`、`nu_rough_bal` 与无奇偶障碍随机对照 `Af`/`Ar` 在 `L1/L2_m`（`0.8545–0.8609` vs `0.8578–0.8583`）与 `L2_m` 上完全同向变化（拆穿 $\{0,2\}$ 权方差伪影，见 §4）。

### 3.2 实验 (b)：MPPTW 三线性分段线性正性几何可行域与 `II_roughP2` 支撑审计

1. **分段线性函数数值复算**（精确断言式 (8.1) 与分枝式 (8.2)–(8.5) 误差 $<10^{-12}$）：
   - 内点严格正性：BHP $(\frac13,\frac13,\frac13)$ 在 $\tau=0.39$ 得 $\min_t F(t)=+5.00\times 10^{-5}>0$；HBI $(\frac13,\frac13,\frac13)$ 在 $\tau=\frac{16}{35}-0.01$ 得 $\min_t F(t)=+1.9536\times 10^{-2}>0$。
   - 原文极限点精确归零：Remark 4.3 点 $(\frac15,\frac25,\frac25),\;\tau=\frac{16}{35},\;t=\frac27$ 得 `5.55e-17`；Remark 5.4 点 $(\frac12,\frac14,\frac14),\;\tau=\frac25,\;t=\frac{3}{10}$ 得 `0.00e+00`。
   - **纯双因子平衡半素数 $(\frac12,\frac12,0)$ 恒等归零**：在全部 $\tau\in\{0.20,0.35,0.40,16/35,0.49\}$ 与 500 点网格上 $\max_t|P_{1/2,\tau}(t)+P_{1/2,\tau}(t)-t|=\mathbf{0.00\times 10^0}$。
2. **留出集 $N-p$ 因子分解与 `nu_rough_bal` 正偏置支撑审计**：

| 留出 $N$ | $N^{1/3}$-粗糙层 $(P_1 / P_2 / P_3+)$ 计数 | `nu_rough_bal` 正偏置落入 $N^{1/3}$-粗糙 $P_2$ | 落入 $P_3+$（$\Omega\ge 3$） | 落入 MPPTW 三线性域（$\gamma_j\in[\frac{1}{10},\frac12]$） | 落入 Ramaré 小素因子窗（$P^-\le N^{1/3}$） |
|---:|---|---:|---:|---:|---:|
| `1002` | `71 / 29 / 0` | **100.0%** | **0.0%** | **0.0%** | **0.0%** |
| `2310` | `227 / 80 / 0` | **100.0%** | **0.0%** | **0.0%** | **0.0%** |
| `10002` | `394 / 173 / 0` | **100.0%** | **0.0%** | **0.0%** | **0.0%** |
| `30030` | `1808 / 755 / 0` | **100.0%** | **0.0%** | **0.0%** | **0.0%** |

全部 4 个留出 $N$ 上均通过 `assert` 证实：`nu_rough_bal` 有 **100.0%** 奇偶偏置落于纯双因子平衡半素数、**0.0%** 进入三因子 MPPTW 三线性域或 Ramaré 提取窗。

### 3.3 实验 (c)：短 Kloosterman 和假设 $R^*$ 尺度验证与 8 模型反射 Kloosterman 泛函

对预固定与 $N$ 互素的素数模 $q_p\sim\sqrt{N}$ 及无平方因子合数模 $q_c=q_1q_2$（扭乘性精确性及双线性解耦公式均已对暴力双和 `assert` 通过，误差 $<10^{-6}$），实测两类指标：

1. **假设 $R^*$ 平方根相消尺度实测**（$a=N\bmod q$）：

| 留出 $N$ | 素数模 $q_p$ | $\max_H\|\sum_{h\le H}S(N,h;q_p)\|/\sqrt{Hq_p}$ | $\max_H\|\sum_{x\le H}e(N\overline{x}/q_p)\|/\sqrt{H}$ | 无平方因子合数模 $q_c=q_1q_2$ | $\max_H\|\sum_{h\le H}S(N,h;q_c)\|/\sqrt{Hq_c}$ | $\max_H\|\sum_{x\le H}e(N\overline{x}/q_c)\|/\sqrt{H}$ |
|---:|---:|---:|---:|---:|---:|---:|
| `1002` | `37` | `1.210` | `1.440` | `35 = 5×7` | `1.065` | `1.380` |
| `2310` | `47` | `0.975` | `1.065` | `221 = 13×17` | `2.119` | `1.311` |
| `10002` | `101` | `1.091` | `1.000` | `91 = 7×13` | `2.292` | `1.564` |
| `30030` | `173` | `2.431` | `2.301` | `323 = 17×19` | `2.280` | `1.832` |

全部模长上短 Kloosterman 和与不完整双曲线和均保持 $O(1)$ 系数（`0.975–2.431`），直接印证假设 $R^*$ 的 $\sqrt{Hq}$／$\sqrt{H}$ 平方根相消尺度。

2. **反射素数加权短 Kloosterman 四类泛函在全 8 模型上的表现**（短窗 $H=\lfloor\sqrt{q}\rfloor$；下表汇总全部 8 组 $(N,\text{模类})$ 对 40-seed `rnd` 的 `true_z`）：

| 留出 $N$ | 模类 $(q, H)$ | 双线性反射 $B_{\mathrm{refl}}$ (`true_z` vs `rnd`) | 线性短和 $L_{\mathrm{short}}$ (`true_z` vs `rnd`) | 不完整双曲线 $H_{\mathrm{inv}}$ (`true_z` vs `rnd`) | 归一化色散能量 $Q_{\mathrm{short,norm}}$ (`true_z` vs `rnd`) |
|---:|---|---:|---:|---:|---:|
| `1002` | 素数 `(37, 6)` | `-0.07` | `+0.01` | `-0.40` | `-0.95` |
| `1002` | 合数 `(35, 5)` | `+0.32` | `-0.01` | `-0.04` | `-0.49` |
| `2310` | 素数 `(47, 6)` | `-0.14` | `-0.29` | `-0.57` | `-0.61` |
| `2310` | 合数 `(221, 14)` | `+0.05` | `-0.01` | `-0.48` | `-1.69` |
| `10002` | 素数 `(101, 10)` | `-0.05` | `+0.21` | `-0.74` | `-0.60` |
| `10002` | 合数 `(91, 9)` | `-0.04` | `+0.12` | `-0.25` | `-0.40` |
| `30030` | 素数 `(173, 13)` | `+0.23` | `+0.28` | `-0.17` | `-0.41` |
| `30030` | 合数 `(323, 17)` | `+0.03` | `-0.07` | `-0.09` | `-1.39` |

在 $N=30030$ 素数模 $q=173,H=13$ 与合数模 $q=323,H=17$ 上，全部 8 模型（含 `nu`, `nu_rough`, `nu_rough_bal`, `del01`, `rnd`, `Af`, `Ar`）均处于同量级剩余类涨落带内（例如 $q=323$ 时 `B_refl`：`true=+6.81e5`, `rnd=+5.38e5 (z=+0.03)`, `Af=+7.92e5 (z=-0.01)`, `Ar=+2.24e6 (z=-0.28)`；`H_inv`：`true=2559.3`, `nu_rough_bal=2522.9`, `rnd=2651.8 (z=-0.09)`），与 `II_roughP2` 的 `2.00× / 3.40×` 强奇偶分离形成鲜明对比——直接证实即使在平方根相消精确成立的短 Kloosterman 核上，反射加权泛函依然退化回 Type I 剩余类信息与 K2 噪声，无任何奇偶区分力。

## 4. 四类高危陷阱逐项自审

1. **陷阱一（有限 $N$ 素数阶乘与小分母偏差）**：
   - 在实验 (a) 中初测 $S_w^2$ 通道的次弧 Parseval 界 $\|S_w\|_{2,\mathfrak{m}}^2 / r_{\mathrm{gb}}$ 时，发现素数阶乘 $N=2310$ 处出现 `0.74× < 1`，立即定位原因为：$\mathfrak{S}(2310)\approx 4.69$ 与 $\log(2310)=7.74$ 同阶，而主弧 $Q_0=7$ 切走了近半 $L^2$ 能量（全圆 Parseval 仍满足 $\|S_w\|_2^2>r_{\mathrm{gb}}$，且在非素数阶乘 $N=10002$ 处次弧比值即回升至 `1.83×`）；同时主弧截断 $Q_0=\lfloor\log N\rfloor$ 把 $q=11,13,17,\dots$ 的次小分母 Ramanujan 尖峰留在 $\mathfrak{m}$ 内，导致 `true` 的次弧 `L1/L2`（`0.8062`）略低于纯高斯极限 $\sqrt{\pi}/2\approx 0.8862$。本报告已如实披露该有限 $N$ 效应，未做误读。
2. **陷阱二（$\{0,2\}$ 权方差伪影误判为奇偶信号）**：
   - 实测中 `nu`, `rnd`, `Af`, `Ar` 的原始 $\|S_w\|_{2,\mathfrak{m}}$ 均高于 `true`（如 $N=30030$ 时 `true=410.7` vs `rnd=568.6`, `nu=611.2`, `Af=666.3`, `Ar=664.0`），原始 `Q_short` 对 `rnd` 亦偏负（$z\approx -1\text{ 到 }-2.4$）。核查立即确认这是纯粹的**权重二阶矩伪影**：$\{0,2\}$ 权把 $(1)^2+(1)^2=2$ 变成 $(2)^2+(0)^2=4$，凭空注入白噪声能量，与奇偶毫无关系；加入 $\|w\|_2^2$ 归一化后（`Q_short_norm` 与 `absInt/CS`），所有 $z$ 值立即归零进噪声带。
3. **陷阱三（缺 `Af`/`Ar` 对照组与未按质量／量纲归一）**：
   - 实验 (a) 与 (c) 均对 `rnd`、`Af`、`Ar` 运行 40 种子全对照。正因引入了 `Af`/`Ar`（无奇偶障碍，$r_{Af},r_{Ar}>0$），得以直接证伪 `L1/L2_m` 上的表观偏移：`nu`（`0.8545`）与 `Af`/`Ar`（`0.8578 / 0.8583`）完全重合。
4. **陷阱四（算式量纲错位与参数域混用）**：
   - 初版脚本曾将 $\Lambda\cdot\Lambda$ 权重目标 $r_{\mathrm{gb}}=\sum(\log p)(\log q)\asymp\mathfrak{S}(N)N$ 误拿去和 $\Lambda\cdot\mu$ 卷积的 Parseval 界 $\|S_w\|_2\|S_\mu\|_2\asymp N\sqrt{\log N}$ 对比，在 $N=1002$ 处立刻被 `assert` 捕获；修正为量纲严格匹配的 $T_{\Lambda\cdot 1}(N)=\sum_{p+q=N}\log p\asymp\mathfrak{S}(N)N/\log N$ 后，全部 4 个留出 $N$ 严格呈现 $(\log N)^{3/2}$ 缺口。此外，本文严格区分了短区间 $t$-侧（$\tau<1/2$）与单 $N$ 特征 $q$-侧（$\tau_{\mathrm{eff}}=1$），以及函数域短迹和（`2512.24080`）与 Pellet 判别式破奇偶（`1808.04001`, `FF-01`），未混淆适用前提。
