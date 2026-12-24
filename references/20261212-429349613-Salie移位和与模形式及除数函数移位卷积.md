# Shifted bilinear sums of Salié sums（Shparlinski–Xiao 2601.10113v1）、Siegel modular forms of degree 2 shifted convolution（Leung–Young 2511.19303v1）与 Smoothed Shifted Convolutions of Generalised Divisor Functions（Lau 2509.07556v2）

Igor E. Shparlinski（UNSW）, Yixiu Xiao（上海交通大学）；Wing Hong Leung, Matthew P. Young（Rutgers University）；Cheuk Fung (Joshua) Lau（University of Oxford）

https://arxiv.org/abs/2601.10113 ; https://arxiv.org/abs/2511.19303 ; https://arxiv.org/abs/2509.07556

原文 HTML 全读（三篇均已拉取原文 HTML 逐节核对主定理、参数范围、证明机制与显式局限）

## 结论（原文精确陈述）

### 1. Igor E. Shparlinski & Yixiu Xiao（`arXiv:2601.10113v1`，2026-01-15）
- **核心恒等式（eq. (1.1)–(1.2)）**：设 $q$ 为大素数，$\gcd(a\lambda,q)=1$，$b\not\equiv 0\pmod q$，$\mu\equiv \lambda/2\pmod q$。Salié 和 $S(t;q)=\sum_{z\in\mathbb{F}_q^*}(\frac{z}{q})e_q(tz+z^{-1})$ 精确编码移位乘积的模平方根 Weyl 和：
  $$\sum_{x^2\equiv amn+b\bmod q} e_q(\lambda x) = \varepsilon_q^{-1} q^{-1/2} S(\mu^2(amn+b);q)\qquad (\gcd(amn+b,q)=1,\;\varepsilon_q=1\text{ 或 }i).$$
- **双线性主定理（§2.1）**：
  - **Theorem 2.1（光滑和）**：$|U_{a,b,\lambda}(m,N)|\ll q^{1/2}\log q$。
  - **Theorem 2.2（Type I，$M\le q,\;MN\le q^{3/2},\;M\le N^2$）**：$|V_{a,b,\lambda}(\boldsymbol{\alpha};M,\mathcal{N})|\le \sqrt{\|\boldsymbol{\alpha}\|_1\|\boldsymbol{\alpha}\|_2}\,M^{1/12}N^{7/12}q^{1/4+o(1)}$（对 $M\asymp N$ 在 $M\ge q^{3/7+\varepsilon}$ 非平凡）。
  - **Theorem 2.3（光滑化 Type I，$MN\ll q$，固定 $r\ge 2$）**：$|V_{a,b,\lambda}(\boldsymbol{\alpha},\boldsymbol{\varphi};M,\mathcal{N})|\le (M^{3/2-1/2r}N^{1/2+1/2r}+M^{1-1/2r}N^{1/2r}q^{1/2-1/4r})q^{o(1)}$（仅在 $N\gg M$ 非平凡）。
  - **Theorem 2.5（一般 Type II）**：$|W_{a,b,\lambda}(\boldsymbol{\alpha},\boldsymbol{\beta};M,N)|\ll \|\boldsymbol{\alpha}\|_2\|\boldsymbol{\beta}\|_\infty(M^{1/2}N^{1/2}+M^{1/2}Nq^{-1/4}+Nq^{1/4}(\log q)^{1/2})$（与 Fouvry–Kowalski–Michel [15, Thm 1.17] 同形）。
  - **Corollary 2.8（截断双曲 Type II，$mn\le P,\;m\ge U,\;n\ge V$）**：$|T_{a,b,\lambda}|\le (PV^{-1/2}+Pq^{-1/4}+Pq^{1/4}U^{-1/2})(Pq)^{o(1)}$。
- **素数应用（§2.2，Theorems 2.10–2.11 & Corollary 2.13）**：经 Vaughan 与 Heath-Brown 恒等式组合 Type I/II，得移位素数模平方根 Weyl 和 $S_{a,b,\lambda}(P)=\sum_{p\le P}\sum_{x^2\equiv ap+b\bmod q}e_q(\lambda x)$ 与区间 $[0,H)$ 偏差界：
  $$|S_{a,b,\lambda}(P)|\;\le\; P^{o(1)}\begin{cases}P^{7/9}q^{1/6}, & P\in(q^{3/4},q^{3/2}],\\ P^{5/6}q^{1/12}, & P\in(q^{3/2},q^2],\\ Pq^{-1/4}, & P>q^2,\end{cases}$$
  在 $P\ge q^{3/4+\varepsilon}$ 上非平凡（与 BFKKM [6, Thm 1.8] 素数 Kloosterman 界同形）。

### 2. Wing Hong Leung & Matthew P. Young（`arXiv:2511.19303v1`，2025-11-24）
- **主定理（Theorem 1.1，eq. (1.5)）**：设 $F\in S_k(\mathrm{Sp}_4(\mathbb{Z}))$ 为固定全纯 2 阶 Siegel 尖点形式，正规化傅里叶系数 $\widetilde{a_F}(M)=a_F(M)\det(M)^{-(k/2-3/4)}$（指标为正定半整 $2\times 2$ 矩阵 $M\in\Lambda^+$）。对固定非零移位矩阵 $Q\in\Lambda$ 与由 Poincaré 级数 $P_Q(Z,\phi_N)$ 诱导的矩阵 Laplace 检验权 $W_N(M_1,M_2,\varphi)$（支集约在 $\|M_i\|\ll N$，平凡界 $N^{3+\varepsilon}$），无条件证明首个高秩（超 $\mathrm{GL}_2$）双尖点移位卷积幂次节省界：
  $$\left|\langle F P_Q(\cdot,\phi_N), F\rangle\right| = \left|\sum_{\substack{M_1,M_2\in\Lambda^+\\ M_1+Q=M_2}}\widetilde{a_F}(M_1)\overline{\widetilde{a_F}(M_2)}W_N(M_1,M_2,\varphi)\right|\;\ll_{Q,F,\varphi,\varepsilon}\;N^{5/2+\varepsilon}.$$
- **方法**：将 Duke–Friedlander–Iwaniec（DFI）$\delta$ 方法与 Nelson 不完备 Eisenstein 恒等式 $1=E(Z,g)$ 推广至 $\mathrm{Sp}_4(\mathbb{Z})$（Theorem 4.5，双复变量、12 条极线），通过直接展开 $\langle F E(\cdot,g) P_Q, F\rangle$ 绕开 Voronoi 公式而**本质依赖 $F$ 的完整 $\mathrm{Sp}_4(\mathbb{Z})$ 自守性**，再利用 Kitaoka 辛 Kloosterman 和界（归结于 Weil 界）与矩阵同余计数（§3）完成估计。
- **原文显式局限（§1.1, §1.5）**：① $\mathrm{GL}_m$（$m\ge 3$）双尖点移位卷积仍完全未解；② $F$ 与移位 $Q$ 均须固定；③ 检验函数 $W_N$ 被锁定在矩阵 Laplace 变换全纯像内，广义辛 $\delta$ 方法尚未建立。

### 3. Cheuk Fung (Joshua) Lau（`arXiv:2509.07556v2`，2025-09-09 / rev. 2026-07-09）
- **主定理（Theorem 1.1 & Theorem 1.2）**：设 $w:[1/2,1]\to[0,\infty)$ 光滑紧支，$k\ge 4$，非零整数 $h$ 满足 $|h|\ll x^{25/28-\eta}$（$0<\eta<25/28$）。则广义除数函数 $d_k(n)$ 与普通除数函数 $d(n)=d_2(n)$ 的光滑移位卷积满足**幂次节省指数与 $k$ 无关**的渐近公式（改进 Topacogullari 2018）：
  $$\sum_n w\!\left(\frac{n}{x}\right)d_k(n)d(n+h) = xP_{k,h,w}(\log x) + O_{k,w,\varepsilon}\!\left(x^{1-\frac{7}{128}\eta+\varepsilon}+x^{\frac{127}{128}+\varepsilon}\right).$$
  Theorem 1.2 给出对 $0\le\delta\le 1/16$、$|h|\ll x^{1-\varepsilon}$ 含 Kim–Sarnak 界 $\theta=7/64$ 的一般形式；但隐含常数 $O_{k,w,\varepsilon}$ 依赖 $k$，且作者明确指出硬截断（sharp cutoff）下与 $k$ 一致的幂次节省目前不可及。
- **核心机制（§2，eq. (2.4)–(2.6)）**：二进分解 $n=a_1\cdots a_k$（$a_i\asymp A_i$）为三种区间：单大因子 $A_1\gg x^{1/3+\frac23\delta}$ 或双大因子 $A_1A_2\gg x^{1/2+\delta}$ 用 **Voronoi 公式**（依赖变量 $a_i$ 为无权光滑整数！）；余下必存在中段子积 $A=\prod_{i\in I}A_i\in[x^{2\delta}, x^{1/3-\frac43\delta}]$，经 Cauchy–Schwarz 化为 $\sum_n w_1(r_1n/x)w_2(r_2n/x)d(r_1n+h)d(r_2n+h)$，重写为行列式方程 $r_2 ad-r_1 bc=h(r_2-r_1)$，调用 **Grimmelt–Merikoski（2024, Thm 10.1）** 在 $\Gamma_2(r_2,r_1)\backslash\mathrm{SL}_2(\mathbb{Z})$ 上的谱估计（Theorem 5.2），得关键误差界（式 (2.6)，Ramanujan 假定下）：
  $$R(A)\;\ll\;\frac{x^{1+\varepsilon}}{A^{1/2}} + A^{3/4}x^{3/4+\varepsilon}.$$

## 对我们的意义（单固定偶数 $N$ 强哥德巴赫与 `II_roughP2` 准入墙）

详见 N10 报告，三项 2025–2026 移位卷积前沿引擎均无法触及 `II_roughP2`（$p_1p_2+q'=N,\;p_1,p_2>N^{1/3}$）或打破单 $N$ 奇偶障碍：
1. **Shparlinski–Xiao（`2601.10113v1`）→ v3.0 第 1 档封死（`[Lean 底座 + 纸面严格 + 数值]`）**：
   - 取 $a=-1,b=N$ 得模 $q$ 周期有界核 $\Phi_{q,h}(m)=\sum_{x^2\equiv m\bmod q}e_q(hx)$（$|\Phi|\le 2$）。
   - **线性版本** $L_{\mathrm{Salie}}(w;q,h)=\sum_{p\in P_N}w(p)\Phi_{q,h}(N-p)$ 属预先固定线性族，由 `T4Variance.lean`（`exists_good_orientation_log`）直接封入第 1 档；在 6 留出偶数上，T4 联合 9 检验 Hoeffding 窗仅为 Shparlinski–Xiao Thm 2.11 误差界 $N^{7/9}q^{1/6}$ 的 `0.7%–5.5%`，且 `90%–97%` 的 `rnd` 实现同时落窗、`nu_rough_bal` 与 `Af/Ar` 噪声完全混同。
   - **双线性版本** $B_{\mathrm{Salie}}^{\mathrm{off}}(w;q,h)=\sum_{p_1\neq p_2,\,p_1p_2<N}w(p_1)w(p_2)\Phi_{q,h}(N-p_1p_2)$：**代数无碰撞定理**——凡 $p_1,p_2\ge 2$ 且 $p_1p_2<N$，必有 $(p_1-1)(p_2-1)\ge 1\implies p_1+p_2\le p_1p_2<N$，**哥猜碰撞数为精确 $0$**！故按 v3.0 定理 A(1)（`Inverse.lean: avg_generic`）恒有 $\mathbb{E}[B_{\mathrm{Salie}}^{\mathrm{off}}(w_{\mathrm{rnd}})]=B_{\mathrm{Salie}}^{\mathrm{off}}(w_0)$，单侧门槛当场第 1 档判死。且固定素模 $q\ll N^{4/3-\varepsilon}$ 的模平方根核对 $N-p_1p_2$ 是素数还是 $P_2/P_3$ 彻底盲视。
2. **Leung–Young（`2511.19303v1`）→ 自守刚性隔离（v3.0 第 3 档结构壁垒，`[文献 + 纸面严格]`）**：
   - 展开 $\langle F E(\cdot,g)P_Q,F\rangle$ 绝对依赖 $F\in S_k(\mathrm{Sp}_4(\mathbb{Z}))$ 的完整辛自守性；$\Lambda(n)$ 与粗糙半素数指示 $\mathbf{1}_{P_{2,\mathrm{rough}}}(n)$ 均非自守，且 $Q$ 固定、$W_N$ 须为矩阵 Laplace 全纯像、系数 $a_F(M)$ 非乘性，完全无法承接单 $N$ 标量移位 $N-p_1p_2$。
3. **Lau（`2509.07556v2`）→ 五重结构壁垒与精确 $N^{1/3}$ 粗糙截断撞墙（`[文献 + 纸面严格 + 数值]`）**：
   - ① 仅处理不对称的 $d_k*d_2$，Linnik 分解 $\Lambda(n)\Lambda(N-n)$ 所需的一切 $d_k*d_j$（$k,j\ge 3$）及 $k\to\log N$ 隐含常数一致性均未触及；
   - ② **精确 $N^{1/3}$ 粗糙墙（eq. (2.6)）**：Lau 的 Cauchy–Schwarz + Grimmelt–Merikoski 谱误差 $R(A)\ll xA^{-1/2}+A^{3/4}x^{3/4}$ 仅在 $A<x^{1/3}$ 上非平凡！而 `II_roughP2`（及 `nu_rough_bal` 全部质量搬移）满足 $p_1,p_2>N^{1/3}$，**$0\%$ 落入 Lau 的谱窗口**（6 留出偶数实测最小相对误差 $A^{3/4}N^{3/4}/N\in[1.050,1.208]>1$），且素数变量 $p_1,p_2$ 非光滑整数，无法调用 eq. (2.4)–(2.5) 的 Voronoi 补救；
   - ③ 即使已知定深度 $d_k*d_2$ 移位卷积，对 `nu` 与 `nu_rough_bal` 仍属除数级 Type-I 盲区。

## 我们的评估与证据等级

- **三篇论文主定理、方法与局限**：文献（预印本未审，原文 HTML 全读逐项校对）。
- **Salié 恒等式、无碰撞定理 $p_1+p_2\le p_1p_2<N$、T4 封死与 Lau eq. (2.6) 的 $N^{1/3}$ 精确平凡化墙**：纸面严格＋数值 `assert` 核验（`n10_neg_moments_shifted_conv_check.py`，6 留出偶数全 8 模型＋120 种子 `rnd`）。

- N10-2026前沿Dirichlet负矩与高秩移位双线性卷积边界探索-20261206.md

## 变更

- 2026-12-06：首次建卡（N10 方向拉取 `2601.10113v1`、`2511.19303v1`、`2509.07556v2` 原文 HTML 精读并完成对手沙盒检验后撰写）。
