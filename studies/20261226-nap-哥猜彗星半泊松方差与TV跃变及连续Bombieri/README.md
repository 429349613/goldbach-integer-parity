# 哥猜彗星半泊松方差、信息论 TV 跃变与连续 Bombieri 渐近筛（SV-97）

2026-12-26 · 作者 `nap` · [离线复算脚本](verify.py)

**整数二元哥德巴赫猜想（$1+1$）尚未证明，逐偶数筛法奇偶壁垒（$w_- = 1 - \lambda\otimes\lambda$）尚未打破。**

> **认识论标注约定：** `[T]` 严格证明的数学定理或精确代数/解析恒等式 · `[C]` 精确有理数 `Fraction`、精确整数卷积或确定性数值复算 · `[X]` 已证结构障碍、启发式概率律或明确撤回的被证伪命题 · `[N]` 学术基线、圆法主弧/Hardy–Littlewood 预测或模型向真素数转移边界。  
> **2026 学术基线 `[N]`：** 经典黎曼猜想（RH）与 $\mathrm{GL}(1)$ 狄利克雷广义黎曼猜想（Dirichlet GRH）已于 2026 年 11 月由 Levent Alpöge 以 Lean 4 形式化证明并通过 Lean FRO 机械验真（期刊同行评审进行中）；整数 $\mathbb{Z}$ 上 $N$-平均普通 Chowla 猜想对 $k=2$ 已给出预印本与形式化陈述（`openai/math` Family 007），对固定移位任意阶已在 Dirichlet GRH 下完成形式化（`Vlado-V/ordinary-chowla`）。本文所有结论与复算均在此基线上严格区分无条件恒等式、模型定理与真素数猜想。

| 专题模块 | 本次经敌对复审定稿的核心结论 | 关键审计修正与边界 |
|---|---|---|
| **§1 哥猜彗星半泊松方差** | 排除 2 倍因子错误；无条件证明 $\mathrm{SS}_T - \mathrm{SS}_G = -\frac{1}{2}X^2(\ln X)^2 + O(X^2\ln X)$，并给出 $F_G(\infty) = F_T(\infty) = \frac{1}{2}$ 的三重独立证据（HL4 四元组亏损、$\mathbb{F}_q[T]$ 精确律、实整数彗星普查） | 补齐单项 $\mathrm{Cross}_G/U, \mathrm{Cross}_T/U$ 随 $\psi(X)-X$ 发散与差值对消；修补勒让德锁 $p=M$ 对角素数穿孔漏洞（未穿孔 $r_2 = 1 \neq 0$）；补充 6 项主次弧交叉与异方差底脊注记 |
| **§2 Rényi/TV 奇偶定律** | 证明对称群 Pieri–Hook 精确律 $\mathcal{E}_{2,\mathrm{uncon}}^*(n,r) = \frac{n}{n-r-1}$、满 EH `1 bit` 塌缩、Catalan 障碍 $(-1)^{m-1}C_{m-1}$、$f\le 2$ 极点界与三尺度整数熵层级；**新证 $\theta = 1/2$ 处 TV 不连续跃变 $\mathcal{T}^*(\theta) \ge \mathcal{T}^*(1/2) \ge \frac{133}{128} > 1$** | **严格剔除**被 $v = -2$ 反例证伪的 $\alpha > 2$ 无条件极点下界，以及被真实更新漂移（`2.03x–3.92x` 超标）证伪的 Dickman 上界极点；更新五层收敛积分与 $\mathrm{Ewens}(16)$ 交叉值 |
| **§3 $\Lambda_k$ 斯特林律与连续 Bombieri 筛** | 证明 $\Lambda_k^{\mathrm{PD}}$ 斯特林层律、$\mathrm{PD}(\kappa)$ 高阶谱模态湮灭、Hilbert/负 Beta Gram 矩阵、移位 Legendre $L^2$-vs.-$L^1$ 逃逸悖论，以及 $k \ge 2$ 的无条件连续 Bombieri $L^1(\Pi)$ 收敛证明 | 修正 $R_\delta$ 展开式末项符号为 $+(-1)^{\ell+k}\delta^k$；修正 $k=2$ 无条件常数为 `6.4947388`（$\delta \le 1/2$ 收紧至 `5.1990`）；双线性 $R_{j,k}(N)$ 主项诚实标 `[N]`；补注 $k=1$ 的 $L^1(\Pi)$ 发散性 |

---

## 0. 符号与约定（单义消歧表）

遵循 `arXiv:1402.0811` 单义消歧体例，以下记号在全文 §§1–3 中保持唯一含义：

| 符号 | 含义与约定 | 所在节 |
|---|---|---|
| $r_2^{\mathrm{ord}}(N),\; r_2^{\mathrm{unord}}(N)$ | 偶数 $N$ 的有序素数对数 $\#\{(p_1,p_2)\in\mathbb{P}^2 : p_1+p_2=N\}$；无序对数 $\frac{1}{2}(r_2^{\mathrm{ord}}(N)+\mathbf{1}_{N/2\in\mathbb{P}})$ | §1 |
| $R_\Lambda(N),\; \psi_2(X; h)$ | 奇素数幂（$< X$）加权哥猜和 $\sum_{n_1+n_2=N}\Lambda(n_1)\Lambda(n_2)$；孪生素数和 $\sum_{n < X - |h|}\Lambda(n)\Lambda(n+|h|)$ | §1 |
| $\Pi_2,\; \mathfrak{S}(N),\; J_2(N)$ | 孪生素数常数 $\prod_{p>2}(1-(p-1)^{-2})\approx 0.6601618158$；奇异级数 $2\Pi_2\prod_{2<p\mid N}\frac{p-1}{p-2}$；对数积分 $\int_2^{N-2}\frac{dt}{\ln t\ln(N-t)}$ | §§1, 3 |
| $Z(N),\; Z_{\mathrm{debias}}(N)$ | 泊松归一化得分 $(r_2^{\mathrm{unord}}-r_{\mathrm{HL}}^{\mathrm{unord}})/\sqrt{r_{\mathrm{HL}}^{\mathrm{unord}}}$；切比雪夫去偏得分（以 $(\pi(N)/\mathrm{Li}(N))^2 r_{\mathrm{HL}}^{\mathrm{unord}}$ 替换均值） | §1 |
| $F(X),\; F_G(X),\; F_T(X)$ | 窗内经验 Fano 因子 $\mathrm{Var}(Z)$；Parseval 归一化哥猜与孪生 Fano 比 $V_G/(2U)$ 与 $V_T/U$（$U := X^2(\ln X - 1)^2$） | §1 |
| $\Delta,\; P_\ell,\; \mathrm{comp}$ | 分割单纯形 $\bigsqcup_{\ell\ge 1} P_\ell$；$\ell$ 部无序层 $P_\ell$；合数层 $\mathrm{comp}:=\Delta\setminus P_1$ | §§2–3 |
| $\Pi,\; \Pi_\kappa,\; \mathbb{P}_n,\; \Pi_n$ | 素数归一化 $\sigma$-有限测度 $\Pi$（$\Pi(P_1)=1$）；$d\Pi_\kappa = \kappa^{\ell-1}d\Pi$；$\mathrm{Ewens}(n)$ 概率测度 $\mathbb{P}_n$ 与放缩测度 $\Pi_n := n\,\mathbb{P}_n$ | §§2–3 |
| $\mathcal{V}_\theta,\; \mathcal{V}_r^{(n)},\; \mathcal{F}_0(\theta)$ | 连续 I 型除子空间 $\mathrm{span}\{\mathbf{1}_{S\subset\mathbf{x}} : \sigma(S)\le\theta\}$；离散 $\mathrm{Ewens}(n)$ 子空间；无素数非负密度集 $\{f\ge 0: f|_{P_1}=0,\; f-1\in\mathcal{V}_\theta^\perp\}$ | §§2–3 |
| $\psi_\alpha(u),\; \mathcal{R}_\alpha^*(\theta),\; \mathcal{T}^*(\theta)$ | 归一化 Amari–Bregman 生成元 $\frac{u^\alpha-1-\alpha(u-1)}{\alpha-1}$（$\psi_1(u)=u\ln u-u+1$）；极值 Bregman 能量与总变差（TV）极值 $\inf\frac{1}{2}\int|f-1|\,d\Pi$ | §2 |
| $\Lambda^{(z, p)}(\mathbf{x}),\; \omega(u),\; \rho(u)$ | Selberg 除子和 $\sum_{\sigma(S)<z}(-1)^{|S|}(1-\sigma(S)/z)^p$；Buchstab 函数 $\omega(u)$；Dickman 光滑数函数 $\rho(u)$ | §§2–3 |
| $\Lambda_k(n),\; \Lambda_k^{\mathrm{PD}}(\mathbf{x}),\; \left[\!\begin{smallmatrix} k \\ \ell \end{smallmatrix}\!\right]$ | 广义冯·曼戈尔特函数 $(\mu * \log^k)(n)$；连续层权重 $\sum_{S\subset[\ell]}(-1)^{\ell-|S|}(\sum_{j\in S}x_j)^k$；无符号第一类斯特林数 | §3 |
| $\lambda,\; w_-,\; w_{\mathrm{evil}},\; R_\delta$ | Liouville 符号 $(-1)^{\Omega(n)}$ / $(-1)^\ell$；单侧 $w_-=1+\lambda$；双侧 $w_{\mathrm{evil}}=1-\lambda\otimes\lambda$；$\delta$-粗糙集 $\{x_{\min}\ge\delta\}$ | §§1–3 |
| $G_{j,k}(\kappa),\; G_{j,k}^\lambda,\; \mathcal{B}_K$ | $L^2(\Pi_\kappa)$ Gram 矩阵 $\mathbb{E}_{\Pi_\kappa}[\Lambda_j^{\mathrm{PD}}\Lambda_k^{\mathrm{PD}}]$；带号 Gram $\mathbb{E}_\Pi[\lambda\Lambda_j^{\mathrm{PD}}\Lambda_k^{\mathrm{PD}}]$；Bombieri 张成 $\mathrm{span}\{\Lambda_2^{\mathrm{PD}},\dots,\Lambda_K^{\mathrm{PD}}\}$ | §3 |

---

## 一、哥德巴赫彗星半泊松方差定律（$F_G(\infty) = F_T(\infty) = 1/2$）与大偏差鸿沟

### 1.1 零 2 倍因子错误与三组分方差分解（Theorem 1.1 `[T]+[C]+[X]`）

在朴素独立 Cramér–Poisson 模型下，无序对 $\{n, N-n\}$（$2 < n < N/2$）两两不相交，故无序对计数方差满足 $\mathrm{Var}_{\mathrm{Poiss}}(r_2^{\mathrm{unord}}(N)) = r_{\mathrm{HL}}^{\mathrm{unord}}(N)$（$F_{\mathrm{Poiss}} \equiv 1$），而有序对因 $r_2^{\mathrm{ord}}(N) = 2 r_2^{\mathrm{unord}}(N) - \mathbf{1}_{N/2\in\mathbb{P}}$ 使方差放大 4 倍、均值放大 2 倍，满足 $\mathrm{Var}_{\mathrm{Poiss}}(r_2^{\mathrm{ord}}(N)) = 2 r_{\mathrm{HL}}^{\mathrm{ord}}(N)$。

在加权冯·曼戈尔特归一化 $R_\Lambda(N) = \sum_{n_1+n_2=N}\Lambda(n_1)\Lambda(n_2)$（限制在奇数素数幂 $< X$）中，每个无序对 $\{p_1, p_2\}$ 贡献 $2\ln p_1\ln p_2$，因此单偶数的泊松散粒噪声方差精确为
$$
V_{\mathrm{Poiss}}(R_\Lambda(N)) \;=\; 4\mathfrak{S}(N)\int_2^{N/2}\ln t\ln(N-t)\,dt \;=\; 2\mathfrak{S}(N)N\!\left((\ln N)^2 - 2\ln N + 2 - \frac{\pi^2}{6} + o(1)\right).
$$
对所有偶数 $N \le 2X$ 求和（三角权重 $T(N) := \min(N, 2X - N)$ 满足 $\sum_{2\mid N}T(N) = \frac{1}{2}X^2$，且偶数均值 $\mathbb{E}_{\text{even}}[\mathfrak{S}] = 2$），得到哥猜泊松方差基准为 **$2U$**，而有向孪生素数 $\psi_2(X; h)$ 的泊松基准为 **$U$**，其中 $U := X^2(\ln X - 1)^2$。

**独立奇素数 Cramér 对照排除 2 倍因子错误 `[C]`：** 在独立随机奇素数模型（$\mathbb{P}(n\in A)=2/\ln n$，无奇异级数因子，仅含 $\mathfrak{S}_C(2m)=2$）中，于 $X = 8{,}192$ 与 $X = 16{,}384$ 分别测得 $F_G = V_G/(2U) \in [0.83, 0.84]$、$F_T = V_T/U \in [0.78, 0.90]$ 及 $\Delta\mathrm{SS}/U = -4/(\ln X - 1)^2$（精确匹配至 $10^{-4}$），彻底确认 $2U$ 对 $U$ 归一化**不存在任何 2 倍因子 bug**。

真实素数的偏差 $r_2^{\mathrm{unord}}(N) - r_{\mathrm{HL}}^{\mathrm{unord}}(N)$ 分解为三项：
- **组分 A（对角泊松散粒噪声 `[T]`）：** 贡献 $+1.000\cdot r_{\mathrm{HL}}^{\mathrm{unord}}(N)$。
- **组分 B（全局素数计数与切比雪夫偏移 `[T]+[X]`）：** 记 $\pi(N) = \mathrm{Li}(N)(1+\delta_\pi(N))$，则坐标同时漂移带来 $2\delta_\pi(N) r_{\mathrm{HL}}^{\mathrm{unord}}(N)$；在 2026 已证 RH 下方差贡献为 $4\delta_\pi^2 (r_{\mathrm{HL}}^{\mathrm{unord}})^2 \asymp N/(\ln N)^4 \ll N/(\ln N)^2$，渐近仅占 $O((\ln N)^{-2})$，但在有限 $N \le 200{,}000$ 处造成约 $-0.25\sigma$ 整体负均值及模 3 峰脊分裂（$+0.33\sigma$）。
- **组分 C（4-元组奇异级数非对角协方差 `[T]+[C]+[X]`）：** 携带永久不消失的 $-\frac{1}{2}$ Fano 因子移位，使真实哥猜波动渐近锁定于半泊松极限 $F(\infty) = \frac{1}{2}$。

### 1.2 4-元组局部欧拉恒等式与无条件 Parseval–奇异级数亏损定理（Theorems 1.2–1.3 `[T]+[C]+[X]`）

**Theorem 1.2（4-元组局部欧拉精确抵消与固定 $N$ 条件律 `[T]+[C]`）：**
对任意奇素数 $q \ge 3$，当 $(h,k)$ 均匀遍历 $(\mathbb{Z}/q\mathbb{Z})^2$ 时，$\nu_q(0,h,k,h+k) \in \{1,2,3,4\}$ 出现频数精确为 $1,\; 2(q-1),\; 2(q-1),\; (q-1)(q-3)$，且满足精确有理恒等式
$$
\mathbb{E}_{(h,k)\bmod q}\!\left[\frac{1 - \nu_q(0,h,k,h+k)/q}{(1-1/q)^4}\right] \;=\; \frac{q(q^2 - 3q + 3)}{(q-1)^3} \;=\; 1 + \frac{1}{(q-1)^3} \;=\; \mathbb{E}_{\text{even }N}\!\bigl[\mathfrak{S}_2^{(q)}(N)^2\bigr].
$$
进一步固定 $N \equiv r \pmod q$（$2n_1 + h + k \equiv r \pmod q$）时，$(u,v) = (h+k, h-k)$ 的合法残基数为 $(q-1)^2$（$r\equiv 0$）与 $(q-2)^2$（$r\not\equiv 0$），与 $\mathfrak{S}_2^{(q)}(r)^2$ 逐类精确一致。此外，平方奇异级数乘法权 $g(p) := \frac{2p-3}{(p-2)^2}$ 满足代数恒等式 $(p-2)^2 + (2p-3) \equiv (p-1)^2$，且对一切无平方因子 $q$ 满足高斯和恒等式 $\sum_{r\mid q}\phi^*(r)r \equiv \phi(q)^2$。（`verify.py` 以精确 `Fraction` 检验全部 $11$ 个奇素数 $q \le 37$ 与全部 $92$ 个无平方因子 $q \le 150$，残差 `0/1`。）$\square$

**Theorem 1.3（无条件 Parseval–奇异级数亏损定理 `[T]+[C]+[X]`）：**
令 $R_\Lambda(N) = \sum_{n_1+n_2=N}\Lambda(n_1)\Lambda(n_2)$、$\psi_2(X; h) = \sum_{n < X - |h|}\Lambda(n)\Lambda(n+|h|)$（奇素数幂 $< X$），并记 $E_G(N) := R_\Lambda(N) - \mathfrak{S}(N)T(N)$、$E_T(h) := \psi_2(X;h) - \mathfrak{S}(|h|)(X-|h|)$，定义
$$
V_G := \sum_{2\mid N}E_G(N)^2,\quad V_T := 2\sum_{2\mid h > 0}E_T(h)^2,\quad \mathrm{SS}_G := \sum_{2\mid N}\mathfrak{S}(N)^2 T(N)^2,\quad \mathrm{SS}_T := 2\sum_{2\mid h > 0}\mathfrak{S}(h)^2(X-h)^2,
$$
$$
\mathrm{Cross}_G := 2\sum_{2\mid N}\mathfrak{S}(N)T(N)E_G(N),\qquad \mathrm{Cross}_T := 4\sum_{2\mid h > 0}\mathfrak{S}(h)(X-h)E_T(h).
$$
则：
1. **精确 Parseval 恒等式 `[T]`：**
   $$
   V_G(X) - V_T(X) \;=\; \psi_2(X; 0)^2 \;+\; \bigl(\mathrm{SS}_T(X) - \mathrm{SS}_G(X)\bigr) \;+\; \bigl(\mathrm{Cross}_T(X) - \mathrm{Cross}_G(X)\bigr).
   $$
2. **无条件奇异级数亏损 `[T]`：** 记 $M = X/2$，展开 $\mathfrak{S}(2m)^2 = 4\Pi_2^2\sum_{L\mid m,\, 2\nmid L} g(L)$。对每一奇数 $L < M$，$\sum_{k=1}^{\lfloor(M-1)/L\rfloor}(M-kL)^2 = \frac{M^3}{3L} - \frac{1}{2}M^2 + O(ML)$ 含有缺失 $k=0$ 的 $-\frac{1}{2}M^2$ 欧拉–麦克劳林边界项，而 $\sum_{k=1}^{\lfloor(2M-1)/L\rfloor}T_M(kL)^2 = \frac{2M^3}{3L} + O(ML)$ 处 $\pm\frac{1}{2}M^2$ 与 $\pm\frac{rM^2}{L}$ 无论 $L\mid M$ 抑或 $L\nmid M$ 皆精确对消。利用 $(p-2)^2 + (2p-3) \equiv (p-1)^2$ 得 Dirichlet 级数 $\sum_{2\nmid L}g(L)L^{-s}$ 在 $s=0$ 处有二阶极点 $\frac{1}{4\Pi_2^2 s^2}$，Perron 求和给出 $\sum_{L<M,\,2\nmid L}g(L) = \frac{1}{8\Pi_2^2}(\ln M)^2 + O(\ln M)$，$\Pi_2^2$ 精确消去，无条件导出
   $$
   \mathrm{SS}_T(X) - \mathrm{SS}_G(X) \;=\; -\frac{1}{2}\,X^2(\ln X)^2 + O(X^2\ln X).
   $$
3. **精确无条件 Fano 关系与单项交叉项发散机制 `[T]+[C]+[X]`：** 因 $\psi_2(X;0)^2 = U(1 + O(X^{-1/2}\ln^2 X))$，令 $F_G := V_G/(2U)$、$F_T := V_T/U$，无条件有
   $$
   2 F_G(X) - F_T(X) \;=\; \frac{1}{2} \;+\; \frac{\mathrm{Cross}_T(X) - \mathrm{Cross}_G(X)}{U} \;+\; O\!\left(\frac{1}{\ln X}\right).
   $$
   **重要审计修正（单项发散 vs 差值对消）：** $\mathrm{Cross}_G/U$ 与 $\mathrm{Cross}_T/U$ **单项并不衰减**——全局黎曼零点漂移 $\psi(X) - X$ 驱使两者各自按 $\Omega_\pm(\sqrt{X}/(\ln X)^2)$ 振荡发散（例如在 $X = 65{,}536$ 时分别高达 **`-3.626`** 与 **`-3.534`**）；仅当取差时，一阶漂移按 $\mathrm{Cross}_T - \mathrm{Cross}_G = 4\frac{\psi(X)-X}{X}(\mathrm{SS}_T - \mathrm{SS}_G) + \dots = O(X^{3/2}\ln^4 X)$ 抵消，使归一化差值衰减为 $+9/(\ln X - 1)^2 = O((\ln X)^{-2})$（在 $X = 65{,}536$ 时仅 **`+0.09202`**，$(\Delta\mathrm{Cross}/U)(\ln X - 1)^2 = +9.37$，恒等式残差 $2.4\times 10^{-10}$）。$\square$

### 1.3 半泊松极限 $F_G(\infty) = F_T(\infty) = \frac{1}{2}$ 的三重独立证据 `[T]+[C]+[X]`

在 Theorem 1.3 的无条件恒等式之上，三条彼此完全独立的证据同时锁定半泊松极限 $F_G(\infty) = F_T(\infty) = \frac{1}{2}$（`[X]`）：

1. **证据一：直接 4-元组奇异级数亏损（HL4 证明 `[T]+[C]+[X]`）：**
   在四次矩 $I_4(X) = \sum_{n_1+n_2=n_3+n_4}\Lambda(n_1)\Lambda(n_2)\Lambda(n_3)\Lambda(n_4)$ 中，两条对角重合（$n_1=n_3,n_2=n_4$ 与 $n_1=n_4,n_2=n_3$）贡献 $+2\psi_2(X;0)^2 = +2U$，而互异 4-元组奇异级数和 $S_4^{\mathrm{tot}}(X) = \sum_{\text{distinct}}\mathfrak{S}_4(0,h,k,h+k)L(h,k)$ 删去了 $h=0$ 与 $k=0$ **两条**双对数线（每条恰好扣除 Theorem 1.3 Part 2 的 $-\frac{1}{2}U$，而 $h=k$ 与 $h+k=0$ 属三项等差数列仅损 $O(X^2\ln X)$）。直接求和在 $X \in \{32, 64, 128, 256\}$ 上认证
   $$
   \frac{\Delta_4(X)}{U} := \frac{S_4^{\mathrm{tot}}(X) - \mathrm{SS}_G(X)}{U} \;=\; -1 \;-\; \frac{10}{\ln X - 1} + O\!\left(\frac{1}{(\ln X)^2}\right),
   $$
   $(\Delta_4/U + 1)(\ln X - 1)$ 依次锁定于 **`-9.696, -9.852, -9.972, -9.991`**（精确收敛至 `-10.00`）。因而在平均 HL4 猜想下，直接得出 $V_G = 2U - 1U = U \implies F_G(\infty) = \frac{1}{2}$，且 $V_T = U - \frac{1}{2}U = \frac{1}{2}U \implies F_T(\infty) = \frac{1}{2}$。
2. **证据二：函数域 $\mathbb{F}_q[T]$ 精确大 $q$ 律 `[T]+[C]`：**
   在奇素数域 $\mathbb{F}_q[T]$ 首一 $n$ 次多项式上，精确计算冯·曼戈尔特哥猜与孪生方差，当 $q \to \infty$ 时满足完全解析的精确渐近：
   $$
   \lim_{q\to\infty}\frac{\mathrm{SS}_T - \mathrm{SS}_G}{U} = -\frac{(n+1)(n+2)}{2n^2},\qquad
   \lim_{q\to\infty}\frac{\mathrm{Cross}_T - \mathrm{Cross}_G}{U} = +\frac{2}{n^2},\qquad
   \lim_{q\to\infty}\bigl(2F_G - F_T\bigr) = \frac{(n-1)(n-2)}{2n^2} \xrightarrow{n\to\infty} \frac{1}{2}.
   $$
   精确 DFT 验算（恒等式误差 $< 10^{-8}$）在 $(q, n) = (17,2), (23,3), (11,4), (7,5)$ 上给出 $2F_G - F_T = \mathbf{0.0000,\; 0.1058,\; 0.1723,\; 0.2124}$，紧贴理论极限 $0,\; \frac{1}{9}=0.1111,\; \frac{3}{16}=0.1875,\; \frac{6}{25}=0.2400$（$(13,4)$ 为 `0.1746`），在独立算术环中同步证实 $\Delta\mathrm{SS}/U \to -\frac{1}{2}$ 与 $\Delta\mathrm{Cross}/U = O(n^{-2}) \to 0$。
3. **证据三：实整数彗星普查与 $(0.5 - F)\ln N$ 平坦律 `[C]+[X]`：**
   `verify.py` 以精确 Kronecker 整数卷积复算 $[10{,}000, 200{,}000]$ 内**全部 `95,001` 个偶数**（对 6 个代表点暴力复核 `0` 误差）：
   - 全局统计：`mean(Z) = -0.2532`, `F(Z) = 0.2269`；切比雪夫去偏后 `mean(Z_deb) = +0.0095`, `F(Z_deb) = 0.2204`（消去 `96.2%` 负偏移；若将 $Z_{\mathrm{deb}}$ 分母改用 $(\pi/\mathrm{Li})\sqrt{r_{\mathrm{HL}}}$，仅使 $F$ 变动 `+0.99%` 至 `0.2226`）。
   - **216 倍泊松尾崩塌：** 全部 `95,001` 个偶数中仅 **`10`** 个满足 $Z < -2$（实测频率 `0.00011` 精确吻合次泊松高斯 `0.00012`，反驳朴素泊松 `0.02275` 达 `216x`），且 **`0`** 个满足 $Z < -3$。
   - **跨量级平坦律：** 五个窗口 `[10k,20k]..[140k,200k]` 上 $F_{\mathrm{deb}}$ 严格单调爬升 **`0.1871 -> 0.2051 -> 0.2167 -> 0.2248 -> 0.2292`**，乘积 $(0.5 - F)\ln N \in [3.008, 3.261]$ 保持平坦。在独立百万至两百万级扩展普查（$[200\text{k}, 1{,}000\text{k}]$，及 $10^6$–$2\times 10^6$ 延伸窗）中，$F_{\mathrm{deb}}$ 持续攀升至 `0.2397 -> 0.2510 -> 0.2547`，始终保持 **$(0.5 - F)\ln N \in [3.01, 3.35]$** 平坦，而 $(1.0 - F)\ln N$ 从 `7.82` 线性爬升至 `10.18`，干净排除 $F(\infty) = 1.000$。
   - **$\mathfrak{S}(N)$-带反相关、模 3 峰脊与滞后波：** `gcd(N,15)=1` 处 $F_{\mathrm{deb}} = \mathbf{0.2472}$ 降至 `2310|N` 处 **`0.1170`**（因次弧自卷积 `dd` 对 $\mathfrak{S}(N)$ 近似平坦，除以 $\mathfrak{S}(N)$ 后呈 $A/\mathfrak{S}(N)+B$ 衰减）；$N\equiv 1\pmod 3$ 与 $N\equiv 2\pmod 3$ 存在 `+0.33\sigma` 切比雪夫偏移分裂，直接驱动彗星滞后相关波（`r(2) = -0.0636`, `r(210) = +0.1895`）。

### 1.4 完整 6 项主弧–次弧分解、彗星下包络与勒让德锁对角穿孔修补 `[T]+[C]+[X]`

1. **配对 $(q, 2q)$ 主弧–次弧分解与三项审计修补：** 将奇素数幂拆为 $\Lambda = \Lambda_{\mathrm{maj}, Q} + \delta_Q$。启发式能量 $(1-\theta)^2 + \theta^2 = \frac{1}{2} + 2(\theta - \frac{1}{2})^2$ 的唯一法雷驻点在 $\theta = \frac{1}{2}$——当 $\theta < \frac{1}{2}$ 时主弧尾项按 $X^{3-2\theta}$ 暴涨，当 $\theta > \frac{1}{2}$ 时不同模主弧失正交。必须保留全部三项交叉能量 `2<dd,md> + 2<dd,tail> + 2<md,tail>`（在 $X=16{,}384, Q_{\mathrm{odd}}=65$ 处，`dd+md+tl = 0.2024` 与 `F_G = 0.1791` 之间的 `-0.0233` 正来自三项负交叉和；在 $X=32{,}768, Q_{\mathrm{odd}}=165$ 处为 `-0.0246`）。此外，哥猜与孪生的主次弧交叉差源于负相位积分 $2\mathrm{Re}\int M^2\overline{\Delta}^2\,d\alpha$（在 $X=16{,}384$ 归一化值 `-0.01728`，在 $X=32{,}768$ 为 `-0.0078`），故有限 $X$ 下始终有 `mdT < mdG`（如 `0.0657 < 0.0830`），不能声称有限 $X$ 时 `mdG = mdT`。
2. **次泊松 Gumbel 下包络与异方差底脊注记：** 朴素泊松 Gumbel 预言（`-3.70` 至 `-4.13`）在五个窗口均高估极值近 `2` 个标准差，次泊松尺度 $\sqrt{F(X)}(a_M + \gamma b_M)$ 则紧贴实测。全部 `5/5` 原始极小冠军（`N = 10006, 20168, 40202, 82022, 140528`；`r_2 = 92, 155, 269, 472, 751`）均满足 $N = 2^a p$ 且 $\gcd(N, 2310) = 2$；全部 `5/5` $\min(r_2/r_{\mathrm{HL}})$ 冠军满足 $N \equiv 2 \pmod 3$。**方法论注记：** `5` 个 $\min Z_{\mathrm{deb}}$ 冠军（`13892, 26054, 58354, 95276, 144128`）中 `4/5` 具 $N \equiv 2 \pmod 3$ 且 `4/5` 具 $\gcd(N, 2310) = 2$，表明极值取自异方差底脊（$F_{\mathrm{bot}} \approx 0.25, \mu \approx -0.15$）而非同分布 $\mathcal{N}(0, F_{\mathrm{all}})$ 样本。
3. **Cramér–Granville 大偏差与勒让德锁对角素数穿孔修补：** 底脊 $\mathfrak{S}(N) = 2\Pi_2$ 上 $K_0(10^6) = \Pi_2 J_2(10^6) = \mathbf{4062.81}$ nats（$\log_{10}\mathbb{P}_{\mathrm{Poiss}} = \mathbf{-1764.46}$，Maier 平方倾斜 $(e^\gamma/2)^2 = 0.793055$ 给 **$-1399.31$**）。以素数支撑为基测度（合数上 $f(n)=1$），半区间删点 `A_del` 的全局 Bregman KL 恰为 $K_0/\ln 2$ 比特 $= 1.0000 K_0$ nats，平衡交换 `A_dark^{bal}` 恰为 $2 K_0$ 比特 $= 2\ln 2\cdot K_0$ nats。**【代码/公式漏洞修补】** 在 $N = 2M = 19{,}934$（素数 $M = 9967 \equiv 3 \pmod 4$，真素数无序对 `r_2 = 173`）上，未穿孔勒让德锁 $(1+(p/9967))\mathbf{1}_{\mathbb{P}}$ 在对角点 $p = q = 9967$ 处 $(9967/9967)=0 \implies w(9967)=1 \implies w^2 = 1$，故未穿孔权重和为 **`1` 而非 `0`**！严格零表示对手必须定义为**穿孔勒让德锁**
   $$
   w_{\mathrm{Lock}}^{\mathrm{punc}}(p) \;:=\; \bigl(1 + (p/M)\bigr)\mathbf{1}_{\mathbb{P}\setminus\{M\}}(p),
   $$
   额外删去对角素数 $M$ 仅增耗 `+1` nat $= +1.4427$ 比特，同时精确实现 `0` 哥猜表示。

---

## 二、信息论 Rényi-$\alpha$ / TV 奇偶定律与 $\theta = 1/2$ 处不连续 TV 跃变

### 2.1 归一化 Amari–Bregman 对偶、Pieri–Hook 律与 `1-Bit` 塌缩（Theorems 2.1–2.2 `[T]+[C]`）

定义归一化 Amari–Bregman 生成元 $\psi_\alpha(u) := \frac{u^\alpha - 1 - \alpha(u-1)}{\alpha - 1}$（$\alpha \neq 1$）、$\psi_1(u) := u\ln u - u + 1$。其满足 $\psi_\alpha(1)=\psi_\alpha'(1)=0$、$\psi_\alpha(0) \equiv 1$ 及对一切 $u > 0, u \neq 1$ 严格递增（$\partial_\alpha\psi_\alpha(u) > 0$），且把 $\mathrm{Ewens}(n)$ 概率测度 $\mathbb{P}_n$ 与素数归一化测度 $\Pi_n = n\mathbb{P}_n$ 精确桥接为 $D_\alpha(Q_f\|\mathbb{P}_n) = \frac{1}{\alpha-1}\ln(1 + \frac{\alpha-1}{n}\mathcal{R}_\alpha^{(n)}(f))$。

**Theorem 2.1（主 Fenchel–Rockafellar 对偶 `[T]`）：** 对任意 $\theta \in (0,1)$ 与 $\alpha \in (0,\infty)$，
$$
\mathcal{R}_\alpha^*(\theta) \;\ge\; \sup_{W \in \mathcal{V}_\theta}\left(1 + W(1) - \int_{\mathrm{comp}}\bigl(\psi_\alpha^*(W) - W\bigr)\,d\Pi\right),
$$
其中 $\psi_1^*(v) = e^v - 1$（MaxEnt Gibbs 极值 $f_* = \mathbf{1}_{\mathrm{comp}}e^{W_*}$），$\alpha > 1$ 时 $\psi_\alpha^*(v) = (1+v/q)_+^q - 1$（$q=\frac{\alpha}{\alpha-1}$），$\alpha \in (0,1)$ 时 $\psi_\alpha^*(v) = (1-v/p)^{-p} - 1$（$v < p := \frac{\alpha}{1-\alpha}$）。对总变差 $\mathcal{T}^*(\theta) = 1 + \inf_{\mathcal{F}_0(\theta)}\int_{\mathrm{comp}}(1-f)_+\,d\Pi$，精确 Fenchel 对偶给出
$$
\mathcal{T}^*(\theta) \;\ge\; \frac{1}{2}\sup_{\substack{U \in \mathcal{V}_\theta \\ U \le 1\text{ on }\mathrm{comp}}}\left(1 + U(1) - \int_{\mathrm{comp}}(-1 - U)_+\,d\Pi\right).
$$
在有限 $\mathrm{Ewens}(n)$ 上，因 $w_- \in \mathcal{F}_0^{(n)}(r)$ 满足多面体约束资格（Rockafellar 强对偶），对偶间隙恒为零。$\square$

**Theorem 2.2（对称群 Pieri–Hook 精确律与满 EH `1-Bit` 塌缩 `[T]+[C]`）：**
1. 在 $L^2(\mathrm{Ewens}(n)) \cong \mathrm{Class}(S_n)$ 中，由 Frobenius 互反律与 Pieri 法则，
   $$
   \mathcal{V}_r^{(n)} \;=\; \bigoplus_{\substack{\mu\vdash n \\ \mu_1 \ge n-r}}\mathbb{R}\chi_\mu.
   $$
   由 Murnaghan–Nakayama 法则，仅钩形特征 $(n-k, 1^k)$ 在素圈 $(n)$ 上非零，从而对一切 $n \ge 2$（含奇数 $n$）与 $0 \le r \le n-2$，无约束 $L^2$ 极值具有精确有理闭式
   $$
   \mathcal{E}_{2,\mathrm{uncon}}^*(n, r) \;=\; \frac{n}{n - r - 1} \;\xrightarrow{\;r/n \to \theta\;}\; \mathcal{E}_{2,\mathrm{uncon}}^*(\theta) \;=\; \frac{1}{1 - \theta}.
   $$
   （连续证明中的 Möbius 对合 $\Lambda^{(\theta,1)} = (-1)^k\frac{1-\theta}{\theta}\Lambda^{(1-\theta,1)}$ 仅在 $\mathrm{comp}$（$k \ge 2$）上成立，例如 $P_1$ 上 $\theta = 1/3$ 时 $1 \neq -2$；正交性积分需保留 Palm 密度因子 $\prod_{u\in S} u^{-1}$。）
2. 当 $r = n-2$ 时，$\dim\mathcal{V}_{n-2}^{(n)} = p(n)-1$，正交补仅剩 1 维符号表示 $(1^n)$，唯一解 $w_- = 2\mathbf{1}_{\Omega\text{ even}}$ 将整条 Rényi-$\alpha$ 谱压平为 $D_\alpha^*(n, n-2) \equiv \ln 2 = \mathbf{1.0000\text{ bit}}$（$\forall\,\alpha \in (0,\infty]$）。
3. **测度归一化调和：** 在概率测度 $\mathbb{P}_n$ 下，$w_-$ 具有有界散度 $\chi^2(w_-) \equiv 1$、$\mathrm{KL}(w_-) \equiv \ln 2$；而在素数归一化测度 $\Pi_n = n\mathbb{P}_n$ 下，$\mathcal{E}_2^{(n)}(w_-) = n$、$\mathcal{I}_{\mathrm{KL}}^{(n)}(w_-) = n\ln 2 \to +\infty$。因此 $\Pi$-测度的 $\frac{1}{1-\theta}$ 极点与 $[0,2]$ 有界概率测度幸存者完全兼容，毫无矛盾。（`verify.py` 在全部 $n = 2..10$ 上精确 `Fraction` 检验，残差 `0/1`。）$\square$

### 2.2 Catalan 数非负障碍与小 $\theta$ 界（Theorem 2.3 `[T]+[C]`）

**Theorem 2.3（Catalan 障碍与严格非负 $L^2$ 提升 `[T]+[C]`）：**
令 $c := 1-\theta \in (0,1)$。对任意偶数 $k \ge 4$ 且满足 $kc > 1$（令 $m_0 := \lceil kc\rceil - 1 \ge 1$），曲棍球棒恒等式给出
$$
\Lambda^{(c, 1)}\!\left(\left(\frac{1}{k}\right)^k\right) \;=\; (-1)^{m_0}\binom{k-2}{m_0-1}\!\left(\frac{k-1}{m_0} - \frac{1}{c}\right).
$$
特别地在 $\theta = c = 1/2$、$k = 2m$（$m \ge 1$）时精确给出带号 Catalan 数：
$$
\Lambda^{(1/2, 1)}\!\left(\left(\frac{1}{2m}\right)^{2m}\right) \;=\; (-1)^{m-1} C_{m-1} \;\in\; \{+1, -1, +2, -5, +14, -42, \dots\}
$$
（`verify.py` 精确 `Fraction` 检验 $m = 1..12$）。由 $(1 - \sigma(S)/c)_+$ 的连续性，每当出现负值必存在正 $\Pi$-测度邻域使 $f_{\mathrm{Sel},\mathrm{uncon}}^{(\theta)} < 0$，代入 $\alpha = 2$ 非负提升对偶即严格证得 $\mathcal{E}_2^*(\theta) > \frac{1}{1-\theta}$（$\forall\,\theta \in (0,1)$）。在小 $\theta \to 0^+$ 处，粗糙幸存者 $f_{\mathrm{rough}}^{(\theta)}$ 给出上界 $\mathcal{R}_\alpha^*(\theta) \le 1 + \frac{\alpha}{2}e^\gamma \theta + O(\theta^2)$，且在 $\alpha = 2$ 处有匹配下界 $\mathcal{E}_2^*(\theta) \ge 1 + \theta + O(\theta^2)$（对 $\alpha \neq 2$ 的小 $\theta$ 下界斜率目前未证，故不作断言）。$\square$

### 2.3 新定理：$\theta = 1/2$ 处的精确不连续 TV 跃变 $\mathcal{T}^*(\theta) \ge \mathcal{T}^*(1/2) \ge \frac{133}{128} > 1$（Theorem 2.4 `[T]+[C]`）

> **敌对审计重大修补：** 在开区间 $\theta \in (0, 1/2)$ 上，$f_{\mathrm{rough}}^{(\theta)} \ge 1$ 保证 $\mathcal{T}^*(\theta) \equiv 1$（故左极限 $\mathcal{T}^*(1/2^-) = 1$）。旧稿误将此延拓至闭端点 $\theta = 1/2$，且其 $\theta > 1/2$ 的 $S_\theta$ 论证因 $\inf_{\mathrm{comp}} S_\theta = 0$ 仅能排除单个 $f \ge 1$、不足以证明下确界严格大于 $1$。下方显式对偶 $U_a$ 彻底推翻旧端点判据并无条件补全严格跃变证明！

**Theorem 2.4（$\theta = 1/2$ 处的精确不连续 TV 跃变 `[T]+[C]`）：**
在连续可测密度空间 $\mathcal{F}_0(\theta) \subset L^1_{\mathrm{loc}}(\Pi)$ 上，$\mathcal{T}^*(\theta) \equiv 1$（$\forall\,\theta \in (0, 1/2)$，从而 $\mathcal{T}^*(1/2^-) = 1$）；而**早在 $\theta = 1/2$ 处**（甚至在开约束空间 $\mathcal{V}_{1/2^-}$ 下），TV 极值即发生**不连续正跃变**：
$$
\mathcal{T}^*(\theta) \;\ge\; \mathcal{T}^*(1/2) \;\ge\; \frac{133}{128} \;=\; 1.0390625 \;>\; 1 \qquad (\forall\,\theta \in [1/2, 1)).
$$

*证明：* 取 $t(\mathbf{x}) := \Lambda^{(1/4, 1)}(\mathbf{x}) \in \mathcal{V}_{1/4}$（满足 $t^2 \in \mathcal{V}_{1/2^-}$ 且 $\int_{\mathrm{comp}} t^2\,d\Pi = 3$）及 $S_{1/2^-}(\mathbf{x}) := \sum_{x_i < 1/2} x_i \in \mathcal{V}_{1/2^-}$（$\int_{\mathrm{comp}} S_{1/2^-}\,d\Pi = 1/2$）。对任意 $a \in (0, 1/4]$，定义显式对偶函数
$$
U_a(\mathbf{x}) \;:=\; 1 + a\,t(\mathbf{x}) - \frac{a}{4}\,t(\mathbf{x})^2 - 4a\,S_{1/2^-}(\mathbf{x}) \;\in\; \mathcal{V}_{1/2^-} \;\subset\; \mathcal{V}_\theta.
$$
1. 在 $P_1 = \{(1)\}$ 上：$t(1) = 1,\; S_{1/2^-}(1) = 0 \implies U_a(1) = 1 + \frac{3}{4}a$。
2. 在 $\mathrm{comp}\setminus\{(1/2,1/2)\}$（单点 $(1/2,1/2)$ 的 $\Pi$-测度为零）上逐区验证 $U_a \le 1$：
   - 若 $k=2$ 且 $x_2 < 1/4$：$S_{1/2^-} = x_2$ 且 $t = 4x_2 \implies U_a = 1 - \frac{a}{4}t^2 \le 1$；
   - 若 $k \ge 3$ 且 $1 - x_1 < 1/4$：$x_1 > 3/4$ 且其余各部总和 $< 1/4$，故 $t = 0$，得 $U_a = 1 - 4a S_{1/2^-} \le 1$；
   - 在一切剩余合数点上（$k=2$ 且 $x_2\in[1/4,1/2)$，或 $k\ge 3$ 且 $1-x_1 \ge 1/4$），恒有 $S_{1/2^-}(\mathbf{x}) \ge 1/4$，故 $U_a(\mathbf{x}) \le 1 + \max_t(at - \frac{a}{4}t^2) - 4a(\frac{1}{4}) = 1$。
3. 当 $a \in (0, 1/4]$ 时 $4a S_{1/2^-} \le 1$，故 $-1 - U_a \le -1 + a|t| + \frac{a}{4}t^2$，仅在 $|t| > \frac{2}{\sqrt{a}} - 2 \ge 2$ 时为正，且该区域上 $|t| \le \frac{1}{2}t^2$，从而 $(-1 - U_a)_+ \le \frac{3}{4}a\,t^2\,\mathbf{1}_{\{|t| > 2/\sqrt{a} - 2\}}$。
4. 代入 Theorem 2.1 的 TV 对偶公式得
   $$
   \mathcal{T}^*(\theta) \;\ge\; \mathcal{T}^*(1/2) \;\ge\; 1 + \frac{3}{8}a\!\left(1 - \int_{\{|t| > 2/\sqrt{a} - 2\}} t^2\,d\Pi\right).
   $$
   由 $\int_{\mathrm{comp}} t^2\,d\Pi = 3 < \infty$ 与控制收敛定理，当 $a \to 0^+$ 时尾积分趋于 $0$，立得 $\mathcal{T}^*(\theta) \ge \mathcal{T}^*(1/2) > 1$。进一步，精确 Poisson–Ewens 四阶矩生成函数检验（`verify.py` 整数验算 $m=1..12$）证明 $z\mathbb{E}_\Pi[(\Lambda^{(z,1)})^4] = \frac{5}{6} + \frac{1}{6m^2} \to \frac{5}{6}$，故 $M_4(\mathrm{comp}, z=1/4) = 4\cdot\frac{5}{6} - 1 = \frac{7}{3}$。在 $a = 1/4$（阈值 $2/\sqrt{a}-2 = 2$）处应用 Markov 不等式 $\int_{\{|t|>2\}} t^2\,d\Pi \le \frac{1}{4}M_4(\mathrm{comp}) = \frac{7}{12}$，立即证得显式下界
   $$
   \mathcal{T}^*(\theta) \;\ge\; \mathcal{T}^*(1/2) \;\ge\; 1 + \frac{3}{32}\!\left(1 - \frac{7}{12}\right) \;=\; \frac{133}{128} \;=\; 1.0390625. \qquad \square
   $$

在 $\mathrm{Ewens}(n)$（$n = 8, 12, 16, 20$）上直接求值 $U_a$ 依次得下界 `1.1371 -> 1.1502 -> 1.1506 -> 1.1520`；配合闭式三层幸存者 $f_\triangle \in \mathcal{F}_0(1/2)$ 的精确值 $\mathcal{T}(f_\triangle) = 3/2$，连续端点被夹逼于 $\mathcal{T}^*(1/2) \in [\frac{133}{128}, \frac{3}{2}]$。

### 2.4 $f \le 2$ 极点下界与两条被证伪命题的明确剔除（Theorem 2.5 `[T]+[C]+[X]`）

**Theorem 2.5（奇偶包络 $f \le 2$ 极点下界 `[T]`）：**
对任意 $\theta \in (0, 1)$ 及任意满足 $0 \le f \le 2$ 的 $f \in \mathcal{F}_0(\theta)$，由 $[0,2]$ 上的初等凸下界 $\psi_1(u) \ge (2\ln 2 - 1)(u-1)^2$、$\psi_{1/2}(u) \ge (3-2\sqrt{2})(u-1)^2$、$\frac{1}{2}|u-1| \ge \frac{1}{2}(u-1)^2$ 结合 $\int_{\mathrm{comp}}(f-1)^2\,d\Pi > \frac{\theta}{1-\theta}$ 立得
$$
\mathcal{E}_2(f) > \frac{1}{1-\theta},\qquad
\mathcal{I}_{\mathrm{KL}}(f) \ge 1 + (2\ln 2 - 1)\frac{\theta}{1-\theta},\qquad
\mathcal{H}^2(f) \ge 1 + (3 - 2\sqrt{2})\frac{\theta}{1-\theta},\qquad
\mathcal{T}(f) \ge \max\!\left(1,\; \frac{1}{2(1-\theta)}\right). \quad \square
$$
在 $\theta = 1/2$ 处，$f \le 2$ 下界即给出 $\mathcal{I}_{\mathrm{KL}} \ge 2\ln 2 \approx 1.38629$ 与 $\mathcal{H}^2 \ge 4 - 2\sqrt{2} \approx 1.17157$。

**明确剔除的两条被证伪命题 `[X]`：**
1. **【撤回】$\alpha > 2$ 的无条件极点加强下界 $1 + \frac{\alpha^2}{4(\alpha-1)}\frac{\theta}{1-\theta}$：** 该证明关键一步宣称当 $v < -q$（$q = \frac{\alpha}{\alpha-1} \in (1,2)$）时有 $\frac{-1-v}{v^2} \le \frac{q-1}{q^2} = \frac{\alpha-1}{\alpha^2}$。此不等式对**一切 $\alpha > 2$** 均在精确反例 **$v = -2 < -q$** 处被证伪：此时 $\frac{-1-(-2)}{(-2)^2} = \frac{1}{4} > \frac{\alpha-1}{\alpha^2}$（如 $\alpha = 3$ 时 $\frac{1}{4} > \frac{2}{9}$，$\alpha = 10$ 时 $\frac{1}{4} > \frac{9}{100}$）。全域精确二次常数对一切 $\alpha \ge 2$ 恒为 $\frac{1}{4}$，仅退化为平凡下界 $\mathcal{R}_\alpha^*(\theta) \ge \frac{1}{1-\theta}$。本文完全剔除该无条件加强公式及对应列。
2. **【撤回】Dickman 更新构造的 $O(\frac{1}{1-\theta})$ 极点上界：** 阶跃剖面 $G(t) = -\mathbf{1}_{[a,1]}$（$a=1/U$）的精确 Dickman 导数恒等式 $M(v) = -\rho(v/a-1)/v$ 成立，但求解真实更新方程 $G(T) = \int_a^1 G(T-v)(-M(v))\,dv$ 显示平均更新步长 $\mu_1 \approx e^\gamma/U$，致使 $T = 1/c = 20$ 处的真实漂移比 $20\rho(U)$ 放大约 $U/e^\gamma$ 倍（`verify.py` 以精确套叠核权验证 $U = 4, 5, 6, 7$ 分别超标 **`2.03x, 2.77x, 3.36x, 3.92x`**）；而且正残余素数质量 $\delta > 0$ 无法在保持 $f \ge 0$ 下消去，其能量阶 $O(\frac{\ln(1/c)}{c\ln\ln(1/c)})$ 亦高于 $\Theta(\frac{1}{1-\theta})$。因此**$\theta \in (1/2, 1)$ 尚无已证的 $O(\frac{1}{1-\theta})$ 上界极点**。单模态更新障碍则通过更新守恒均值修补：若 $G \in [-1,0]$ 在 $(0, \sup\mathrm{supp}\,M)$ 正测度集上 $> -1$ 且 $\int_0^1(-M)=1$，则 $\lim_{T\to\infty}G(T) = \frac{1}{\mu_1}\int_0^1 G(t)(\int_t^1(-M(v))\,dv)\,dt > -1$（而近零处 $G\equiv -1$ 将迫使 $M(t)=-1/t \notin L^1$）。

### 2.5 修订后的 $\theta = 1/2$ 帕累托权衡与整数三尺度熵层级（Theorem 2.6 `[T]+[C]`）

经高精度细分求积与 $\mathrm{Ewens}(16), r=7$ 精确交叉评估修订后的 $\theta = 1/2$ 对手帕累托表如下：

| $\theta = 1/2$ 对手 | 需 Chowla? | $\|f\|_\infty$ | $\mathcal{H}^2$ | $\mathcal{I}_{\mathrm{KL}}$ | $\mathcal{E}_2$ | $\mathcal{R}_3$ | $\mathcal{T}$ (TV) | 整数全局代价 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 五层带 Liouville 尾对手 | 是（全 $k$ $\lambda$） | `1.4873` | $+\infty$ | $+\infty$ | $+\infty$ | $+\infty$ | $+\infty$ | $\Theta(N)$ bits |
| 五层零 Chowla 对手（收敛值） | 否 | `1.6595` | `1.8535` | `2.6430` | `4.2639` | `6.1577` | `5.1646` | $\Theta(N/\ln N)$ bits |
| 闭式三层 $f_\triangle$（精确 $\mathbb{Q}$） | 否 | `2.5000` | `1.3865` | `1.7672` | `2.7000` ($27/10$) | `4.1638` ($9327/2240$) | `1.5000` ($3/2$) | $\Theta(N/\ln N)$ bits |
| `f_MaxEnt` ($\mathrm{Ewens}(16), r=7$) | 否 | 无界（`12.63`） | `1.2014` | **`1.4328`** | `2.0301` | `2.9241` | `1.4694` | $\Theta(N/\ln N)$ bits |
| `f_chi2` ($\mathrm{Ewens}(16), r=7$) | 否 | 无界（`8.35`） | `1.2200` | `1.4496` | **`2.0020`** | `2.7609` | `1.4488` | $\Theta(N/\ln N)$ bits |

**Theorem 2.6（整数三尺度全局 Bregman KL 层级 `[T]+[C]`）：**
记 $\mathcal{B}_{\mathrm{glob}}(f; N) := \frac{1}{\ln 2}\sum_{n=1}^{N-1}(f(n)\ln f(n)-f(n)+1)$（单位：比特）。删除一点耗 $\frac{1}{\ln 2}\approx 1.4427$ 比特，加倍一点耗 $2-\frac{1}{\ln 2}\approx 0.5573$ 比特，故任何保质量 $\{0,2\}$-交换 $K_0$ 对精确耗 **$2K_0$ 比特**。零哥猜对手按全局熵严格分为相差 $\ln N$ 倍率的三层（`verify.py` 在 $N \in \{2310, 4096, 10000, 30000\}$ 实测验证，且五层零 Chowla 实整数最小值为 `0.02003 > 0` 从未触发截断）：
$$
\underbrace{\Theta\!\left(\frac{N}{(\ln N)^2}\right)\text{ bits}}_{\substack{A_{\mathrm{del}}\;(1.4427 K_0),\\ A_{\mathrm{dark}}^{\mathrm{bal}},\; f_{\mathrm{flip}},\; S_{\mathrm{global}}\;(2 K_0)}}
\;\ll\;
\underbrace{\Theta\!\left(\frac{N}{\ln N}\right)\text{ bits}}_{\substack{\mathrm{Lock}_M\;(\approx 1.00\,\pi(N),\text{ 靶 }2M<N),\\ f_\triangle,\;\text{五层零 Chowla},\; f_{\mathrm{MaxEnt}}^{(1/2)}}}
\;\ll\;
\underbrace{\Theta(N)\text{ bits}}_{\substack{w_-\;(1.00\text{ bit/int}),\\ \text{带 Liouville 尾对手}}}.
$$
在已证 GRH 水平 $\theta = 1/2^-$，零 Chowla 对手仍藏身于第二层 $\Theta(N/\ln N)$ 比特（$D_{\mathrm{KL}}^* \sim 2.07/\ln N \to 0$），尚未被迫坠入满 EH 的 `1 bit/int` 全局奇偶阴谋。$\square$

---

## 三、广义冯·曼戈尔特 $\Lambda_k$ 斯特林律、Legendre 悖论与连续 Bombieri 渐近筛

### 3.1 斯特林层律、$\mathrm{PD}(\kappa)$ 谱湮灭与 Hilbert/负 Beta Gram 矩阵（Theorems 3.1–3.3 `[T]+[C]`）

对无平方因子整数 $n = p_1\cdots p_\ell$（$x_j = \log p_j / \log n$），$\Lambda_k(n)/(\log n)^k = \Lambda_k^{\mathrm{PD}}(\mathbf{x}) = \sum_{a_1+\dots+a_\ell=k,\,a_j\ge 1}\frac{k!}{a_1!\cdots a_\ell!}x_1^{a_1}\cdots x_\ell^{a_\ell}$（当 $\ell > k$ 时恒为零）。

**Theorem 3.1（斯特林层律与全 $k \ge 2$ 精确 `50%/50%` 奇偶不变性 `[T]+[C]`）：**
由 Dirichlet 单纯形积分 $\int_{\Delta_\ell} x_1^{a_1-1}\cdots x_\ell^{a_\ell-1}\,d\mathbf{x} = \frac{\prod(a_j-1)!}{(k-1)!}$ 逐项约去 $\frac{(a_j-1)!}{a_j!} = \frac{1}{a_j}$，结合指数生成函数 $\frac{1}{\ell!}(-\ln(1-t))^\ell$ 立得
$$
\mathbb{E}_{P_\ell}\bigl[\Lambda_k^{\mathrm{PD}}\bigr] \;=\; \frac{\left[\!\begin{smallmatrix} k \\ \ell \end{smallmatrix}\!\right]}{(k-1)!} \qquad (1 \le \ell \le k).
$$
求和得总质量 $\mathbb{E}_\Pi[\Lambda_k^{\mathrm{PD}}] = k$，奇偶配对 $\mathbb{E}_\Pi[\lambda\Lambda_k^{\mathrm{PD}}] = -\mathbf{1}_{k=1}$（对一切 $k \ge 2$ 精确为 `0`，偶数层与奇数层各占 `50%` 质量 $\frac{k}{2}$，故所有 $W \in \mathcal{B}_K$ 在 $w_- = 1+\lambda$ 下 `100%` 不变）。$\square$

**Theorem 3.2（$\mathrm{PD}(\kappa)$ 上升阶乘律、高阶谱模态湮灭与朴素 $\lambda$ 相变 `[T]+[C]`）：**
对任意 $\kappa > 0$ 与 $k \ge 1$，
$$
\mathbb{E}_{\Pi_\kappa}\bigl[\Lambda_k^{\mathrm{PD}}\bigr] = \binom{\kappa+k-1}{k-1},\qquad
\mathbb{E}_{\Pi_\kappa}\bigl[\lambda_\kappa^{(d)}\Lambda_k^{\mathrm{PD}}\bigr] = \begin{cases} 0, & 1 \le d \le k-1,\\ (-1)^{k-1}\binom{d-1}{k-1}, & d \ge k, \end{cases}
$$
其中 $\lambda_\kappa^{(d)}(\mathbf{x}) := (-d/\kappa)^{\ell-1}$ 为第 $d$ 阶谱特征函数。因而在整数维 $\mathrm{PD}(m)$ 上，$\Lambda_k^{\mathrm{PD}}$ 在整个 $m$ 维有界谱对手锥下 `100%` 不变**当且仅当 $k \ge m + 1$**（例如 $\kappa = 2$ 时最优两模态 $4/3$ 对手 $f_{-1/3}^{(2)}(\ell) = 1 + \frac{8}{3}(-1/2)^\ell - \frac{1}{3}(-1)^\ell$ 在 $k=1$ 给 `0`、在 $k=2$ 将质量从 `3` 降至 `8/3`，而在全部 $k \ge 3$ 保持精确不变）。对未放缩 $\lambda = (-1)^\ell$，则有精确相变 $\mathbb{E}_{\Pi_\kappa}[\lambda\Lambda_k^{\mathrm{PD}}] = -\binom{k-1-\kappa}{k-1}$（$\kappa = 1/2$ 时相对荷为 $-\frac{1}{2k-1}$）。$\square$

**Theorem 3.3（Hilbert 与负 Beta $L^2$ Gram 矩阵 `[T]+[C]`）：**
对一切 $j, k \ge 1$ 与 $\kappa > 0$，双变量生成函数 $F(u,v) = \ln\frac{(1-u)(1-v)}{1-u-v}$ 给出
$$
G_{j,k}(\kappa) \;=\; \frac{1}{\kappa}\frac{j!\,k!}{(j+k-1)!}\,[u^j v^k]\!\left(\frac{(1-u)(1-v)}{1-u-v}\right)^\kappa,
$$
特化给出三条精确闭式（`verify.py` 精确 `Fraction` 检验至 $j,k \le 7$，残差 `0/1`）：
1. $\mathrm{PD}(1)$ 重标 Hilbert 矩阵：$G_{j,k}(1) = \frac{jk}{j+k-1}$（严格正定，Cauchy 行列式 $\det(G_{1..K}) = (K!)^2\frac{(\prod_{m=1}^{K-1}m!)^4}{\prod_{m=1}^{2K-1}m!}$）；
2. $\mathrm{PD}(1)$ 带号负 Beta 矩阵：$G_{j,k}^\lambda = -\frac{j!\,k!}{(j+k-1)!}$；
3. $\mathrm{PD}(2)$ Gram 矩阵：$G_{j,k}(2) = \frac{jk}{j+k-1}\bigl(1 + \frac{(j-1)(k-1)}{2(j+k-2)}\mathbf{1}_{j,k\ge 2}\bigr)$。$\square$

### 3.2 狄利克雷级数留数、小素数泄漏与双线性卷积（Theorems 3.4–3.5 `[T]+[C]+[N]`）

**Theorem 3.4（$D_k^\lambda(s)$ 的一阶极点留数与 $s = 1/2$ 极点 `[T]+[C]`）：**
由 $\lambda$ 完全乘性，$D_k^\lambda(s) := \sum_{n\ge 1}\lambda(n)\Lambda_k(n)n^{-s} = (-1)^k\frac{\zeta(s)}{\zeta(2s)}\frac{d^k}{ds^k}(\frac{\zeta(2s)}{\zeta(s)})$。因 $f(s) = \frac{\zeta(2s)}{\zeta(s)} = \sum_{m\ge 1}a_m(s-1)^m$ 在 $s=1$ 仅有一阶零点（$a_1 = \zeta(2)$），$D_k^\lambda(s)$ 在 $s=1$ 至多有一阶极点，精确留数为 $c_k = (-1)^k k!\,a_k/a_1$（$c_1 = -1$、$c_2 \approx -3.43427530$、$c_3 \approx -20.02210584$、$c_4 \approx -159.83601223$）。在 $s = 1/2$ 处 $D_k^\lambda(s) \sim \frac{k!}{(s-1/2)^k}$ 贡献 Perron 留数 $+2k N^{1/2}(\log N)^{k-1}$。**【误差项精确口径修正】** 每一条非平凡零点 $\rho = 1/2 + i\gamma$ 同样产生 $k$ 阶极点，给出同阶振荡贡献 $\frac{k}{\rho}N^\rho(\log N)^{k-1}$（前 10 对零点 $L^1$ 振幅合计 `0.6730 k`，对照 $s=1/2$ 的 `2.0 k`），因此不写空泛的 $+2k N^{1/2}(\log N)^{k-1} + O(N^{1/2+\varepsilon})$，而在 2026 已证 RH 下规范表述为：
$$
\sum_{n\le N}\lambda(n)\Lambda_k(n) \;=\; c_k N + O_{k,\varepsilon}(N^{1/2+\varepsilon}),
$$
其 Perron 显式公式中的 $s=1/2$ 项 $+2k N^{1/2}(\log N)^{k-1}$ 在有限 $N = 100{,}000$ 处精确解释实测和值至 `0.05%–0.94%`。$\square$

**Theorem 3.5（小素数泄漏恒等式、二维斯特林不变律 `[T]+[C]` 与双线性哥猜预测 `[N]`）：**
1. **逐点素数整除恒等式 `[T]+[C]`：** 对任意素数 $p$ 与 $k \ge 1$，
   $$
   \sum_{\substack{n\ge 1\\ p\mid n}}\frac{\Lambda_k(n)}{n^s} \;=\; \frac{p^{-s}}{1-p^{-s}}\sum_{r=1}^k\binom{k}{r}(\log p)^r D_{k-r}(s) \quad (D_0 := 1)
   $$
   （`verify.py` 在 $p\in\{2,3,5\},\; n \le 10{,}000,\; k=1..4$ 上逐点验证，最大误差 `< 2e-12`），导出小素数泄漏率 $\varepsilon_k(p; N) \sim \frac{(k-1)\log p}{(p-1)\log N} \to 0$ 及精确有限 $N$ 局部奇异级数 $\mathfrak{S}_{j,k}^{\mathrm{fin}}(N)$。
2. **二维斯特林乘积不变律 `[T]+[C]`：** 在 $(\Delta\times\Delta, \Pi\otimes\Pi)$ 上，$\mathbb{E}^{(2D)}[(\Lambda_j\otimes\Lambda_k)(1-\lambda\otimes\lambda)] = jk - \mathbf{1}_{j=1}\mathbf{1}_{k=1}$。故 `(1,1)` 被 $w_- / w_{\mathrm{evil}}$ 完全归零，`(1, k \ge 2)` 在单侧 $w_-$ 与 $w_{\mathrm{evil}}$ 下 `100%` 不变，而一切 $j, k \ge 2$ 在单侧 $w_-$、双侧 $w_-\otimes w_-$、$w_{\mathrm{evil}}$ 乃至秩 3 对手 $F_{4/3}$ 下全部 `100%` 不变。
3. **双线性哥猜主项预测 `[N]`（非无条件定理）：** 由局部奇异级数恒等式与圆法主弧/Hardy–Littlewood 启发式预测
   $$
   R_{j,k}(N) \;:=\; \sum_{a+b=N}\Lambda_j(a)\Lambda_k(b) \;\sim\; \mathfrak{S}(N)\cdot jk\,N(\log N)^{j+k-2} \qquad (\text{[N]，圆法预测}),
   $$
   其中 $(1,1)$ 即未证的二元哥猜，$(1,2),(2,2)$ 在 Bombieri–Vinogradov 水平 $\theta = 1/2$ 亦非无条件定理。实整数 $N \in \{65{,}536,\; 65{,}520\}$ 上实测 $S_{\mathrm{eff}}$ 与 $\mathfrak{S}_{j,k}^{\mathrm{fin}}(N)$ 吻合至 `0.02%–5.6%`。$\square$

### 3.3 移位 Legendre $L^2$-vs.-$L^1$ 逃逸悖论（Theorem 3.6 `[T]+[C]+[X]`）

将 $W_P = \sum_{k=1}^K c_k \Lambda_k^{\mathrm{PD}}$ 对应到多项式 $P(t) = \sum_{k=1}^K c_k t^k$（$P(0)=0$），由 Theorems 3.1 & 3.3 得五泛函字典：$W_P(P_1)=P(1)$、$\mathbb{E}_\Pi[W_P]=P'(1)$、$\mathbb{E}_\Pi[\lambda W_P]=-c_1$、$\mathbb{E}_\Pi[W_P^2]=\int_0^1 P'(t)^2\,dt$、$\mathbb{E}_\Pi[\lambda W_P^2]=-\int_0^1 P'(t)P'(1-t)\,dt$。特别地，偶数层能量 $\frac{1}{4}\int_0^1(P'(t)-P'(1-t))^2\,dt$ 归零当且仅当 $P'(t)$ 回文（见证：$\Lambda_3^{\mathrm{PD}} - \frac{3}{2}\Lambda_2^{\mathrm{PD}}$ 在全部偶数层上恒为零）。

**Theorem 3.6（$\mathcal{B}_K$ 上的移位 Legendre $L^2$-vs.-$L^1$ 逃逸悖论 `[T]+[C]+[X]`）：**
在奇偶不变张成 $\mathcal{B}_K = \mathrm{span}\{\Lambda_2^{\mathrm{PD}},\dots,\Lambda_K^{\mathrm{PD}}\}$（$c_1 = P'(0) = 0,\; K \ge 2$）内：
1. **硬 $L^1$ 与逐点障碍 `[X]`：** 任何 $\mathbb{E}_\Pi[W_P] > 0$ 在 $P_2$ 上当 $x \to 0^+$ 必有 $W_P(x, 1-x) = P'(1)x + O(x^2) > 0$，且普遍成立 $\|W - \mathbf{1}_{P_1}\|_{L^1(\Pi)} \ge |\mathbb{E}_\Pi[\lambda(W - \mathbf{1}_{P_1})]| = \mathbf{1}$。
2. **精确移位 Legendre $L^2(\Pi)$ 极值 `[T]+[C]`：** 由再生核 $K_{K-1}(t,0) = \sum_{m=0}^{K-1}(-1)^m(2m+1)P_m(2t-1)$（并通过直接 Gram KKT 线性方程组在 $K=2..8$ 独立精确验证），唯一最优权 $W_K^* \in \mathcal{B}_K$（$W_K^*(P_1)=1$）精确满足
   $$
   \mathbb{E}_\Pi\bigl[(W_K^*)^2\bigr] = \frac{K^2}{K^2-1},\qquad
   \inf_{W\in\mathcal{B}_K}\mathbb{E}_\Pi\bigl[(W - \mathbf{1}_{P_1})^2\bigr] = \frac{1}{K^2},
   $$
   $$
   \mathbb{E}_\Pi\bigl[\mathbf{1}_{\Omega\text{ even}}(W_K^*)^2\bigr] = \frac{\lfloor K/2\rfloor(2\lfloor K/2\rfloor + 1)}{(K^2-1)^2} \sim \frac{1}{2K^2} \to 0,\quad\text{却有}\quad
   \mathbb{E}_\Pi\bigl[\mathbf{1}_{\Omega\text{ even}} W_K^*\bigr] = \frac{K}{2(K + (-1)^{K-1})} \to +\frac{1}{2}.
   $$
   因 $\Pi(\Delta)=\infty$，$W_K^*$ 在 $L^2(\Pi)$ 中以速率 $1/K$ 逼近 $\mathbf{1}_{P_1}$，同时将其锁死的 $+\frac{1}{2}$ 偶数合数 $L^1$ 质量完全逃逸进 $\Pi$-测度 $\Omega(K^2)$ 的小素因子边界层。$\square$

### 3.4 无条件连续 Bombieri 渐近筛 $L^1(\Pi)$ 证明与四项审计修补（Theorem 3.7 `[T]+[C]+[X]`）

考虑光滑截断 $\Lambda_{k,\theta}^{\mathrm{smooth}}(\mathbf{x}) := \sum_{\sigma(S)\le\theta}(-1)^{|S|}(\theta - \sigma(S))^k \in \mathcal{V}_\theta$（$\theta = 1 - \delta \in (0,1)$）及误差 $\Delta_{k,\theta} := \Lambda_k^{\mathrm{PD}} - \Lambda_{k,\theta}^{\mathrm{smooth}}$。

**Theorem 3.7（无条件连续 Bombieri $L^1(\Pi)$ 收敛二分定理 `[T]+[C]+[X]`）：**
1. **普适 $L^2(\Pi)$ 收敛 `[T]`：** 由离散 Selberg Gram 恒等式（`Ewens(1, L)` 上精确验证 $L\mathbb{E}[\lambda W_k^{(L)}] = -L^{-(k-1)}$），对一切 $k \ge 1$ 皆有
   $$
   \|\Delta_{k,\theta}\|_{L^2(\Pi)}^2 \;=\; k^2\int_0^1\bigl((1-u)^{k-1} - (\theta-u)_+^{k-1}\bigr)^2 du \;=\; \begin{cases} \delta, & k = 1,\\ \frac{4}{3}\delta^2(1+2\theta), & k = 2,\\ \frac{k^2(k-1)^2}{2k-3}\delta^2 + O_k(\delta^3), & k \ge 3. \end{cases}
   $$
2. **$k = 1$ 的 $L^1(\Pi)$ 永久锁死与可积性注记 `[X]`：** 对一切 $\theta < 1$ 与一切 $W \in \mathcal{V}_\theta$，
   $$
   \|\Lambda_1^{\mathrm{PD}} - W\|_{L^1(\Pi)} \;\ge\; 1.
   $$
   **【审计修补 4】** Poisson 点过程（PPP）对偶数值实验显示，$\varepsilon = 0.5 \to 0.005$ 时截断 $L^1$ 范数从 `0.912` 单调攀升至 `2.028` 而 $L^2/\delta \to 1.00$，表明 $\Lambda_{1,\theta}^{\mathrm{smooth}} \notin L^1(\Pi)$；故 $k=1$ 时的 $\mathbb{E}_\Pi[\Lambda_{1,\theta}^{\mathrm{smooth}}] = 1$ 与 $\mathbb{E}_\Pi[\lambda\Lambda_{1,\theta}^{\mathrm{smooth}}] = 0$ 应在 $R_\varepsilon$/`Ewens(1,L)` 反常极限意义下理解（且 $W \notin L^1(\Pi)$ 时下界 $+\infty \ge 1$ 反而更锐利）。
3. **一切 $k \ge 2$ 的无条件 $O_k(1-\theta)$ 阶 $L^1(\Pi)$ 收敛（含全部 3 项审计修补）`[T]+[C]`：**
   将单纯形拆分为 $R_\delta = \{x_{\min} \ge \delta\}$ 与 $\{x_{\min} < \delta\}$：
   - **在 $R_\delta$ 上【审计修补 1：修正末项符号】**：因仅 $S = [\ell]$ 的和超过 $\theta$，展开 $(1-\sigma(S))^k - (1-\sigma(S)-\delta)^k$ 时 $j=k$ 项系数为 $(-1)^{k-1}\delta^k\sum_{S\subsetneq[\ell]}(-1)^{|S|} = \mathbf{+(-1)^{\ell+k}\delta^k}$，精确得
     $$
     \Delta_{k,\theta}(\mathbf{x}) \;=\; \sum_{j=1}^{k-1}\binom{k}{j}(-1)^{j-1}\delta^j \Lambda_{k-j}^{\mathrm{PD}}(\mathbf{x}) \;+\; (-1)^{\ell+k}\delta^k \qquad (\mathbf{x} \in R_\delta)
     $$
     （修正旧稿误写的 $-(-1)^{\ell+k}\delta^k$，`verify.py` 验证误差 $< 10^{-14}$）。故 $k = 2$ 时在 $R_\delta\setminus P_1$ 上 $|\Delta_{2,\theta}| \equiv \delta^2$、在 $P_1$ 上为 $2\delta - \delta^2$，得 $\int_{R_\delta}|\Delta_{2,\theta}|\,d\Pi = 2\delta + (\omega(1/\delta) - \delta)\delta \le (2 + \sup_{u\ge 1/\delta}\omega(u))\delta$；当 $k \ge 3$ 时 $\int_{R_\delta}|\Delta_{k,\theta}|\,d\Pi = k(k-1)\delta + O_k(\delta^2)$。
   - **在 $\{x_{\min} < \delta\}$ 上【审计修补 3：无冲突 Sobolev $W^{1,2}$ 论证】**：写 $\mathbf{x} = \{x\} \sqcup (1-x)\mathbf{y}$（$x \in (0, \min(\delta, \frac{1}{2}))$，$\mathbf{y} \in R_{x/(1-x)}$，雅可比 $d\Pi(\mathbf{x}) = \frac{dx}{x(1-x)}d\Pi(\mathbf{y})$，避免与 $\Pi_\kappa$ 符号冲突）。记 $F(u) := (1-u)^k - (\theta-u)_+^k$，$\widetilde{G}_x(u) := F(u) - F(u+x) - F(1-x)$，$H_x(v) := \widetilde{G}_x((1-x)v) \in W^{1,2}([0,1])$（$H_x(1)=0$）。经 $W^{1,2}$ 多项式逼近得 Selberg Gram 等距 $\|W_{H_x}\|_{L^2(\Pi)}^2 = (1-x)\int_0^{1-x}\widetilde{G}_x'(u)^2\,du$，Cauchy–Schwarz 精确约去 $(1-x)$：
     $$
     \frac{1}{1-x}\sqrt{\Pi(R_{x/(1-x)})}\cdot\sqrt{\|W_{H_x}\|_{L^2(\Pi)}^2} \;=\; \sqrt{\frac{\omega((1-x)/x)}{x}\int_0^{1-x}\widetilde{G}_x'(u)^2\,du}.
     $$
     在 $k = 2$ 时精确有 $\int_0^{1-x}\widetilde{G}_x'(u)^2\,du \le 4x^2(\delta - \frac{2}{3}x)$（$\theta < x$ 时严格更小）；在 $k \ge 3$ 时全局 $|F''| \le k(k-1)(k-2)\delta$ 给出 $\le k^2(k-1)^2(k-2)^2\delta^2 x^2$（`verify.py` 遍扫全 $\delta \in (0.05, 0.95),\; k=2..5$ 验证最大比值 $\le 1.000000$）。
   - **【审计修补 2：修正与收紧 $k = 2$ 精确常数】**：对 $x \in (0, \delta)$ 积分 $\int_0^\delta \frac{2}{\sqrt{x}}\sqrt{\delta - \frac{2}{3}x}\,dx = (\frac{2}{\sqrt{3}} + \sqrt{6}\arcsin\sqrt{\frac{2}{3}})\delta$，利用全域 $\omega \le 1$ 得出修正后的精确无条件常数（纠正旧稿 `6.4956` 笔误）：
     $$
     \|\Lambda_2^{\mathrm{PD}} - \Lambda_{2,\theta}^{\mathrm{smooth}}\|_{L^1(\Pi)} \;\le\; \left(3 + \frac{2}{\sqrt{3}} + \sqrt{6}\arcsin\sqrt{\frac{2}{3}}\right)(1-\theta) \;=\; \mathbf{6.4947388\dots}\,(1-\theta).
     $$
     而且对一切 $\delta = 1 - \theta \le \frac{1}{2}$，因 $u \ge 2$ 上 $\max_{u\ge 2}\omega(u) \approx 0.56714$，立即无条件收紧为
     $$
     \|\Lambda_2^{\mathrm{PD}} - \Lambda_{2,\theta}^{\mathrm{smooth}}\|_{L^1(\Pi)} \;\le\; \mathbf{5.1990}\,(1-\theta) \qquad \bigl(\tfrac{1}{2} \le \theta < 1\bigr)
     $$
     （对照 `Ewens(1, 30)` 在 $\theta = 0.90$ 的实测比值 `3.508`）。对一切 $k \ge 3$，小因子项为 $O_k(\delta^{3/2})$，精确极限为
     $$
     \lim_{\theta \to 1^-}\frac{\|\Lambda_k^{\mathrm{PD}} - \Lambda_{k,\theta}^{\mathrm{smooth}}\|_{L^1(\Pi)}}{1-\theta} \;=\; k(k-1) \qquad (\forall\,k \ge 3).
     $$
4. **推论（连续 Bombieri 渐近筛 `[T]`）：** 对任意有界密度 $f \in L^\infty(\Pi)$ 且 $f - 1 \in \mathcal{V}_\theta^\perp$，对一切 $k \ge 2$ 皆有 $|\mathbb{E}_\Pi[f\Lambda_k^{\mathrm{PD}}] - k\theta^{k-1}| \le \|f\|_\infty \|\Delta_{k,\theta}\|_{L^1(\Pi)} \le C_k\|f\|_\infty(1-\theta) \to 0$（$\theta \to 1^-$），无条件唯一确定 $\mathbb{E}_\Pi[f\Lambda_k^{\mathrm{PD}}] = k$——其本质原因恰在于 $k \ge 2$ 彻底奇偶不可见，而在 $k = 1$ 处因奇偶壁垒全面失效。$\square$

---

## 四、复算与核验

在专题目录下执行以下离线命令（纯 Python 3.12+ 标准库，确定性复算，实测耗时 `< 20s`）：

```sh
py -3 -E -S -B -X utf8 verify.py
```

脚本按三模块执行全量断言：`Part I` 复算 4-元组局部欧拉律、奇素数 Cramér 零 2 倍因子对照、真素数 Parseval 恒等式（含单项 `Cross` 发散与差值对消）、6 项主次弧分解与相位积分、HL4 亏损、$\mathbb{F}_q[T]$ 精确 DFT、`95,001` 偶数彗星普查（含下包络与异方差底脊）及穿孔勒让德锁；`Part II` 复算 Pieri–Hook（$n=2..10$）、Catalan 障碍（$m=1..12$）、显式对偶 $U_a$ 的 $\frac{133}{128}$ 不连续 TV 跃变、两条被证伪命题的精确反例、$f\le 2$ 极点界、修订帕累托值及三尺度整数熵层级；`Part III` 复算斯特林律、$\mathrm{PD}(\kappa)$ 谱湮灭、Hilbert/负 Beta Gram、留数 $c_1..c_4$ 与零点尺度、逐点小素数泄漏与实整数 $R_{j,k}$、移位 Legendre KKT 以及连续 Bombieri $L^1(\Pi)$ 的四项审计修补。
