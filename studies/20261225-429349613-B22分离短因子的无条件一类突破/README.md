# B22 分离短因子的无条件一类突破

2026-12-25 · 作者：`429349613` · 独立复算脚本：[verify.py](verify.py)

本专题针对研究台开放题 `L-goldbach-b22-separated-short-factor-residual`（与配套远距题 `L-goldbach-blue-type2-b22-far-gap-residual`），直接回应[前沿作战图](../../FRONTIER.md)主线 1 的问题②（“单端 Type-I 能否撤除 GRH 并闭合顶角 $(1/3,1/3)$”）。在**同一固定大偶数 $N$**、**同一官方硬截断短因子权 $c(a)=-\sum_{e\mid a,\,e\le U}\mu(e)$（$U=\lfloor N^{1/16}\rfloor$）**与**同一逐偶数任意对数幂误差预算 $O_A(NL^{-A})$** 下，本专题**完全撤除 $\zeta$-RH 与 Dirichlet GRH**，在全部闭三角形 $1/4\le \alpha\le\beta\le 1/3$ 上无条件超越先前 `[T2]`（$\zeta$-RH），并经白盒重调 Lichtman Prop 5.2 与两轮独立对抗审稿（含 4 项强制补丁 P1–P4），在**含完整闭对角线 $\alpha=\beta\in[1/4,1/3]$ 与精确顶角 $(1/3,1/3)$ 在内的整个闭三角形**上无条件严格超越 `[T3]`（$\zeta$-RH + Dirichlet GRH），无需 Heath-Brown 恒等式、无需粘合带。

**范围界定：** 本专题属于严格无奇偶锁的 `B22Separated` 单端 Type-I 进展，**未解决**纯双 Type-II 核心 $a u_1 v_1 + b u_2 v_2 = N$（$\theta_Q\ge 2/3$），也**未证明** `B22Separated` 全题或整数 $1+1$ 哥德巴赫猜想；本专题由书面推导、两轮独立对抗白盒审稿与纯标准库复算支撑，尚未作 Lean 形式化。

---

## 一、主定理一览与先前基线对照

沿用 [429349613 B22 专题](../20261224-429349613-B22分离短因子的宽弧与长素数色散/README.md)、[nap B22 专题](../20261225-nap-B22分离短因子与广义奇偶障碍/README.md)与 [B22 查重与输入](../../references/20261224-429349613-B22分离短因子与截断筛权查重.md)的记号：考虑
$$S_{\mathrm{sep}}(N) = \sum_{\substack{ap+bq=N \\ a\sim A,\; b\sim B,\; b>aR \\ p,q>\sqrt N}} c(a)\,c(b)\,\alpha_p\,\beta_q,$$
其中 $A=N^\alpha, B=N^\beta$（$1/4\le \alpha\le \beta\le 1/3$），$R=\exp((\log N)^{3/50})$，$U=\lfloor N^{1/16}\rfloor$，以及单端 Type-I 残差（将长端 $q$ 或 $p$ 替换为除数卷积 $d\cdot m$，系数 $|\alpha_d|\le \tau_k(d)$，$d\sim N^\delta$）。无条件 Kim–Sarnak 谱参数取 $\theta=7/32$，Lichtman（2023，`arXiv:2309.08522v1`）Prop 5.2 的无条件三因子天花板为 $(5-\theta)/8 = 153/256$。

| 位置 $(\alpha,\beta)$ | 先前 `[T2]` ($\zeta$-RH) | 先前 `[T3]` (RH+GRH, $q$-TI / $p$-TI) | **定理 1A** ($q$-TI, 纯初等, 0 Kuznetsov) | **定理 1B** ($q$-TI, $N^\rho$ 拆分+Prop 5.2, 任意 $p,d$) | **定理 2C / 3W** ($p$-TI, 任意无分解 $d$, 任意 $q$) | **定理 2B / 3W** ($p$-TI, 双好分解 / 非对称 Vaughan $I_2$) | **定理 2A / 3W** ($p$-TI, 三好分解 / 闭对角双好分解) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 左下 $(1/4,1/4)$ | `1/8` (`0.1250`) | `1/4` / `1/4` | **`7/48`** (`0.1458`) | **`1/4`** (`0.2500`, 持平 GRH!) | **`41/160`** (`0.2563 > 1/4`, 3W) | **`89/256`** (`0.3477`, 3W 双好分解) | **`89/256`** (`0.3477`, `+25/256`, 0 HB) |
| 左上 $(1/4,1/3)$ | `1/24` (`0.0417`) | `1/6` / `1/4` | **`2/21`** (`0.0952`, `2.29×`) | **`1/10`** (`0.1000`, `2.40×`) | `23/96` (`0.2396`) | **`49/160`** (`0.3063`) | **`89/256`** (`0.3477`, `+25/256`) |
| 中上 $(7/24,1/3)$ | `1/18` (`0.0556`) | `1/6` / `5/24` | `31/288` (`0.1076`) | `7/60` (`0.1167`) | **`37/160`** (`0.2313 > 5/24`) | **`47/160`** (`0.2938`) | **`235/768`** (`0.3060`) |
| 闭对角 $\alpha=\beta\in[1/4,1/3]$ | `7/24-2α/3` | `1/2-α` / `1/2-α` | `max(5/16-2α/3,...)` | `max(...,1/4 at BL)` | **`57/160-2α/5`** (处处严胜 `[T3]`) | **`153/256-α`** (`+25/256`, 0 HB) | **`153/256-α`** (`+25/256`, 0 HB) |
| 精确顶角 $(1/3,1/3)$ | `5/72` (`0.0694`) | `1/6` / `1/6` | **`13/120`** (`0.1083`) | **`2/15`** (`0.1333`) | **`107/480`** (`0.2229`, `+9/160`, 3W) | **`203/768`** (`0.2643`, `+25/256`, 3W) | **`203/768`** (`0.2643`, `+25/256`, 3W) |

> **全闭三角形双好分解一致下界（定理 3W）：** 对任意 $1/4\le\alpha\le\beta\le 1/3$，取两档双好分解的最大值 $\max\!\left(\frac{57}{160}+\frac{3}{5}\beta-\alpha,\;\frac{153}{256}-\beta\right)-\varepsilon$，在全闭三角形上相对 `[T3]`（$1/2-\alpha$）的精确全局最小胜差为 **`+83/2048 ≈ +0.04053`**（在 $(\alpha,\beta)=(1/4,\,629/2048)$ 处取等）；三好分解在全闭三角形上一致达 `153/256 - α`（平推胜差 **`+25/256 ≈ +0.09766`**）。定理 3（HB 6 阶 + 10 行子集和二分）保留为半开对角线 $[1/4,1/3)$ 上仅用黑盒 `Prop 5.2` 的独立备证（一致胜差 `+1/432`）。

---

## 二、五条无条件主定理的精确陈述与证明骨架

全部定理均在**无条件**（零 $\zeta$-RH、零 Dirichlet GRH）下成立，允许固定偶数 $N$ 含任意素因子（含高素数阶乘）。

### 定理 1A（纯初等 $q$-Type-I，零 Kuznetsov，任意 $p$ 与任意无分解 $\alpha_d$）
将官方短因子展开 $c(a)=-\sum_{e_1\mid a,\,e_1\le U}\mu(e_1)$、$c(b)=-\sum_{e_2\mid b,\,e_2\le U}\mu(e_2)$ 写为 $e_1 a' p + e_2 b' d m = N$，**合并变量** $r = e_1 p$、$s = e_2 d$，在 $(r,s)$（选择 1）或仅在 $r$（选择 3）外施 Cauchy–Schwarz 色散，并在 $M_{\mathrm{dual}}<1$ 区间利用纯 $m=0$ Ramanujan 互素和与 $m\neq 0$ Weil Kloosterman 界分别平衡，得对一切 $1/4\le\alpha\le\beta\le 1/3$ 与任意 $\varepsilon>0$：
$$\delta_q^{\mathrm{elem}}(\alpha,\beta) = \max\!\left(\frac{5}{16}+\frac{\alpha}{3}-\beta,\;\min\!\left(\alpha-\frac{1}{8},\;\max\!\left(1-\alpha-2\beta+\eta_1^*,\;\frac{2}{5}+\frac{2}{5}\alpha-\frac{6}{5}\beta-\frac{2}{5}\eta_1^*\right)\right)\right)-\varepsilon,$$
其中最坏壳层 $\eta_1^* = \operatorname{clip}_{[0,1/16]}(\alpha+\frac{4}{7}\beta-\frac{3}{7})$。特别地，选择 3 一项即在整个闭三角形上比 `[T2]`（$\frac{7}{24}+\frac{\alpha}{3}-\beta$）严格胜出至少 $+1/48$，四角取值：`BL = 7/48`、`TL = 2/21`（`2.29×[T2]`）、`TR = 13/120`（`1.56×[T2]`）。

### 定理 1B（$c(a)$ 的 $N^\rho$ 拆分 + Lichtman Prop 5.2，任意 $p$ 与任意无分解 $\alpha_d$）
将 $c(a) = c_{\le N^\rho}(a) + c_{(N^\rho, U]}(a)$（$\rho>0$ 任意小）。
- 在**高壳层** $e_1\in(N^\rho, U]$ 上，对 $e_1 a' p + b d m = N$ 直接应用 Lichtman Prop 5.2（取光滑变量 $m_{\mathrm{sm}} = a'p$、$u=\eta_1\in[\rho,1/16]$、$(Q_1,Q_2,Q_3)=(1,d,b)$），得任意无分解 $d$ 的水平 $\min(\frac{7}{8}-2\beta, \frac{11}{32}-\frac{2}{5}\beta)-\varepsilon$（在 $\beta=1/3$ 处达 `5/24`）；若 $d$ 为三好分解，则高壳层在整个闭三角形上达到满上限 `153/256 - \beta`（顶角 `203/768`）。
- 在**低壳层** $e_1\le N^\rho$ 上，定理 1A 失去 $e_1$ 惩罚，令任意无分解 $q$-Type-I 升至 `TL = 1/10`、`TR = 2/15`；在左下角 $(1/4,1/4)$，对 $p\sim N^{3/4}$ 直接用 `Prop 5.2`（$u=\alpha=1/4, A=d, B=b=1/4, C=0$）无条件达到 **`1/4`**（持平 GRH `[T3]`！）。

### 定理 2A / 2B / 2C（全非对角区 $\alpha<\beta$ 的无条件 $p$-Type-I，$q$ 完全任意）
对 $1/4\le \alpha < \beta \le 1/3$，将 $p$-端写作 $a d m + b q = N$，在完成下文修复 R1–R5 后，以 $b_1\sim N^\beta$ 为双线性变量 $u=\beta$、$q$ 归入乘性卷积端、$a_{\mathrm{res}}=N$ 调用 Lichtman Prop 5.2（$\theta=7/32$）：
- **定理 2A（三好分解 / 显式三因子 $d=d_1d_2d_3$）**：取 $A=\alpha+d_1=\beta$、$B=d_2=25/128$、$C=d_3=103/256-\beta$，给出
  $$\delta_p^{(2A)}(\alpha,\beta) = \frac{153}{256}-\alpha-\varepsilon,$$
  在全部 $\alpha<\beta$ 上无条件比 RH+GRH 基线 `[T3]`（$1/2-\alpha$）平推胜出 **`+25/256`**（`TL = 89/256 = 0.3477`，近右上 `203/768 = 0.2643`）。
- **定理 2B（双好分解 / 非对称 Vaughan $I_2$，覆盖 Iwaniec $\widetilde\lambda_d^\pm$）**：取 $d_1\le \beta-\alpha-\varepsilon$、$d_2\le \frac{57}{160}-\frac{2}{5}\beta-\varepsilon$、$d_3=0$，给出
  $$\delta_p^{(2B)}(\alpha,\beta) = \frac{57}{160}+\frac{3}{5}\beta-\alpha-2\varepsilon$$
  （`TL = 49/160 = 0.30625 > 1/4`；近右上 `107/480 = 0.2229 > 1/6`）。
- **定理 2C（完全任意无分解 $\alpha_d$，覆盖标准无分解 GPY 权 $\Lambda_Z$）**：取 $A=\alpha<\beta$、$B=\frac{57}{160}-\frac{\alpha+\beta}{5}-\varepsilon$、$C=0$，给出
  $$\delta_p^{(2C)}(\alpha,\beta) = \frac{57}{160}-\frac{\alpha+\beta}{5}-\varepsilon$$
  （中上 `(7/24,1/3)` 为 `37/160 = 0.23125 > 5/24`，近右上为 `107/480 = 0.2229 > 1/6`）。

### 定理 3（半开对角线 $\alpha=\beta\in[1/4,1/3)$ 与粘合带，经反审加强为仅需**双好分解** $d_3=0$）
当 $\alpha=\beta\in[1/4,1/3)$ 时，令 $\delta_{\mathrm{diag}}(\alpha) = \max\!\left(\min\!\left(\frac{57}{64}-\frac{5}{2}\alpha,\;\frac{57}{32}-6\alpha\right),\;\frac{2-3\alpha}{5}\right)-\varepsilon$，交点 $\alpha_* = 221/864$：
1. **无 HB 段**（$\alpha\in[1/4, 221/864]$）：采用 Placement 2（$u=\alpha$, 刚性模 $b$ 置于 $B$，$d_1=\min(\alpha,\frac{57}{32}-6\alpha)$，$d_3=\max(0,\frac{57}{32}-7\alpha)/2$），左下角 $(1/4,1/4)$ 零 Heath-Brown 即达 **`17/64`**。
2. **HB 6 阶 + 10 行子集和二分段**（$\alpha\in[221/864, 1/3)$）：对长变量 $q\sim N^{1-\alpha}$ 作 6 阶 Heath-Brown 恒等式分解（$m_i\le N^{(1-\alpha)/6}\le N^{1/8}$），设 $L_\delta = 1-2\alpha-\delta$、$H_\delta = 1-\alpha-\delta$，其中 $\delta=(2-3\alpha)/5$。因 $L_\delta > 2/15 > 1/8$ 且 $1-2\alpha > \alpha$、$2\delta < H_\delta$，**子集和二分引理**断言：对任意满足 $\sum_{i=1}^r x_i = 1-\alpha$ 的正实数元组，必有 (i) 最大元 $x_1\ge H_\delta$（此时仅余光滑长变量 $x_1$，用 2D Poisson + Weil 除数和 $d_2$ 直接得 $\frac{2}{3}(\alpha+H_\delta)=\alpha+\delta$，并按修复 R6 以基本引理筛移除 $P^-(x_1)\ge z_0$），或 (ii) 存在子集和 $u\in(0,L_\delta)\cup(\alpha,H_\delta)$（此时调用 `Prop 5.2`，且经反审验证**仅需双好分解 $d_3=0$** 即满足全部 4+4 条不等式！）。
3. **全域一致胜差与粘合带**：在整个半开对角线 $[1/4,1/3)$ 上，$\delta_{\mathrm{diag}}(\alpha) - (1/2-\alpha) \ge \mathbf{+1/432}$ 一致成立（右上极限 `1/5 > 1/6`）；对任意 $\eta_0>0$，在粘合带 $0\le \beta-\alpha\le \varepsilon_*(\eta_0)$ 上与定理 2A/2B 无缝衔接，从而在**去掉顶角任意小邻域 $[1/3-\eta_0,1/3]^2$ 的全部区域**上无条件严格超越 `[T3]`！

### 定理 4（精确顶角 $(1/3,1/3)$ 的无分解 Type-I $\times$ Type-I）
若 $p=d_1 m_1$、$q=d_2 m_2$ 均为 Type-I（$d_1,d_2\sim N^D$ 无分解），直接对 $e_1 a' m_1 \equiv N \pmod{e_2 b' d_2}$ 应用 2D Poisson + Weil 除数和得 $5D < 2 - 3\beta - 2\eta_1$：纯初等（零 Kuznetsov）在精确顶角 $(1/3,1/3)$ 得 **`7/40 = 0.175 > 1/6`**，结合 $N^\rho$ 拆分得 **`1/5 = 0.200 > 1/6`**。

---

## 三、独立反方审稿与六项强制技术修复（R1–R6）

本专题在入库前经独立反方代理逐行核对 Lichtman（2023，`arXiv:2309.08522v1`）`primesAPGold2.tex` 原文（Prop 5.2 第 1179–1186 行、Lemma 4.6–4.7 与 Lemma 4.4），查出并严格修复 6 处技术缺口，同时**撤回了一项被反审证伪的副断言**（见第四节）：

- **R1（`Prop 5.2` 的 $P^-(n)>z_0$ 粗糙假设）**：原文第 1186 行要求序列 $\alpha_n$ 支撑在 $P^-(n)>z_0$ 上，而官方 $b$ 不粗糙。修复：分解 $b_1=b''b'$，其中 $b''$ 为 $z_0$-光滑部、$P^-(b')>z_0$；截断 $b''>y_0$ 的尾项（由光滑数界呈超多项式衰减），将 $b''\le y_0$ 吸收进 $m_{\mathrm{new}}=b''q$，同时将硬截断 $c(b)$ 以窄壳层 $\Delta U=U L^{-C_1}$ 光滑化（$L^2$ 误差可控）并由 Mellin 变换解耦 $e\le U$，使 $b'$ 满足 Siegel–Walfisz 条件。
- **R2（移位一致条件 $|a_{\mathrm{res}}|=N < x^{1+\varepsilon}$）**：`Prop 5.2` 要求 $|a_{\mathrm{res}}|<x^{1+\varepsilon}$，其中 $x=N/(ad)$ 仅在 $bq=N-adm \asymp N$ 时与 $N$ 同量级。修复：利用 Cauchy–Schwarz 与 Shiu 界截去 $bq \le N L^{-A_1}$ 与 $ap \le N L^{-A_1}$ 的边界带（对任意 $A_1$ 贡献 $O(N L^{-A_1/2+O(1)})$），使主域内 $x \asymp N L^{-O(1)}$ 严格满足 $|a_{\mathrm{res}}|=N < x^{1+\varepsilon}$。
- **R3（非无平方因子 $g=\gcd(b,N)$、素数阶乘尾与 $t\neq 0$ 无条件主项相消）**：验证对一切（含非无平方因子）$g\mid N$ 恒有 $c(g b_1)=c(\operatorname{rad}(g)b_1)$ 且对 $e_0\le U/\operatorname{rad}(g)$ 精确有 $\widetilde\mu_{\operatorname{rad}(g)}(e_0)=0$；当 $N$ 为素数阶乘时，按 $g > G_0 = \exp(C(\log\log N)^2)$ 截尾（由 $\sum_{g\mid N}\tau(g)^2/g = \prod_{p\mid N}(1+4/p)$ 无指数损失）；对所有 $M_0\le N^2$ 与 $t\neq 0$，利用 $e_0^{it}\cdot e_0^{-it}=1$ 的 Perron 展开无条件验证主项精确抵消。
- **R4（除数界系数 $(\gamma_{q_1},\lambda_{q_2},\nu_{q_3})$）**：通过 Shiu 界（`lemma:Divisor`）截断 $\tau(q)>L^{C_0}$ 尾项，使全部系数满足 `Prop 5.2` 要求的除数有界条件。
- **R5（短区间局部化）**：以宽 $L^{-C_0}$ 的短区间剖分各变量，在误差 $O_A(N L^{-A})$ 内解耦条件 $b>aR$、$p,q>\sqrt N$、$m\sim M$ 与 $\log m$ 因子。
- **R6（定理 3 中 Weil $d_2$ 分支移除 $P^-(x_1)\ge z_0$）**：在 Heath-Brown 阶数 6 的 $x_1\ge H_\delta$ 分支中，利用基本引理上下筛 $\lambda_f^\pm$（水平 $D_{\mathrm{FL}}=N^{\varepsilon/10}$）移除粗糙指示函数 $\mathbf 1_{P^-(x_1)\ge z_0}$，同时显式写出非对称 Vaughan 截断点以确保消费者权匹配。

---

## 四、反方证伪记录与诚实适用边界

1. **撤回原稿“通用 GPY $L^2$ 能量削减 `10609/16384`（`-35.25%`）”断言**：独立反方在 `audit_1D` 中给出三条反证：(i) 标准 GPY 筛权 $\Lambda_Z$ 是无分解单变量权，不能调用定理 2A 的三因子界（只能调用定理 2C）；(ii) 由 `Prop 5.2` 单调性，任何容许除数 $d\le N^{\delta_{2A}}$ 必满足 $P^+(d)\le N^{\delta_{2C}}$，Dickman 调和积分精确给出 $G(\mathcal D_{\mathrm{Prop52}})/\log N \le 2\delta_{2A}-\delta_{2C}-\delta_{2A}\log(\delta_{2A}/\delta_{2C}) < \delta_{2A}$，不能套用全除数平方能量公式 $(1-\delta/Q_p)^2$；(iii) 单侧线性筛余量与双侧平方能量不可直接混用。另外在左上角 `(1/4,1/3)`，反方验证了 Heath-Brown $k=3$ 盒 `(0.17,0.17)`、$k=6$ 盒 `(0.11,0.11,0.11)` 及平衡 Vaughan $V_1=V_2=D/2$（上限精确锁死在 `23/96 < 1/4`）均无法进入定理 2A。故各消费者权须按其真实因子结构分别对应：无分解 $\to$ 定理 2C，双好分解 / Iwaniec $\widetilde\lambda_d^\pm$ $\to$ 定理 2B 与定理 3，显式三因子 $\to$ 定理 2A。
2. **与 `[T4]`、`[T5]`、`[X1]`–`[X13]` 完全自洽**：本专题只改进 `B22Separated` 的单端 Type-I 分支；纯双 Type-II 核心 $a u_1 v_1 + b u_2 v_2 = N$ 仍满足 $\theta_Q = 1-\beta+\eta_2 \ge 2/3 > 5/8 > 153/256$（亏损 $\ge 53/768$），未受本专题触动。

---

## 五、精确顶角 $(1/3,1/3)$ 与全闭三角形的白盒无条件闭合（定理 3W，过双轮对抗审稿）

早期黑盒调用 Lichtman (`arXiv:2309.08522v1`, `primesAPGold2.tex`) Prop 5.2 在精确顶角 $(1/3,1/3)$ 处受阻，仅因原文第 444 行与 Lemma 4.4 硬编码了 $y_0 = x^{1/\log\log x} \gg R = D(N) = \exp((1+\log N)^{3/50}) = \exp(L^{3/50})$。本节白盒拆解 `primesAPGold2.tex` 全证明链与 Maynard `[JM1]`（`Fixed.tex`）第 14 节，并经一轮白盒独立审稿与一轮敌对反审（查出并补全 P1–P4 四处隐蔽缺口），**无条件彻底闭合精确顶角 $(1/3,1/3)$、完整闭对角线 $\alpha=\beta\in[1/4,1/3]$ 及整个闭三角形 $1/4\le\alpha\le\beta\le 1/3$**。

### 定理 3W（白盒次指数 `Prop 5.2`：全闭三角形统一无条件 $p$-Type-I）
对任意 $1/4\le\alpha\le\beta\le 1/3$、任意 $q$ 与官方分离条件 $b > aR$（$R=\exp(L^{3/50})$），将粗糙与光滑截断白盒重调为严格次指数层级：
$$z_0 = \exp(L^{3/100}), \qquad y_0 = \exp\!\left(\tfrac{1}{6}L^{3/50}\right), \qquad D = y_0^2 = \exp\!\left(\tfrac{1}{3}L^{3/50}\right), \qquad G_0 = \exp\!\left(C_g(\log L)^2\right),$$
满足严格尺度序 $0 < \eta=3/100 < 3/50 < \theta=7/32 < 1-\eta=97/100 < 1$。则在完全零 $\zeta$-RH、零 Dirichlet GRH、零 Heath-Brown、零粘合带下，逐偶数以 $O_A(N L^{-A})$ 误差成立：
1. **精确顶角 $(1/3,1/3)$ 与完整闭对角线 $\alpha=\beta\in[1/4,1/3]$**（取 $d_1=0$）：
   - 完全无分解任意 $\alpha_d$（$C=0$）：$\delta_p = \frac{57}{160}-\frac{2}{5}\alpha-\varepsilon$，在精确顶角达 **`107/480 = 0.2229 > 1/6`**（胜 `[T3]` `+9/160`），在左下角达 **`41/160 = 0.2563 > 1/4`**（胜 `[T3]` `+1/160`）。
   - 双好分解 $d=d_2 d_3$（取 $B=25/128,\,C=103/256-\alpha$）：$\delta_p = \frac{153}{256}-\alpha-\varepsilon$，在精确顶角达 **`203/768 = 0.2643 > 1/6`**，在整个闭对角线上平推胜 `[T3]` **`+25/256`**！
2. **全闭三角形 $1/4\le\alpha\le\beta\le 1/3$ 统一界**：
   - 三好分解（$d_1$ 见补丁 P4）：一致达 $\frac{153}{256}-\alpha-\varepsilon$（处处平推胜 `[T3]` `+25/256`）。
   - 双好分解：取 $(d_1\text{ 档},d_2,0)$ 与 $(0,d_2,d_3)$ 两者之大，在整个闭三角形上相对 `[T3]` 的精确全局最小胜差为 **`+83/2048 ≈ +0.04053`**（在 $(\alpha,\beta)=(1/4, 629/2048)$ 处精确取等）。

### 三项白盒核心拆解修复（W1–W3）
- **W1（删除多余的 `FouvryDecomposition`，消除小 $y_0$ 组合爆量）**：逐行核查 Maynard `[JM1]` `lmm:FouvryDecomposition`（`Fixed.tex` L2379/3120）与 Lichtman `primesAPGold2.tex` L999、L1220，确认 $E_2$ 单项互素条件已**直接蕴含** $\gcd(n_2 r_1', n_1 r_2' s_2')=1$ 与 Bézout 互素 $\gcd(n_1 r_2, q d r_1)=1$（即使 $\gcd(n_1, r_2)>1$ 亦无例外成立！），故 `FouvryDecomposition` 与 Lemma 14.5 在整条链路中 100% 冗余，完全删除后小 $y_0=\exp(\frac16 L^{3/50})$ 不产生任何组合因子恶化。
- **W2（删除失效的 `Lemma 4.3`，改由 `Lemma 5.1` 除数有界 Cauchy–Schwarz 闭合）**：确认 Lichtman `Lemma 4.3`（`SiegelWalfiszMaintain`）在 $z_0=\exp(L^{3/100})$ 处因 $(1-\eta)2^{B+A}-AC\to+\infty$ 确实失效；将其撤出证明链，直接对外层 `Lemma 5.1` 和施除数有界 Cauchy–Schwarz + AM–GM：
  $$\sum_{1\le |f|\le F}\sum_{\substack{n_1,n_2\sim N,\;n_1\neq n_2 \\ n_1\equiv n_2\pmod{df}}}\tau(n_1)^2\tau(n_2)^2 \le 2\sum_{f\le F}\sum_{n_1\sim N}\tau(n_1)^4\!\left(\frac{2N}{df}+1\right) \ll \frac{N^2}{d}L^{O(1)},$$
  全程不再调用 `Lemma 4.3`。
- **W3（查出并修复 Lichtman v1 `Lemma 4.6` L804–811 的 Bézout Taylor 失误）**：原稿 `primesAPGold2.tex` L806–810 将 Bézout 残余相位 $e(ah/(qdr_1r_2n_1))$ 直接 Taylor 展开扔掉并宣称误差 $O((a/x)\log^6 x)$ 与 $Mx^{1-\varepsilon}$；当移位 $|a|=N\asymp x$ 且 $u=\frac{hM}{qdr_1r_2}\asymp 1$ 落入 $\hat\psi_0(u)$ 主支撑时，相位 $\Phi=\frac{a}{n_1M}u=\Theta(1)$（如 $u=0.5$ 时 $|e(\Phi)-1|=2.0$，不可丢弃！）。修复：将 $e(ah/(qdr_1r_2n_1))$ 保留在 $(q,r_1,r_2,n_1,h)$ 五维连续分部求和（5D Abel / Fubini）内部；利用 $\hat\psi_0$ 的 Schwartz 衰减 $\sup_{u\ge 0}|u|^k|\hat\psi_0^{(j)}(u)|\ll_{j,k} 1$，五维全变差代价仅为 $O((1+|a|/x)^5 L^{O(1)})\ll L^{O(1)}$，零 $L^{5C}$ 膨胀。

### 第二轮敌对反审查出并补齐的四项强制补丁（P1–P4）
- **P1（同步修复 `Lemma 4.7` / `lemma:BFI2` 与 Maynard `lmm:BFISimple` 同源 Bézout 失误）**：敌对反审发现 Lichtman `primesAPGold2.tex` L843–844 援引 Maynard `Fixed.tex` L3926–3934、L3958 的 `Lemma 4.7` 存在**同一处** Bézout 失误——同样丢弃了 $\Theta(1)$ 相位 $e(ah/(n_1 q d r_1))$ 且误将 $\gcd(ah,n_1)$ 写为 $\gcd(h,n_1)$。修复：在 1D $q'$ 分部求和内保留 $e(ah/(n_1 q d r_1))$（由 $\hat\psi_0$ Schwartz 衰减，全变差代价仅 $O((1+|a|/x)L^{O(1)})$），并用 $\sum_{n_1\sim N}\gcd(ah,n_1)\le 2N\tau(ah)\ll x^{o(1)}N$ 精确吸收 $a$ 因子。
- **P2（用光滑 Perron + Shiu 替代朴素尖锐 Perron，封口 $z_0=\exp(L^{3/100})$ 的 Siegel–Walfisz）**：对 $f(n)=\prod_{p\mid n}(1-p^{-s})$ 在 $P^-(n)>z_0,\,(n,dX)=1$ 上的 Dirichlet 级数，逐素数 Euler 因子精确给出代数恒等式 $H(w,s,\chi)\equiv 1$：
  $$F(w,s,\chi)=\frac{L(w,\chi)}{L(w+s,\chi)}\prod_{p\le z_0 \text{ 或 } p\mid dX}\frac{1-\chi(p)p^{-w}}{1-\chi(p)p^{-w-s}}。$$
  敌对反审指出：朴素尖锐 Perron 在 $z_0=\exp(L^{3/100})$ 处**失败**，因 $n\sim N$ 可含 $k\sim\frac13 L^{97/100}$ 个略大于 $z_0$ 的素因子，导致 $|f(n)|\ge 1.5^k=\exp(\Omega(L^{97/100}))\gg T_0=\exp(c_3 L^{3/100})$。修复：改用过渡宽 $\Delta = N T_0^{-1/2} = N\exp(-\frac{c_3}{2}L^{3/100})$ 的光滑 Perron 窗 $\Phi$（同时满足 $\Delta\ll_A N L^{-A}$ 与 $\Delta\gg N^{0.99}$），两条过渡带由 Shiu 定理控至 $O(\Delta L^{O(1)})=O_A(N L^{-A})$，大素因子 $p>z_0,p\mid d_{\mathrm{sw}}$ 以 $\tau(d_{\mathrm{sw}})$ 吸收，并由 Siegel 定理 $1-\beta_1\gg_{B'} L^{-1/100}\gg\sigma_1=c_2 L^{-3/100}$ 严格避开例外零点。
- **P3（以精确 $L_0=\operatorname{lcm}(g,h_0)=gh_1$ 约分，消除素数阶乘 $X$ 上的 $g\mid X$ 爆量）**：敌对反审指出：在素数阶乘 $X$ 上，$\#\{g\mid X:g\le G_0\}\ge\exp(c(\log L)^2)\gg L^A$（且 Siegel 定理禁止把 BDH 模上限 $Q_0$ 抬到 $\exp(c(\log L)^2)$），若不先约去公因子则直接对 $g$ 求和 $O(XL^{-A'})$ 会爆量。修复：用素数阶乘 Rankin 界截去 $g,h_0>G_0$ 后，**显式将方程 $a d m + b q = X$ 两端同除以 $L_0=\operatorname{lcm}(g,h_0)=g h_1$**（其中 $g=\gcd(b,X),\,h_0=\gcd(ad,X),\,h_1=h_0/\gcd(ad,g)$），形成到约化方程 $q_{\mathrm{mod}} m' + b_{\mathrm{rough}} m_{\mathrm{new}} = X'$（$\gcd(q_{\mathrm{mod}},X')=1,\,X'=X/L_0$）的**精确 1-1 双射**；由此每个分块的尺度降为 $x_{L_0}\asymp X/L_0$，误差求和因子 $\sum_{L_0\mid X}\tau(L_0)^{O(1)}/L_0 \ll (\log L)^{O(1)}$ 严格收敛！
- **P4（全闭三角形统一取 $D_1=\max(1, B/(AR))$，替代字面 $d_1=\beta-\alpha$）**：敌对反审发现非对角区 $\beta>\alpha$ 若字面取 $D_1=N^{\beta-\alpha}$，会导致 $B/(AD_1)=1$、丧失 $R$-间隙（$N_{\mathrm{var}}/(Q_1 D)\le 1$ 破坏 $N>Q_1 D L^C$）。修复：在全闭三角形上统一取 $D_1=\max(1, B/(AR))$，保证处处 $B/(AD_1)\ge R$，从而 $N_{\mathrm{var}}/(Q_1 D)\ge R/(2G_0 y_0^3)=\exp(\frac12 L^{3/50})/(2G_0)\gg L^C$，且因 $R^{-1}=N^{-o(1)}$ 零幂次损耗地吸收进 $-\varepsilon$！

---

## 六、离线复算

在专题目录运行纯 Python 3 标准库脚本：
```sh
python -E -S -B -X utf8 verify.py
```
覆盖全部 8 组精确校验：(1) 定理 1A–4 的有理数精确恒等式与网格验算；(2) 死路速杀核对 K1–K4；(3) `Prop 5.2` 对偶 LP `153/256`、3588 次子尺度单调性、消费者权反例与 Dickman 调和支撑界；(4) 真整数全 60 个 $g$（含非无平方因子）6000 次校验、$t\neq 0$ 主项抵消、素数阶乘尾、光滑化 $L^2$ 界与合并变量恒等式；(5) 定理 1A 二维 $(\eta_1,\eta_2)$ 暴力网格与 $m=0$ Ramanujan gcd 和；(6) 定理 3 双好分解 $d_3=0$ 校验与 43600 次定向对抗子集和攻击；(7) 半开对角粘合带核验；(8) **定理 3W 白盒精确顶角与全闭三角形专项核验**（精确顶角 `203/768`/`107/480`、闭对角与闭三角形全局最小胜差 `+83/2048`、次指数尺度层级与 12 项渐近不等式、复 Dirichlet 特征 $H\equiv 1$ 精确验证、Lichtman v1 `Lemma 4.6/4.7` Bézout 失误复现 + 5D Abel 分部求和 + 1D Bézout + Schwartz 衰减、`Lemma 4.3` 爆量与 `Lemma 5.1` CS 修复、`FouvryDecomposition` 冗余校验含 $\gcd(n_1,r_2)>1$、尖锐 Perron 失效 vs 光滑 Perron + Siegel 排斥、以及 $L_0=\operatorname{lcm}(g,h_0)$ 真整数 1-1 双射与 $D_1=\max(1,B/(AR))$ 验证）。
