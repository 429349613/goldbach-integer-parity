# B22 分离短因子的无条件一类突破

2026-12-25 · 作者：`429349613` · 独立复算脚本：[verify.py](verify.py)

本专题针对研究台开放题 `L-goldbach-b22-separated-short-factor-residual`（与配套远距题 `L-goldbach-blue-type2-b22-far-gap-residual`），直接回应[前沿作战图](../../FRONTIER.md)主线 1 的问题②（“单端 Type-I 能否撤除 GRH 并闭合顶角 $(1/3,1/3)$”）。在**同一固定大偶数 $N$**、**同一官方硬截断短因子权 $c(a)=-\sum_{e\mid a,\,e\le U}\mu(e)$（$U=\lfloor N^{1/16}\rfloor$）**与**同一逐偶数任意对数幂误差预算 $O_A(NL^{-A})$** 下，本专题**完全撤除 $\zeta$-RH 与 Dirichlet GRH**，在全部闭三角形 $1/4\le \alpha\le\beta\le 1/3$ 上无条件超越先前 `[T2]`（$\zeta$-RH），并在全非对角区域 $\alpha<\beta$ 及半开对角线 $\alpha=\beta\in[1/4,1/3)$ 上无条件严格超越 `[T3]`（$\zeta$-RH + Dirichlet GRH）。

**范围界定：** 本专题属于严格无奇偶锁的 `B22Separated` 单端 Type-I 进展，**未解决**纯双 Type-II 核心 $a u_1 v_1 + b u_2 v_2 = N$（$\theta_Q\ge 2/3$），也**未证明** `B22Separated` 全题或整数 $1+1$ 哥德巴赫猜想；精确顶角 $(1/3,1/3)$ 的黑盒 `Prop 5.2` 仍受 Lichtman Lemma 4.4 参数 $y_0=x^{1/\log\log x}$ 限制，列作独立白盒待核项。

---

## 一、主定理一览与先前基线对照

沿用 [429349613 B22 专题](../20261224-429349613-B22分离短因子的宽弧与长素数色散/README.md)、[nap B22 专题](../20261225-nap-B22分离短因子与广义奇偶障碍/README.md)与 [B22 查重与输入](../../references/20261224-429349613-B22分离短因子与截断筛权查重.md)的记号：考虑
$$S_{\mathrm{sep}}(N) = \sum_{\substack{ap+bq=N \\ a\sim A,\; b\sim B,\; b>aR \\ p,q>\sqrt N}} c(a)\,c(b)\,\alpha_p\,\beta_q,$$
其中 $A=N^\alpha, B=N^\beta$（$1/4\le \alpha\le \beta\le 1/3$），$R=\exp((\log N)^{3/50})$，$U=\lfloor N^{1/16}\rfloor$，以及单端 Type-I 残差（将长端 $q$ 或 $p$ 替换为除数卷积 $d\cdot m$，系数 $|\alpha_d|\le \tau_k(d)$，$d\sim N^\delta$）。无条件 Kim–Sarnak 谱参数取 $\theta=7/32$，Lichtman（2023，`arXiv:2309.08522v1`）Prop 5.2 的无条件三因子天花板为 $(5-\theta)/8 = 153/256$。

| 位置 $(\alpha,\beta)$ | 先前 `[T2]` ($\zeta$-RH) | 先前 `[T3]` (RH+GRH, $q$-TI / $p$-TI) | **定理 1A** ($q$-TI, 纯初等, 0 Kuznetsov) | **定理 1B** ($q$-TI, $N^\rho$ 拆分+Prop 5.2, 任意 $p,d$) | **定理 2C** ($p$-TI, 任意无分解 $d$, 任意 $q$) | **定理 2B** ($p$-TI, 双好分解 / 非对称 Vaughan $I_2$) | **定理 2A / 3** ($p$-TI, 三好分解 / 对角双好分解) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 左下 $(1/4,1/4)$ | `1/8` (`0.1250`) | `1/4` / `1/4` | **`7/48`** (`0.1458`) | **`1/4`** (`0.2500`, 持平 GRH!) | — (对角见定理 3) | — (对角见定理 3) | **`17/64`** (`0.2656`, 无 HB) |
| 左上 $(1/4,1/3)$ | `1/24` (`0.0417`) | `1/6` / `1/4` | **`2/21`** (`0.0952`, `2.29×`) | **`1/10`** (`0.1000`, `2.40×`) | `23/96` (`0.2396`) | **`49/160`** (`0.3063`) | **`89/256`** (`0.3477`, `+25/256`) |
| 中上 $(7/24,1/3)$ | `1/18` (`0.0556`) | `1/6` / `5/24` | `31/288` (`0.1076`) | `7/60` (`0.1167`) | **`37/160`** (`0.2313 > 5/24`) | **`47/160`** (`0.2938`) | **`235/768`** (`0.3060`) |
| 近右上 $(1/3^-,1/3)$ | `5/72` (`0.0694`) | `1/6` / `1/6` | **`13/120`** (`0.1083`, `1.56×`) | **`2/15`** (`0.1333`, `1.92×`) | **`107/480`** (`0.2229 > 1/6`) | **`107/480`** (`0.2229 > 1/6`) | **`203/768`** (`0.2643`) |
| 对角极限 $(1/3^-,1/3^-)$ | `5/72` (`0.0694`) | `1/6` / `1/6` | `13/120` (`0.1083`) | `2/15` (`0.1333`) | — | — | **`1/5`** (`0.2000 > 1/6`, 双好分解!) |
| 精确顶角 $(1/3,1/3)$ | `5/72` (`0.0694`) | `1/6` / `1/6` | **`13/120`** (`0.1083`) | **`2/15`** (`0.1333`) | Type-I$\times$I: **`7/40`** (初等) / **`1/5`** ($N^\rho$ 拆) | — | 白盒待核（见第五节） |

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

## 五、精确顶角 $(1/3,1/3)$ 的白盒开放问题

在精确顶角 $(\alpha,\beta)=(1/3,1/3)$，因 $b>aR$ 仅提供 $b/a > R = \exp(L^{3/50})$ 的次幂分离，而 Lichtman `primesAPGold2.tex` Lemma 4.4 硬编码了 $y_0 = x^{1/\log\log x} \gg R$，故黑盒 `Prop 5.2` 在精确顶角处失效（且 `(1/3,1/6,1/6)` 盒在 $u=1/6$ 处恰卡在 $\delta=1/6$ 边界）。若白盒重调 $(z_0,y_0)=(\exp(L^{1/20}),\,\exp(\frac{1}{4}L^{3/50}))$，剩余唯一待核项是 Maynard `[JM1]` Lemma 14.5 在小 $y_0$ 下的组合因子是否仍维持 $O_A(N L^{-A})$ 预算，留作下一轮专项白盒核查。

---

## 六、离线复算

在专题目录运行纯 Python 3 标准库脚本：
```sh
python -E -S -B -X utf8 verify.py
```
覆盖全部 7 组精确校验：(1) 定理 1A–4 的有理数精确恒等式与网格验算；(2) 死路速杀核对 K1–K4；(3) 真整数 $g$-壳层精确归零、$N^\rho$ 拆分 Euler 因子与合并变量恒等式；(4) `Prop 5.2` 对偶 LP `153/256`、3588 次子尺度单调性、消费者权反例与 Dickman 调和支撑界；(5) 全 60 个 $g$（含非无平方因子）6000 次校验、$t\neq 0$ 主项抵消、素数阶乘尾与光滑化 $L^2$ 界；(6) 定理 1A 二维 $(\eta_1,\eta_2)$ 暴力网格与 $m=0$ Ramanujan gcd 和；(7) 定理 3 双好分解 $d_3=0$ 校验、43600 次定向对抗子集和攻击与粘合带核验。
