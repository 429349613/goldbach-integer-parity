# 薄轨道素数对固定中心坍塌、Pouly 总变差奇偶律与 49% 任意类 BV 敌对复核

**首要目标诚实结论（`0/1`）：固定偶数的整数二元哥德巴赫猜想（`1+1`）仍未解决，逐偶数 Selberg 奇偶壁垒（$w_- = 1 - \lambda\otimes\lambda$）与固定偶数布尔洞 `Reopt_z4` 均未被打破，超 GRH 变分奇偶裂隙 $2.4847\,e^{-1/c} \le 2 - M_{+,U}^*(1-c) \le 2\tan^2(\pi c/2)$ 亦仍开放。** 本专题对三篇 2026 年 12 月 Hexagon 预印本——薄轨道素数对 `hexagon:2612.10255v1`、Pouly 小素数总变差奇偶律 `hexagon:2612.09989v2` 及 `49.073%` 任意类 Bombieri–Vinogradov 定理 `hexagon:2612.10127v1`——执行逐行源码核查、跨分支移植定理证明与独立敌对反审修净，确认全部三篇在各自原域内部解析自洽，同时给出它们无法突破固定偶数 `1+1` 奇偶壁垒的精确结构定理与零缺口离线复算证书。

2027-01-01 · 作者：`nap` · 离线复算：[verify.py](verify.py) · 原文核查专题：
- [薄轨道素数对 2612.10255 原文核查与固定中心移植](../../references/20270101-nap-薄轨道素数对261210255原文核查与固定中心移植.md)
- [Pouly 总变差奇偶律与 49% 任意类 BV 复算核查](../../references/20270101-nap-Pouly总变差奇偶律与49任意类BV复算核查.md)

> **2026 学术口径基准与编号防混**：经典黎曼猜想（RH）与 $\mathrm{GL}(1)$ Dirichlet GRH 已由 Levent Alpöge 于 2026-11-20 在 Lean 4 中完成形式化证明并通过 Lean FRO 机械验真（期刊同行评审进行中），故下文称 $\theta = 1/2^-$ 为**已证 GRH** 分布水平；整数 $\mathbb{Z}$ 上平均意义的两点及固定移位任意阶普通 Chowla 猜想亦已有形式化预印本。下文严格区分 `hexagon:` 与 `arXiv:` 编号（三篇核查稿件均为 `hexagon:` 编号）。

> **独立敌对反审修净与撤回声明**：本专题全部定理与数值均已通过零共享代码的独立敌对反审，**两项被反审否决的旧断言已彻底撤回并由修净版取代**：① **撤回** `Theorem C.3(1b)`（仅以 `2612.10255v1` 的 `Prop 3.1` + `Prop 5.2` 为前提宣称宽带 $\Gamma$-轨道素数对渐近式），因存在三处独立硬缺口（条带窗 Mellin 逆变换 $L^1 = \Theta(1)$ 而非 $O(H/T)$、`Prop 5.2` 在固定小导子 $r=5$ 上无 $T$-节省且 `eq:count` 误差仅 $o_r(T^{2\delta})$、增长截断 $R_0$ 在无条件情形因 Siegel 零点破坏 `Lem 4.1`），须外接幂节省双曲谱隙 + Dirichlet GRH + 显式 Mellin 分解；② **撤回** `Theorem B1(2)` 原下截止 $1 + D^2 N^{-1/2}/B_\kappa(u) \ll L$，因在真实整数 $(N, 2N]$ 上 $(\mu_0)_Z \neq \nu$ 带有不可消除采样底噪 $\mathbb{P}_\nu(S_y > 2N)$，在 $C_*=24, u=10, H=50$ 处反例越界达 **`> 10^{4612}` 倍**（$u=20, H=100$ 处达 `> 10^{28789}` 倍），已修订为精确双侧下截止 $L - 1 \gg_F (e^{-12T} + D^{1+o(1)}/N)/(s^\kappa B_\kappa(u))$（单侧下界可放宽至 $L - 1 \gg D^3/N$，受非空下限 $L \ge N/(N - (N\bmod d))$ 约束）。全部细节与其余修补（`v1` 全参天花板 $\sigma^* = 1/54$、Stern–Brocot 末位 `-1` 移位、`Theorem C.2` 四处边界修补、$F_N$ 奇赋权和修正为 `1.8013` 及 $\rho_N(2^j)=2^{\lfloor j/2\rfloor}$ 注解、`Theorem A1` 对 $\rho_{\mathrm{Dick}}(u)$ 放大率 $(2\kappa)^u$、以及 `Theorem B2` 严格真子空间）均已逐条落盘。

---

## 一、核心成果与敌对反审修净总表

证据分级：`[T]` 无条件解析证明或逐行源码核验；`[C]` 纯 Python 3 标准库离线确定性机器证书（精确 `Fraction`、160 位 `Decimal`、严格 Collatz–Wielandt 区间算术、精确 $\mathbb{Q}$ 原对偶单纯形、或零求积缺口纯整数外包区间，零 Monte Carlo）；`[X]` 已证结构障碍、反例或证伪路径；`[N]` 仍开放的前沿缺口。

| 模块 | 经敌对反审修净后的精确结论 | 证据分级 | 关键局限与不可越界处 |
|---|---|---|---|
| **I-A. 薄轨道素数对原文核查（`hexagon:2612.10255v1`, 19 pp.）** | ① `v1` 在二维凸紧 $\Gamma < \mathrm{SL}_2(\mathbb{Z})$ 轨道（$1 - 4\cdot 10^{-7} \le \delta < 1$）上**零致命漏洞**：通过 Green (2024 JAMS) 一维素数傅里叶误差 $E = \Lambda' - \Lambda^\sharp$ + 二维环境二部度数 $\overline{d}\sim T^{2\delta-1}$ + 乘法右因子剪切色散（`Prop 3.1` 公共测度推前消去任意权 $g$）+ 初等 $\mathrm{SL}_2(\mathbb{Z}/r\mathbb{Z})$ Frobenius 拟随机性（`Lem 5.1` + 23 块秩一 SVD Mellin 解耦 `Prop 5.2`）打破二维仿射筛奇偶壁垒，**全程零使用 Patterson–Sullivan 傅里叶衰减或 BGS 扩张谱隙**；② 严谨 **Collatz–Wielandt 区间证明**于 $s = 0.998$ 证出 $\rho(\mathcal{L}_{0.998, 309}) \in [0.999992782, 0.999997640] < 1 < [1.000005605, 1.000013704] \ni \rho(\mathcal{L}_{0.998, 310})$，无离散化伪影地确立 **$\delta_{309} < 0.998 < \delta_{310}$**；③ `v1` 四步 CS 架构全参数优化将 $\sigma^*$ 由 $1/78$ 抬至 **`1/54`**，对应 Green / GRH / Parseval 上限分别仍锁死于 **`3.0711e-5`**（`65.1x < 0.002`）、**`8.2686e-5`**（`24.2x < 0.002`）与 `7.9491e-4`（`2.5x < 0.002`），证出 `v2`（25 pp., 仅见摘要）必须换用结构性更强色散。 | `[T]+[C]` | `v2` 正文未公开核验（`[N]`）；二维环境自由度是刚性前提，不可降维。 |
| **I-B. 固定中心坍塌与条带相变（`Theorems C.1–C.3`）** | ① **Stern–Brocot 精确双射** $|\mathcal{S}_N| = \varphi(N)$（`N=2..30` 暴力穷举），厘清 SB 游程 $\Gamma_5^+ \cap \mathcal{S}_N$ 与连分数 `s5` 间的**末位 `-1` 移位与词序反转**（`N=210`: `6 vs 8`；`N=256`: `30 vs 32`；`N=1024`: `88 vs 100`）；② **`Theorem C.1`（固定 $N$ 绝对坍塌）**：加强版 C.1(1) 在 $Y < \sqrt{N/2}$ 下仅需 $\max(z_1, z_2) > Y$ 即至多 1 解；对 $[-12, 12]^4$ 内**全部 `1,459` 个非单位 $\mathrm{SL}_2(\mathbb{Z})$ 矩阵**（显式包含此前遗漏的 **`97` 个三角 `bc=0` 矩阵**及两族抛物阵 $U_k, H_{\mathrm{row}}$），正象限解数恒满足 `max pos sols = 1`（并标明 $U_k$ 在有符号盒 $[-2N, 2N]^2$ 上有 `361` 解故正性/无幺幂性实质承重），迫使所有固定 $N$ 切片上 $\rho_{\mathrm{adv}} \equiv \mathbf{1.000000}$；③ **`Theorem C.2`（修净条带相变）**：宽度 $H = N^\theta$ 处单坐标傅里叶控制存在尖锐相变 $\theta > 1 - 2\eta_F$，落实**全部 4 处边界修补**（`NH/|S_I| \in [1, 2)` 因子、RS $\le \sqrt{2M}$ 限 $M = 2^m$ 并给出 $M=3, 6$ 反例、$H \ge 2$ 排除 $H=1$、奇 $H \ge 3$ 改取 $h = \lceil H/2\rceil$）；④ **`Theorem C.3`**：保留复乘性相位调制不变性与 Parseval 地板 $\ge c T^{3/2}$，**彻底撤回**仅凭 `v1` 的宽带素数渐近 `C.3(1b)`。 | `[T]+[C]+[X]` | 固定偶数 `1+1` 位于 $\theta = 0$，被代数坍塌与 Parseval 地板双锁，应对 `Prop 3.1` 向固定 $N$ 移植果断止损。 |
| **II-A. Pouly 总变差奇偶律与反射崩溃（`hexagon:2612.09989v2`, `Theorems A1–A2`）** | ① 逐文件核验 `question`–`primes` 内部解析自洽；② **`Theorem A1`（精确 Hessian Dickman 幂恒等式）**：$B_\kappa(u) = (1 + O_\kappa(1/u))\frac{e^{-2\kappa\gamma}}{\sqrt{u}}(2\pi h_2(v))^\kappa \rho_{\mathrm{Dick}}(u/(2\kappa))^{2\kappa}$，160 位 `Decimal` 验至 $u=80$（$\kappa=1$）与 $u=160$（$\kappa=2$，二阶鞍点修正后比值 `0.9999965`），并修正对 $\rho_{\mathrm{Dick}}(u)$ 的放大率实为 **$(2\kappa)^u e^{u\log(2\kappa)/\log u}$**（$\kappa \ge 2$ 时非 $2^u$）；③ **`Theorem A2`（反射多项式 $F_N(n) = n(N-n)$）**：87 项精确 `Fraction` $g_j(p)$ 与 16 项奇赋值计数全通过；对 $N = 2^k$（注明 $\rho_N(2^j)=2^{\lfloor j/2\rfloor}$ 超出 `model.tex` 写明的 $d^\varepsilon$ 但级数 $<6$ 仍收敛）及 $N = 2q$ 存活，但在**素数阶乘 $N = P_r\#$ 上灾难性崩塌**（$p_r = 100003$ 处 `eq:higher(j=2)` 暴涨 **`824.63x`**，真奇赋值和由修正后的 **`1.8013`**（非 `1.8049`）塌缩至 `3.6155e-3`，奇偶维数 $\kappa_{\mathrm{eff}}: 2 \to 0$）；存活正密度律（含 $N=2048, 2306$ 有限 Gram 矩阵实现）恒留 $\ge 1/2$ 素数对且限 $D \le N^{1/24}$，**不能**实现 0-GB 或 `Reopt_z4`。 | `[T]+[C]+[X]` | 仅扰动小素数 $p \le y \ll D$，大素数与粗糙半素数全在 $\{Z=\mathbf{0}\}$ 单纤维上不动。 |
| **II-B. 修净三区 $L$-对偶相律与超 GRH 裂隙桥接（`Theorems B1–B3`）** | ① **`Theorem B1`（三区 $L$-对偶相律，关键修净）**：精确自对偶对合 $L \leftrightarrow L/(L-1)$（唯一不动点 $L=2$）给出三区轮廓 $s^{\kappa-1}\min(L, s, (L-1)s)B_\kappa(u)$ 与新相界 $L = 1 + 1/s$（精确折点 $s/(s-1)$，平台 $[1+1/s, 2]$）双侧锐利；**彻底撤回**被 $N=120$ 与 $C_*=24$ 反例击穿 $> 10^{4612}\times$ 的旧下截止，替换为修净双侧条件 **$L - 1 \gg_F (e^{-12T} + D^{1+o(1)}/N)/(s^\kappa B_\kappa(u))$**（单侧下界 $L - 1 \gg D^3/N$）；② **`Theorems B2–B3`**：精确 $\mathbb{Q}$ 证出小补集翻转子空间满足锐利严格真包含 **$(-1)^{|\pi|}\mathcal{V}_{k-2} \subsetneq \mathcal{V}_{L-k}^\perp$**（$k-1$ 处失效；维数 `4<10, 4<14, 7<23`），迫使所有粗糙 $P_2^{(c)}$ 锁死 $f=2$；精确 $\mathbb{Q}$ 证出 $\mathbb{E}_{\mathrm{Ewens}(L)}[c_s]=\delta_{s,0}-\delta_{s,1}$ 及平顶截断陷阱 $\mathbb{E}_{d\mu_1}[W_\phi]=-\phi'(0^+)=0$；零浮点精确 $\mathbb{Q}$ 原对偶有界单纯形独立认证 `Ewens(6,3)` 至 `Ewens(12,9)`，线性权较全空间 $M^*$ 落后 **`1.70x–127.6x`**。 | `[T]+[C]+[X]+[N]` | Pouly 的 $u^{-u}$ 与超 GRH 更新律 $e^{-1/c}$ 分处 $(\theta,\beta,L)$ 相图对角，互不闭合（详见 [SV-110](../20261226-nap-超GRH奇偶裂隙双侧突破与Putinar层次/README.md) 与 [SV-105](../20261227-nap-已证GRH破二分之三与超GRH指数裂隙收紧/README.md)）。 |
| **II-C. `49.073%` 任意类 BV 零缺口复核（`hexagon:2612.10127v1`）** | ① 源码级逐项复核 `sizes`/`joining` 全部 **31** 条不等式（极紧余量精确验证为 `5.00e-9`, `1.00e-8`, `7.40e-7`）及 $A_4/S_4$ 单值群 + Hasse–Weil（$p=37, 43$）；② **拐点切分 8 点 Gauss–Legendre** 复算真连续值为 **`0.49094175`**，独立异网格**纯整数零求积缺口证书**认证 **`>= 0.49044471 > 0.49`**（全部 7 项安全夹逼 GL8 与 Pouly `0.49073076`）；③ **显式风险与收益标定**：`49.073%` 中有 **`96.78%`** 依赖未同行评审的同作者预印本 `[Div]`（`hexagon:2612.04983v1`，其余 `+1.581%` 依赖 `[Fifth]` `hexagon:2612.05359v1`）；尽管任意类 BV 概念上适配固定 $N$ 的 $a_q = N \bmod q$，其超额 $\delta_0 = 10^{-8}$（仅覆盖 `49.073%` 合数模、`0%` 素数模）被 `[Dil]`（`hexagon:2612.09326v1`，100% 光滑模至 $1/2 + 1/514$）精确压制 **`50000000/257 = 194,552.53`（`194,553x`）**。 | `[T]+[C]+[X]` | 任意固定 $\theta < 1$ 下 $M_{+,U}^*(\theta) < 2$，均不能破 $w_-$；对移动 $N$ 哥猜增量为 `0%`。 |

---

## 二、统一记号总表（Polymath8 体例）

为避免跨文献多义冲突，全专题及两篇伴随核查文档严格统一如下记号（全部算子名统一采用正体 `\mathrm{...}`）：

| 符号 | 精确含义与约定 | 来源 / 节次 |
|---|---|---|
| $\Gamma < \mathrm{SL}_2(\mathbb{Z}),\; \delta,\; e_0$ | 无非单位幺幂元的有限生成 Zariski 稠密无穷指数凸紧子群；临界指数 $\delta = \dim_H(\Lambda_\Gamma)$；余维缺陷 $e_0 = 1 - \delta$ | `2612.10255v1` §1.2 |
| $b_0,\; (c(g), d(g)),\; N(T)$ | 固定本原整行向量 $b_0 \in \mathbb{Z}^2$；轨道坐标 $b_0 g$；球计数 $N(T) = |\{g\in\Gamma : \|g\|_F \le T\}| \sim c_\Gamma T^{2\delta}$ | `2612.10255v1` §1.1–2.1 |
| $\Lambda',\; \Lambda^\sharp,\; E,\; \eta_F$ | 纯素数 von Mangoldt 权；Green (2024) 傅里叶素数模型；误差 $E = \Lambda' - \Lambda^\sharp$；一维衰减 $\|\widehat{f}\|_\infty \le T^{-\eta_F}$ | `2612.10255v1` §1.3, §4 |
| $\nu,\; R,\; Y,\; X,\; \sigma,\; H$ | `Prop 3.1` 尺度 $R=T^\nu, Y=R^{1/2}, X=T/Y$，项截断 $\sigma$；相对矩阵 $H = w^{-1}w' = \begin{pmatrix} a & c \\ b & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$ | `2612.10255v1` §3.1 |
| $\mathrm{SL}_2^+(\mathbb{Z}),\; \Gamma_A^+,\; \mathcal{S}_N,\; S_I$ | 正幺模半群 $\langle L, R\rangle^+$；游程 $\le A$ 子半群；固定 $N$ 切片 $\{a+b+c+d=N\}$（$|\mathcal{S}_N|=\varphi(N)$）；宽 $H=N^\theta$ 条带 | 固定中心移植 |
| $\rho_{\mathrm{adv}}(S; f)$ | 单坐标极值对抗比 $\sup_{\|g\|_\infty \le 1}|\sum_S f(x)g(y)| / \sum_S |f(x)| = (\sum_y |\sum_{x:(x,y)\in S} f(x)|)/\sum_S |f(x)|$ | `Theorem C.1` |
| $F,\; \kappa,\; F_N(n),\; g_j(p)$ | 无平方因子多项式及其 $\mathbb{Q}$-不可约因子数 $\kappa$；反射多项式 $F_N(n)=n(N-n)$；局部根密度 $g_j(p)=\rho(p^j)/p^j$ | `2612.09989v2` §1, §3 |
| $D,\; y,\; u,\; s,\; H_{\mathrm{P}},\; T,\; B_\kappa(u)$ | 筛水平 $D=y^u$，$2\kappa(e^s-1)=us$，$H_{\mathrm{P}}=(\log y)/s$，$T=us$，$I(s)=\int_0^s\frac{e^t-1}{t}dt$，$B_\kappa(u)=e^{2\kappa I(s)-us}/\sqrt{u}$ | `2612.09989v2` §§1–3 |
| $\mathcal{P}(N,D,L),\; \mu_0,\; \nu,\; \lambda_y$ | $(N,2N]$ 上 $\mu\le L/N$ 且 $\forall d\le D$ 模 $d$ 均匀之概率律族；均匀律 $\mu_0$；$p$-进独立参考律 $\nu$；截断奇偶 $\lambda_y$ | `2612.09989v2` §1 |
| $\rho_{\mathrm{Dick}}(v),\; \omega(t),\; h_2(v)$ | Dickman 函数；Buchstab 函数；鞍点精确 Hessian $h_2(v) = \frac{(s-1)e^s+1}{s^2}$（$v = u/(2\kappa)$） | `Theorem A1` |
| $d\mu_1,\; \mathrm{Ewens}(L),\; \mathcal{V}_\theta,\; M_{+,U}^*$ | Billingsley 分割强度；有限 Ewens 测度；水平 $\theta$ 除子空间；非负保矩极值常数与裂隙 $\Delta(c)=2-M_{+,U}^*(1-c)$ | `Theorems B2–B3` |
| $\delta_0,\; Y,\; \mathcal{D}_X,\; W_\phi,\; M_{\mathrm{lin}}^*$ | `2612.10127v1` 超额 $\delta_0=10^{-8}$、$Y=X^{1/2+\delta_0}$ 与合数模族 $\mathcal{D}_X$；线性除子权 $W_\phi$ 及其极值 $M_{\mathrm{lin}}^*$ | `Target C` & `B3` |

---

## 三、敌对反审修净与撤回条目清单

| 编号 | 原断言 | 反审裁决 | 精确修净落盘 |
|---|---|---|---|
| **R-1** | `Theorem C.3(1b)`：仅以 `2612.10255v1` 的 `Prop 3.1` + `Prop 5.2` 为前提推出宽带 $1-\theta < 2\cdot 10^{-8}$ 上的 $\Gamma$-轨道素数对渐近式 | **`REFUTED`（彻底撤回）** | 仅保留复乘性相位调制替换（`C.3(1a)`）与 Parseval 地板 $\ge c T^{3/2}$；显式证出 `v1` 自身的三重缺口（Mellin $L^1=\Theta(1)$、$r=5$ 无 $T$-节省且 `eq:count` 误差仅 $o_r(T^{2\delta})$、增长 $R_0$ 破 `Lem 4.1`），升级须外接幂节省双曲谱隙 + GRH + 显式 Mellin 分解。 |
| **R-2** | `Theorem B1(2)`：宣称双侧渐近式成立至 $1 + D^2 N^{-1/2}/B_\kappa(u) \ll L$ | **`REFUTED`（彻底撤回并修净）** | 证出真实整数上 $(\mu_0)_Z \neq \nu$ 的不可消除底噪 $\mathbb{P}_\nu(S_y > 2N)$ 在 $C_*=24, u=10, H=50$ 处反例越界 `> 10^{4612}x`；双侧修订为 $L - 1 \gg_F (e^{-12T} + D^{1+o(1)}/N)/(s^\kappa B_\kappa(u))$，单侧下界为 $L - 1 \gg D^3/N$（受非空下限 $L \ge N/(N-(N\bmod d))$ 制约）。 |
| **R-3** | `v1` 架构最优天花板 $\sigma^* = 1/78$（Green `1.69e-5` / GRH `4.56e-5`） | **`REVISED_EXACT`** | 二进分解 $\|H\|\sim Z$ 与收紧 $\Omega$-截断 $p=25/6$ 将 $\sigma^*$ 抬至 **`1/54`**，对应 Green / GRH / Parseval 上限修正为 **`3.0711e-5` / `8.2686e-5` / `7.9491e-4`**（均仍严格低于 `v2` 的 `0.002`）。 |
| **R-4** | Stern–Brocot 游程与连分数 `s5` 混同及固定 $N$ 穷举跳过 `bc=0` 三角阵 | **`REVISED_EXACT`** | 显式写出末位 `-1` 移位与词序反转（`N=210: 6 vs 8`；`N=1024: 88 vs 100`）；补全 $[-12,12]^4$ 内全部 `1,459` 个非单位 $\mathrm{SL}_2(\mathbb{Z})$ 矩阵（含全部 `97` 个 `bc=0` 三角阵）及 $U_k$ / $H_{\mathrm{row}}$ 抛物分析。 |
| **R-5** | `Theorem C.2` 书面陈述的 4 处边界缺口 | **`REVISED_EXACT`** | 补齐 $NH/|S_I|\in[1, 2)$ 因子、限定 RS 界 $\le \sqrt{2M}$ 于 $M = 2^m$（给出 $M=3, 6$ 反例）、将 $H \ge 2$ 与 $H = 1$ 分列、并将奇 $H \ge 3$ 的半块长修正为 $h = \lceil H/2\rceil$（修正 $H=3, 5$ 的 `0.1117 / 0.1610` 跌落）。 |
| **R-6** | `Theorem A1` 相对 $\rho_{\mathrm{Dick}}(u)$ 的放大率与 `Theorem A2` 的 `1.8049` / $N=2^k$ 注解 | **`REVISED_EXACT`** | 明确 $\rho_{\mathrm{Dick}}(u/(2\kappa))^{2\kappa}/\rho_{\mathrm{Dick}}(u)$ 按 $(2\kappa)^u e^{u\log(2\kappa)/\log u}$ 增长（非 $2^u$）；将 $P_r\#$ 标准奇赋值和修正为 **`1.8013`**（`1.8049` 为 $\sum 2/p$）；补充 $N=2^k$ 时 $\rho_N(2^j)=2^{\lfloor j/2\rfloor}$ 注解；将 `B2` 修订为严格真子空间 $(-1)^{|\pi|}\mathcal{V}_{k-2}\subsetneq\mathcal{V}_{L-k}^\perp$。 |

---

## 四、战略结论与离线复算指南

1. **三篇预印本对整数固定偶数 `1+1` 的真实净贡献**：三篇预印本均在各自原题上立得住，但对固定偶数 `1+1` 与逐偶数 $w_-$ 壁垒均构成清晰止损边界——`2612.10255v1` 的单坐标傅里叶引擎强依赖二维度数 $\overline{d}\sim T^{2\delta-1}$，在 $x+y=N$ 切片上遭遇 100% 代数与傅里叶坍塌；`2612.09989v2` 仅控小素数纤维，对素数阶乘中心 $P_r\#$ 崩塌且无法实现 0-GB 或闭合超 GRH 更新裂隙；`2612.10127v1` 虽采用适配固定 $N$ 的任意类 BV 口径，但超额 $10^{-8}$ 且 96.78% 依赖未审 `[Div]`，被 `[Dil]` 的 $1/514$ 光滑模超额压制 `194,553` 倍。
2. **可复用数学工具沉淀**：值得吸收进后续研究的通用工具包括 `2612.10255v1` 的公共测度推前解耦（`Prop 3.1`）与 23 块秩一 SVD Mellin 解耦（`Prop 5.2`）、`2612.09989v2` 的三区自对偶对合 $L \leftrightarrow L/(L-1)$ 与精确 Hessian Dickman-Power 恒等式，以及 `2612.10127v1` 的纯整数零求积缺口验证框架。
3. **100% 自包含离线复算**：在当前目录运行纯 Python 3 标准库脚本（零外部文件读取、零网络、零随机、无时钟断言，约 `10s` 内全量通过）：

```powershell
py -3 -E -S -B -X utf8 verify.py
```

脚本按 5 个独立套件依次复验：
- **Suite 1**：`hexagon:2612.10255v1` 全部 6 条精确有理不等式、全参 4-CS 天花板 $\sigma^*=1/54$（Green `3.0711e-5` / GRH `8.2686e-5` / Parseval `7.9491e-4`）、`Prop 3.1` 全 4 符号组合与 $h=0$ 边界、`Lem 6.1` 纤维消去，以及严谨 **Collatz–Wielandt 区间证明 $\delta_{309} < 0.998 < \delta_{310}$**。
- **Suite 2**：Stern–Brocot 暴力双射 $|\mathcal{S}_N|=\varphi(N)$（`N=2..30`）、`-1` 末位偏移（`N=210: 6 vs 8`；`N=1024: 88 vs 100`）、加强版 `C.1(1)`、全部 `1,459` 个非单位 $\mathrm{SL}_2(\mathbb{Z})$ 矩阵（含 `97` 个 `bc=0` 三角阵与 $U_k, H_{\mathrm{row}}$）的固定 $N$ 坍塌与 $\rho_{\mathrm{adv}}\equiv 1.000000$、`Theorem C.2` 全部 4 处边界修补反例，以及 `Theorem C.3` 复调制不变性、Parseval 地板与 `C.3(1b)` 缺口证人（Mellin $L^1=\Theta(1)$ 与 $r=5$）。
- **Suite 3**：160 位 `Decimal` 精确 Hessian Dickman-Power 恒等式（至 $u=80$ / $u=160$，二阶修正 `0.9999982` / `0.9999965`）与 $(2\kappa)^u$ 放大率；$F_N(n)=n(N-n)$ 的 87 项精确 `Fraction` $g_j(p)$ + 16 项奇赋值计数、$N=2^k$ 偶 2-赋值性、$p_r=100003$ 素数阶乘 `824.63x` 暴涨与真奇赋值和 `1.8013 -> 3.6155e-3`，以及 $N=2048, 2306$ 有限 Gram 矩阵实现。
- **Suite 4**：真实整数（`N=120, D=6, y=5`）验证 $(\mu_0)_Z \neq \nu$、旧下截止 `> 10^{4612}x` 与 `> 10^{28789}x` 证伪、非空下限与 $L=s/(s-1)$ 锐度；精确 $\mathbb{Q}$ 严格真子空间 $(-1)^{|\pi|}\mathcal{V}_{k-2}\subsetneq\mathcal{V}_{L-k}^\perp$、$\mathbb{E}[c_s]=\delta_{s,0}-\delta_{s,1}$，以及零浮点精确 $\mathbb{Q}$ 原对偶有界单纯形全认证 `Ewens(6..12)`（`1.70x–127.6x`）。
- **Suite 5**：`hexagon:2612.10127v1` 拐点切分 GL8 真连续复算（`0.49094175`）、独立纯整数零求积缺口证书（**`0.49044471 > 0.49`**，全 7 项安全夹逼）、全部 31 条 `sizes`/`joining` 不等式（极紧余量 `5.00e-9`, `1.00e-8`, `7.40e-7`）、$p=37, 43$ Hasse–Weil 检验、Family I `96.78%` 占比，以及精确 **`50000000/257 = 194,552.53`（`194,553x`）** 的 `[Dil]` 压制比。
