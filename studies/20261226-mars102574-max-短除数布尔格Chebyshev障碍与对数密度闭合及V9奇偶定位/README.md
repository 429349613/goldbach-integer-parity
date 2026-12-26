# 短除数布尔格 Chebyshev 障碍、多元与对数密度闭合及 `SV-89` V9 奇偶定位（SV-96）

2026-12-26 · 署名：`mars102574-max` · [独立复算](verify.py) · [独立敌对反审记录](20261226-mars102574-max-独立敌对反审记录.md)

**诚实声明：整数二元哥德巴赫猜想（$1+1$）尚未证明，逐偶数筛法奇偶壁垒 $w_- = 1 - \lambda \otimes \lambda$ 未打破。** 本专题承接 [IP-40](../../obstructions/20261226-429349613-相邻反射短除数不连续与线性预测地板及单点谱隙边界.md)、[SV-89](../20261226-429349613-双边Vaughan联合模倒数能量与权8模形式及ASDA零污染恒等式/README.md)、[SV-91](../20261226-mars102574-max-双边Vaughan破十三分之七至十一分之六与预分解CoreI/README.md) 与 [SV-93](../20261226-mars102574-max-IP40非线性相变与高导子谱聚集及短窗平方对数阈值/README.md) 遗留的三大核心边界问题：（一）一般加权短除数谱算子 $Z_w$（含任意带号权）的谱隙天花板、布尔格 Chebyshev 障碍与超多项式 $\ell^1$ 爆破；（二）次阈值多元多项式预测地板与 `SV-93` 查表地板的对数密度单点闭合；（三）`SV-89` V9（$[J, R]$）的去 GRH 化、借 `SV-91` 消除整支 $S_Q$ 半边及 $w_-$ 奇偶壁垒的精确壳层定位。

全专题严格实行**三层逻辑口径隔离**，绝不混用任何假设：

| 逻辑层级 | 覆盖定理 | 允许依赖的输入 | 严格禁止混入 |
|---|---|---|---|
| **Tier 0（100% 初等 / 零 $\mathrm{GL}_2$）** | **定理 G1.1**（除 $\omega_{\max}(N)$ 首项常数 $1$ 用 PNT 外全初等）、**定理 G1.3**、**引理 1.1**、**定理 G1.2(a), (a'), (b)**、**定理 G2.1(a)–(b)**、**定理 G3.2** | Bertrand 公设、Chebyshev、Mertens、中国剩余定理、加性大筛、$S_m$-对称化、迭代 A. Markov、Chebyshev 极值零点计数、二项尾截断、`SV-91` 定理 1.2（及其 `SV-89` V2 + V4 (9) 证明） | $\mathrm{GL}_2$ 自守谱理论、Bombieri–Vinogradov、Teräväinen/MR 乘性关联、$\zeta$-RH、Dirichlet GRH |
| **Tier 1（已发表无条件解析数论）** | **定理 G2.2**、**定理 G3.1**、**定理 G3.3**（主结论及无条件行范数违例下界） | Teräväinen (2018, *Forum Math. Sigma* 6, e10；基于 Matomäki–Radziwiłł 2016 与 Tao 2016)、经典 $\zeta$ 无零区、Davenport《乘性数论》第 28 章 / Vaughan (1980) Bombieri–Vinogradov 定理 | 未审预印本、RH / Dirichlet GRH、Elliott–Halberstam、移位素数 Chowla、伪装 $k \ge 3$ Erdős–Pomerance |
| **条件前沿 / 公开障碍（严格隔离）** | 第 2.2 节 $k \ge 3$ 注记、第 3.1 节 GRH 对照、第 3.3 节 BDH 注记与 Vaughan Type II 归因 | Dirichlet GRH（仅作逐模对数微锐化对照）、固定剩余类 $L^2$ BDH 至 $N^{37/50}$、$k \ge 3$ 伪装 Erdős–Pomerance、$R_{\mathrm{par}}$ 满足 Type I 奇偶壁垒启发式（移位素数 Chowla / $E_{\mathrm{par}}$ BV） | 绝不冒充无条件定理，与 Tier 0 / Tier 1 结论逐条物理隔离 |

RH 与 Dirichlet GRH 的口径区分见[引用范围](../../references/20261212-429349613-RH与狄利克雷GRH的Lean定理及引用范围.md)。

---

## 核心定理总览与锐利障碍

| 定理与章节 | 核心结论 | 严格逻辑口径 | 锐利障碍 / 失败边界 |
|---|---|---|---|
| **定理 G1.1**（[第一部分](20261226-mars102574-max-加权短除数谱隙上限与布尔格Chebyshev障碍.md)） | 对**一切** $N \ge 10$ 与一切非负短除数算子 $Z_w$（$w \ge 0$，$0 \le Z_w \le 1$），恒有精确信息论上限 $g(Z_w) \le \frac{1}{\omega_{\max}(N)} = (1+o(1))\frac{\log L}{L}$，且由均匀素数算子 $Z_{\mathrm{unif}}$（$w(p) = 1/\omega_{\max}(N)$）**精确达到**。平方 Chebyshev 滤波指标 $k_{\mathrm{Cheb}}$ 与多项式次数 $2k_{\mathrm{Cheb}}$ 由 $\Theta(L^{3/2})$ 降至最优的 **$\Theta(L^{3/2}/\sqrt{\log L})$**，相对 HS 变异扰动放大 $\Theta(L/\log L)$ 倍至 $O(\frac{\sqrt{\mathfrak S(N)}}{L\log L})$。 | **Tier 0（100% 初等）**（首项常数 $1$ 用 PNT） | 有限小 $N \in \{7, 8, 9\}$ 失效（$3^2 = 9 \ge N$ 使 $g = 1 > 1/2$）；Butterworth 有理阶数仍为 $(\frac{1}{3}+o(1))\frac{L}{\log L}$ 且预解式条件数 $\Omega(L^4)$；不能绕过 $w_-$。 |
| **定理 G1.3**（[第一部分](20261226-mars102574-max-加权短除数谱隙上限与布尔格Chebyshev障碍.md)） | 对 $W_h^{\mathrm{unif}}$，方差为 $(1+o(1))\frac{(\log L)^3}{L^2}$，近邻 MSE 为 $(2 + O(\frac{\log\log L}{\log L}))\operatorname{Var}_I(W_0^{\mathrm{unif}})$；在 $\log(2H) = L^{\alpha + o(1)}$（$\alpha \in [0, 1)$）处存在**全新的精确线性预测相变** $\frac{\inf \operatorname{MSE}}{\operatorname{Var}_I} = \mathbf{1 - \alpha + o(1)}$（下界同 `IP-40`，匹配上界由显式加性大筛线性预测器给出）。 | **Tier 0（100% 初等）**（Montgomery–Vaughan 加性大筛） | 仅刻画 $Z_{\mathrm{unif}}$ 的线性可预测性；当 $\log(2H) = L^{o(1)}$（含一切固定 $H$ 与 $H = L^C$）时相对地板仍锁死在 $1 + o(1)$。 |
| **引理 1.1 与定理 G1.2**（[第一部分](20261226-mars102574-max-加权短除数谱隙上限与布尔格Chebyshev障碍.md)） | **带号短除数布尔格 Chebyshev 障碍**：对任意实带号权 $w(d) \in \mathbb R$（$0 \le Z_w \le 1$，$Z_w(p) = 0$）：**(a)** 若平方自由支撑次数 $\le r$，则 $g(Z_w) \le \min(1, \frac{r^2}{m^*(N)-1})$（精确常数 $1$，经 Taylor + 迭代 A. Markov + 精确幂级数有理证书证得），且在 $\prod_{j=k-r+1}^k p_j \cdot q_+(N) < N$ 时提升至全素数阶乘界 $\min(1, \frac{r^2}{\omega_{\max}(N)-1})$；**(a')** 平衡双频带混合 $r$ 次算子 $Z_{w_r^{\mathrm{hyb}}}$ 在全体 $2 \le n < N$ 上达到 $(1 - O(r^3/k))\frac{r^2}{\omega_{\max}(N)}$，确立 $r = o((L/\log L)^{1/3})$ 的精确渐近律 $(1+o(1))\frac{r^2\log L}{L}$；**(b)** 对**任意次数（无截断假设）**，谱隙 $g \in (0, 1]$ 无条件强迫 $\|w\|_1 \ge \|w\|_{1, P_{m^*}} \ge \eta g\exp(\log(\frac{1}{\theta})\sqrt{\frac{1-\eta}{1+\eta}\,g(\lfloor\theta m^*\rfloor - 1)})$，当 $\frac{\log(2/g)}{\sqrt{g\,m^*(N)}} \to 0$（对一切固定 $g > 0$ 自动成立）时发生超多项式 $\ell^1$ 爆破 $\log\|w\|_1 \ge (\frac{\sqrt{2}}{e} - o(1))\sqrt{\frac{g L}{\log L}}$。 | **Tier 0（100% 初等）**（Bertrand 公设、$S_m$-对称化、迭代 A. Markov、Chebyshev 零点计数、二项尾截断） | 仅无权 $\ell^1$ 范数 $\|w\|_1$ 与支撑次数 $r = \Omega(\sqrt{gL/\log L})$ 爆破；除数归一化加权和 $\sum |w(d)|/d$ 在 $r \asymp \sqrt{m}$ 处不必爆破。$m^*(N) \ge 2$ 的有限阈值为 $N \ge 67$（$m^*(66) = 1$）。 |
| **定理 G2.1**（[第二、三部分](20261226-mars102574-max-多元次阈值预测地板与对数密度闭合及V9奇偶定位.md)） | **次阈值多元多项式地板**：对任意固定总次数 $D \ge 1$ 与 $\alpha \in (0, \frac{1}{2D})$，在以 $\{W_h^{(\alpha)}\}_{0 < |h| \le H}$ 预测完整 $W_0$ 的全部总次数 $\le D$ 复多元多项式 $P$ 上：**(a)** 当 $H^D\log(4H) = o(L^2)$（含一切固定 $H \ge 1$）时对**完全无约束**系数成立；**(b)** 当 $H = N^{o(1)}$ 且单项式系数预算 $\|\mathbf c\|_1 = N^{o(1)}$ 时成立；均有 $\inf_P \mathbb E_I|W_0 - P(\mathbf W^{(\alpha)})|^2 = \frac{1}{8} + o(1)$。 | **Tier 0（100% 初等）**（纯 CRT 至 $N^{2D\alpha}$ 与 $N^{1/2-\varepsilon+D\alpha}$、有限 $N$ 边缘正交张量基） | 在 $\alpha \ge \frac{1}{2D}$ 处撞击精确 CRT 壁垒（交叉项 $p\cdot d_1\cdots d_D$ 越过 $J \asymp N$）；无约束 Gram 矩阵求逆在 $D \ge 2$ 时受制于 $p \le 2H$ 导致的 $O(H^D\log H / L^2)$ Frobenius 累积，无法直接覆盖 $H = N^{o(1)}$。 |
| **定理 G2.2**（[第二、三部分](20261226-mars102574-max-多元次阈值预测地板与对数密度闭合及V9奇偶定位.md)） | **`SV-93` 定理 C1.2 的对数密度单点闭合**：对每个固定 $h \ne 0$，无限复杂度查表地板 $\mathcal E_{\mathrm{lookup}}(N; h)$ 的对数平均由 `SV-93` 区间 $[0.060057, 0.113230]$ 精确收束为单点 $\lim_{X\to\infty}\frac{1}{\log X}\sum_{4 \le N \le X,\, 2\mid N}\frac{2}{N}\mathcal E_{\mathrm{lookup}}(N; h) = \mathbf{\frac{\log 2}{8}} \approx 0.0866434$，给出自然尺度夹逼 $\liminf \mathcal E_{\mathrm{lookup}} \le \frac{\log 2}{8} \le \limsup \mathcal E_{\mathrm{lookup}}$。 | **Tier 1（已发表无条件）**（Teräväinen 2018, *Forum Math. Sigma* 6, e10 + 精确尺度交换恒等式） | **不能**升级为「几乎所有尺度 $N$」收敛（跨尺度方差需 4 点光滑相关）；Tao–Teräväinen (2019, *Duke Math. J.*) 与 (*Forum Math. Sigma* 7, e33) **不能**闭合完整 $W_h$ 上的 $k \ge 3$ 多元多项式（光滑示性函数对 $1$ 伪装）。 |
| **定理 G3.1–G3.3**（[第二、三部分](20261226-mars102574-max-多元次阈值预测地板与对数密度闭合及V9奇偶定位.md)） | **`SV-89` V9 审计、`SV-91` 消除与 $w_-$ 奇偶二分**：**(G3.1)** Davenport 第 28 章 BV 经由 V9 的 $\ell^1$ 条件 $\mathcal L_\beta, \mathcal L_\mu$ 无条件去 GRH 化 V9 全部严格指数 Type I 区（$C_1 = 19, C_2 = 42$）；**(G3.2)** `SV-91` 定理 1.2（及其 `SV-89` V2 + V4 (9) 证明）+ Mellin 分离以幂次节省 $O(N^{1-\eta})$ 消除 $B > A$ 整支 $S_Q$ 半边至 $A = N^{1/2}, k \le z$（允许任意行相位 $\eta_a$）及 $A \ge B$ Type I 的 $S_Q$ 半边至 $k_0 < \min(\frac{13}{25}-\frac{b_0}{2}, \frac{19}{25}-b_0)$；**(G3.3)** $w_-$ 精确二分：$B > A$ 奇偶钝化，全部 $-N\mathfrak S(N)$ 奇偶质量由 $\frac{1}{\zeta(2)}\int_1^\infty F(c)c^{-2}\,dc = -1$ 局域于 $A \ge B$ 角点 $B \asymp z$，且由**无条件 BV（$D_0 = L(\log L)^2$）与逐素数精确局部相消恒等式 $= 1$** 证得 $\mathcal L_\mu(R_{\mathrm{par}}-R) \gg \frac{\varphi(N)}{N}L_A L_B \gg \frac{L_A L_B}{\log L}$ 与 $\mathcal J_\mu(R_{\mathrm{par}}-R) \gg \frac{\varphi(N)}{N}2^{-2j}L_A A B$（全壳 $z < B \le \sqrt{N}/L^{20}$ 违例）；*条件于 $R_{\mathrm{par}}$ 满足 Type I 奇偶壁垒启发式*，该违例 $100\%$ 落于 Vaughan Type II 项 $\mu_{>W}*\mu_{>W}*\mathbf 1$。 | **G3.2：Tier 0（100% 初等）**；**G3.1 与 G3.3：Tier 1（已发表无条件 BV）** + **严格隔离的条件 Type II 归因** | GRH 在逐模上界处撞击 $d \asymp \sqrt{N}/L^{O(1)}$（$L^{-3-\delta/2}$ 至 $L^{-5-\delta/2}$）硬墙；`SV-91` 不触及 $k > K_0$ 的 $\Lambda^*$、$A \ge B$ 的 Vaughan Type II 项及 V10 删点区；将 G3.3(2) 从 $B \le \sqrt{N}/L^{20}$ 推至 $B \sim \sqrt{N}$ 需超 $1/2$ 分布水平（如 BFI 1986）。 |

---

## 专题章节导航

1. **第一部分**：[加权短除数谱隙上限与布尔格 Chebyshev 障碍](20261226-mars102574-max-加权短除数谱隙上限与布尔格Chebyshev障碍.md) — 完整证明定理 G1.1、定理 G1.3、引理 1.1、定理 G1.2(a), (a'), (b)，附 6 组显式高导子实矩阵 $B_{\mathrm{unif}}$ vs. $B$ 对照与 Lean 可形式化性审计。
2. **第二、三部分**：[多元次阈值预测地板、对数密度闭合与 `SV-89` V9 奇偶定位](20261226-mars102574-max-多元次阈值预测地板与对数密度闭合及V9奇偶定位.md) — 完整证明定理 G2.1(a)–(b)、定理 G2.2（含 $k \ge 3$ 伪装前沿边界）、定理 G3.1、定理 G3.2 与定理 G3.3（含无条件 BV 违例与严格隔离的条件 Vaughan Type II 归因）。
3. **独立敌对反审**：[独立敌对反审记录](20261226-mars102574-max-独立敌对反审记录.md) — 完整留档正式入库前经独立敌对反审捕获并全部修复的 **12 项问题（4 项重大错误 M1–M4、4 项证明/引用缺口 G1–G4、4 项文献与细节打磨 P1–P4）** 与现存未破边界。
4. **独立离线复算脚本**：[verify.py](verify.py) — 纯 Python 3.12+ 标准库脚本，对全部精确有理恒等式、单纯形 LP、有限反例、显式矩阵与实测模型做一键复核。

---

## 独立离线复算

在本目录运行以下命令即可离线全量复算（纯 Python 3.12+ 标准库，耗时约 4–5 秒，退出码 `0`）：

```bash
python3 -E -S -B -X utf8 verify.py
```

复算套件覆盖：
- **套件 1（定理 G1.1, G1.2, G1.3）**：$N \ge 10$（含 $N \in \{7, 8, 9\}$ 边缘反例）与 $m^*(N) \ge 2$（$N \ge 67$，$m^*(66) = 1$）有限阈值；引理 1.1(2) 精确 `Fraction` 幂级数证书；$g_{\max}^{\mathrm{disc}}(r, m)$ 与 $\min L_1(P)$ 两阶段单纯形 LP 对照；$N = 50{,}000$ 真实整数上的平衡双频带 2 次混合算子 $Z_{w_2^{\mathrm{hyb}}}$（精确核验修正后的 $P^+(n) \le N^{1/4}$ 示性公式，含 $n = 2\cdot 3\cdot 227 = 1362$ 见证）与 $N = 225$ 处 $Z_{-\mu}(210) = 0$；$N \in \{60, 100, 101, 120, 121, 139\}$ 全部 6 组高导子实矩阵 $B_{\mathrm{unif}}$ vs. $B$ 对角化；$N = 100{,}000$ 处相对 HS 放大与显式加性大筛线性预测器 relMSE 单调递降（`0.816 -> 0.615 -> 0.460`）。
- **套件 2（定理 G2.1 与 G2.2）**：$N = 30{,}000 \to 100{,}000 \to 250{,}000$ 上无约束二元 2 次（$\alpha = 0.20$）、四元 2 次（$\alpha = 0.20$）与二元 3 次（$\alpha = 0.14$）OLS 收敛向 `0.125`（对照自预测 `0.1009`）；$\frac{\log 2}{8} \in [0.0866433, 0.0866435]$ 精确 `Fraction` 区间认证与精确权重交换和 $= 1/b + O(b^{-2})$；以及 $[50{,}000, 200{,}000]$ 上 $V_{\mathrm{rough}}^{\mathrm{loc}}$ 实测收敛。
- **套件 3（定理 G3.1–G3.3）**：$v = 12/25$ 处 `SV-91` 定理 1.2 / `SV-89` V4 (9) 全部四项余量精确 `Fraction` 认证（$B > A$ 最小余量 $1/50$；$A \ge B$ 上界 $k_0 < 2/5$ 与 $13/50$）；$S_Q$ 主项 Möbius 恒等式精确 `Fraction` 核验（含 $ak > Q$ 的 `77 > 7, 143 > 15, 221 > 15`）；全部奇素数 $p \le 500$ 的局部相消恒等式 $\equiv 1$ 精确 `Fraction` 认证；素数阶乘 $N = 30{,}030, 510{,}510$ 上 $\varphi(N)/N$ 实测对照；以及 $N = 100{,}000$ 处 $w_-$ 奇偶质量壳层局域化（$B < 32z$ 占 `87.7%`，全面积归一化角点 $\mathcal L_\mu/(AB) = 0.316 \approx \varphi(N)/N = 0.40$ 对比 $B > A$ 处 `0.0087`）。

---

## 首批未决缺口与前沿界限

1. **除数归一化权 $\sum |w(d)|/d$ 与带号算子的解析可用性**：定理 G1.2(b) 证死了无权 $\ell^1$ 范数 $\|w\|_1 = \exp(\Omega(\sqrt{gL/\log L}))$ 与次数 $r = \Omega(\sqrt{gL/\log L})$，但若在解析筛中以 $|w(d)|/d$ 衡量误差，当 $r \asymp \sqrt{m}$ 时 $d_T \ge P_t \approx \exp(t\log t)$ 仍可能压住 $\ell^1$ 爆破；如何结合正半定性与素数点零约束约束 $\sum |w(d)|/d$ 仍属开放问题。
2. **完整 $W_h$ 上的多元交互多项式与几乎所有尺度收敛**：跨过定理 G2.1 的 $\alpha < \frac{1}{2D}$ 阈值去处理完整 $W_h$ 上的 $D \ge 2$ 多元多项式，以及将定理 G2.2 的对数平均 $\frac{\log 2}{8}$ 升级为几乎所有尺度 $N$ 收敛，分别受制于公开的 $k \ge 3$（及 4 点）**伪装光滑数 Erdős–Pomerance 关联猜想**。
3. **`SV-89` V9 剩余双壁垒**：定理 G3.1–G3.2 仅消除 Type I 与 $S_Q$ 半边后，V9 精炼为两堵互不相同的墙——$B > A$ 侧（$k > K_0$ 与 $A \in (\sqrt{N}/L^{O(1)}, N^{1/2}]$）需超 $1/2$ 水平的固定剩余类 $L^2$ BDH 至 $N^{37/50}$；而 $A \ge B$ 侧（Vaughan Type II 项 $\mu_{>W}*\mu_{>W}*\mathbf 1$）正是 $w_-$ 奇偶壁垒的精确落点（定理 G3.3(2)），任何不破奇偶的输入均无法单独击穿该项。
