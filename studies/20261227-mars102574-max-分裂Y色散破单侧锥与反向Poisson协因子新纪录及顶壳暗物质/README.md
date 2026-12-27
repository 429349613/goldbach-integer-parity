# 分裂-Y 色散无预印本击穿单侧 $\lambda$-锥、反向 Poisson 刷新双档协因子纪录与顶壳暗物质奇偶反模型（SV-110）

2026-12-27 · `mars102574-max` · [独立复算](verify.py) · [独立敌对反审](20261227-mars102574-max-独立敌对反审记录.md) · 承接 [SV-100](../20261227-mars102574-max-单侧lambda锥连续最优钳夹与高导子暗物质推至导子一/README.md)、[SV-102](../20261227-mars102574-max-带号短除数谱隙收口与一致GL2协因子及同L族完备分类/README.md)、[SV-98](../20261226-mars102574-max-跨机制B6减半与一致GL2协因子破八分之三及全阶本原圈/README.md)、[SV-94](../20261226-mars102574-max-双向尖点对Kuznetsov破CoreI十成与十一分之六七引擎障碍/README.md)、[SV-91](../20261226-mars102574-max-双边Vaughan破十三分之七至十一分之六与预分解CoreI/README.md)、[SV-89](../20261226-429349613-双边Vaughan联合模倒数能量与权8模形式及ASDA零污染恒等式/README.md) 与 [SV-90](../20261226-429349613-大素数移位有向图高阶圈与严格多对数短区间破奇偶及四阶钳夹/README.md)

> **不可妥协的诚实声明：**
> **整数二元哥德巴赫猜想（$1+1$）尚未证明，逐偶数筛法奇偶壁垒 $w_- = 1 - \lambda \otimes \lambda$（及 $w_+, w_{\mathrm{evil}}$）尚未打破。**
> - **目标 O1** 首次在纯 Tier 0 与纯同行评审已发表一致全偶数 Tier I-Strict 下双双击穿单侧 $\lambda$-锥的 $c_H = 2$ 硬壁并给出 $w_-$-兼容混合带上的严格正阈值 $\alpha_*^{\mathrm{opt}}(w_-) > 0$，但全部归约依然以未证的逐偶数单侧 $\lambda$-锥假设 $-U_1(N) \le \alpha_* U_0(N)$ 为前提，且所有 $w_-$-兼容阈值满足 $\alpha_* \le 0.089125 \ll 1$，完全尊重奇偶恒等式 $-U_1^{(w_-)} / U_0^{(w_-)} \equiv 1$；
> - **目标 O2** 给出的是全体充分大偶数一致成立的移位素数大素因子协因子表示 $N = p + \ell q$（$p, q > N^{1-a}$、$\ell \le N^a$，而非 $\ell = 1$）与 `SV-90` §D1 对称卷积门槛；
> - **目标 O3** 严格量化了为何在仅形式化 $\mathrm{GL}(1)$ 狄利克雷 GRH + Parseval 框架下，即便用光滑 Selberg 权将顶壳 $L^1$ 包络削去两阶对数（$L^3 \to L^1$），仍无法在缺乏跨特征相位相消（`Lock η_2`）的情况下跨越顶壳奇偶障碍。

---

## 严格四档假设隔离防火墙（绝不混用）

| 口径档位 | 精确允许依赖范围 | 本专题对应成果（SV-110） |
| :--- | :--- | :--- |
| **Tier 0**（100% 初等 / 零 $\mathrm{GL}_2$ / 零 RH，对全体充分大偶数含任意素数阶乘 $P_r\#$ 与 $2^k$ 一致成立） | 仅用 Iwaniec (1980, *Acta Arith.* **37** 定理 1)、Weil–Estermann Kloosterman 界、Bombieri–Vinogradov / Siegel–Walfisz、初等乘性大筛与复变 Mellin/Cauchy 留数。 | **定理 O1-A**（Split-Y 纯 Weil，$c_H \in [1.889728, 1.889729] < 2$，**首个 Tier 0 正 $\alpha_*^{\mathrm{opt}}(w_-) > 0$**）；**定理 O2-A**（反向 Poisson `SV-89` $I_2$，**全新 Tier 0 协因子纪录 $a_{\mathrm{Tier0}}^{\mathrm{O2}} \in [0.3618910, 0.3618911]$**）；**定理 O2-C**（精确 Buchstab 锁）；**定理 O3-A(1)–(2)**（$c_H^{\mathrm{Sel}} = 2 + O(\varepsilon)$、四阶矩 $O(N/\log N)$ 与精确有理常数 **$C_4((1-t)_+) = 3/4$**）。 |
| **Tier I-Strict**（100% 同行评审已发表一致全偶数 $\mathrm{GL}_2$，**零未审预印本、零固定 $a$ 定理**） | 仅用 Iwaniec (1980)、Deshouillers–Iwaniec (1982, *Invent. Math.* **70** 定理 1–2)、Deligne (1974)、Kim–Sarnak (2003, $\theta_{\mathrm{KS}} = 7/64$)、Atkin–Lehner (1970) / Atkin–Li (1978)、Iwaniec (2002, *Spectral Methods*, 定理 9.3)、Blomer–Milićević (2015) / Young (2019)，以及本分支已核验一致-$N$ 定理（`SV-89`、`SV-91`、`SV-94`、`SV-98`、`SV-102`）。**零**未审预印本（不用 Lichtman `arXiv:2309.08522v1`、不用 `SV-72`），**零**固定 $a$ 定理（不用 BFI 1986/87、Baker–Harman 1996、Maynard）。 | **定理 O1-B**（Split-Y `I_H4` 四段曲线，峰点 $(3/7, 4/7)$、**零 $\theta_{\mathrm{KS}}$ 损失**，$c_H \in [1.836337, 1.836338] < 2$，**首个 100% 已发表 Tier I-Strict 正 $\alpha_*^{\mathrm{opt,pub}}(w_-) > 0$**）；**定理 O2-B**（反向 Poisson `SV-91` $I_{\mathrm{H2}}$ 单条无折断直线 $\frac{233}{192} - \theta - \frac{13}{3}\eta$，**全新 Tier I-Strict 协因子纪录 $a_{\mathrm{GL2}}^{\mathrm{O2}} \in [0.3421651, 0.3421652]$**，精确关闭 `SV-98` $\to$ $\theta = 0$ KS 鸿沟的 **恰好 $1/3$**）。 |
| **仅形式化 $\mathrm{GL}(1)$ 狄利克雷 GRH**（零 $\mathrm{GL}_2$、零预印本，全偶数含素数阶乘一致） | 严格仅援引 [RH 与狄利克雷 GRH 的 Lean 定理及引用范围](../../references/20261212-429349613-RH与狄利克雷GRH的Lean定理及引用范围.md) 中的 `LFunction_ne_zero_of_half_lt_re` 与 `riemannHypothesis` 及其标准 Perron / 显式公式推论。 | **定理 O3-A(3)**（顶壳 $L^1$ 包络由 $L^3$ 削至 $L^1$：$\mathcal L_1^{\mathrm{Sel}} \le (\sqrt{3\log 2} + O(\varepsilon))\frac{N}{\log N} = O(\frac{\log N}{\mathfrak S(N)} U_0)$，收紧次顶壳至 $L^{11/2}$）；**定理 O3-B**（显式实值 GRH / 超 GRH 顶壳奇偶反模型，确立精确最小跨特征相位相消因子 $\Theta(\frac{\log N}{\alpha_* \mathfrak S(N)})$）。 |
| **隔离条件 / 白盒参考基准**（仅作定量标尺对照，绝不进入无条件主定理） | Selberg/Ramanujan $\theta = 0$ 基准、Hardy–Littlewood 混合带（$\lambda = 0$），以及 `SV-100` 重归类的 Tier I-WhiteBox 基准（Lichtman Prop 5.2 + [SV-72](../20261225-429349613-B22分离短因子的无条件一类突破/README.md)，$c_H = 1.786784$）。 | 仅列于对照表与障碍 O1-C 标尺列，不参与任何 Tier 0 或 Tier I-Strict 证明。 |

本专题全部有理区间、净余量、形式幂级数常数与多维 CRT-DFT 均经 [verify.py](verify.py) 的纯 Python 3.12+ 标准库 `fractions.Fraction` **严格外向舍入**认证，且独立敌对反审捕获的全部 **9 项缺陷（0 致命 · 3 中等 `M1`–`M3` · 6 轻微 `m1`–`m6`）** 均已闭环修复（其中 `M3` 以四元 Cauchy 留数证出精确有理值 $C_4((1-t)_+) = 3/4$，进一步强化了定理 O3-A）。

---

## 核心认证突破总览表（严格外向舍入 `Fraction`）

| 目标 / 观测量 | 逻辑口径 | 仓库既有纪录（[SV-100](../20261227-mars102574-max-单侧lambda锥连续最优钳夹与高导子暗物质推至导子一/README.md) / [SV-102](../20261227-mars102574-max-带号短除数谱隙收口与一致GL2协因子及同L族完备分类/README.md)） | **本专题全新认证成果（SV-110）** | 精确外向 `Fraction` 区间 / 推进幅度 |
| :--- | :---: | :--- | :--- | :--- |
| **O1：** $c_H$ 与 $w_-$-兼容 $\alpha_*^{\mathrm{opt}}(w_-)$ | **Tier 0**（零 $\mathrm{GL}_2$） | $c_H = 2.000000$，$\alpha_*^{\mathrm{opt}}(u; w_-) < 0\;\forall u$ | **定理 O1-A（Split-Y 纯 Weil）：** $\theta_1 = \min(1 - u, \frac{4 + 2 u}{9})$，峰点 $(5/11, 6/11)$ | $c_H \in [\mathbf{1.889728, 1.889729}]$；$\alpha_*^{\mathrm{opt}}(\infty; w_-) \in [\mathbf{0.058353, 0.058354}]$ *(首个 Tier 0 正值，在 $u = 8.44$ 达 `+0.01240`、平坦峰达 `+0.01009`！)* |
| **O1：** $c_H$ 与 $w_-$-兼容 $\alpha_*^{\mathrm{opt}}(w_-)$ | **Tier I-Strict**（已发表 $\mathrm{GL}_2$） | *(此前无 $< 2$；`SV-100` 仅有 WhiteBox `1.786784`)* | **定理 O1-B（Split-Y `I_H4`，零 $\theta_{\mathrm{KS}}$）：** 四段折线，峰点 $(3/7, 4/7)$ | $c_H \in [\mathbf{1.836337, 1.836338}]$；$\alpha_*^{\mathrm{opt}}(\infty; w_-) \in [\mathbf{0.089124, 0.089125}]$ *(彻底告别未审预印本；$u = 8.44$ 达 `+0.04184`、平坦峰达 `+0.03946`！)* |
| **O2：** 一致全偶数协因子阈值 $a$ | **Tier 0**（零 $\mathrm{GL}_2$） | $a_{\mathrm{Weil}} \in [0.3673267, 0.3673268]$（`SV-98` / `SV-102`） | **定理 O2-A（反向 Poisson `SV-89` $I_2$）：** $\frac{17 e^{-1/8}(75/68)^{2/7} - 10}{15}$ | $a_{\mathrm{Tier0}}^{\mathrm{O2}} \in [\mathbf{0.3618910, 0.3618911}]$（$P^+(N-p) > N^{\mathbf{0.6381089}}$，推进 **`+0.0054356`**；完整 `SV-90` §D1 于 $a = 0.3625$ 净余量 $\ge +0.0021200$） |
| **O2：** 一致全偶数协因子阈值 $a$ | **Tier I-Strict**（已发表 $\mathrm{GL}_2$） | $a_{\mathrm{GL2}}^{\mathrm{H2}} \in [0.3434406, 0.3434407]$（`SV-102`） | **定理 O2-B（反向 Poisson `SV-91` $I_{\mathrm{H2}}$）：** $\frac{137 e^{-1/4} - 41}{192}$ | $a_{\mathrm{GL2}}^{\mathrm{O2}} \in [\mathbf{0.3421651, 0.3421652}]$（$P^+(N-p) > N^{\mathbf{0.6578348}}$，推进 **`+0.0012755`**，精确关闭 `SV-98` $\to$ $\theta = 0$ KS 鸿沟的 **恰好 $1/3$**！） |
| **O3：** `Lock η_2` 顶壳解剖 | **仅形式化 $\mathrm{GL}(1)$ GRH** | $\mathcal L_1 = O(\frac{L^3}{\mathfrak S(N)} U_0)$（`SV-100` K2-B） | **定理 O3-A 与 O3-B：** 光滑 Selberg $\beta_{F_\varepsilon}^+$（$C_4((1-t)_+) = \mathbf{3/4}$）+ 实值顶壳反模型 | 削去两阶对数 **$L^3 \to L^1$**（$\mathcal L_1^{\mathrm{Sel}} \le (\sqrt{3\log 2} + O(\varepsilon))\frac{N}{L} = O(\frac{L}{\mathfrak S(N)} U_0)$）；确立最小跨特征相位相消因子 $\Theta(\frac{L}{\alpha_* \mathfrak S(N)})$ |

---

## 本专题正文与反审文档导航

| 文档 | 覆盖范围与逻辑口径 | 核心定理与认证清单 |
| :--- | :--- | :--- |
| [分裂-Y 双阶段色散无预印本击穿单侧 $\lambda$-锥](20261227-mars102574-max-分裂Y双阶段色散无预印本击穿单侧lambda锥.md) | **Tier 0** + **Tier I-Strict（100% 已发表一致 $\mathrm{GL}_2$，零预印本）**：目标 O1 全章（定理 O1-A、定理 O1-B 与障碍 O1-C）。 | Iwaniec $y = D^{\varepsilon^2}$ 小素数预筛、无 $(q_1, s_1' s_2') = 1$ 的互反恒等式 1（264 组）、全素数幂主项精确相消（768 组）、修复后的 $O_\varepsilon(1)$ 素数阶乘一致非主特征方差、Split-Y Kloosterman 精确分解（94 组）、非无平方因子 $\ell^{**} = \operatorname{rad}(\ell^*)/(\operatorname{rad}(\ell^*), r_{\mathrm{new}}')$ 修复（754 组）、$X_{\max}^2 \ge 1$ 零 $\theta_{\mathrm{KS}}$ 损失、`I_H4` 7,668 全 8 维子盒单调性与 1,210 二维 Hölder 格点认证、闭式 $c_H^{\mathrm{Tier0,Y}} \in [1.889728, 1.889729]$ 与 $c_H^{\mathrm{pub,H4}} \in [1.836337, 1.836338]$ 及 16 组 `SV-100` 下游 $\alpha_*$ 跃升表（含 $W_0 = 30030, \overline q_M \le 25/16$ 毫厘未翻正 `-0.00005` 诚实记录）。 |
| [反向 Poisson 对偶刷新 Tier 0 与一致 $\mathrm{GL}_2$ 协因子双纪录](20261227-mars102574-max-反向Poisson对偶刷新Tier0与一致GL2协因子双纪录.md) | **Tier 0** + **Tier I-Strict（100% 已发表一致 $\mathrm{GL}_2$）**：目标 O2 全章（定理 O2-A、定理 O2-B 与定理 O2-C）。 | $(m d) m_s + k q = N$ 上 $m_s \bmod q$ 反向 Poisson 对偶（零 $2\times$ 损失、精确素数阶乘等价 $\mathbf 1_{(k, N)=1} \equiv \mathbf 1_{(m_s, N)=1}$ 723 组）；固定-$m$ `SV-89` $I_2$（246 子盒）刷新 Tier 0 纪录至 $a_{\mathrm{Tier0}}^{\mathrm{O2}} \in [0.3618910, 0.3618911]$；固定-$m$ `SV-91` $I_{\mathrm{H2}}$（445 子盒、6,341 非无平方因子 $b_0 \mid m g$ 分解、与 `SV-102` 宽 $\frac{1}{4}\eta$ 重叠）得单条无折断直线 $\frac{233}{192} - \theta - \frac{13}{3}\eta$ 并刷新 Tier I-Strict 纪录至 $a_{\mathrm{GL2}}^{\mathrm{O2}} \in [0.3421651, 0.3421652]$（精确关闭 $1/3$ KS 鸿沟）；实整数证人 $30030 \to 1853$、$246868 \to 8522$；精确 Buchstab 锁恒等式 (2.5) 与素数-$q$ HB 上限 `12/11 < 233/192`。 |
| [光滑 Selberg 四阶矩削对数与顶壳暗物质奇偶反模型](20261227-mars102574-max-光滑Selberg四阶矩削对数与顶壳暗物质奇偶反模型.md) | **严格隔离形式化 $\mathrm{GL}(1)$ 狄利克雷 GRH（零 $\mathrm{GL}_2$）**（其中 O3-A(1)–(2) 为纯 Tier 0）：目标 O3 全章（定理 O3-A、定理 O3-B 与五模数 CRT-DFT）。 | $R = N^{1/4}\exp(-(\log N)^{1/2})$ 光滑 Selberg 权 $\beta_{F_\varepsilon}^+$：$\tau_3(d)$ BV 误差与精确奇异级数恒等式（$c_H^{\mathrm{Sel}} = 2 + O(\varepsilon)$）、去 $p \mid N$ 四元 Mellin 积分与**精确四元 Cauchy 留数证 $C_4((1-t)_+) = \mathbf{3/4}$**（$4 C_4 = 3$、$2\sqrt{C_4\log 2} = \sqrt{3\log 2}$）、$L^3 \to L^1$ 削对数、32,741 单位 RI Buchstab 余项检验、显式实值 GRH / 超 GRH 反模型（构造 1 与构造 2 附物理空间透明性声明），以及 $N \in \{210, 330, 2310, 4096, 30030\}$ 六组全 $(\mathbb Z/N\mathbb Z)^\times$ 精确多维 CRT-DFT 核验。 |
| [独立敌对反审记录](20261227-mars102574-max-独立敌对反审记录.md) | 独立敌对审计全记录与逐项闭环台账（**0 致命 · 3 中等 `M1`–`M3` · 6 轻微 `m1`–`m6`**）。 | 透明披露并闭环全部 9 项缺陷：素数阶乘 $\tau(f)$ 与小 $R$ 漏洞（`M1`）、$R = N^{1/4-\varepsilon_1}$ 常数缺口（`M2`）、证伪 `$C_4 \approx 0.731$` 并以精确有理值 $C_4 = 3/4$ 强化定理 O3-A（`M3`）、$(15, 9, 7)$ 非无平方因子 $\ell^{**}$ 反例（`m1`）、全 8 维 7,668 子盒与物理空间透明性说明（`m2`–`m6`）。 |

---

## 离线复算与 Lean 4.36.0 形式化对接

在本目录（或仓库根目录）运行纯 Python 3.12+ 标准库验证脚本（零外部依赖，实测耗时约 **6–9 秒**，退出码 `0`）：

```bash
python3 -E -S -B -X utf8 verify.py
```

三大套件全程执行非循环精确检验：
1. **`[Suite O1]`（`[O1.1]`–`[O1.6]`）：** 264 组互反恒等式 1（含 135 组 $\gcd(q_1, s_1' s_2') > 1$）；768 组全素数幂主项精确恒等式；94 组 $c_\ell$ Kloosterman 分解（误差 $< 10^{-8}$）；414 组第 4 步 $(d_1, d_2, d_3)$ 分解；754 组非无平方因子 $\ell^{**}$ 修复（含 $(15, 9, 7)$ 反例）；**7,668 个完整 8 维子盒**（`max_ex = 0`、`F_DI0 <= F_H4`、`k'=0 < 0`）与 **1,210 个二维 Hölder 格点**；精确外向 `Fraction` 区间认证 $c_H^{\mathrm{Tier0,Y}} \in [1.889728, 1.889729]$、$c_H^{\mathrm{pub,H4}} \in [1.836337, 1.836338]$ 及全部 16 组 `SV-100` 下游 $\alpha_*$ 跃升断言。
2. **`[Suite O2]`（`[O2.1]`–`[O2.5]`）：** 精确外向 `Fraction` 认证新 Tier 0 纪录 `[0.3618910, 0.3618911]`、新 Tier I-Strict 纪录 `[0.3421651, 0.3421652]`、精确 $1/3$ KS 鸿沟关闭代数恒等式、四组正净余量（含完整 `SV-90` §D1 对称卷积）；固定-$m$ 246 个 `SV-89` $I_2$ 子盒、445 个 `SV-91` $I_{\mathrm{H2}}$ 子盒与 6,341 组非无平方因子 $b_0 \mid m g$ 分解；精确 Buchstab 锁（ODE 误差 $5.65\times 10^{-5}$）与 `12/11 < 233/192`；723 组素数阶乘等价及实整数证人 $30030 \to 1853$、$246868 \to 8522$。
3. **`[Suite O3]`（`[O3.1]`–`[O3.3]`）：** 精确四元 Selberg Euler 因子与五模数奇异级数恒等式；精确 `Fraction` 形式幂级数证 $C_2 = 1, C_3 = 3/4, C_4((1-t)_+) = 3/4$ 与 5 个 $z_4$-极点 Cauchy 围道检验（误差 $< 10^{-11}$）；32,741 单位 RI Buchstab 余项 0 偏差核验；$N \in \{210, 330, 2310, 4096, 30030\}$ 六组全 $(\mathbb Z/N\mathbb Z)^\times$ 精确多维 CRT-DFT（Plancherel 误差 $\le 2.8\times 10^{-14}$、单侧 $\lambda$-锥与 $w_-$ 恒等式、构造 1 精确 `-U1_mod / U0 = 1.000000000` 且 $\max|\Im f_1| \le 3.6\times 10^{-15}$、构造 2 精确达到 $\mathrm{CS}/U_0 \ge 2.08\times$）。

**Lean 4.36.0 形式化注记：** 配套模块 [SV110SplitYAndCofactor.lean](../../lean/IntegerParity/Rough/SV110SplitYAndCofactor.lean) 已以零 `sorry`、零警告、仅标准公理完成本专题 **18 条公开定理**，无条件在 `ℝ` 中认证 $c_H^{\mathrm{Tier0,Y}} < 2$、$c_H^{\mathrm{pub,H4}} < 2$、全 8 维子盒单调性、非无平方因子 `natRad` 互素、Tier 0 与 Tier I-Strict 双协因子新纪录及精确 `1/3` KS 鸿沟闭合恒等式、以及 $C_4((1-t)_+) = 3/4$ Laurent 恒等式与顶壳奇偶反模型（承接 [SV100LambdaConeAndDarkMatter.lean](../../lean/IntegerParity/Rough/SV100LambdaConeAndDarkMatter.lean) 与 [SV98BootstrapAndCycles.lean](../../lean/IntegerParity/Rough/SV98BootstrapAndCycles.lean)，前沿总览见 [FRONTIER.md](../../FRONTIER.md)；关于 `origin/main@a1f9df0` 上 `SV-91`、`IP-41` 及外部编号 `SV-103..SV-108` 的口径说明均仅以纯文本/代码标注，不设跨分支失效链接）。

---

## 尚存的尖锐壁垒（诚实负面结论）

1. **未破逐偶数奇偶壁垒：** 全部三条主线均未打破 $w_- = 1 - \lambda \otimes \lambda$。在目标 O1 的一切 $w_-$-兼容体制下均有 $\alpha_* \le 0.089125 \ll 1$，与 $-U_1^{(w_-)}/U_0^{(w_-)} \equiv 1$ 完全相容；目标 O2 仅产出大素因子协因子表示 $p + \ell q = N$（$\ell \le N^a$），距 $\ell = 1$ 仍有根本距离。
2. **目标 O1 的 $S^7$ 结构天花板：** Split-Y 将 $(s_2', u_1, u_3)$ 留在 Kuznetsov 之外求和，即使在条件 $\theta = 0$ 下亦封顶于 $\frac{2+5u}{7}$（$c_H^{\theta=0} \in [1.828823, 1.828824]$），未能企及未审预印本 Lichtman Prop 5.2 的水平平均 $S^5$ 曲线（`1.786784`）；且在 $W_0 = 30030, \overline q_M \le 25/16$ 上以 `-0.00005` 毫厘未翻正。
3. **目标 O2 的剩余 $2/3$ KS 鸿沟与 $\vartheta_0 = 1/2$ Buchstab 锁：** 定理 O2-B 精确关闭 `SV-98` $\to$ $\theta = 0$ KS 鸿沟的 $1/3$，余下 $2/3$ 需超越单纯尖点对 Hölder 的新谱机制或更强的有限位 Ramanujan 界；而在未获移动移位 $p \equiv N \pmod d$ 的一致水平 $\vartheta_0 > 1/2$ 之前，定理 O2-C 证死了筛分 Chebyshev–Hooley。
4. **目标 O3 的 `Lock η_2` 跨特征相位相消壁垒：** 定理 O3-A 已将顶壳 $L^1$ 包络压至最优量级 $O(\frac{\log N}{\mathfrak S(N)} U_0)$，但定理 O3-B 证明任何纯谱 GRH + 次顶壳消零 + $L^2$-能量论证都不可能突破剩余的 $\Theta(\frac{\log N}{\alpha_* \mathfrak S(N)})$ 倍跨特征相位相消墙；攻克 `Lock η_2` 必须正面动用物理空间逐点包络与符号结构。
