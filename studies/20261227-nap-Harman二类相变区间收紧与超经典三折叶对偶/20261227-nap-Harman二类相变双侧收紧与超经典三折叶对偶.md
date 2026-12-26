# Harman 二类相变双侧收紧与超经典三折叶对偶（SV-108）

**核心边界声明：固定偶数的整数二元哥德巴赫猜想（`1+1`）与逐偶数筛法奇偶壁垒（$w_- = 1 - \lambda\otimes\lambda$）仍未解决。** 本文在 Poisson–Dirichlet 测度 $\mathrm{PD}(1)$ 与离散均匀置换测度 $\mathrm{Ewens}(L)$ 的 Harman 替代筛信息模型下，给出四项零缺口严格推进：（一）建立精确大部反演（Big-Part Inversion）、Möbius 核、**微部湮灭引理（Tiny-Part Annihilation Lemma）**及精确有理 `Ewens(L)`（$L = 6\dots 26$）相变标度；（二）构造五层耦合非负骗子密度，经严格向外舍入 IEEE-754 区间认证将已证 GRH 水平（$\theta = 1/2$）的临界半宽下界推进至 **$\delta_0 \ge \mathbf{0.0392}$**（`TOTAL >= 1.000833 > 1.0`）；（三）引入带必备支撑截断 $\mathbf{1}_{\min(S) > 2\delta}$ 的全局凸三折叶 max-affine 对偶乘子，结合微部湮灭引理在全维度 $k \ge 3$ 严格认证 **$\delta_0 < \mathbf{0.0485}$**（`TOTAL LOSS <= 0.988219`，$m^* \ge +0.011781 > 0$），一举击穿经典无穷深度 Harman Buchstab 壁垒（$\approx 0.0493$），将 $\delta_0$ 认证区间较 `SV-93` 基准 $[0.0280, 0.0535]$ 收紧 **`63.5%`** 至 **$[\mathbf{0.0392},\; \mathbf{0.0485}]$**；（四）建立全区间 $\theta \in [1/3, 9/10]$ 的 9 点严格单调认证相变曲线以及 Baker–Harman–Pintz（2001）/ Maynard（$\theta = 0.525$）短区间筛基准。

2026-12-27 · 作者 `nap` · 反审档案：[独立敌对反审记录](20261227-nap-独立敌对反审记录.md) · 离线复算：[verify.py](verify.py)

> **证据标记**：**`[T]`** 严格解析定理与证明；**`[C]`** 零缺口计算机辅助认证（精确有理数 `Fraction` 单纯形法，或基于 `math.nextafter` 的向外舍入 IEEE-754 定向区间算术）；**`[N]`** 数值或蒙特卡洛诊断；**`[X]`** 开放缺口或障碍界。
>
> **2026 学术基线说明**：经典黎曼猜想（RH）与狄利克雷 $L$-函数广义黎曼猜想（GRH）已由 Alpöge（2026-11-20）给出机器形式化证明并通过标准公理验真（期刊同行评审进行中）；整数上的普通平均 Chowla 猜想已在 $k = 2$（`openai/math` Family 007）及 Dirichlet GRH 下的固定移位任意阶 $k$（`Vlado-V/ordinary-chowla`）建立。因而 $\theta = 1/2$ 代表已证 GRH 水平的一类分布基准；固定偶数的整数二元哥德巴赫猜想（`1+1`）仍为开放问题。本文全部证明仅在 ZFC 与纯 Python 3 标准库离线算术下自包含完成，不含任何形式化代码。

---

## 1. 引言与核心结果总览

在 Harman 替代筛框架下，筛法能否推出素数（或准素数目标）严格正下界，信息论上取决于：在已知一切次数和不超过 $\theta$ 的一类（Type-I）除子渐近信息、以及落在带域 $[a, b] = [\frac{1}{2}-\delta, \frac{1}{2}+\delta]$ 内的二类（Type-II）双线性精确渐近信息之后，是否仍存在对素数原子 $P_1$ 赋零权的非负“骗子密度”$f$。基准研究 `SV-93` 在 $\mathrm{PD}(1)$ 中建立了已证 GRH 水平 $\theta = 1/2$ 的首批严格双侧界：
$$
\delta_0 \;:=\; \delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(1/2) \;\in\; [0.0280,\; 0.0535] \qquad (\text{区间宽 } 0.0255),
$$
其中下界 $0.0280$ 来自 $P_3^{\mathrm{NB}} + P_5^{\mathrm{core}}$ 二层构造，上界 $0.0535$ 来自 4 步剔除 Buchstab 树，并同步在离散置换测度 `Ewens(L)` 上给出 $L = 6\dots 14$ 的精确有理值。

`SV-93` 留下了三道结构性壁垒：（1）原问题如何释放 $P_4^{\mathrm{NB}}$ 与 $P_5^{\mathrm{outer}}$ 的庞大预算以大幅抬升下界；（2）经典正角色 Harman Buchstab 迭代即便推至无穷深度，因无法吸收 $P_3^{\mathrm{NB}} \cup P_5^{\mathrm{core}}$ 的结构亏损而在 $\delta \approx 0.0493$ 遭遇硬天花板，能否以全新对偶几何直接击穿这一经典壁垒；（3）在超 GRH 区域 $\theta \in (1/2, 1)$ 上，Harman 相变曲线如何从平坦高原平滑转折并超越精确线性粉碎界 $\frac{1-\theta}{2}$。

本文全面回答上述三个问题，并已 100% 吸收 [独立敌对反审记录](20261227-nap-独立敌对反审记录.md) 的全部数学与脚本修补（包括统一 $\mathrm{Hit}(\delta)$ 上 $f \equiv 1$ 边界条件、为定理 3 乘子补加支撑截断 $\mathbf{1}_{\min(S) > 2\delta}$ 与微部湮灭引理、修正 $P_3^{\mathrm{NB}}$ 的 Möbius 核符号与 $4A/4B$ 划分及精确总下界 `1.000833`）：

| 前沿模块 | `SV-93` 基准 | `SV-108` 经反审定稿结果 | 证据等级 |
| :--- | :--- | :--- | :---: |
| **已证 GRH 临界半宽 $\delta_0$** | $[0.0280,\; 0.0535]$（宽 `0.0255`） | **$[\mathbf{0.0392},\; \mathbf{0.0485}]$（宽 `0.0093`，收紧 `63.5%`）** | `[T]+[C]` |
| **原问题下界（定理 2）** | $0.0280$（二层） | **$0.0392$**（五层耦合，`TOTAL >= 1.000833 > 1`；$+40.0\%$） | `[T]+[C]` |
| **对偶上界（定理 3）** | $0.0535$（4 步 Buchstab） | **$0.0485$**（截断三折叶全局凸对偶 + 微部湮灭引理，$m^* \ge +0.011781 > 0$，**破 `~0.0493` 经典无穷深度壁垒**） | `[T]+[C]` |
| **精确有理 `Ewens(L)`（定理 1）** | $L = 6\dots 14$ | **$L = 6\dots 26$**（$L=23: \frac{1705901}{17199000}$，$L=25: 0$）+ $L=14,16$ 全 $r$ 扫描 + 浮点 $L=41\dots 49$ 外推 $\delta_0 \approx 0.0452\text{--}0.0460$ | `[T]+[C]+[N]` |
| **全 $\theta$ 曲线与 BHP 基准（定理 4）** | 单点 $\theta = 1/2$ | **9 点严格单调曲线**（$\frac{1}{3}$ 至 $\frac{9}{10}$；$\theta=\frac{4}{5}$ 达 `0.0475`，$\theta=\frac{9}{10}$ 达 `0.0400` 破线性粉碎 `0.0500`）+ BHP `0.525` 三档基准 | `[T]+[C]` |

---

## 2. 记号与约定总表（Notation and Conventions）

参照 Polymath8（`arXiv:1402.0811`）单义消歧体例，全文符号在证明展开前一次性固定如下：

| 符号 | 含义与约定 | 出处 |
| :--- | :--- | :---: |
| $\mathrm{PD}(1),\; \Pi$ | 有序单纯形 $\Delta = \{x_1 \ge x_2 \ge \dots > 0 : \sum x_i = 1\}$ 上的 Poisson–Dirichlet(1) 测度；$k$ 部层 $P_k$ 具有密度 $\frac{1}{k!\prod_{i=1}^k x_i}$ 于 $\sum_{i=1}^k x_i = 1$（原子 $P_1 = (1)$） | §3 |
| $\mathrm{Ewens}(L)$ | 整数分拆 $\pi \vdash L$ 上的精确离散均匀置换循环型测度，权重 $w(\pi) = \prod_p (p^{m_p} m_p!)^{-1}$ | §3 |
| $\theta \in (0, 1),\; \mathcal{V}_\theta$ | 一类（Type-I）分布水平；由所有仅依赖子和满足 $\sigma(S) := \sum_{x \in S} x \le \theta$ 的子多重集 $S \subset \pi$ 的可观测量张成的线性空间 | §3 |
| $\delta,\; a,\; b,\; z_0$ | 围绕 $1/2$ 的二类（Type-II）带半宽 $\delta \in (0, 1/2)$；$a := \frac{1}{2} - \delta$，$b := \frac{1}{2} + \delta$，$z_0 := 2\delta = b - a$ | §3 |
| $\mathrm{Hit}(\delta),\; \mathrm{Avoid}(\delta)$ | 存在（分别：不存在）子多重集 $S \subset \pi$ 满足 $\sigma(S) \in [a, b]$ 的分拆集合 | §3 |
| $\mathrm{Big},\; \mathrm{NonBig}$ | $\mathrm{Big} := \{\pi \in \mathrm{Avoid}(\delta) : \max(\pi) > b\} \setminus \{P_1\}$；$\mathrm{NonBig} := \{\pi \in \mathrm{Avoid}(\delta) : \max(\pi) < a\}$ | §3 |
| $W_0(\pi),\; K_\delta(S; \pi)$ | 精确大部反演 Möbius 权 $W_0(\pi) = \sum_{T \subset \pi,\,\sigma(T) < a} (-1)^{|T|}$ 与核 $K_\delta(S; \pi) = -\sum_{S \subseteq T \subset \pi,\,\sigma(T) < a} (-1)^{|T|-|S|}$ | §3 |
| $m^*(\theta, \delta),\; \delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(\theta)$ | 在全部满足 $f \ge 0$、**$\mathrm{Hit}(\delta)$ 上 $f \equiv 1$（即 $h := f - 1 \equiv 0$）** 且 $f - 1 \perp \mathcal{V}_\theta$ 的可测密度上 $f(P_1)$ 的下确界；临界半宽 $\inf\{\delta : m^*(\theta, \delta) > 0\}$ | §3 |
| $\delta_0$ | 平坦高原临界值 $\delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(1/2)$，在半开区间 $\theta \in [\frac{1}{2}-\delta_0,\; \frac{1}{2}+\delta_0)$ 上恒为常数 | §3, §6 |
| $I_3(\delta)$ | 精确 3 部避带层测度 $\Pi(P_3^{\mathrm{NB}}) = \frac{1}{3}\int_{2\delta}^a \frac{\ln(a/(b-x))}{x(1-x)}\,dx$；在原对偶问题中均以 $2 I_3(\delta)$ 出现 | §4, §5 |
| $\tilde{\beta}_k(S),\; U_{\tilde{\beta}}(\pi)$ | 带微部支撑截断的对偶乘子 $\tilde{\beta}_k(S) := \beta_k(S)\,\mathbf{1}_{\min(S) > 2\delta}$（$k = 2, 3, 4$），及对偶剩余泛函 $U_{\tilde{\beta}}(\pi) := W_0(\pi) + \sum_{\emptyset \neq S \subset \pi,\,\sigma(S) < a} K_\delta(S;\pi)\,\tilde{\beta}(S)$ | §3, §5 |
| $\omega(u),\; f_{\mathrm{lin}}(u),\; F_{\mathrm{lin}}(u)$ | Buchstab 函数与 Iwaniec–Jutila 线性筛下/上界函数（在认证表中采用 $e^{-\gamma}$ 归一化） | §6 |

---

## 3. 定理 1：精确大部反演、微部湮灭引理与精确有理 `Ewens(L)` 标度（`[T]+[C]+[N]`）

### 3.1 精确大部反演归约与微部湮灭引理（`[T]`）

设密度 $f \ge 0$ 满足 Harman 二类精确渐近条件与一类正交条件：令 $h(\pi) := f(\pi) - 1 \ge -1$，则
$$
h \equiv 0 \quad (\text{即 } f \equiv 1) \quad \text{于 } \mathrm{Hit}(\delta), \qquad h \perp \mathcal{V}_a.
$$
由于任何 $\pi \in \mathrm{Avoid}(\delta)$ 均不含子和落入 $[a, b]$ 的子多重集，因此正交条件 $h \perp \mathcal{V}_a$ 与半开**平坦高原（Flat Plateau）** $\theta \in [\frac{1}{2}-\delta_0,\; \frac{1}{2}+\delta_0)$ 上任意 $\theta$ 处的 $h \perp \mathcal{V}_\theta$ 完全等价（特别包含 $\theta = 1/2$）。

任何 $\pi \in \mathrm{Big}$ 均具有唯一的最大部 $M = 1 - \sigma(S) > b$，与一个唯一的非空小部多重集 $S = \pi \setminus \{M\}$（满足 $\sigma(S) < a$）一一配对，记为 $\pi = \pi_{\mathrm{Big}}(S)$。由于 $\mathrm{Hit}(\delta)$ 上 $h \equiv 0$，匹配每一个满足 $\sigma(S) < a$ 的子多重集矩 $\int_{\mathrm{Avoid}(\delta)} h(\pi)\,N_S(\pi)\,d\Pi(\pi) = 0$，在小部偏序集 $\{T \subset \pi : \sigma(T) < a\}$ 上作精确 Möbius 容斥反演，即可由 $h|_{\mathrm{NonBig}}$ 唯一决定全部 $h|_{\mathrm{Big}}$ 与素数质量偏移 $1 - f(P_1)$：

**定理 1（精确大部反演原对偶归约 `[T]`）：**
1. 对一切非空小多重集 $S$（$\sigma(S) < a$），成立精确大部反演恒等式
   $$
   h\bigl(\pi_{\mathrm{Big}}(S)\bigr)\,d\Pi\bigl(\pi_{\mathrm{Big}}(S)\bigr) \;=\; \sum_{\pi \in \mathrm{NonBig}} K_\delta(S; \pi)\,h(\pi)\,d\Pi(\pi),
   \qquad K_\delta(S; \pi) := -\sum_{\substack{S \subseteq T \subset \pi \\ \sigma(T) < a}} (-1)^{|T| - |S|},
   $$
   而空集（$S = \emptyset$）矩方程给出素数原子偏移：
   $$
   1 - f(P_1) \;=\; \int_{\mathrm{NonBig}} W_0(\pi)\,h(\pi)\,d\Pi(\pi),
   \qquad W_0(\pi) := \sum_{\substack{T \subset \pi \\ \sigma(T) < a}} (-1)^{|T|}.
   $$
2. 由此，$\mathrm{PD}(1)$（以及离散 `Ewens(L)`）在已证 GRH 平坦高原上的 Harman 极值问题**无损等价于**如下原对偶规划：
   - **原问题（骗子密度构造）**：在约束 $h \ge -1$（于 $\mathrm{NonBig}$）及 $\sum_{\pi \in \mathrm{NonBig}} K_\delta(S; \pi)\,h(\pi)\,d\Pi(\pi) \ge -d\Pi(\pi_{\mathrm{Big}}(S))$（对一切非空 $\sigma(S) < a$）下最大化 $I(h) := \int_{\mathrm{NonBig}} W_0(\pi)\,h(\pi)\,d\Pi(\pi)$。只要 $\sup I(h) \ge 1$，即可按比例缩放构造出满足 $f(P_1) = 0$ 的可行非负密度，从而证明 $\delta_0 \ge \delta$。
   - **对偶问题（Lagrangian 正性证书）**：寻找非负可测乘子 $\tilde{\beta}(S) \ge 0$（$\emptyset \neq S,\; \sigma(S) < a$），使其对一切 $\pi \in \mathrm{NonBig}$ 满足对偶可行性
     $$
     U_{\tilde{\beta}}(\pi) \;:=\; W_0(\pi) + \sum_{\substack{\emptyset \neq S \subset \pi \\ \sigma(S) < a}} K_\delta(S; \pi)\,\tilde{\beta}(S) \;\le\; 0.
     $$
     则对一切可行密度 $f$ 必有
     $$
     f(P_1) \;\ge\; L(\tilde{\beta}) \;:=\; 1 - \int_{\mathrm{Big}} \tilde{\beta}(S)\,d\Pi\bigl(\pi_{\mathrm{Big}}(S)\bigr) - \int_{\mathrm{NonBig}} \bigl(-U_{\tilde{\beta}}(\pi)\bigr)\,d\Pi(\pi).
     $$
     只要 $L(\tilde{\beta}) > 0$，即证 $m^*(1/2, \delta) \ge L(\tilde{\beta}) > 0$，从而 $\delta_0 < \delta$。

在对偶问题中处理任意多部层（含所有 $k \ge 11$ 与含极小部的高维边界层）的关键，是下述 5 行结构恒等式：

**引理 1.1（微部湮灭引理，Tiny-Part Annihilation Lemma `[T]`）：**
*设 $\pi \in \mathrm{Avoid}(\delta)$ 包含至少一个满足 $e \le 2\delta = b - a$ 的微部 $e$。则 $W_0(\pi) \equiv 0$，且对一切满足 $e \notin S$ 的子多重集 $S \subseteq \pi$（特别地，对一切满足 $\min(S) > 2\delta$ 的 $S \subseteq \pi$）恒有 $K_\delta(S; \pi) \equiv 0$。从而，若对偶乘子 $\tilde{\beta}$ 在 $\min(S) \le 2\delta$ 上恒为零，则对一切满足 $\min(\pi) \le 2\delta$ 的 $\pi \in \mathrm{NonBig}$（涵盖全部 $k \ge 4$，特别是全部 $k > \lfloor 1/(2\delta) \rfloor$）恒有 $U_{\tilde{\beta}}(\pi) \equiv 0 \le 0$。*

**证明：** 对任意 $T \subseteq \pi \setminus \{e\}$，若 $\sigma(T) < a$，则 $\sigma(T \cup \{e\}) = \sigma(T) + e < a + 2\delta = b$；由于 $\pi \in \mathrm{Avoid}(\delta)$ 禁止任何子和落入 $[a, b]$，必有 $\sigma(T \cup \{e\}) < a$。反之由 $e > 0$ 显然有 $\sigma(T \cup \{e\}) < a \implies \sigma(T) < a$。因此在小部集族 $\{T' \subset \pi : \sigma(T') < a\}$ 上，对合映射 $T \leftrightarrow T \cup \{e\}$ 将每一对互补元素按相反奇偶性 $(-1)^{|T|} + (-1)^{|T|+1} = 0$ 精确配对抵消，立得 $W_0(\pi) = 0$；对任意 $S \subseteq \pi \setminus \{e\}$，同一配对限制在含 $S$ 的小部集族上给出 $K_\delta(S; \pi) = 0$。最后，对任何包含 $e$ 的子多重集 $S$ 均有 $\min(S) \le e \le 2\delta$，故 $\tilde{\beta}(S) = 0$，从而 $U_{\tilde{\beta}}(\pi) = 0$ 恒成立。$\square$

**低层精确 Möbius 结构（`[T]`，已按有序坐标 $x_1 \ge \dots \ge x_k$ 经全子集穷举核验）：**
- **$P_3^{\mathrm{NB}}$**（$x_1 < a$）：全部单部均 $< a$ 而全部对子均 $> b$，故 $W_0 = 1 - 3 = -2$，且 **$K_\delta(\{x_i\}) = -1$**（$i = 1, 2, 3$）。令 $h_3 \equiv -1$ 贡献直接目标增益 $+2 I_3(\delta)$，并在 $P_2 \cap \mathrm{Big}$ 上通过 $K_\delta(\{x_i\}) h_3 = (-1)(-1) = +1$ 注入正密度增量 $+\ln\!\frac{a}{b-x}\,\mathbf{1}_{x > 2\delta}$。
- **$P_4^{\mathrm{NB}}$** 因 $(x_1 + x_4) + (x_2 + x_3) = 1$ 而严格无重叠分解为两个子层（均满足 $W_0 = 1 - 4 + 3 = 0$）：
  1. **$4A$**（$x_1 + x_4 > b,\; x_2 + x_3 < a$）：小对子恰为 $\{x_2, x_3\}, \{x_2, x_4\}, \{x_3, x_4\}$；核值为 $K_\delta(\{x_1\}) = -1$，$K_\delta(\{x_2\}) = K_\delta(\{x_3\}) = K_\delta(\{x_4\}) = +1$，以及三对子均 $K_\delta = -1$。
  2. **$4B$**（$x_1 + x_4 < a,\; x_2 + x_3 > b$）：小对子恰为 $\{x_1, x_4\}, \{x_2, x_4\}, \{x_3, x_4\}$；核值为 $K_\delta(\{x_1\}) = K_\delta(\{x_2\}) = K_\delta(\{x_3\}) = 0$，$K_\delta(\{x_4\}) = +2$，以及三对子均 $K_\delta = -1$。
  因两层均 $W_0 \equiv 0$，令 $h_4 \equiv -1$ 不损直接目标，同时向 $P_3 \cap \mathrm{Big}$ 注入正预算 $v_3^{(4A)} + v_3^{(4B)}$（并从 $P_2 \cap \mathrm{Big}$ 扣除受控量 $v_2^{(4B)} + v_2^{(4A)}$）。
- **$P_5^{\mathrm{NB}} \cap \{x_5 > 2\delta\}$** 严格无重叠分解为四个主子层：
  1. **$P_5^{\mathrm{core}}$**（$x_1 + x_2 < a$）：$W_0 = +6$，10 对子全 $K_\delta = -1$，5 单部全 $K_\delta = +3$。
  2. **$P_5^{\mathrm{outer}}$**（$x_1 + x_2 > b,\; x_1 + x_3 < a$）：$W_0 = +4$，三元组 $\{x_3, x_4, x_5\}$ 与 6 个跨组对子 $\{x_1, x_j\}, \{x_2, x_j\}$（$j \in \{3, 4, 5\}$）满足 $K_\delta = -1$，三小对子 $\{x_3,x_4\}, \{x_3,x_5\}, \{x_4,x_5\}$ 满足 $K_\delta = 0$，5 单部全 $K_\delta = +2$。
  3. **$P_5^{+2}$**（$x_1 + x_3 > b,\; x_1 + x_4 < a,\; x_2 + x_3 < a$）：$W_0 = +2$，三元组 $\{x_2, x_4, x_5\}$ 与 $\{x_3, x_4, x_5\}$ 满足 $K_\delta = -1$。
  4. **$P_5^{W_0=-2}$**（$x_1 + x_5 > b$，等价于 $\{x_2, x_3, x_4, x_5\}$ 的全部 4 个三元组 $< a$）：$W_0 = -2$，该 4 个三元组 $K_\delta = -1$，6 个对子 $K_\delta = +1$，5 单部全 $K_\delta = -1$。
- **$P_6^{\mathrm{NB}} \cap \{x_i > 2\delta\}$** 在全部对子 $< a$ 且无三元组越过 $b$ 时 $W_0 \equiv 0$（且在 $\delta = 0.0392$ 处总测度仅约 $3.30 \times 10^{-4}$）。

### 3.2 精确有理 `Ewens(L)` 标度（$L = 6\dots 26$）、全 $r$ 扫描与连续外推（`[C]+[N]`）

大部反演将离散 `Ewens(L)` 线性规划的约束规模由全分拆数 $p(L)$ 压缩至 $|\mathrm{NonBig}| \le 55$ 行（$L = 25$），使得纯 Python 精确 `Fraction` 两阶段单纯形法得以零误差认证至 $L = 26$，并逐项断言强对偶与原解可行性（全面复现 `SV-93` 全部 5 组 $L = 6\dots 14$ 基准，偏差为 `0`）：

| $L$ | 带域 $[\mathrm{lo}..\mathrm{hi}]$ | $\delta_{\mathrm{mid}}$ | $|\mathrm{NonBig}|$ | 精确有理 $I_{\max}$ | 精确有理 $m^*$ | 小数 $m^*$ | 标记 |
| :-: | :-: | :-: | :-: | :---: | :---: | :-: | :-: |
| 18 | $[9..9]$ | `0.02778` | 40 | `487349747/275968000`（`1.765965`） | `0` | `0.000000` | `[C]` |
| 18 | $[8..10]$ | `0.08333` | 4 | `2567/8820`（`0.291043`） | `6253/8820` | `0.708957` | `[C]` |
| 19 | $[9..10]$ | `0.05263` | 14 | `4221097/6209280`（`0.679805`） | `1988183/6209280` | `0.320195` | `[C]` |
| 21 | $[10..11]$ | `0.04762` | 29 | `4260784663/5349576960`（`0.796471`） | `1088792297/5349576960` | `0.203529` | `[C]` |
| 23 | $[11..12]$ | `0.04348` | 34 | `15493099/17199000`（`0.900814`） | **`1705901/17199000`** | `0.099186` | `[C]` |
| 25 | $[12..13]$ | `0.04000` | 55 | `6672847457/6403320000`（`1.042092`） | **`0`** | `0.000000` | `[C]` |
| 26 | $[12..14]$ | `0.05769` | 29 | `316945031/548856000`（`0.577465`） | `231910969/548856000` | `0.422535` | `[C]` |

对 `Ewens(14, [7..7])`（$r = 5\dots 12$）与 `Ewens(16, [8..8])`（$r = 6\dots 14$）的精确有理全 $r$ 扫描严格证实**平坦高原**（$r = \mathrm{lo}-1$ 与 $r = \mathrm{hi}$ 具有完全相同的精确 $(m^*, M^*)$：$L = 14$ 为 `0` 与 `2213897/1140480`；$L = 16$ 为 `0` 与 `19856593/10135125`）以及超 GRH 爬升至精确**线性粉碎（Linear Shattering）**（$L = 14$ 于 $r = 12$、$L = 16$ 于 $r = 13, 14$ 达到 $m^* = M^* = 1$）。

将大部反演以 IEEE-754 浮点延拓至 $d = 2$ 带、$L \in \{41, 43, 45, 47, 49\}$（`[N]`），可清晰追踪相变零点穿越：
- $L = 41$（$\delta_{\mathrm{mid}} = 0.04878$）：$I_{\max} = 0.788566$，$m^* = 0.211434$；
- $L = 43$（$\delta_{\mathrm{mid}} = 0.04651$）：$I_{\max} = 0.886082$，$m^* = 0.113918$；
- $L = 45$（$\delta_{\mathrm{mid}} = 0.04444$）：$I_{\max} = 0.932999$，$m^* = 0.067001$；
- $L = 47$（$\delta_{\mathrm{mid}} = 0.04255$）：$I_{\max} = 1.027679$，$m^* = 0.000000$；
- $L = 49$（$\delta_{\mathrm{mid}} = 0.04082$）：$I_{\max} = 1.098052$，$m^* = 0.000000$。

对 $d = 1$（$L \in (23, 25)$）与 $d = 2$（$L \in (45, 47)$）过零点作线性 $1/L$ 外推，提示连续 $\mathrm{PD}(1)$ 真实临界点位于 $\delta_0 \approx \mathbf{0.0452\text{--}0.0460}$（`[N]`），正落于本文认证区间 $[0.0392, 0.0485]$ 内部。

---

## 4. 定理 2：多层原问题突破 $\delta_0 \ge 0.0392$（`[T]+[C]`）

**定理 2（`[T]+[C]`）：** *在 $\theta = 1/2$ 与 $\delta = 0.0392 = \frac{392}{10000}$ 处，存在显式可测非负骗子密度 $f$ 于 $\mathrm{PD}(1)$ 上，满足 $f(P_1) = 0$、**$\mathrm{Hit}(0.0392)$ 上 $f \equiv 1$（即 $h \equiv 0$）** 且 $f - 1 \perp \mathcal{V}_{1/2}$。因而*
$$
\delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(1/2) \;\ge\; \mathbf{0.0392}
$$
*（较 `SV-93` 基准 $0.0280$ 提升 $+40.0\%$，较 Baker–Harman–Pintz 基本中值定理半宽 $0.0250$ 高出 $+56.8\%$）。*

### 证明与五层显式构造（`[T]`）

在以下五个两两不相交的激活层上构造 $h|_{\mathrm{NonBig}} \ge -1$，其余所有层一律置 $h \equiv 0$：

1. **$P_3^{\mathrm{NB}}$、$P_4^{\mathrm{NB}}$（$4A + 4B$）与 $P_5^{W_0=-2}$**：置 $h_3 \equiv -1$、$h_4 \equiv -1$，并在 $P_5^{W_0=-2}$ 上置 $h_5 \equiv -1$。
   - **直接目标增益**：$+2 I_3(\delta) + 2\Pi(P_5^{W_0=-2})$。
   - **$P_2 \cap \mathrm{Big}$ 逐点下界**：由第 3.1 节低层核符号，$P_5^{\mathrm{core}}$（$K_\delta = +3,\; h \ge 0$）、$P_5^{\mathrm{outer}}$（$K_\delta = +2,\; h \ge 0$）与 $P_5^{W_0=-2}$（$K_\delta = -1,\; h = -1$）向 $P_2 \cap \mathrm{Big}$ 注入的质量全部严格非负，舍弃它们以及 $4A$ 中 $x = x_1$ 的正项给出保守逐点下界：
     $$
     h_2(x, 1 - x) \;\ge\; \ln\!\frac{a}{b - x}\,\mathbf{1}_{x > 2\delta} \;-\; 2 I_3\!\left(\frac{\delta + x/2}{1 - x}\right) \;-\; (1 - x)\int_{\max(b - x,\; x + 2\delta)}^a \frac{\ln\!\bigl((a - x)/(b - z_1)\bigr)}{z_1(1 - x - z_1)}\,dz_1,
     $$
     其中第二项精确对应 $4B$ 层中 $x_4 = x$ 的贡献，第三项保守包络 $4A$ 层中 $x \in \{x_2, x_3, x_4\}$ 的贡献。在 $(0, a)$ 上作 80 格向外舍入一维区间积分（`verify.py` 套件 2），严格认证 $\min_{x \in (0, a)} h_2(x, 1-x) \ge \mathbf{-0.76641} > -1.0$ 全域成立。
   - **$P_3 \cap \mathrm{Big}$ 解锁预算**（对有序对 $x \ge y,\; x + y < a$）：由 $4A$（$\ln\frac{a}{b-y} + \ln(1 + \frac{y - 2\delta}{b - x - y})$）与 $4B$（$\mathbf{1}_{x - y > 2\delta}\ln\frac{a - y}{b - x}$）联合解锁，并扣除 $P_5^{W_0=-2}$ 的负影：
     $$
     B_3(x, y) \;=\; 1 + \mathbf{1}_{y > 2\delta}\left(\ln\!\frac{a}{b - y} + \ln\!\left(1 + \frac{y - 2\delta}{b - x - y}\right)\right) + \mathbf{1}_{x - y > 2\delta}\ln\!\frac{a - y}{b - x} - v_3^{(5,-2)}(x, y).
     $$
   - **$P_4 \cap \mathrm{Big}$ 解锁预算**（对有序三元组 $u \ge v \ge w,\; S_3 := u + v + w < a$）：由 $P_5^{W_0=-2}$ 注入正预算
     $$
     B_4(u, v, w) \;=\; 1 + \mathbf{1}_{w > 2\delta}\left(\ln\!\frac{a}{b - w} + \ln\!\left(1 + \frac{w - 2\delta}{b - S_3}\right)\right).
     $$

2. **$P_5^{\mathrm{core}}$**（$x_1 + x_2 < a$）：置 $h_5^{\mathrm{core}}(\mathbf{x}) := c_0 \prod_{i=1}^5 x_i \ge 0$，其中 $c_0 = 38438$。由 `SV-93` 的精确六边形面积公式 $H(S, D)$（采用 ULP 加固分支判据 `s <= dn(2.0*d)` 与 `S_lo <= up(1.5*D_hi) and dn(1.5*D_hi) <= S_hi`），其在 $P_3 \cap \mathrm{Big}$ 上的投影有闭式表达式 $v_3^{\mathrm{core}}(x, y) = \frac{c_0}{12} x y (1 - x - y) H(S, D)$，总目标贡献精确等于 $\frac{c_0}{40}\iint_{x+y < a} H(S, D)\,dx\,dy$。

3. **$P_5^{\mathrm{outer}}$**（$x_1 + x_2 > b,\; x_1 + x_3 < a$）：对每个满足 $S_3 = x_3 + x_4 + x_5 < a$、$M_3 := \max(x_3, x_4, x_5)$ 且 $S_3 - 2 M_3 > 2\delta$ 的小部三元组 $(x_3, x_4, x_5)$，定义
   $$
   h_5^{\mathrm{outer}}(x_1, x_2, x_3, x_4, x_5) \;:=\; w_{\mathrm{out}}\,\min\!\left(U_{\mathrm{cap}},\; \frac{B_4(x_3, x_4, x_5)}{\ln\!\bigl((a - M_3)/(b - S_3 + M_3)\bigr)}\right),
   $$
   取定精确有理参数 $U_{\mathrm{cap}} = 11$ 与 $w_{\mathrm{out}} = \frac{9245}{10000} \le 1$。
   - **$P_4 \cap \mathrm{Big}$ 零误差解析饱和**：对无序对 $(x_1, x_2)$ 积分（对称因子 $1/2$，等价于对 $x_1 \in (b - S_3 + M_3,\; a - M_3)$ 积分两次后取半，利用被积函数关于 $x_1 \leftrightarrow 1 - S_3 - x_1$ 对称）：
     $$
     \frac{1}{2}\int_{b - S_3 + M_3}^{a - M_3} \frac{1 - S_3}{x_1(1 - S_3 - x_1)}\,dx_1 \;=\; \ln\!\frac{a - M_3}{b - S_3 + M_3},
     $$
     故在 $P_4 \cap \mathrm{Big}$ 上处处**解析成立** $v_4^{\mathrm{outer}}(x_3, x_4, x_5) \le w_{\mathrm{out}}\,B_4(x_3, x_4, x_5) < B_4(x_3, x_4, x_5)$，无需任何数值逼近。
   - **$v_3^{\mathrm{outer}}$ 的精确有序楔压缩**：将 $(x_4, x_5)$ 内层二重积分限制到有序楔 $x_4 \ge x_5$ 并加倍被积函数，使 $M_3 = \max(y, x_4)$ 完全独立于 $x_5$，彻底消除盒子膨胀。

4. **$P_3 \cap \mathrm{Big}$ 全域零缺口二维认证（`[C]`）**：采用自适应最大堆二维分支定界（`1262` 个盒子），严格认证
   $$
   \sup_{x \ge y,\; x + y < a} \frac{v_3^{\mathrm{core}}(x, y) + v_3^{\mathrm{outer}}(x, y)}{B_3(x, y)} \;\le\; \mathbf{0.999926} \;<\; 1.
   $$
   由此全部大部约束 $h|_{\mathrm{Big}} \ge -1$ 严格成立，且严格向外舍入下界总和超过 `1`。$\square$

### $\delta = 0.0392$ 认证质量分解与递进阶梯（`[C]`）

| 原问题层结构 / 里程碑 | 认证下界 $\delta_0 \ge$ | $\delta = 0.0392$ 处向外舍入质量分解 |
| :--- | :---: | :--- |
| 仅 $P_3^{\mathrm{NB}}$（`SV-93`） | `0.02435` | $2 I_3(0.0392) \ge \mathbf{0.761196}$ |
| $P_3^{\mathrm{NB}} + P_5^{\mathrm{core}}$（`SV-93`） | `0.0280` | $+ P_5^{\mathrm{core}} \ge \mathbf{0.105919}$（受 $P_4^{\mathrm{NB}}$ 预算增益放大） |
| $+ P_4^{\mathrm{NB}}(4A + 4B) + P_5^{W_0=-2}$ | `~0.0320` | $+ 2\Pi(P_5^{W_0=-2}) \ge \mathbf{0.016909}$ |
| **$+ P_5^{\mathrm{outer}}$（`SV-108` 完整构造）** | **`0.0392`** | $+ P_5^{\mathrm{outer}} \ge \mathbf{0.116809} \implies \mathbf{\text{TOTAL} \ge 1.000833 > 1.0}$ |

**高层诚实诊断（`[N]`）**：蒙特卡洛抽样显示在 $\delta = 0.0392$ 处 $P_6^{\mathrm{NB}} \cap \{x_i > 2\delta\}$ 满足 $W_0 \equiv 0$ 且测度仅约 $3.30 \times 10^{-4}$，$P_7^{\mathrm{core}}$ 测度仅约 $2.6 \times 10^{-7}$（贡献 $\sim 5 \times 10^{-6}$）。将下界进一步逼近连续极限 $\sim 0.0458$ 须依靠 $P_5^{\mathrm{core}} + P_5^{\mathrm{outer}} + P_5^{+2}$ 上的非多项式分片密度，而非 $k \ge 6$ 高层。

---

## 5. 定理 3：截断三折叶全局凸超经典对偶击穿经典壁垒 $\delta_0 \le 0.0485$（`[T]+[C]`）

### 5.1 经典 6 步 Buchstab 升级与 $\approx 0.0493$ 无穷深度壁垒（`[C]+[N]`）

将 `SV-93` 在 $\theta = 1/2$ 处的 4 步剔除 Buchstab 树升级为 **6 步 Buchstab + 精确 $k = 6$ 剔除抵扣**（`verify.py` 套件 4），可将经典 Harman 上界由 `0.0535` 压低至 **`0.0525`**（$L_{6\text{-step}+k6} \ge +0.01168 > L_{4\text{-step}} \ge +0.00981 > 0$）。然而，任何只允许正角色迭代分解的经典 Harman Buchstab 树（即便迭代至无穷深度）在 $P_3^{\mathrm{NB}} \cup P_5^{\mathrm{core}}$ 上都遗留不可消除的结构性损耗，因而在 $\delta \approx 0.0493$ 处撞上不可逾越的经典天花板。

### 5.2 定理 3：带支撑截断的全局凸三折叶 max-affine 对偶（`[T]+[C]`）

**定理 3（`[T]+[C]`）：** *在 $\theta = 1/2$ 与 $\delta = 0.0485 = \frac{485}{10000}$ 处，任何满足 $f \ge 0$、**$\mathrm{Hit}(0.0485)$ 上 $f \equiv 1$（即 $h \equiv 0$）** 且 $f - 1 \perp \mathcal{V}_{1/2}$ 的可测密度 $f$ 均满足*
$$
f(P_1) \;\ge\; \mathbf{+0.011781} \;>\; 0.
$$
*因此 $\delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(1/2) < \mathbf{0.0485}$——严格击穿经典无穷深度 Harman Buchstab 壁垒（$\approx 0.0493$）。*

### 显式截断三折叶证人与四项精确解析机制（`[T]`）

对有序对 $x \ge y$（$x + y < a$）、有序三元组 $x \ge y \ge z$（$x + y + z < a$）及有序四元组 $x_1 \ge x_2 \ge x_3 \ge x_4$（$\sum_{i=1}^4 x_i < a$），先定义主体乘子 $\beta_2, \beta_3, \beta_4$，再**显式乘以必备微部截断因子 $\mathbf{1}_{\min(S) > 2\delta}$**，即置 $\tilde{\beta}_k(S) := \beta_k(S)\,\mathbf{1}_{\min(S) > 2\delta}$（$k = 2, 3, 4$；其余 $|S|$ 置零）：
$$
\tilde{\beta}_2(x, y) \;:=\; \left[\frac{48831}{2500}\!\left(2y - \tfrac{1}{2}x - \tfrac{23}{100}\right)_+ + \frac{48831}{10000}\!\left(\tfrac{1}{2}x + \tfrac{3}{2}y - \tfrac{21}{50}\right)_+ + \frac{465073}{10000}\!\left(x + y - \tfrac{11}{25}\right)_+\right]\mathbf{1}_{y > 2\delta},
$$
$$
\tilde{\beta}_3(x, y, z) \;:=\; \left[\frac{4001}{1000}\,\mathbf{1}_{y + z - x > 2\delta} \;+\; \frac{1001}{1000}\,\mathbf{1}_{x - y > 2\delta,\; y \le \frac{1}{4} - \frac{5}{2}\delta,\; x \le a - 4\delta}\right]\mathbf{1}_{z > 2\delta},
\qquad
\tilde{\beta}_4(x_1, x_2, x_3, x_4) \;:=\; 15\,\mathbf{1}_{x_4 > 2\delta}.
$$

四项精确解析机制共同使全维度 $k \ge 3$ 的零缺口认证既严密又高效（`verify.py` 套件 3 耗时 `< 4s`）：

1. **微部截断与微部湮灭引理的必备性（消除 $+\infty$ 发散与 $P_7^{\mathrm{NB}}$ 违例 `[T]`）**：
   若省略因子 $\mathbf{1}_{\min(S) > 2\delta}$，则原始乘子 $\beta_2$ 的第三折叶（当 $x + y \in (0.44, 0.4515)$ 且 $y \to 0^+$）、$\beta_3$ 的第二项（$z \to 0^+$）及常数 $\beta_4 \equiv 15$（$x_4 \to 0^+$）在 $\min(S) \in (0, 2\delta]$ 上均引起 $\sim C\ln(1/\varepsilon) \to +\infty$ 的对数积分发散，同时在 $P_7^{\mathrm{NB}}$ 处对 $\pi = (0.43934,\; 0.13979^{\times 4},\; 0.001,\; 0.0005) \in \mathrm{Avoid}(0.0485)$ 产生 $U_{\mathrm{raw}}(\pi) = +85.996 \gg 0$ 的显式可行性违例。乘上 $\mathbf{1}_{\min(S) > 2\delta}$ 后：
   - 对**一切**含微部的 $\pi \in \mathrm{NonBig}$（$\min(\pi) \le 2\delta$，涵盖全部 $k \ge 4$ 与全部 $k \ge 11$），**引理 1.1（微部湮灭引理）**无条件给出 $W_0(\pi) \equiv 0$ 与 $K_\delta(S; \pi) \equiv 0$（对一切 $\min(S) > 2\delta$），从而 $U_{\tilde{\beta}}(\pi) \equiv 0 \le 0$ 恒成立且贡献零松弛损失；
   - 对所有不含微部的分拆（$\min(\pi) > 2\delta = 0.0970$），必有 $k \le \lfloor 1/(2\delta) \rfloor = 10$（因 $11 \cdot 2\delta = 1.067 > 1$），且此时每个子多重集自动满足 $\min(S) > 2\delta$，故 $\tilde{\beta}_k \equiv \beta_k$，全部三项大部成本积分精确限制于 $\min(S) > 2\delta$，完全保住 `TOTAL LOSS <= 0.988219` 与 $m^* \ge +0.011781 > 0$。
2. **有序单纯形上的零 Hessian、零折点全局凸性（`[T]`）**：在 $\{x_1 \ge \dots \ge x_5\}$ 上，每个有序对 $(x_i, x_j)$（$i < j$）满足 $\max(x_i, x_j) = x_i$、$\min(x_i, x_j) = x_j$。尽管第一折叶具有负 $x$-斜率 $\alpha_1 = -\frac{1}{2}$（从而在 $x > 0.25$ 处截断 $\tilde{\beta}_2$ 并将对偶质量锐利聚焦在 $P_5^{\mathrm{core}}$ 峰值 $(0.20, 0.20)$ 附近），但每一项 $A_r\max(0, \alpha_r x_i + \gamma_r x_j - \tau_r)$（$A_r > 0$）均为 $\mathbb{R}^5$ 上的**凸函数**。因而 $F(\mathbf{x}) := \sum_{1 \le i < j \le 5} \beta_2(x_i, x_j)$ 在有序单纯形上 **100% 全局凸**：在任意盒子中点 $\mathbf{m}$ 处取激活项示性函数 $s_{r,ij} = \mathbf{1}_{\alpha_r m_i + \gamma_r m_j > \tau_r}$，即可导出精确的全局仿射下包络 $F(\mathbf{x}) \ge c_0 + \mathbf{g}\cdot\mathbf{x}$（**零二次余项、零折点误差**），其在 $[\mathbf{l}, \mathbf{u}] \cap \{\sum x_i = 1\}$ 上的最小值可由一维 Lagrange 对偶闭式下界化。
3. **$\varepsilon = 0$ 精确代数支撑恒等式（`[T]`）**：在 $P_5^{\mathrm{outer}}$（$x_1 + x_3 < a,\; x_2 + x_3 < a$）上两式相加得 $(1 - x_3 - x_4 - x_5) + 2x_3 < 2a = 1 - 2\delta \implies x_4 + x_5 - x_3 > 2\delta$ 恒成立；在 $P_5^{+2}$（$x_1 + x_3 > b,\; x_1 + x_4 < a,\; x_2 + x_3 < a$）上相减立得 $x_2 - x_4 > 2\delta$、$x_4 < \frac{1}{4} - \frac{5}{2}\delta$ 与 $x_2 < a - 4\delta$ 恒成立。
4. **$P_5^{W_0=-2}$ 精确解析松弛转移与 $\tilde{\beta}_4$ 组合压制（`[T]`）**：在 $P_5^{W_0=-2}$ 上舍弃非负对子和 $+\sum_6 \tilde{\beta}_2 \ge 0$ 得 $-U_{\tilde{\beta}} \le 2 + \sum_4 \tilde{\beta}_3$，从而将整块五维松弛积分解析转移为 $2\Pi(P_5^{W_0=-2}) + \int_{P_4 \cap \mathrm{Big}} \tilde{\beta}_3(1 + v_4^{(5,-2)})\,d\Pi_4$ 并由一维精确 $\ln$-积分认证。同时，$\tilde{\beta}_4 = 15\,\mathbf{1}_{x_4 > 2\delta}$ 压制全部 $k = 6\dots 10$ 的三元组对四元组组合比值 $\max_{6 \le k \le 10} \frac{\binom{k}{3}(k-4)}{\binom{k}{4}}\cdot 4.001 = \frac{24}{7}(4.001) \approx 13.72 < 15$，而其大部成本仅 `0.005717`。

### $\delta = 0.0485$ 对偶损失认证分解（`verify.py` 套件 3，`[C]`）

| 对偶损失分项 | 向外舍入严格上界 | 认证方法 |
| :--- | :---: | :--- |
| $2 I_3(0.0485)$ | $\le 0.638075$ | 4000 格定向区间求积 |
| $\int_{P_3 \cap \mathrm{Big}} \tilde{\beta}_2(1 + v_3^{(4A)} + v_3^{(4B)})\,d\Pi_3$ | $\le 0.209677$ | $200 \times 200$ 截角有序网格（$\min > 2\delta$） |
| $\int_{P_4 \cap \mathrm{Big}} \tilde{\beta}_3(1 + v_4^{(5,-2)})\,d\Pi_4$ | $\le 0.110933$ | $240 \times 240$ 网格 + 4 段精确 $z$-对数积分 |
| $2 \Pi(P_5^{W_0=-2})$ | $\le 0.007417$ | 向外舍入三维单纯形包络 |
| $\int_{P_5 \cap \mathrm{Big}} \tilde{\beta}_4\,d\Pi_5$（$\tilde{\beta}_4 = 15\,\mathbf{1}_{x_4 > 2\delta}$） | $\le 0.005717$ | 16 层精确 4-单纯形体积上界 |
| 残余松弛 $\int_{\mathrm{NonBig}} (-U_{\tilde{\beta}})\,d\Pi$（$k = 5\dots 10$；含微部恒为 `0`） | $\le 0.016401$ | 全 $k=5\dots 10$ 穷举 B&B（`k5:9818, k6:1155, k7:498, k8:204, k9:11, k10:1`） |
| **总对偶损失 $\implies m^* \ge 1 - \text{Loss}$** | **$\le 0.988219 \implies L \ge +0.011781 > 0$** | **`ALL_k_OK = True` + 微部湮灭自检 + 50,000 抽样 `0` 违例（$\max U = -0.00100$）** |

---

## 6. 定理 4：全区间 9 点严格单调 $\theta$-相变曲线与 BHP / Maynard（`0.525`）基准（`[T]+[C]`）

### 6.1 9 点严格单调认证相变曲线（`[T]+[C]`）

综合次 GRH 精确对偶（$\theta < \frac{1}{2}-\delta_0 \implies \delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(\theta) = \frac{1}{2} - \theta$）、定理 2–3 在半开平坦高原 $[\frac{1}{2}-\delta_0, \frac{1}{2}+\delta_0)$ 上的双侧界（及端点 $\delta_{\mathrm{crit}}(\frac{1}{2}+\delta_0) \le \delta_0$）、$\theta$-单调性（$\theta_2 \ge \theta_1 \implies \delta_{\mathrm{crit}}(\theta_2) \le \delta_{\mathrm{crit}}(\theta_1)$），以及套件 4 向外舍入认证的 **6 步 + $k=6$ 剔除 + 角色反转（JR）Harman Buchstab 筛**，得到 $\theta \in [1/3, 9/10]$ 的完整 9 点严格单调相变曲线（严格区分经典 Harman Buchstab 曲线与精确线性粉碎界 $\frac{1-\theta}{2}$）：

| $\theta$ | 小数 | 认证下界 | 6 步+$k6$ 剔除+JR 上界（$L > 0$） | 精确线性粉碎界 $\frac{1-\theta}{2}$ | **最佳认证区间** |
| :---: | :---: | :---: | :---: | :---: | :---: |
| `1/3` | `0.33333` | `0.16667`（精确） | `0.16667`（$L \ge +1.00000$） | `0.33333` | **精确 `1/6 = 0.16667`** |
| `2/5` | `0.40000` | `0.10000`（精确） | `0.10000`（$L \ge +0.80491$） | `0.30000` | **精确 `1/10 = 0.10000`** |
| `1/2` | `0.50000` | **`0.0392`**（定理 2） | `0.05250`（$L \ge +0.01168$） | `0.25000` | **`[0.0392, 0.0485]`**（定理 2 + 3） |
| `153/256` | `0.59766` | — | `0.05200`（$L \ge +0.00728$） | `0.20117` | **`<= 0.0485`**（定理 3 + 单调性） |
| `8/13` | `0.61538` | — | `0.05200`（$L \ge +0.01817$） | `0.19231` | **`<= 0.0485`**（定理 3 + 单调性） |
| `2/3` | `0.66667` | — | `0.05050`（$L \ge +0.00258$） | `0.16667` | **`<= 0.0485`**（定理 3 + 单调性） |
| `3/4` | `0.75000` | — | `0.04900`（$L \ge +0.00256$） | `0.12500` | **`<= 0.0485`**（定理 3 + 单调性） |
| `4/5` | `0.80000` | — | **`0.04750`**（$L \ge +0.00422$） | `0.10000` | **`<= 0.0475`**（优于 $\theta=1/2$ 对偶！） |
| `9/10` | `0.90000` | — | **`0.04000`**（$L \ge +0.00214$） | `0.05000` | **`<= 0.0400`**（战胜线性粉碎 `0.0500`！） |

可见超 GRH 相变曲线存在显著的真实向下弯曲：在 $\theta = 4/5$ 处角色反转 Harman 筛已严格低于 $\theta = 1/2$ 的超经典对偶天花板（`0.0475 < 0.0485`），而在 $\theta = 9/10$ 处严格认证 $\delta_{\mathrm{crit}}(9/10) \le 0.0400$，较精确线性粉碎界 `0.0500` 再压缩 `20%`。

### 6.2 与 Baker–Harman–Pintz（2001）及 Maynard（`0.525`）短区间筛的精确关系（`[T]+[C]`）

考察短区间 $[x,\; x + x^\theta]$ 中素数存在的著名 Baker–Harman–Pintz（2001）/ Maynard 指数 $\theta = 0.525$（$y = x^{0.525}$）：
1. **基本中值定理带域 $[0.475, 0.525]$（$\delta = 0.0250$）**：此处同时受两重障碍制约。解析上，Dirichlet 多项式的基本中值定理仅给出 $O(y)$ 的 $L^2$ 预算，尚需额外筛权相消以获得 $o(y)$ 渐近；而在 $\mathrm{PD}(1)$ 信息论层面上——**即便免费赋予 $[0.475, 0.525]$ 上的精确 $o(y)$ 二类渐近信息**——定理 2 认证下界 $\delta_0 \ge 0.0392$ 仍高出 $\delta = 0.0250$ 达 **$56.8\%$**，且 $\theta = 0.525 < \frac{1}{2} + 0.0392 = 0.5392$ 严格落入平坦高原 $[\frac{1}{2}-\delta_0, \frac{1}{2}+\delta_0)$。因此，**任何**仅依赖 $\mathcal{V}_{0.525}$ 一类与 $[0.475, 0.525]$ 二类信息的筛法都不可能在 $\mathrm{PD}(1)$ 中证出素数正下界。
2. **中度展宽 $[0.440, 0.560]$（$\delta = 0.0600$）**：套件 4 严格认证正下界 $L_{6\text{-step+JR}} \ge \mathbf{+0.21197} > 0$。
3. **BHP–Watt 展宽 $[0.400, 0.600]$（$\delta = 0.1000$）**：借助 Watt 四次矩 / Kloosterman 和均值估计（及 Maynard 的精细二类估计）将有效二类范围展宽至 $[0.40, 0.60]$（$\delta = 0.1000$）后，已深入严格正相区，套件 4 认证 $L_{6\text{-step+JR}} \ge \mathbf{+0.80312} > 0$。

---

## 7. 诚实未竟缺口与开放前沿（`[X]`）

1. **残余连续区间（$[0.0392, 0.0485]$，宽 `0.0093`）**：离散外推指向真实相变点 $\delta_0 \approx 0.0452\text{--}0.0460$，位于不足 $1\%$ 的窄带内。
   - *原问题侧（$0.0392 \to \sim 0.045$）*：须以认证非均匀分片密度取代 $P_5^{\mathrm{core}}$ 上的秩 1 密度 $c_0\prod x_i$，并激活 $P_5^{+2}$ 层质量。
   - *对偶侧（$0.0485 \to \sim 0.0465$）*：套件 3 中 $P_5^{\mathrm{core}}$ 残余松弛单一项即占 `0.016401`（$> 1.6\%$）；若对 $\int_{P_5^{\mathrm{core}}}(-U_{\tilde{\beta}})\,d\Pi_5$ 采用更紧的凸上包络并联合微调 $\tilde{\beta}_3$，有望立即将对偶上界压至 $\approx 0.0475\text{--}0.0478$。
2. **超 GRH 连续原问题下界（$\theta > \frac{1}{2} + \delta_0$）**：在 $\theta > b$ 后，大部反演不再与 $\mathcal{V}_\theta$ 完全解耦；构造连续 $\mathrm{PD}(1)$ 超 GRH 骗子密度仍开放。
3. **二元哥德巴赫 `1+1` 算术障碍**：本文所有结果均精确刻画 Harman 替代筛在 $\mathrm{PD}(1)$ / `Ewens(L)` 信息论模型中的相变位置。突破固定偶数整数二元哥德巴赫猜想 `1+1` 的奇偶壁垒，仍需超越 $N^{1/2}$ 附近双线性二类范围的非筛算术突破。
