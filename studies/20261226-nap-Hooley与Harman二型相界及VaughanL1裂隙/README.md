# Hooley 扭转与 Harman 二型信息论相界及 Vaughan $L^1$ 裂隙（SV-112）

2026-12-26 · 作者 `nap` · [独立复现与零间隙区间验算脚本](verify.py)

**整数二元哥德巴赫猜想（$1+1$）尚未证明，逐偶数筛法奇偶壁垒（$w_- = 1 - \lambda\otimes\lambda$）尚未打破。** 本文全部 $\mathrm{PD}(1)$ 连续筛模型与有限 $\mathrm{Ewens}(L)$ 分拆模型结果均属于筛信息论空间中的精确相界定理，与固定偶数 $N$ 上的真素数转移保持严格区分 `[N]`。

> **2026 年学术基准口径 `[N]`：** 经典黎曼猜想（RH）与 $\mathrm{GL}(1)$ 狄利克雷广义黎曼猜想（GRH）已由 Levent Alpöge 于 2026 年 11 月以 Lean 4 形式化证明并通过 Lean FRO 机械验真（期刊同行评审进行中），本文将一型分布水平 $\theta = 1/2$ 视为已证基准；整数上的 $N$-平均普通 Chowla 猜想（$k = 2$ 及基于 Dirichlet GRH 的任意阶 $k \ge 3$）已有公开预印本与形式化结果；Wren Aquila（`hexagon:2611.00798v1`，2026 年 11 月）系**未经同行评审**的 Hexagon 预印本，本文直接对照其原文中的小因子二型模型与阶梯角点展开独立核验。
>
> **认识论标签：** `[T]` 严格解析或组合证明 · `[C]` 精确有理数（`Fraction`）或零蒙特卡洛、零采样盲区、严格外舍入区间认证 · `[X]` 已证结构障碍、天花板或反例证伪 · `[N]` 有限尺度实证或模型到真素数的转移边界。

---

## 核心结论总览

| 研究模块 | 本次严格证明与零间隙认证的结论 | 仍缺的步距 / 适用范围边界 |
| :--- | :--- | :--- |
| **§1.1–1.4 Model 2（小因子二型 $(0, \nu]$）** | 有理全 $k$ 对偶 $W_{\mathrm{M2},0}$ 经严格 $O(h^2)$ 区间认证压至 **$\nu > 0.109861$**（`0.116` 处 **`> +12.01%`**，为单行基线 $W_{\mathrm{all}}$ 的 4 倍）；移位 Bombieri–Möbius 叠加二阶有限差分给出严格 Aquila 角点 **`1/20 <= 0.32120 < 1/3`**、**`1/14 <= 0.24455 < 1/4`**、**`1/11 <= 0.17275`**；确定性五层原问题零间隙认证 **$\nu = 0.1000$**（$\inf f \ge +0.013137 > 0$，压缩 $\alpha = 0$ 未知窗至 `[0.1000, 0.109861]`）`[T]+[C]` | Model 2 连续筛模型结果；单锚二次提升障碍表明消除与 Aquila 阶梯间剩余 `0.072–0.121` 间隙需多锚联合关联 `[X]+[N]` |
| **§1.5 Model 1（中心二型 $[1/2-\nu, 1/2]$）** | 纯 $\mathcal{V}_z$ **零 Hooley** 全 $k$ 证书 $W_{\mathrm{break},\infty}^{(z,u_0)}$ 经 100% 确定性零 MC 认证击穿 $1/18$ 至 **$\nu = 0.05320$（`1/18.80`）**；单射修复后（`t_hi = 1/6`）五层原问题加分支定界认证 **$\nu = 0.0280$**（$f \ge +0.05103 > 0$）；$W_{\mathrm{BM}}^{(1-z)} \equiv \mathbf{1}_{P_1}$ 与联合 Model 1+2 区间曲线严格成立 `[T]+[C]` | 移位素数 $\{N-p\}$ 上尚无任何非平凡 $\nu > 0$ 二型渐近；纯 Model 1 的朴素截断在 $\mathcal{F}_z \cap \{P^->\delta\}$ 上按 $\Theta(\delta^{-2})$ 发散 `[X]+[N]` |
| **§2 Harman 信息论相曲线 $\delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(\theta)$** | 精确平坦高原在**半开区间** $[1/2-\delta_0, 1/2+\delta_0)$ 成立，精确闭式值 $\delta_{\mathrm{crit}}(1/3) = 1/6$、$\delta_{\mathrm{crit}}(2/5) = 1/10$；零间隙 $P_3 + P_5^{\mathrm{core}}$ 多项式原问题认证 **$\delta_0 \ge 0.0280$**（`TOTAL >= 1.002478 > 1`），证明 **Baker–Harman–Pintz (2001) 基本 MVT `[0.475, 0.525]`（$\delta = 0.0250$）在不拓宽时于 $\mathrm{PD}(1)$ 信息论不可能**；外舍入 4 步扣除 Harman 筛认证 **$\delta_0 \le 0.0535$**，夹逼 **$\delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(1/2) \in [0.0280, 0.0535]$**；超 GRH 线性粉碎 $\theta + 2\delta \ge 1 \implies m^* = M^* = 1$，且 $\theta = 9/10$ 处 4 步+JR 已认证 **`<= 0.0470 < 0.0500`** `[T]+[C]` | 右端点 $\theta = 1/2 + \delta_0$ 仅证 $\delta_{\mathrm{crit}}(1/2+\delta_0) \le \delta_0$（闭合右端需额外证明左连续性或 $\mathcal{F}(1/2,\delta_0)\neq\emptyset$）；$\delta_0 \in [0.0280, 0.0535]$ 精确值待进一步收窄 `[N]` |
| **§3 Vaughan $L^1$ 裂隙与扭转权反例** | 6 行自包含 Vaughan 劣弧下界 $\|S_\Lambda\|_{L^1(\mathfrak{m}(Q_0))} \ge \frac{1}{4\pi^2} N^{1/2}(1 - o(1))$（对一切 $Q_0 \le \frac{1}{4} N^{1/2}$）彻底阻断固定偶数圆法 $L^1 \times L^\infty$ 与 $L^2 \times L^2$ 路径；$\chi_M$-锁给出精确 `-100.000000%` 移位素数二型免疫；显式扭转权反例 $a_m = m^{it_0}, b_k = k^{it_0}$ 在 $y = x^{0.7755} > x^{3/4}$ 击穿任意有界权的短区间二型断言，将短区间二型严格限定于筛权 / Dirichlet 多项式权重 `[T]+[C]+[X]` | 固定偶数二元哥德巴赫停留在 $\delta = 0$（位于奇偶锁死区 $[0, 0.0280)$ 内部）；跨过 $L^1$ 裂隙需要超越序列盲圆法的新算术机制 `[X]` |

---

## §0. 记号与约定（Notation and Conventions）

| 符号 | 含义与约定 | 章节 |
| :--- | :--- | :---: |
| $\Delta, P_k, \Pi$（或 $\mu$） | 分拆单纯形 $\Delta = \bigsqcup_{k \ge 1} P_k$，$P_k = \{x_1 \ge \dots \ge x_k > 0 : \sum_{i=1}^k x_i = 1\}$；素数归一化 $\mathrm{PD}(1)$ 筛强度测度 $\Pi(P_1) = 1$，$d\Pi|_{P_k} = \frac{1}{k!}\frac{dx_1\cdots dx_{k-1}}{x_1\cdots x_k}$（§1 与 §2 中 $\mu \equiv \Pi$） | §§1–2 |
| $\mathrm{Ewens}(L), w(\pi)$ | 有限整数 $L$ 分拆上的 $\mathrm{Ewens}(1)$ 测度，$w(\pi) = \bigl(\prod_j j^{m_j} m_j!\bigr)^{-1}$，$w((L)) = 1/L$ | §§1–2 |
| $\lambda(\mathbf{x}),\, \mathcal{V}_\theta,\, \lambda\mathcal{V}_\alpha$ | Liouville 符号 $\lambda(\mathbf{x}) = (-1)^{|\mathbf{x}|}$；一型空间 $\mathcal{V}_\theta = \mathrm{span}\{\Phi_S : \sigma(S) \le \theta\}$（$\Phi_S(\pi) = \binom{\pi}{S}$）；Hooley 扭转空间 $\lambda\mathcal{V}_\alpha$（$\lambda f \in \mathcal{V}_\alpha^\perp$ 表示扭转 $\lambda$-相消水平 $\alpha$） | §§1–2 |
| $\omega(u), \omega_-(u), f_k(u)$ | 无号与带号 Buchstab 函数（$(u\omega(u))' = \omega(u-1)$，$(u\omega_-(u))' = -\omega_-(u-1)$，$\omega(\infty) = e^{-\gamma}$，$\omega_-(\infty) = 0$）；$k$-部粗糙密度 $u f_k(u) = \int_{k-1}^{u-1} f_{k-1}(s)\,ds$ | §§1–2 |
| $f_{\mathrm{lin}}(u), F_{\mathrm{lin}}(u)$ | Jurkat–Richert 线性筛下界/上界函数（表中与脚本均采用 $e^{-\gamma}$ 归一化形式） | §2 |
| **Model 2**（$\Omega_\nu$） | 小因子二型信息 $(0, \nu]$（Wren Aquila 原文模型）：在 $P^-(\mathbf{x}) := \min_i x_i \le \nu$ 上钉死 $f \equiv 1$，仅在 $\Omega_\nu := \{P^-(\mathbf{x}) > \nu\}$ 上自由 | §1 |
| **Model 1**（$\mathcal{F}_z$ / $\mathrm{Avoid}(\delta)$） | 中心 $1/2$ 双线性二型带 $[a, b] = [1/2-\delta, 1/2+\delta]$（§1 中记 $z = a = 1/2-\nu$）：在 $\mathrm{Hit}(\delta) := \{\pi \in \mathrm{comp} : \exists S \subset \pi,\, \sigma(S) \in [a, b]\}$ 上钉死 $f \equiv 1$，仅在 $\mathcal{F}_z \equiv \mathrm{Avoid}(\delta) \cup P_1$ 上自由 | §§1–2 |
| $T_3, Q_4, P_k^{\mathrm{out}}, P_k^{\mathrm{core}}$ | $T_3 := P_3 \cap \{x_i < 1/2\}$；$Q_4 := P_4 \cap \{x_i < 1/2\}$；$P_k^{\mathrm{out}} := P_k \cap \{x_1 > 1/2\}$；$P_k^{\mathrm{core}} := P_k \cap \{x_i < 1/2\}$；大部避集 $\mathrm{Big}(\delta) := \{x_1 > 1/2+\delta\}$ | §§1–2 |
| $N_m(\mathbf{x}), m_i, t_i$ | $N_m := \#\{S \subset \mathbf{x} : |S| = m,\, \sigma(S) < 1/2\}$；$m_i := \#\{j \neq i : x_i + x_j < 1/2\}$；$t_i := \#\{\{j, \ell\} \not\ni i : x_i + x_j + x_\ell < 1/2\}$ | §1 |
| $\mathcal{F}_{\mathrm{Harman}}(\theta, \delta), \delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(\theta)$ | 满足 $f \ge 0, f(P_1)=0, f-1 \in \mathcal{V}_\theta^\perp, f|_{\mathrm{Hit}(\delta)}\equiv 1$ 的无素数密度族；临界半宽 $\delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(\theta) := \inf\{\delta : \mathcal{F}_{\mathrm{Harman}}(\theta, \delta) = \emptyset\}$，$\delta_0 := \delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(1/2)$ | §2 |
| $S_{\mathbb{P}}(\alpha), S_\Lambda(\alpha), B_{M,K}(\alpha)$ | 素数与 von Mangoldt 指数和 $\sum_{n \le N} \mathbf{1}_{\mathbb{P}}(n) e(\alpha n)$、$\sum_{n \le N} \Lambda(n) e(\alpha n)$；双线性指数和 $\sum_{m\sim M, k\sim K} a_m b_k e(\alpha mk)$ | §§3–4 |
| $\mathfrak{M}(Q), \mathfrak{m}(Q)$ | 主弧 $\bigcup_{q \le Q,\, (a,q)=1} \{|\alpha - a/q| \le Q/(qN)\}$ 与劣弧 $[0,1) \setminus \mathfrak{M}(Q)$ | §§3–4 |
| $\chi_M, f_M$ | 素数 $M \equiv 3 \pmod 4$ 的实二次本原特征（$\chi_M(-1)=-1$）；$N=2M$ 上的零哥德巴赫替身 $f_M(n) = (1+\chi_M(n))\mathbf{1}_{\mathbb{P}\setminus\{M\}}(n)$ | §§3–4 |

---

## §1. 零蒙特卡洛 Hooley + 二型相界：Model 2 与 Model 1 的严格区间刻画

### 1.1 Model 1 与 Model 2 的模型辨析及窄 $1/3$-带连续生存 `[T]+[C]`

将一型水平 $\theta = 1/2$（对应 2026 年已证 $\mathrm{GL}(1)$ GRH）与 Hooley 扭转 $\lambda$-相消（$\lambda f \in \mathcal{V}_\alpha^\perp$）结合二型信息时，必须严格区分两种本质不同的二型假设：
- **Model 2（小因子二型 $(0, \nu]$）：** 假定对一切不超过 $x^\nu$ 的因子有二型渐近，在 $\mathrm{PD}(1)$ 中等价于 $f(\mathbf{x}) \equiv 1$ 只要 $P^-(\mathbf{x}) \le \nu$（仅 $\Omega_\nu = \{P^- > \nu\}$ 上自由）。直读 Wren Aquila（`hexagon:2611.00798v1`，未审预印本）摘要（*“Type II information for factors up to $x^\nu$”*，阶梯角点 `(1/30, 4/15)` 至 `(1/11, 1/10)` 及 $d = 1$ 时的 $\nu \ge 0.116$）确认，其研究对象正是 **Model 2**。
- **Model 1（中心 $1/2$ 双线性二型 $[1/2 - \nu, 1/2]$）：** 仅假定中段因子 $[x^{1/2-\nu}, x^{1/2+\nu}]$ 的二型渐近（等价于 $f \equiv 1$ 离开 $\mathcal{F}_z := \{\nexists S \subset \mathbf{x} : \sigma(S) \in [z, 1-z]\}$，$z = 1/2 - \nu$），容许任意多极小因子落在 $(0, 2\nu)$ 中。如下文定理 1.4 所示，在 Model 1 中即便**零 Hooley**也可强迫至 $\nu = 0.05320 < 1/18$，故 Aquila 的 `(1/11, 1/10)` 与 `(1/14, 1/8)` 角点在 Model 1 中根本不可能成立。

**窄 $1/3$-中心二型带的精确连续生存（消除有限 $L$ 假象 `[T]+[C]`）：** 对于一型 $\mathcal{V}_{1/2}$ + 全局奇偶平衡 $\alpha = 0$ + 中心在 $1/3$ 的二型带 $[a, b] \subset (0, 1/2)$（避集 $\mathcal{G}_{[a, b]} := \{\nexists S : \sigma(S) \in [a, b] \cup [1-b, 1-a]\}$），在有限 `Ewens(15)` `[5,5]` 与 `Ewens(18)` `[6,6]` 中观察到的单点翻转实为有限 $L$ 假象：精确对偶权 $W_0 = 9 A_1^{(1/2)} - 2 B_2^{(1/2)}$ 在 $P_5^{\mathrm{core}}$ 上取值 $6(m_3 - 1)$，至 `Ewens(21)` `[7,7]` 时 `(6,6,5,2,2)` 避开 `7, 14` 且 $m_3 \ge 2$，使无素数密度重新可行。在连续极限 $\mathrm{PD}(1)$ 中，只要 $\mu(T_3 \cap \mathcal{G}_{[a, b]}) \ge 1/2$，即可取 $h(1) = -1$、$T_3 \cap \mathcal{G}_{[a,b]}$ 上取常负值、$Q_4 \cap \mathcal{G}_{[a,b]}$ 上取零溢出盒 $B_\eta^* = \{(1/2-t_1, 1/2-t_2, t_1+t_2-x_4, x_4) : \eta < x_4 < t_2 < t_1 < \varepsilon\}$（满足 $m_{(x_1,x_2,x_3,x_4)} \equiv (1,1,1,3)$ 故在 $x \ge \varepsilon$ 上零溢出），由 $|S|=2, 1$ 约束唯一导出有界四层无素数密度 $f = 1 + h > 0$。对 $[1/3-\delta, 1/3+\delta]$，精确定积分给出临界半宽
$$d_3 = \mathbf{0.03843980} \qquad (\text{全带宽 } 2 d_3 = \mathbf{0.07687960}),$$
严格证伪了“零宽 $1/3$-点二型即可打破奇偶”的有限 $L$ 错觉（[verify.py](verify.py) 套件 2C 实证）。

### 1.2 Model 2，$\alpha = 0$ 全 $k$ 有理对偶突破（定理 1.1）`[T]+[C]`

首先，单行权 $W_{\mathrm{all}}(\mathbf{x}) := 2 - \lambda(\mathbf{x}) - \sum_{\emptyset \neq S,\, \sigma(S) < 1/2} 1 \in \mathcal{V}_{1/2} + \mathbb{R}\lambda$ 由互补配对给出 $W_{\mathrm{all}}|_{P_k} \equiv 3 - (-1)^k - 2^{k-1}$ 几乎处处成立，已可在 $\nu > 0.115122$ 强迫正密度素数（在 Aquila `0.116` 处给出 `+2.98%`）。进一步调节 $\lambda$-权并叠加截断二次势 $G_\phi^{(2)} \in \mathcal{V}_{1/2}$，可得到严格突破 `0.110` 的全 $k$ 有理证书：

**定理 1.1（Model 2，$\alpha = 0$ 全 $k$ 有理对偶证书 $W_{\mathrm{M2},0}$ `[T]+[C]`）：**
取精确有理参数 $b = \frac{7}{25}$，$c_3 = -\frac{1}{10}$，$r = \frac{1}{2}$，$c_{\mathrm{step}} = \frac{59}{300}$，$\tau = \frac{1}{5}$，定义
$$W_{\mathrm{M2},0}(\mathbf{x}) := (1 - b) - b\lambda(\mathbf{x}) - (1 - 2b)N_1(\mathbf{x}) + (1 - 4b)N_2(\mathbf{x}) + c_3 N_3(\mathbf{x}) - r \sum_{m \ge 4} N_m(\mathbf{x}) + c_{\mathrm{step}} \sum_{x_i < 1/5} (m_i - 1).$$
则：
1. *(成员性与全 $\Delta$ 几乎处处非正性)* $\sum_{x_i < 1/5} (m_i - 1) = \sum_{x_i+x_j<1/2}(\mathbf{1}_{x_i<1/5}+\mathbf{1}_{x_j<1/5}) - \sum_{x_i<1/5} 1 \in \mathcal{V}_{1/2}$，故 $W_{\mathrm{M2},0} \in \mathcal{V}_{1/2} + \mathbb{R}\lambda$。$W_{\mathrm{M2},0}(1) = +1$，且对**一切 $k \ge 2$** 在 $P_k$ 上几乎处处满足 $W_{\mathrm{M2},0}(\mathbf{x}) \le 0$（无需任何 $P^- > \nu$ 截断）。
   - **反审精化（零测超平面与 $P_5^{\mathrm{core}}$ 紧界）：**（a）在零测边界超平面 $\mathbf{x} = (1/6,\dots,1/6)$（对应离散 `Ewens(24)` 的 `(4,4,4,4,4,4)`）上，若采用严格不等式 `< 1/2`，则 $N_3$ 退化为 `0` 而使 $W_{\mathrm{M2},0}$ 跳升至 **`+0.7200 > 0`**；在 $\sigma(S) = 1/2$ 处赋对称半权 `1/2` 即可在包含离散 `Ewens(24)` 在内的所有点处恢复 $N_3 = 10$ 与 $W_{\mathrm{M2},0} = \mathbf{-0.2800 < 0}$。（b）在 $P_5^{\mathrm{core}}$ 上，任何 $m_3 \ge 1$ 个和 $> 1/2$ 的无匹配偶对必含至少一个 $> 1/4 > 1/5$ 的部，故 $G_\phi^{(2)} \le (12 - m_3) c_{\mathrm{step}}$；精算各 $m_3 = 0..4$ 得真实紧上界位于 $m_3 = 0$ 处的 **$-\frac{1}{25} = -0.0400$**，而 $m_3 = 2$ 处严格为 **$-\frac{59}{150} = -0.3933$**（优于此前粗略估计的 `0`）。对 $k \ge 10$，$W_{\mathrm{M2},0} \le 1 - b - b(-1)^k + \frac{1}{2} - 2^{k-2} + \frac{3}{50}k + \frac{19}{50}\binom{k}{2} + \frac{2}{5}\binom{k}{3} + \frac{59}{300}k(k-2) \le -173 < 0$ 且严格递减。
2. *(零 MC 严格 $O(h^2)$ 外舍入区间强迫界)* 将二维 $G_\phi^{(2)}$ 积分经 $s = x + y$ 精确化归为一维核 $K(s) = \frac{2}{s}\ln\frac{s-\nu}{\nu}$（$s \in [2\nu, 0.2+\nu]$）与严格递减核 $\frac{1}{s}\ln\frac{0.2(s-\nu)}{\nu(s-0.2)}$（$s \in [0.2+\nu, 0.5]$），配合 $O(h^2)$ 外舍入 Buchstab 区间引擎（`spu = 1600`，$\omega(10)$ 区间宽 `1.63e-8`），在 Model 2（$\theta = 1/2, \alpha = 0$）下零蒙特卡洛认证：
   - **$\nu = 0.109861$**：$\mathbb{E}_{\Omega_\nu}[W_{\mathrm{M2},0}] \in [\mathbf{+0.000169},\; +0.000706] > 0$（严格强迫正密度素数）；
   - **$\nu = 0.110000$**：$f(1) \ge \mathbf{+0.003086}$（**`> +0.31%`** 素数定理主项）；
   - **$\nu = 0.116000$（Aquila 阈值）**：$f(1) \ge \mathbf{+0.120177}$（**`> +12.01%`**，较单行 $W_{\mathrm{all}}$ 的 `+2.98%` 提升 **4 倍**）。$\square$

### 1.3 Model 2，$\alpha > 0$ 移位 Bombieri–Möbius、有限差分塌缩与单锚障碍（定理 1.2）`[T]+[C]+[X]`

这里 $\alpha \in [0, 1/2)$ 是 Hooley 扭转分布水平（$\lambda f \in \mathcal{V}_\alpha^\perp$），满足对一切 $\sigma(T) \le \alpha < 1$ 有 $\int_{\mathbf{x} \supset T} \lambda(\mathbf{x})\,d\mu = 0$，故任何 $W \in \mathcal{V}_{1/2} + \lambda\mathcal{V}_\alpha$ 在 $\Omega_\nu$ 上精确保持 $\int_{\Omega_\nu} W f\,d\mu = \int_{\Omega_\nu} W\,d\mu$。

**定理 1.2（移位 Bombieri–Möbius、二阶有限差分塌缩与单锚障碍 `[T]+[C]+[X]`）：**
1. *(移位 Bombieri–Möbius 证书 $W_{\mathrm{shift}}^{(\alpha,\beta)}$)* 对任意 $\alpha \in [0, 1/2)$ 与 $\beta \in [\alpha, 1/2]$，由 Bombieri–Möbius 恒等式 $W_{\mathrm{BM}}^{(1-\beta)} \equiv \mathbf{1}_{P_1}$ 经补集置换 $U = \mathbf{x}\setminus S$ 得
   $$W_{\mathrm{shift}}^{(\alpha,\beta)}(\mathbf{x}) := \sum_{\sigma(S) < 1/2} (-1)^{|S|}\bigl(1 - \beta - \sigma(S)\bigr) - \lambda(\mathbf{x})\sum_{\sigma(T) \le \alpha} (-1)^{|T|}\bigl(\beta - \sigma(T)\bigr) - \sum_{\alpha < \sigma(T) < 1/2} |\beta - \sigma(T)| \in \mathcal{V}_{1/2} + \lambda\mathcal{V}_\alpha,$$
   在全 $\Delta$ 上逐点等于 $\mathbf{1}_{P_1}(\mathbf{x}) - 2\sum_{\alpha<\sigma(T)<\beta,\, |\mathbf{x}\setminus T|\text{ 奇}}(\beta-\sigma(T)) - 2\sum_{\beta<\sigma(U)<1/2,\, |\mathbf{x}\setminus U|\text{ 偶}}(\sigma(U)-\beta) \le \mathbf{1}_{P_1}(\mathbf{x})$。取中点 $\beta = \frac{\alpha + 1/2}{2}$ 使罚积分减半，渐近边界斜率由未移位 $W_{\mathrm{miracle}}^{(\alpha)}$ 的 $\sqrt{2} e^\gamma \approx 2.51882$ 提升 $\sqrt{2}$ 倍至 **$2 e^\gamma \approx 3.56214$**：
   $$\alpha_{\mathrm{shift}}(\nu) = \frac{1}{2} - 2 e^\gamma \nu + o(\nu).$$
   严格 $O(h^2)$ 外舍入区间认证给出四角界：`1/30 <= 0.38132`，`1/20 <= 0.32198`，`1/14 <= 0.24566`，`1/11 <= 0.17428`。
2. *(二阶有限差分塌缩 $W_{\mathrm{shift, FD}}^{(\alpha,\beta,\gamma)}$)* 任取截断 $\gamma \in (\nu, (1/2 - \alpha)/3)$，将每个 $T = B \sqcup A$ 分解为 $B \subset \mathbf{x}_{>\gamma}$ 与 $A \subset S_{\le \gamma}$（$m = |S_{\le \gamma}|$）。对一切 $\alpha < \sigma(B) \le 1/2 - 3\gamma$，所有 $|A| \le 3$ 均满足 $\sigma(B) + \sigma(A) < 1/2$，展开 $\frac{(m-1)(m-2)}{2} = \sum_{|A|\le 2}(-1)^{|A|}$ 与 $(m-2)^2 \sum_{y \in S_{\le\gamma}} y = \sum_{|A|=1}\sigma(A) - \sum_{|A|=2}\sigma(A) + 2\sum_{|A|=3}\sigma(A)$ 确认纯 $\mathcal{V}_{1/2}$ 界
   $$H_B^{(3)}(S_{\le\gamma}) := |\beta - \sigma(B)|\frac{(m-1)(m-2)}{2} + (m-2)^2 \sum_{y \in S_{\le\gamma}} y + \sum_{\substack{A \subset S_{\le\gamma},\, |A|\ge 3 \\ \sigma(B)+\sigma(A) < 1/2}} |\beta - \sigma(B) - \sigma(A)| \;\ge\; |Q_B(S_{\le\gamma})|$$
   将 $m = 1$ 塌缩为 $y_1$、$m = 2$ 精确塌缩为 `0`（跨 $m = 1..6$ 对抗验算 $\max W_{\mathrm{shift, FD}} = +2.78 \times 10^{-17} \le 0$）。对二维/三维 Palm 项 $g_1, g_2, g_3$ 采用**严格外舍入区间网格**（消除 $y = \beta - s_B$ 折点误差与非外舍入中点），认证三处严格 Aquila 角点：
   - **`nu = 1/20`**：**$\alpha \le 0.32120 < 1/3$**（`LB = +0.00077 > 0`），
   - **`nu = 1/14`**：**$\alpha \le 0.24455 < 1/4$**（`LB = +0.00081 > 0`），
   - **`nu = 1/11`**：**$\alpha \le 0.17275$**（`LB = +0.00084 > 0`，将与 Aquila `1/10` 的差距压减 **57%**）。
3. *(单锚二次奇偶提升障碍 `[X]`)* 任何单锚二次奇偶提升片在渐近 Poisson 极限（强度 $L = \ln(t/\mathrm{lo})$）下的 Palm 期望恒满足
   $$\mathbb{E}_{\mathrm{Poiss}(L)}\!\left[-\frac{1}{2} + r - \binom{r}{2}\right] \;\equiv\; -\frac{1}{2}(L - 1)^2 \;\le\; 0,$$
   证明进一步缩小与 Aquila 阶梯之间的残余间隙（`0.072–0.121`）必须借助跨层多锚联合关联。$\square$

### 1.4 Model 2，$\alpha = 0$ 五层原问题零间隙认证与 `VOLT5` 审计（定理 1.3）`[T]+[C]+[X]`

**定理 1.3（Model 2 五层原问题零间隙生存至 $\nu = 0.1000$ 与失效墙 `[T]+[C]`）：**
对任意 $\nu \le \mathbf{0.1000}$（`1/10`），存在显式有界五层（$k \le 5$）无素数密度 $f = 1 + h \ge 0$（$f(1) = 0$）满足 $f - 1 \in \mathcal{V}_{1/2}^\perp$、$\mathbb{E}[\lambda f] = 0$ 且在 $\Omega_\nu$ 外 $f \equiv 1$。这击穿了四层粗糙壁垒 $\alpha_{\max}^{(4)} = 0.096664$，将 Model 2 在 $\alpha = 0$ 处的未知区间压缩 **47%** 至 **`[0.1000, 0.109861]`**。

*构造与零间隙确定性证明（含两项反审修复）：* 在 $P_5^{\mathrm{out}}$ 与 $k \ge 6$ 上设 $h \equiv 0$；设 $h(1) = -1$，$Q_4 \cap \Omega_\nu$ 上 $h \equiv -1$，$P_5^{\mathrm{core}} \cap \{m_3 = j\} \cap \Omega_\nu$ 上 $h \equiv -c_{5,j}$（$j \in \{0, 1\}$，$m_3 \ge 2$ 上为 `0`），$T_3 \cap \Omega_\nu$ 上 $h \equiv -c_3$；由 $|S| = 3, 2, 1$ 约束唯一确定 $h(P_4^{\mathrm{out}}) \ge 0$、$h(P_3^{\mathrm{out}}) \ge 0$ 与 $h(P_2)$。对 $P_5^{\mathrm{core}}$ 在 $P_2$ 上的容斥系数 $(1 - m_x + t_x)$ 恒为 $-3$（$m_3 = 0$）与 $-2$（$m_3 = 1$）。全局守恒由 $3 - 6\mu(Q_4 \cap \Omega_\nu) - 12 c_{5,0} M_0 - 6 c_{5,1} M_1 = 0$ 与 $2 c_3 \mu(T_3 \cap \Omega_\nu) = 1 + 6 c_{5,0} M_0 + 4 c_{5,1} M_1$ 给出（$M_j := \mu(P_5^{\mathrm{core}} \cap \{m_3 = j\} \cap \Omega_\nu)$）。
- **100% 确定性零间隙认证：** 将 $P_5^{\mathrm{core}}(x) \cap \{m_3 \in \{0, 1\}\}$ 按有序变量 $u_1 \ge u_2 \ge u_3 \ge u_4 \ge \nu$ 拆分为无重叠多胞体，于 $\nu = 0.1000$ 算得 6 位确定性参数 **`M0 = 0.010951`**、**`M1 = 0.033082`**、**`c50 = 1.0000`**、**`c51 = 0.2943`**、**`c3 = 0.92063`**（$|S|=0$ 与 $\mathbb{E}[\lambda h] = 0$ 残差 `< 1e-12`）。**反审修复了边界采样盲区与反向舍入：** $h(1-x, x)$ 朝左端点 $x \to 0.1000^+$ 严格下降，真实全局极小值为 $f(0.9, 0.1^+) = +0.01529$；经尺度变换 $u_i = (1-x) v_i$ 使所有积分限关于 $R = 1 - x$ 单调，在 390 个网格单元上采用保守方向参数界（下界 `c3_lo`、上界 `c51_hi`）覆盖**全部 $x \in (0.1000, 0.5000)$**，严格认证
  $$\inf_{x \in (0.1000,\, 0.5000)} f(1 - x, x) \;\ge\; \mathbf{+0.013137} \;>\; 0.$$
  同法于 $\nu = 0.1005$ 给出 $f(0.8995, 0.1005^+) = \mathbf{-0.00464 < 0}$，精确锁定五层失效墙 $\nu \approx 0.10038$。此外，确定性 `VOLT5` $P_4$ 网格审计确认对角点 $\nu = \alpha = 0.050$ 通过（`f_min = +0.0291 > 0`），而 $\delta = 0.060$ 在 $P_4$ 失效（`-0.1082 < 0`）。$\square$

#### 表 1.1：Model 2（小因子二型 $(0, \nu]$）完整严格区间相界总表（对照 Wren Aquila `hexagon:2611.00798v1`）`[T]+[C]`

| 二型水平 $\nu$ | 无条件原问题生存（下界） | Aquila 阶梯下界（未审） | 严格区间 $W_{\mathrm{shift}}$ 上界 | 严格区间 $W_{\mathrm{shift, FD}}$ / $W_{\mathrm{M2},0}$ 上界 |
| ---: | :--- | :--- | :---: | :---: |
| `0` | $\alpha < 1/2$（纯奇间隙 $f_m$）`[T]` | — | $\alpha \ge 1/2$（$W_{\mathrm{BM}}$） | **$\alpha \ge 1/2$（精确无间隙）** |
| **`1/30`** (`0.0333`) | — | $\alpha < 4/15 = 0.26667$ | **`<= 0.38132`** | **`<= 0.38132`** |
| **`1/20`** (`0.0500`) | `VOLT5` `(0.05, 0.05)`（`+0.0291`） | $\alpha < 1/5 = 0.20000$ | `<= 0.32198` | **`<= 0.32120 < 1/3`**（`LB=+0.00077`） |
| **`1/14`** (`0.0714`) | — | $\alpha < 1/8 = 0.12500$ | `<= 0.24566` | **`<= 0.24455 < 1/4`**（`LB=+0.00081`） |
| **`1/11`** (`0.0909`) | — | $\alpha < 1/10 = 0.10000$ | `<= 0.17428` | **`<= 0.17275`**（`LB=+0.00084`） |
| **`1/10`** (`0.1000`) | **五层 $\alpha = 0$ 零间隙生存（`f >= +0.013137`）** | — | — | 未知 $\alpha = 0$ 窗 `[0.1000, 0.109861]` |
| **`0.109861`** | — | — | — | **$\alpha \ge 0$（$W_{\mathrm{M2},0}$，`LB=+0.000169`）** |
| `0.1160` | — | $\alpha \ge 0$（$d=1$） | — | **`> +12.01%` 素数定理主项** |

### 1.5 Model 1（中心二型 $[1/2-\nu, 1/2]$）零 Hooley 对偶、五层原问题与联合曲线（定理 1.4–1.6）`[T]+[C]+[X]`

**定理 1.4（Model 1 纯 $\mathcal{V}_z$ 零 Hooley 全 $k$ 对偶击穿 $1/18$ 至 $\nu = 0.05320$ `[T]+[C]`）：**
对任意 $\nu \in (0, 1/14)$，设 $z = 1/2 - \nu$，$u_0 = \frac{1 + 18\nu}{7}$，$c = \frac{3}{5(2/5 - u_0)}$，定义纯 $\mathcal{V}_z$（**零 Hooley**）权
$$W_{\mathrm{break},\infty}^{(z, u_0)}(\mathbf{x}) := W_{\mathrm{step}}^{(z)}(\mathbf{x}) - c \sum_{\substack{B = \{x_i, x_j\} \subset \mathbf{x}_{> 2\nu} \\ S' \subset \mathbf{x}_{\le 2\nu},\; \sigma(B \sqcup S') < z}} (-1)^{|S'|}(x_i + x_j - u_0)_+ \;-\; 2 \sum_{\substack{B \subset \mathbf{x}_{> 2\nu},\; |B| \ge 4 \text{ 偶} \\ S' \subset \mathbf{x}_{\le 2\nu},\; \sigma(B \sqcup S') < z}} (-1)^{|S'|} \;\in\; \mathcal{V}_z.$$
1. **小部解耦与全 $k$ 非正性：** 在 $\mathcal{F}_z$ 上，只要存在 $\le 2\nu$ 的小部，小部子集和无法跨越 $[z, 1-z]$，交替和 $(1-1)^{|\mathbf{x}_{\le 2\nu}|} = 0$ 迫使 $W_{\mathrm{break},\infty}^{(z, u_0)} \equiv 0$。当 $P^-(\mathbf{x}) > 2\nu$ 时：偶数 $k$ 上 $W_{\mathrm{step}}^{(z)} \equiv 0$；$k = 5$ 上按凸函数 $(u - u_0)_+$ 的 Jensen 不等式在 $m_3 \in \{0, 1, 2\}$ 均得 $\le 0$；对**一切奇数 $k \ge 7$**，因为 $\mathcal{F}_z$ 上互补配对恒满足 $1 + \sum_{m=1}^{k-1} N_m = 2^{k-1}$（即便 $N_4 = 0$ 亦成立，如 $(1/7)^7$ 有 $1+7+21+35=64$），减去 $2\sum_{m \ge 4\text{ 偶}} N_m$ 将全部 $|B| \ge 3$ 项变为 $-1$，恒有
   $$W_{\mathrm{break},\infty}^{(z, u_0)}(\mathbf{x}) \;\le\; 2 + 2 N_2 - 2^{k-1} \;\le\; 2 + k(k - 1) - 2^{k-1} \;\le\; -20 \;<\; 0.$$
2. **反审修复与 100% 确定性零 MC 认证：** 必须完整计入 $P_5^{\mathrm{out}} \cap \mathcal{F}_z$ 上的 $-2 N_4$ 项（当 $\nu < 1/18$ 时 $P_5^{\mathrm{out}} \cap \mathcal{F}_z$ 确有 $N_4 = 1$：例如 $\nu = 0.0533$ 时见证点 `(0.56, 0.11, 0.11, 0.11, 0.11)` 满足 $4 \times 0.11 = 0.44 < z = 0.4467$，漏计将遗失 $-7.07 \times 10^{-6}$），同时分段处理 `eP4` 内折点，并以确定性四维积分（$P_5^{\mathrm{core}}$）、精确 $P_5^{\mathrm{out}}$ 界、$\mathcal{F}_z$-受限四余因子分解（$P_6$）、$x_1+x_2+x_3 \lessgtr z$ 分案（$P_7$）及粗糙测度界（$P_8, P_9$）彻底替代易在 $P_8, P_9$ 零命中的蒙特卡洛估计。确定性零 MC 严格认证：
   - $\nu = 1/18$：`+0.08697 > 0`；
   - **$\nu = 0.05330$（`1/18.76`）**：**`+0.00575 > 0`**；
   - **$\nu = 0.05320 < 1/18$（`1/18.80`）**：**`+0.00191 > 0`**（纯 $\mathcal{V}_z$ 零 Hooley 强迫界进一步突破至 `1/18.80`！）。$\square$

**定理 1.5（Model 1 五层 $\alpha = 0$ 原问题零间隙生存至 $\nu = 0.0280$ — 含单射修复 `[T]+[C]`）：**
对任意 $\nu \le \mathbf{0.0280}$（`1/35.7`），存在有界五层（$k \le 5$）无素数密度 $f = 1 + h \ge 0$ 满足 $f-1 \in \mathcal{V}_{1/2}^\perp$、$\mathbb{E}[\lambda f] = 0$ 且在 $\mathcal{F}_{1/2-\nu}$ 外 $f \equiv 1$（击穿四层墙 $\nu_3^* = 0.024398$）。
- *构造与两项反审修复：* 设 $h(1) = -1$、$T_3(z)$ 上 $h \equiv -1$、$P_5^{\mathrm{core}} \cap \mathcal{F}_z \cap \{m_3 = 0\}$ 上取**正质量** $h \equiv +c_5 = \frac{1 - 2\mu(T_3(z))}{6\mu(P_{5,0})} > 0$（从而 $h(P_4^{\mathrm{out}}) \equiv 0$ 且 $h_{P_5}(P_2) \ge 0$，唯一负溢出在 $P_3^{\mathrm{out}}$），并在 $Q_4 \cap \mathcal{F}_z$ 的零溢出盒 $B_\eta^{\mathrm{M1}}$ 上取 $h \equiv -c_4(\eta)$ 平衡 $\mathbb{E}[\lambda h] = 0$。
  - **单射性修复：** 若将盒上界取作 `t_hi = 0.20`，则参数域有 **7.38%** 落入 $x_3 = t_1 + t_2 - x_4 \ge x_1$ 的三对一非单射重叠区（显式碰撞见证：$(0.19, 0.18, 0.001)$ 与 $(0.18, 0.131, 0.001)$ 均映至同一分拆 `{0.001, 0.310, 0.320, 0.369}`）。收缩为严格单射上界 **`t_hi = 1/6`** 后，恒有 $x_3 < 1/3 < 1/2 - t_1 = x_1 < x_2$（**`0.00%` 重叠**）；在 $\nu = 0.0280, \eta = 10^{-7}$ 处得 `c4 = 0.23229 < 1`，且由 $I_B(x_4)$ 单调增严格给出 $|h_{Q_4}(P_2)| \le 2 c_4 I_B(\nu/2) = \mathbf{0.09379 \ll 1}$。
  - **零间隙分支定界：** 尺度变换 $u_i = (1-x-y) v_i$ 消去 $(1-x-y)$，精细确定性积分得 $\mu(P_{5,0}) = 0.00328485$（`c5 = 3.22939`），自适应分支定界覆盖整个三角形 $\{a \le x \le y,\, x+y \le z\}$ 零采样盲区认证
    $$\sup_{(x,y) \in P_3^{\mathrm{out}} \cap \mathcal{F}_z} |h(P_3^{\mathrm{out}})| \;\le\; \mathbf{0.948974} \;<\; 1 \qquad \bigl(f \;\ge\; \mathbf{+0.05103} \;>\; 0\bigr). \quad \square$$

**定理 1.6（Model 1 精确恒等式、$\Theta(\delta^{-2})$ 发散率与联合 Model 1+2 曲线 `[T]+[C]+[X]`）：**
1. 在 $\mathcal{F}_z$ 上 $W_{\mathrm{BM}}^{(1-z)}(\mathbf{x}) = \sum_{\sigma(S)<z}(-1)^{|S|}(1-z-\sigma(S)) - \lambda(\mathbf{x})\sum_{\sigma(T)<z}(-1)^{|T|}(z-\sigma(T)) \equiv \mathbf{1}_{P_1}(\mathbf{x})$（实测最大误差 `3.3e-16`），一步导出 $\alpha + \nu \ge 1/2$ 精确恢复线。
2. 在 $\mathcal{F}_z \cap \{P^- > \delta\}$ 上，仅子集 $\{x_1 > 1-z\}$ 对未解耦截断罚和的贡献即达 $\Theta(\delta^{-2})$（修正旧估 $O(\delta^{-1})$），说明纯 Model 1 中 $\alpha > 0$ 的连续下推必须在 $\lambda\mathcal{V}_\alpha$ 内实施小部解耦 `[X]`。
3. 在联合 Model 1 + Model 2 区域 $\mathcal{F}_{1/2-\nu_1} \cap \Omega_{\nu_2}$ 上，因罚项非负且单调性 $\mathbb{E}_{\mathcal{F}_z \cap \Omega_{\nu_2}}[\text{Penalty}] \le \mathbb{E}_{\Omega_{\nu_2}}[\text{Penalty}]$ 成立，$W_{\mathrm{shift}}^{(\alpha,\beta)}$ 积分上限缩至 $z = 1/2 - \nu_1$，由严格 $O(h^2)$ 区间引擎认证联合边界 $\alpha_{\mathrm{joint}}(\nu_1, \nu_2) \lesssim (1/2 - \nu_1) - 2 e^\gamma \nu_2$：`(0.02, 1/30) <= 0.36135`，`(0.03, 1/20) <= 0.29200`，`(0.04, 1/14) <= 0.20575`。$\square$

---

## §2. Harman 替代筛信息论相曲线 $\delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(\theta)$ 与外舍入 Buchstab 迭代筛

本节面向一般一型水平 $\theta \in (0, 1)$ 与中心二型带 $[a, b] = [1/2-\delta, 1/2+\delta]$（即 Model 1 在任意 $\theta$ 下的完整 Harman 架构），精确刻画信息论临界曲线 $\delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(\theta)$。

### 2.1 逐点钉死、$\delta \ge 1/6$ 塌缩、$2\delta$-跳跃引理与 $2\delta$-光滑性引理（定理 2.1）`[T]`

**定理 2.1 `[T]`：** 设 $0 < \delta < 1/2$，$a = 1/2 - \delta$，$b = 1/2 + \delta$（当 $\delta = 0$ 时 $\Pi(\mathrm{Hit}(0)) = 0$，性质 (1) 在 $\mathrm{PD}(1)$ 中平凡成立）。
1. *(精确逐点钉死)* 非负可测密度 $f$ 满足一切有界双线性检验 $\mathbb{E}_\Pi[(f-1)\sum_{\sigma(S)\in[a,b]} a(S) b(\pi\setminus S)] = 0$ **当且仅当**在 $\mathrm{Hit}(\delta)$ 上 $\Pi$-几乎处处 $f(\pi) = 1$（由乘积推前测度与 $\Pi|_{\mathrm{Hit}(\delta)}$ 互绝对连续且 Radon–Nikodym 导数为有限正重数 $\#\{S \subset \pi : \sigma(S) \in [a,b]\} \ge 1$）。
2. *(大部塌缩)* 当 $\delta \ge 1/6$ 时，若 $\pi \in \mathrm{Avoid}(\delta)$ 满足 $x_1 \le b$，则首次跨越 $a$ 的前缀和满足 $x_m = s_m - s_{m-1} > 2\delta$ 且 $a > (m-1)x_m > 2(m-1)\delta \implies 3\delta < 1/2$，矛盾；故 $\mathrm{Avoid}(\delta) \equiv \mathrm{Big}(\delta) := \{x_1 > b\}$。
3. *($2\delta$-跳跃引理)* 令 $W_0(\pi) := \sum_{\sigma(S) \le a} (-1)^{|S|} \in \mathcal{V}_a$。对一切 $\pi \in \mathrm{Avoid}(\delta)$：若 $|\pi|$ 为偶数或 $x_{\min}(\pi) \le 2\delta$，则 $W_0(\pi) \equiv 0$。从而 $W_0$ 仅在所有部均 $> 2\delta$ 的奇数层 $P_{2m+1}$ 上非零，严格沿阶梯 $\delta < \frac{1}{2(2m+1)}$（$1/6, 1/10, 1/14, \dots$）依次开启（$W_0$ 中心值依序为 $-2, +6, -20$）。特别地，对 $\delta \in [1/10, 1/6)$，合数上仅 $P_3 \cap \{x_i < a\}$ 使 $W_0 = -2$，其余避集上恒为 `0`。
4. *($2\delta$-光滑性引理)* 凡满足 $x_1(\pi) \le 2\delta$ 的分拆，其前缀和步长不超过 $b - a = 2\delta$，必落入 $[a, b]$，故属于 $\mathrm{Hit}(\delta)$。$\square$

### 2.2 半开平坦高原与线性底边律（定理 2.2 — 含反审修复 #1）`[T]+[C]`

**定理 2.2（半开平坦高原、线性底边与精确闭式点 `[T]+[C]`）：**
1. *(平坦高原)* 对任意 $\delta \in (0, 1/2)$，任何满足 $\sigma(S) \in [a, b]$ 的一型除子仅出现在 $\mathrm{Hit}(\delta)$ 内（其上已有 $f - 1 \equiv 0$），故可行集 $\mathcal{F}_{\mathrm{Harman}}(\theta, \delta)$ 以及极值 $m_{\mathrm{Harman}}^*(\theta,\delta), M_{\mathrm{Harman}}^*(\theta,\delta)$ 在 $\theta \in [1/2-\delta, 1/2+\delta]$ 上**恒定不变**。
2. *(线性底边)* 当 $\theta < 1/2 - \delta$ 时，$U_{\theta,\delta} := \{(1-x, x) \in P_2 : \theta < x < a\}$ 的测度为 $\Pi(U_{\theta,\delta}) = \ln\frac{a(1-\theta)}{b\theta} > 0$，且避开 $[a,b]$ 与一切 $\le \theta$ 的非空真子集，故 $f = 1 - \mathbf{1}_{P_1} + \Pi(U_{\theta,\delta})^{-1}\mathbf{1}_{U_{\theta,\delta}} \in \mathcal{F}_{\mathrm{Harman}}(\theta,\delta)$，证得 $\delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(\theta) \ge \max(0, 1/2 - \theta)$。
3. *(半开高原与精确两支律 — 反审修复 #1)* 令 $\delta_0 := \delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(1/2)$，则
   $$\delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(\theta) \;\equiv\; \frac{1}{2} - \theta \quad \forall\,\theta \in \left(0,\, \frac{1}{2} - \delta_0\right], \qquad \delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(\theta) \;\equiv\; \delta_0 \quad \forall\,\theta \in \left[\frac{1}{2} - \delta_0,\, \frac{1}{2} + \delta_0\right),$$
   且在右端点满足 **$\delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(\frac{1}{2} + \delta_0) \le \delta_0$**。
   - **右端点不可盲目闭合的精确理由：** 在 $\theta = \frac{1}{2} + \delta_0$ 处，任取 $\delta < \delta_0$ 均有 $\theta > \frac{1}{2} + \delta$，落在该 $\delta$ 对应的高原 $[1/2-\delta, 1/2+\delta]$ 右侧之外，无法由高原恒定性继承可行性；离散 `Ewens(L)`（$L \le 12$）精确 LP 中共有 **7 组**参数在 $r = \mathrm{hi} + 1$ 处出现 $m^*$ 向上跳变（例如 $L = 9, d = 1$ 时 $r \in [3, 5]$ 恒为 `8/9` 而 $r = 6$ 跳至 `1`）。闭合右端点需要额外证明 $\mathcal{F}_{\mathrm{Harman}}(1/2, \delta_0) \neq \emptyset$ 或左连续性，本文如实保持半开区间陈述。
4. *(精确闭式阈值)* 对一切 $\theta \in (0, 1/3]$ 有 $\delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(\theta) \equiv \frac{1}{2} - \theta$ 且在 $\delta = \frac{1}{2} - \theta \ge \frac{1}{6}$ 处由 $W_0$ 强制 **$m^* = M^* = 1$**（特别地 **$\delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(1/3) = 1/6$**）；在 $\theta = 2/5$ 处 **$\delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(2/5) = 1/10$**，且跨过 `1/10` 时从 $m^* = 0$ 跳变至 $m^*(2/5, 1/10) \ge 1 - 2 I_3(1/10) \ge \mathbf{0.81386} > 0$。$\square$

### 2.3 零间隙 $P_3 + P_5^{\mathrm{core}}$ 多项式原问题 $\delta_0 \ge 0.0280$ 与 BHP (2001) 不可能性（定理 2.3）`[T]+[C]`

**定理 2.3（严格正下界 $\delta_0 \ge 0.0280$ 与 BHP 基本 MVT 不可能性 `[T]+[C]`）：**
在已证 GRH 水平 $\theta = 1/2$（以及整个半开高原 $[1/2-\delta_0, 1/2+\delta_0)$）上，任意微小 $\delta > 0$ **绝不能**打破奇偶壁垒：
1. *(初等 $P_3$ 下界)* 定义 $2 I_3(\delta) := 2\Pi(P_3 \cap \{x_i < a\}) = \frac{2}{3}\int_{2\delta}^{1/2-\delta}\frac{\ln\frac{1/2-\delta}{1/2+\delta-x}}{x(1-x)}\,dx$（$2 I_3(0) = \frac{\pi^2}{6}$），其唯一根位于 $\delta_* \in [0.02435, 0.02445]$（精确值 `0.02439797`；外舍入认证 `2*I_3(0.02435) > 1`、`2*I_3(0.02445) < 1`），由此已得三层生存下界 $\delta_0 \ge \delta_*$。
2. *($P_3 + P_5^{\mathrm{core}}$ 精确多项式突破 $\delta_0 \ge 0.0280 > \delta_*$)* 令 $P_5^{\mathrm{core}}(\delta) := \{(x_1,\dots,x_5) \in P_5 : x_i > 2\delta,\; x_i + x_j < a\}$（其上所有 $|S| \ge 3$ 均满足 $\sigma(S) > b$，且 $W_0 \equiv +6$）。取 $h(1) = -1$、$P_3 \cap \{x_i < a\}$ 上 $h = -1$，并在 $P_5^{\mathrm{core}}(\delta)$ 上取多项式密度 $h(\pi) = +u_5(\pi) := C \prod_{i=1}^5 x_i \ge 0$。因在 $x + y < a$ 上恒有 $b - x - y > 2\delta$，对应的 $P_3 \cap \mathrm{Big}(\delta)$ 偶补偿项 $h(1-x-y, x, y) = -v_3(x, y)$ 精确塌缩为闭式二次六边形面积：
   $$v_3(x, y) = C\,\frac{x y(1 - x - y)}{12}\,\mathcal{H}(S, D), \qquad D := \min(x, y) - 2\delta,\quad S := 2(x + y) - \frac{1}{2} - 3\delta,$$
   $$\mathcal{H}(S, D) := \mathbf{1}_{D > 0}\Bigl[S_+^2 - 3(S - D)_+^2 + 3(S - 2D)_+^2 - (S - 3D)_+^2\Bigr]$$
   （由精确 `Fraction` Sutherland–Hodgman 多边形裁切 + Shoelace 面积公式在 100 组对抗点上逐点验证零误差）。选 $C := \bigl(\sup_{x+y<a} \frac{xy(1-x-y)}{12}\mathcal{H}(S,D)\bigr)^{-1}$ 保证 $v_3 \le 1$（$f \ge 0$）；在单部约束 $|S| = 1$ 上，每个五元组直接贡献 $+1$、经 4 个偶补偿贡献 $-4$（净 $-3$），故 $v_2(x) \ge 0$ 自动处处成立；全局归一化条件化为
   $$\mathrm{TOTAL}(\delta) \;:=\; 2 I_3(\delta) + \frac{C}{40}\iint_{x+y < a} \mathcal{H}(S, D)\,dx\,dy \;\ge\; 1.$$
   采用经边缘 ULP 守卫修复（`H_up` 中 `s <= dn(2.0*d)` 与峰值判断 `S_lo <= up(1.5*D_hi) and dn(1.5*D_hi) <= S_hi`）的严格 IEEE-754 外舍入零间隙区间认证（$N = 5000, M = 420$），在 **$\delta = 0.0280$** 处证得
   $$2 I_3(0.0280) \;\ge\; \mathbf{0.935959}, \qquad \mathrm{boost}_{P_5^{\mathrm{core}}}(0.0280) \;\ge\; \mathbf{0.066519}, \qquad \mathrm{TOTAL}(0.0280) \;\ge\; \mathbf{1.002478} \;>\; 1$$
   （该多项式族天花板约 $\delta \approx 0.02841$），严格认证 **$\delta_0 \ge 0.0280$**。
3. *(Baker–Harman–Pintz 2001 基本 MVT 不可能性推论)* 在短区间 $[x, x + x^{0.525}]$ 中，基本 Perron/MVT 提供的二型带为 $[1-\phi, \phi] = [0.475, 0.525]$（半宽 $\delta_{\mathrm{MVT}} = \mathbf{0.0250}$），且 $\theta = 0.525 \in [1/2 - 0.0280, 1/2 + 0.0280)$ 落入平坦高原内。因为 $\mathbf{0.0250 < 0.0280 \le \delta_0}$，定理 2.3 从信息论第一性原理证明：**在不拓宽二型区间的前提下，任何筛法架构都绝不可能仅凭一型 $\theta = 0.525$ 与基本 MVT 二型 $[0.475, 0.525]$ 在 $\mathrm{PD}(1)$ 中检出素数**——这正是 BHP (2001) 必须引入 Watt 四阶均值定理与三线性指数和把二型带拓宽至 $[0.40, 0.60]$（$\delta = 0.10$）的根本原因。$\square$

### 2.4 超 GRH 线性粉碎定理与分拆格 Möbius 对偶（定理 2.4）`[T]+[C]`

**定理 2.4（超 GRH 线性粉碎 $\theta + 2\delta \ge 1 \implies m^* = M^* = 1$ `[T]+[C]`）：**
凡满足 $\theta + 2\delta \ge 1$（即 $\delta \ge \frac{1-\theta}{2}$）的 $(\theta, \delta)$，任何匹配 $\mathcal{V}_\theta$ 且在 $\mathrm{Hit}(\delta)$ 上等于 `1` 的密度 $f$（**即便允许带号**，无需 $f \ge 0$）必满足 $f(1) \equiv 1$（$m_{\mathrm{Harman}}^* = M_{\mathrm{Harman}}^* = 1$），从而 $\delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(\theta) \le \frac{1-\theta}{2} \to 0^+$（$\theta \to 1^-$）。

*证明（含两项反审严密化修复）：* 令 $h = f - 1$，$B(\pi) = \{x \in \pi : x > 2\delta\}$，$K_{\max} = \lfloor \frac{1}{2\delta}\rfloor$。按 $|B(\pi)| = K_{\max}, \dots, 1$ 降归纳证 $h \equiv 0$ 于 $\mathrm{Avoid}(\delta)$：对有序分拆 $\pi \in \mathrm{Avoid}(\delta)$，唯一选取**典范跨越部** $x_{\mathrm{can}}(\pi) > 2\delta$（首次使前缀和越过 $[a, b]$ 的部），令 $D = \pi \setminus \{x_{\mathrm{can}}\}$，则 $\sigma(D) = 1 - x_{\mathrm{can}} < 1 - 2\delta \le \theta$。
- **修复 (a)（重部多重集二项式线性组合）：** 当 $D$ 含重部时，$\mathbf{1}_{D \subset \pi'}$ 并非 $\mathcal{V}_{1-2\delta}$ 中的线性元；应构造精确属于 $\mathcal{V}_{1-2\delta} \subseteq \mathcal{V}_\theta$ 的尘埃湮灭原子
  $$\widetilde{\Phi}_D^{\mathrm{dust}}(\pi') \;:=\; \sum_{\substack{T:\, \forall t \in T,\, t \le 2\delta \\ \sigma(D \cup T) \le 1 - 2\delta}} (-1)^{|T|} \binom{D \cup T}{D} \Phi_{D \cup T}(\pi') \;=\; \binom{\pi'}{D} \sum_{\substack{T \subset \pi'\setminus D,\; \forall t \in T,\, t \le 2\delta \\ \sigma(D) + \sigma(T) \le 1 - 2\delta}} (-1)^{|T|} \binom{\pi' \setminus D}{T}.$$
- **修复 (b)（连续 $\mathrm{PD}(1)$ 典范核与 $\varepsilon$-筛正则化）：** 在连续 $\mathrm{PD}(1)$ 中，将检验函数 $g(D)$ 支于使 $x = 1 - \sigma(D)$ 恰为 $D \cup \{x\}$ 之典范跨越部的区域（消除多跨越部重叠），并利用严格余量 $\sigma(D) < 1 - 2\delta \le \theta$ 对极小尘埃施加基本引理 $\varepsilon$-筛截断（$\varepsilon \to 0^+$）。凡含非空尘埃的 $\tau$ 均由 $(1-1)^{|\rho|} = 0$ 消去，仅剩单点 $\tau = (x_{\mathrm{can}})$ 迫使 $h(\pi) = 0$，最后由 $\widetilde{\Phi}_\emptyset^{\mathrm{dust}}$ 得 $h(1) = 0$。$\square$

- **精确有理 `Ewens(L)` 验证与分拆格 Möbius 对偶 `[C]`：** 对 `L = 6..14` 的全部 **39** 组 $(L, d)$ 精确 `Fraction` 秩检验确认在 $r_{\mathrm{shat}} = L - (\mathrm{hi} - \mathrm{lo} + 2)$ 处列满秩（带号粉碎 100% 成立）；在 `Ewens(16, r = 11, [8..8])`（$\theta = 11/16$）处，精确单纯形法认证 **$m^* = \frac{77}{81}$、$M^* = \frac{205}{189}$**，且精确存在对偶元 $U \in \mathcal{V}_{11}$ 满足 $U((16)) = 1$、$U(4,3,3,3,3) = -4! = \mathbf{-24}$（分拆格 Möbius 函数 $\mu_{\Pi_5}(\hat{0}, \hat{1})$）且在其余避集分拆上恒为 `0`。

### 2.5 Harman $2\delta$-渐近引理与外舍入 2 步 / 4 步+JR 筛（定理 2.5–2.6）`[T]+[C]`

**定理 2.5（Harman $2\delta$-渐近引理与 LP 对偶等价 `[T]`）：** 当 $\theta + \delta \ge 1/2$ 时，对任意 $\sigma(D) < a$ 有 $S(f_D, 2\delta) \equiv S(1_D, 2\delta)$（特别是 $S(f, 2\delta) \equiv \omega(1/(2\delta))/(2\delta)$）；并且 Harman 筛法的“非负舍弃原则”正是 $\mathcal{F}_{\mathrm{Harman}}(\theta, \delta)$ 的精确拉格朗日 LP 对偶：
$$m_{\mathrm{Harman}}^*(\theta, \delta) = \sup\left\{1 - \int_{\mathrm{Avoid}(\delta)} \bigl(-U(\pi)\bigr)\,d\Pi(\pi) \;:\; U \in \mathcal{V}_\theta,\; U(1) = 1,\; U|_{\mathrm{Avoid}(\delta)} \le 0\right\}. \quad \square$$

**定理 2.6（严格 IEEE-754 外舍入 Harman 2 步与 4 步+JR 强迫曲线 `[T]+[C]`）：** 基于严格 IEEE-754 外舍入 Buchstab $\omega(u)$ 与 Jurkat–Richert $e^{-\gamma} f_{\mathrm{lin}}(u), e^{-\gamma} F_{\mathrm{lin}}(u)$ 区间表（`K = 400`，在 $[19, 20]$ 上用延迟常微压缩控尾，并对 $k = 4$ 扣除项 `k4_credit_lo_on_box` 完成 300 盒 / 2,700 点对抗验算零高估），零间隙认证如下完整相曲线：

#### 表 2.1：零间隙严格 IEEE-754 外舍入 Harman 相曲线 vs. 信息论 $\delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(\theta)$ `[T]+[C]`

| 一型水平 $\theta$ | 线性底边 $\max(0, \frac{1}{2}-\theta)$ | Harman 2 步上界 | Harman 4 步+JR 上界（严格区间 $L_{\mathrm{cert}}$） | 线性粉碎 $\frac{1-\theta}{2}$（精确 $m^*=M^*=1$） | **已证 $\delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(\theta)$ 区间** |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **`1/4`** (`0.250`) | `0.2500` | `<= 0.2500` | **`<= 0.2500`**（`+1.0000`） | `0.3750` | **精确 $= 0.2500$**（$m^*=M^*=1$） |
| **`1/3`** (`0.333`) | `0.1667` | `<= 0.1667` | **`<= 0.1667`**（`+1.0000`） | `0.3333` | **精确 $= 1/6$**（$m^*=M^*=1$） |
| **`2/5`** (`0.400`) | `0.1000` | `<= 0.1000` | **`<= 0.1000`**（`+0.81386`） | `0.3000` | **精确 $= 1/10$**（$m^* \ge 0.81386$） |
| **`1/2`** (`0.500`) | `0.0000` | `<= 0.0665` *(exc)* | **`<= 0.0535`**（`+0.02386`） | `0.2500` | **`[0.0280, 0.0535]`**（Proved-GRH 平台） |
| **`0.525`** *(BHP)* | `0.0000` | `<= 0.1000`（`+0.80038`） | **`<= 0.0535`**（`+0.02386`） | `0.2375` | **`[0.0280, 0.0535]`**（`0.0250` 不可能；`0.10` 暴破） |
| **`153/256`** (`0.598`) | `0.0000` | `<= 0.0665` | **`<= 0.0530`**（`+0.01917`） | `0.2012` | **`<= 0.0530`** |
| **`8/13`** (`0.615`) | `0.0000` | `<= 0.0665` | **`<= 0.0525`**（`+0.00860`） | `0.1923` | **`<= 0.0525`** |
| **`2/3`** (`0.667`) | `0.0000` | `<= 0.0665` | **`<= 0.0515`**（`+0.00946`） | `0.1667` | **`<= 0.0515`** |
| **`3/4`** (`0.750`) | `0.0000` | `<= 0.0665` | **`<= 0.0495`**（`+0.00491`） | `0.1250` | **`<= 0.0495`** |
| **`9/10`** (`0.900`) | `0.0000` | `<= 0.0665` | **`<= 0.0470`**（**`+0.12082`**） | **`0.0500`** | **`<= 0.0470`** *(4 步+JR 严格紧于 `0.0500`)* |

*(在 $\theta = 1/2$ 处完整层级均经零间隙认证：2 步原始 $\le 0.0715$ [`+0.04572`]、2 步扣除 $\le 0.0665$ [`+0.03040`]、4 步原始 $\le 0.0570$ [`+0.01079`]、**4 步扣除 $\le 0.0535$ [`+0.02386`]**。注：**反审修复 #1** 将 $\theta = 9/10$ 处的 Harman 4 步+JR 界 **`<= 0.0470`**（严格区间认证 `L_cert = +0.12082 > 0`）与线性粉碎精确 $m^* = M^* = 1$ 阈值 `0.0500` 分列，保持 Harman 列的严格单调性。)*

---

## §3. 短区间与固定偶数二元哥德巴赫之间的精确 $L^1$-Fourier 裂隙

### 3.1 短区间 Dirichlet $L^1$ 范数与受限筛权二型解锁（定理 3.1 — 含反审修复 #2）`[T]+[C]+[X]`

**定理 3.1（短区间 $L^1$ 预算与筛权限定条件 `[T]+[C]+[X]`）：**
设短区间 $I = [x, x + y] \cap \mathbb{Z}$（$1 \le y \le x$，整数长 $L = |I| \approx y$）。
1. *(精确 Dirichlet 核 $L^1$ 范数)* 在加法圆周 $\mathbb{T}$ 上，
   $$\int_0^1 \bigl|\widehat{\mathbf{1}_I}(\alpha)\bigr|\,d\alpha \;=\; \frac{4}{\pi^2}\log L + C_{\mathrm{Dir}} + O\!\left(\frac{1}{L}\right) \;=\; O(\log x), \qquad C_{\mathrm{Dir}} \approx 0.98943127$$
   （[verify.py](verify.py) 套件 6A 分叶复算得 `0.98944351`；注意此处主项是对数 $\log y$ 而非 $\log(x/y)$，而 $T = x/y$ 是下述 Mellin/Perron 频率截断）。
2. *(圆法仅压制劣弧)* 设 $B_{M,K}(\alpha) = \sum_{m\sim M, k\sim K} a_m b_k e(\alpha mk)$（$MK \asymp x, |a_m|, |b_k| \le 1$）。由 Cauchy–Schwarz 与 Dirichlet 逼近，在劣弧 $\mathfrak{m}(Q)$ 上 $\sup_{\mathfrak{m}(Q)} |B_{M,K}| \ll x(Q^{-1/2} + M^{-1/2} + K^{-1/2} + (Q/x)^{1/2})(\log x)^{1/2}$。乘以 $\|\widehat{\mathbf{1}_I}\|_{L^1} = O(\log x)$ 可将**劣弧贡献**压为 $o(y)$（需 $y \gg x^{3/4+\varepsilon}$），但**不能控制 $q = 1$ 主弧**。
3. *(乘性 Perron/MVT 仅锁住 $O(y)$ 基线预算 — 必须限定筛权 / Dirichlet 多项式权！)* 令 $T = x/y$、$MK = x$。Montgomery–Vaughan 均值定理给出的相对误差因子满足精确代数不等式
   $$x^{-1/2}(T + M)^{1/2}(T + K)^{1/2} \;=\; \left(1 + \frac{T}{M} + \frac{T}{K} + \frac{T^2}{x}\right)^{1/2} \;>\; \mathbf{1} \qquad (\text{恒大于 } 1!).$$
   因此，原始 MVT 绝不单独给出 $o(y)$！其真正作用是借乘性伸缩不变性把 $y \gg x^{1/2+\varepsilon}$ 时的 $L^2$ 基线预算控制在 $O(y)$（而非爆炸项），从而当且仅当 $a_m, b_k$ 为**筛权 / Dirichlet 多项式权**（如素数、Möbius、截断筛权，借助无零点区、Heath-Brown 恒等式与 Halász–Montgomery–Huxley 大值定理在 $[T_0, T]$ 上取得 $(\log x)^{-A}$ 级相消，见 Harman 2007 第 7 章）时，才能在 $M \in [x^{1-\phi+\varepsilon}, x^{\phi-\varepsilon}]$ 上解锁真正的短区间二型渐近！
4. *(反审显式扭转权反例 — 证伪任意有界 $a_m, b_k$ 的短区间二型 `[X]+[C]`)* 取 $x = 10^6$、$y = 45{,}000 = x^{0.7755} \gg x^{3/4}$、$M, K \in [600, 1600]$、$t_0 = \frac{4\pi}{\ln 2} \approx 18.129$，并令有界权 **$a_m = m^{i t_0},\; b_k = k^{i t_0}$**（$|a_m| = |b_k| = 1$）。直接精确求和（套件 6B）得：
   $$\left|\sum_{mk \in [x, x+y]} a_m b_k\right| = \mathbf{40{,}226.5} \;\; (\text{无权计数 } 41{,}313 \text{ 的 } \mathbf{97.37\%}), \qquad \frac{y}{x}\left|\sum_{mk \in [x, 2x]} a_m b_k\right| = \mathbf{1{,}105.5} \;\; (\text{仅占短和 } \mathbf{2.75\%})!$$
   原因一目了然：在圆法中 $(mk)^{i t_0} \approx x^{i t_0} e\!\bigl(\frac{t_0}{2\pi x}(mk - x)\bigr)$ 集中于加法频率 $|\alpha| \approx \frac{t_0}{2\pi x} \sim \frac{1}{y} \ll \frac{Q}{x}$，完全落在 $q = 1$ 单主弧内部，劣弧界毫无作用；这严格证明定理 3.1(2)–(3) 的短区间二型渐近结论**不可**脱离筛权/Dirichlet 多项式假设而推广至任意有界权重。$\square$

### 3.2 固定偶数移位素数的 6 行自包含 Vaughan 劣弧 $L^1$ 墙（定理 3.2 `CONFIRMED_EXACT`）`[T]+[C]+[X]`

移位 $n \mapsto N - n$ 彻底摧毁了乘性伸缩不变性，迫使二型和回到加法圆周 $\mathbb{T}$，而素数指数和 $S_\Lambda(\alpha)$ / $S_{\mathbb{P}}(\alpha)$ 遭遇不可约的 $N^{1/2}$ 劣弧 $L^1$ 爆炸：

**定理 3.2（6 行自包含 Vaughan 劣弧 $L^1$ 裂隙 `[T]+[C]`）：**
对任意 $Q_0 \le \frac{1}{4} N^{1/2}$ 与标准主弧 $\mathfrak{M}(Q_0) = \bigcup_{q' \le Q_0, (a',q')=1}\{|\alpha - a'/q'| \le \frac{Q_0}{q' N}\}$、劣弧 $\mathfrak{m}(Q_0) = [0,1) \setminus \mathfrak{M}(Q_0)$，
$$\int_{\mathfrak{m}(Q_0)} |S_\Lambda(\alpha)|\,d\alpha \;\ge\; \frac{1}{4\pi^2}\,N^{1/2}\bigl(1 - o(1)\bigr), \qquad \int_{\mathfrak{m}(Q_0)} |S_{\mathbb{P}}(\alpha)|\,d\alpha \;\ge\; \frac{1}{4\pi^2}\,\frac{N^{1/2}}{\log N}\bigl(1 - o(1)\bigr).$$

*完整 6 行证明：`[T]`*
1. 令 $Q_{\mathrm{hi}} := \lfloor \frac{1}{2} N^{1/2} \rfloor$，对无平方因子模 $q \in (Q_0, Q_{\mathrm{hi}}]$ 与 $(a, q) = 1$ 置弧 $I_{q, a} := [\frac{a}{q} - \frac{1}{6N}, \frac{a}{q} + \frac{1}{6N}]$。
2. 对任意不同有理点 $a/q \neq a_1/q_1$（$q, q_1 \le Q_{\mathrm{hi}}$），$|a/q - a_1/q_1| \ge \frac{1}{Q_{\mathrm{hi}}^2} \ge \frac{4}{N} > \frac{1}{3N}$，故全体 $I_{q,a}$ **两两不交**。
3. 对任意 $q' \le Q_0 \le \frac{1}{4} N^{1/2}$ 与 $q \in (Q_0, Q_{\mathrm{hi}}]$，有 $\frac{q Q_0}{N} + \frac{q q'}{6N} \le \frac{1}{8} + \frac{1}{48} = \frac{7}{48} < 1 \implies \frac{1}{q q'} > \frac{Q_0}{q' N} + \frac{1}{6N}$，故所有 $I_{q,a}$ 与 $\mathfrak{M}(Q_0)$ **100% 不交**（全落在 $\mathfrak{m}(Q_0)$ 内）。
4. 当 $|\beta| \le \frac{1}{6N}$ 时，对一切 $1 \le n \le N$ 有 $\Re(e(\beta n)) = \cos(2\pi\beta n) \ge \frac{1}{2}$。对每个无平方因子 $q$，$\sum_{(a,q)=1} |S_\Lambda(a/q + \beta)| \ge \bigl|\sum_{n \le N} \Lambda(n) c_q(n) e(\beta n)\bigr|$，其中 $(n,q)=1$ 时 $c_q(n) = \mu(q)$，而 $p \mid q$ 时精确满足 $|c_q(p^k) - \mu(q)| = p$。
5. 乘以 $\mu(q)$ 取实部得 $\sum_{(a,q)=1} |S_\Lambda(a/q + \beta)| \ge \frac{1}{2}\psi(N) - \sum_{p \mid q} p \lfloor\frac{\log N}{\log p}\rfloor \log p = \frac{1}{2} N - O(q \log N)$（因 $\sum_{p \mid q} p \le q$）。
6. 在长度 $\frac{1}{3N}$ 的 $|\beta| \le \frac{1}{6N}$ 上积分并对 $\sim \frac{6}{\pi^2}(Q_{\mathrm{hi}} - Q_0) \ge \frac{3}{2\pi^2} N^{1/2}$ 个无平方因子 $q$ 求和，即得 $\int_{\mathfrak{m}(Q_0)} |S_\Lambda|\,d\alpha \ge \frac{3}{2\pi^2} N^{1/2} \cdot \frac{1}{6}(1 - o(1)) = \frac{1}{4\pi^2} N^{1/2}(1 - o(1))$；将 $\Lambda$ 换为 $\mathbf{1}_{\mathbb{P}}$ 即得 $S_{\mathbb{P}}$ 下界。$\square$

- **圆法双路径阻断 `[T]+[X]`：**（i）**$L^1 \times L^\infty$ 路径**在任意 $Q \le N$ 上均给出 $\|S_\Lambda\|_{L^1(\mathfrak{m}(Q))} \sup_{\mathfrak{m}(Q)} |B_{M,K}| \gg N^{1/2} \cdot N Q^{-1/2} = N^{3/2} Q^{-1/2} \gg N$，永不能低于主项 $N$；（ii）**$L^2 \times L^2$ 路径**按 Parseval 给 $\|S_{\mathbb{P}}\|_{L^2}\|B_{\mathbb{P},\mathbb{P}}\|_{L^2} \asymp \frac{N}{(\log N)^{3/2}}$，对照主项 $\frac{N}{(\log N)^3}$ 净损 $(\log N)^{3/2}$ 且零节省。
- **50% Landau 劈分的高斯主干经验律 `[N]+[C]`：** 由 $\sum_{q \le N^{1/2}} \frac{\mu(q)^2}{\phi(q)} \sim \frac{1}{2}\log N$，主弧吸收 $L^2$ 能量的恰好 $50\%$（仅占零测度），剩余 $50\%$ 弥散于劣弧表现为复高斯主干，预言 $\|S_\Lambda\|_{L^1} \sim \sqrt{\frac{\pi}{8}}\,(N\log N)^{1/2} \approx \mathbf{0.62666}\,(N\log N)^{1/2}$。

### 3.3 无条件 $\chi_M$-锁与陈氏 `1+2` 切换逃逸（定理 3.3 & 命题 3.4）`[T]+[C]+[X]`

**定理 3.3（无条件移位素数 $\chi_M$-锁 `-100%` 免疫 `[T]+[C]+[X]`）：**
在 $N = 2M$（$M \equiv 3 \pmod 4$ 素数）处，取在 $\theta = 1/2^-$ 内满足 GRH（因 $q \le N^{1/2} < M \implies (q, M) = 1$）的零哥德巴赫替身 $f_M(n) = (1 + \chi_M(n))\mathbf{1}_{\mathbb{P}\setminus\{M\}}(n)$，并取**素数支撑的**二型权 $a_m = \chi_M(m)\mathbf{1}_{\mathbb{P}}(m)$、$b_k = \chi_M(k)\mathbf{1}_{\mathbb{P}}(k)$。对任意 $p = 2M - mk \in \mathbb{P}\setminus\{M\}$，因 $p \equiv -mk \pmod M$ 有 $\chi_M(p) = -\chi_M(m)\chi_M(k)$，故逐项恒成立
$$a_m b_k\bigl(f_M(2M - mk) - \mathbf{1}_{\mathbb{P}}(2M - mk)\bigr) \;\equiv\; -\mathbf{1}_{\mathbb{P}}(m)\mathbf{1}_{\mathbb{P}}(k)\mathbf{1}_{\mathbb{P}}(2M - mk),$$
求和得精确 **`-100.000000%`** 奇偶翻转（同时有精确恒等式 `Lock_unw + TRUE_chi === TRUE_lk`）。与短区间不同，即便限定素数支撑筛权，固定偶数 $N = 2M$ 上也不存在序列盲二型渐近。$\square$

**命题 3.4（陈氏 `1+2` 与二元 `1+1` 的上界/渐近不对称 `[T]`）：** 陈氏定理对 $P_3$ 扣减项 $\#\{p_1 + q_1 q_2 q_3 = N\}$ 仅需**上界**，通过切换原理改为在 $\{N - q_1 q_2 q_3\}$ 中筛素数 $p_1$ 即可化归纯一型（损失因子 2 的上界筛仍保正下界）；而 Harman 筛解 `1+1` 需要 $N - p = mk$ 的精确 **`1.00` 渐近**（上界与下界同趋 `1`），切换后仍撞上 Type-I 的 `0× / 2×` 奇偶壁垒，使固定偶数 `1+1` 牢牢锁死在 $\delta = 0 < 0.0280$。$\square$

---

## §4. 实测验证矩阵与复现指南

### 4.1 6 行 Vaughan 劣弧实测与 FFT $L^1$ 实测矩阵（套件 6C–6E）`[C]+[X]`

| 规模 $N$ | 6 行不交弧下界 $/ N^{1/2}$ （渐近 $\frac{1}{4\pi^2} = 0.02533$） | $\|S_\Lambda\|_{L^1} / \sqrt{N\ln N}$ （高斯预言 $\sqrt{\pi/8} = 0.6267$） | $\mathfrak{m}(N^{1/2}/4)$ 劣弧留存率 | $\chi_M$-锁靶 $2M$ 精确恒等式 (`Lock_unw + TRUE_chi = TRUE_lk`) | $\chi_M$ 净翻转率 |
| ---: | :---: | :---: | :---: | :---: | :---: |
| `1024` | — | `0.6164` | `81.9%` | `2M = 1006`：`24 + 0 = 24` | **`-1.000000`** |
| `4096` | `0.02206` | `0.6189` *(2N/4N 差 `< 3e-3`)* | `83.4%` | `2M = 4078`：`60 + 6 = 66` | **`-1.000000`** |
| `16384` | `0.02403` *(636 弧两两及与 $\mathfrak{M}$ 均不交)* | `0.6247` | `85.1%` | `2M = 16382`：`192 + 25 = 217` | **`-1.000000`** |
| `65536` | **`0.02500`** | **`0.6257`** *(偏差 `0.15%`)* | **`85.8%`** | `2M = 65438`：`604 + 95 = 699` | **`-1.000000`** |

*(注：前述四类无素数哥德巴赫对替身中，$w_-$ 应准确表述为支于半素数的**无素数对替身**而非 $r_{w_-}(N) = 0$；在 $N = 16384$ 处对 636 条 Vaughan 弧已直接核验两两不交、与 $\mathfrak{M}(32)$ 全不交、Ramanujan 恒等式 $|c_q(p^k) - \mu(q)| = p$ 及逐点下界成立。)*

### 4.2 独立复现

在当前专题目录下运行纯 Python 3.12+ 标准库脚本（离线、确定性、零蒙特卡洛、零采样盲区）：

```bash
py -3 -E -S -B -X utf8 verify.py
```

实测全部 6 个验证套件一次性通过，总耗时 **`13.00s`**（`EXIT=0`）。
