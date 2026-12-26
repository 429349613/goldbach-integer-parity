# SV-107　全维 $\mathrm{PD}(\kappa)$ 相变曲线、Machine-C 全相图与半 Dickman 更新抬升

**作者**：`nap` · **日期**：2026-12-27 · **离线复算**：[verify.py](verify.py)（纯 Python 3 标准库，离线、确定性、零外部依赖） · **反审档案**：[独立敌对反审记录](20261227-nap-独立敌对反审记录.md)

> **诚实总评**：固定偶数的整数二元哥德巴赫猜想（`1+1`）仍未解决。本论文自包含地给出两套经独立敌对反审逐行核验并完成全部修补的纯数学结构定理：
> - **第一编（§§1–4）**：彻底解剖 Linnik $\mathrm{PD}(1/2)$ 奇偶裂隙，证出精确 Abel–Beta 卷积恒等式并证伪“朴素 5 行 Iwaniec 破壁”，揭示大 $L$ 有限尺度变号陷阱，收紧零缺口区间至 $\theta_{\mathrm{force}}^{\mathrm{PD}(1/2)} \in [0.5000, 0.5375]$；确立全维 $\kappa \in (0, 2]$ 的四区普适相变曲线 $\theta_{\mathrm{force}}^{\mathrm{PD}(\kappa)}$、连续 $\Theta(\varepsilon^{-1})$ 奇偶振幅极点律 $M_{+,U}^*(\kappa, \theta)$（含 $\kappa = 2$ 升级 `4/3` 存活解与严格 2-ULP 有限 $T_3^\eta$ 上界），以及 $m$ 次阿贝尔范数型的守恒律与 Linnik $m=2$ 唯一性。
> - **第二编（§§5–7）**：建立 Machine-C 与非负障碍高度的精确对偶等价（修补全 $H \ge 3$ 离散公式 $v_2^*(H,1,H-3) = -\frac{1}{2^{H-2}-1}$），给出 $\theta \in [1/2, 1)$ 的 12 点完整相图与精确门槛 $\theta_{1/10}^* \approx 0.645\text{–}0.649 > 5/8$、$\theta_{1/20}^* \approx 0.7932$（修净 `4/5` 精确 `0.8000` 切片为 `Floor(4/5) = 0.0476–0.0478`、`u_eff = 4.18–4.20`）；完备分类三类结构修正（非对称加权、Harman Type-II 注入、高阶 $P_3/P_4$ 双线性交叉）；证明光滑核同构 $\dim\mathcal{V}_K^\perp = |\mathcal{S}|$、修补后的半 Dickman 双零更新抬升与升级版补对偶极限，无条件确立对一切 $c = 1 - \theta \in (0, 1/2]$ 成立的严格非归零双边率：
> $$\frac{c^2\,\ln(1/c)}{1.87 + o(1)} \;\le\; \mathrm{Floor}_{\mathrm{MachC}}(1 - c) \;\le\; \frac{c}{3.06 - o(1)}.$$
>
> *(2026 学术基线 `[N]`：经典 RH 与 Dirichlet GRH 已由 Levent Alpöge 于 2026 年 11 月 20 日给出机器形式化证明并通过标准公理验真，期刊同行评审进行中。本文所有奇偶障碍、$\mathrm{PD}(\kappa)$ 阈值与 Machine-C 地板均为纯 ZFC 无条件结构定理，不涉及任何形式化代码。)*

---

## §0. 记号与约定总表

参照 Polymath8（`arXiv:1402.0811`）体例，全文记号在此一次性单义固定，绝不复用冲突。

| 符号 | 精确含义与约定 | 章节 |
| :--- | :--- | :---: |
| $\kappa > 0$, $\mathrm{PD}(\kappa)$, $\mathrm{Ewens}(\kappa, L)$ | 筛维参数；Poisson–Dirichlet 连续极限与有限分拆律 $p_{\kappa,L}(\pi) = w_\kappa(\pi)/Z_\kappa(L)$，其中 $w_\kappa(\pi) = \kappa^{\ell(\pi)}/z_\pi$，$Z_\kappa(L) = \binom{L+\kappa-1}{L}$ | §§1–4 |
| $\mathcal{V}_\theta$, $V_{\max}(\kappa, L, r)$ | 除子测试线性空间 $\mathrm{span}\{\mathrm{mult}(S, \cdot) : \sigma(S) \le \theta\}$；素数归一化最优下界筛效率 $\max\{\mathbb{E}[W]/p_p : W \in \mathcal{V}_r,\, W(P_1)=1,\, W(\mathrm{comp})\le 0\}$ | §§1–2 |
| $M_{+,U}^*(\kappa, \theta)$, $\theta_{\mathrm{force}}^{\mathrm{PD}(\kappa)}$ | 锐无素数原函数上界 $\inf\{\|f\|_\infty : f \ge 0,\, f(P_1)=0,\, f-1 \perp \mathcal{V}_\theta\}$；连续极限奇偶破壁阈值 $\inf\{\theta : M_{+,U}^*(\kappa, \theta) = +\infty\}$ | §§1–3 |
| $g_\kappa(L)$, $E_1(m)$, $a_{1-\kappa}(d)$ | 非归一化 $\mathrm{Ewens}(\kappa,L)$ 期望 $\sum_{\pi \vdash L} w_\kappa(\pi) W(\pi)$；平坦标准筛累计期望 $\sum_{\sigma(S)\le \min(m,r)} \lambda(S)w_\kappa(S)$；分数二项核 $(-1)^d\binom{1-\kappa}{d}$ | §1 |
| $W_{\mathrm{RI}}^-(\theta, z; \beta)$, $\mathcal{K}_{\kappa,\beta}$ | 截断 $z$、参数 $\beta \ge 1$ 的逐点 Rosser–Iwaniec 下界筛权；推广正一维积分压缩算子（$\kappa \in (0,1)$, $\beta \ge 1$） | §§1–3 |
| $\beta_\kappa^{\mathrm{RI}}$, $q_\kappa(s)$, $\sigma_\kappa(u)$ | 标准组合 $\beta$-筛筛选极限；伴随方程 $s q_\kappa'(s) = (\kappa-1)q_\kappa(s) + \kappa q_\kappa(s+1)$ 解；连续 $\kappa$ Selberg 上筛函数 | §2 |
| $T_3(\theta)$, $J_3(\theta)$, $T_3^\eta$ | 中央三素数单纯形 $\{x_1,x_2,x_3 < 1-\theta\}$；归一化积分 $\frac{1}{3}\int_{2\theta-1}^{1-\theta}\frac{\ln((1-\theta)/(\theta-x))}{x(1-x)}\,dx$（$J_3(1/2)=\pi^2/12$）；有界截断 $\{x_i \le \frac{1}{2}-\eta\}$ | §§2–3 |
| $R_2(\theta)$, $W_{\mathrm{Mob}}$ | 粗糙半素数带 $\{(x,1-x) : \theta < x < 1-\theta\}$（素数归一化质量 $\kappa\ln\frac{1-\theta}{\theta}$）；$\theta=1/2$ 处互补对称 Möbius 权 | §§1, 3 |
| $\theta \in [0,1)$, $c := 1-\theta$, $s$, $u := c/s$ | Machine-C 分布水平与补隙；粗糙度截断（$p > X^s$）及缩放 Buchstab–Dickman 比值 | §§5–7 |
| $\mathcal{T}_s$, $\mathcal{T}_{H,m}$, $\mu_s$ | 连续 $s$-粗糙对数分拆单纯形（素数顶点 $\pi=(1)$ 处 $\mu_s(\{\pi\})=1$）；离散零偏网格（总和 $H$、最小部 $m$、中点 $s_{\mathrm{mid}}=(m-\frac{1}{2})/H$、$\theta_{\mathrm{mid}}=(K+\frac{1}{2})/H$、光滑核门槛 $C:=H-K$） | §§5–7 |
| $v_2^*(s; \mathcal{V})$, $M_{+,U}^*(s; \mathcal{V})$ | Machine-C 奇偶缺口 $1 - \inf_{V\in\mathcal{V}, V(\pi)=1}\|V\|_{L^1(\mathrm{comp})} = 1 - \sup_{\delta\in\mathcal{V}^\perp, \|\delta|_{\mathrm{comp}}\|_\infty \le 1}(-\delta(\pi))$；单侧非负障碍高度 | §§5–6 |
| $\mathrm{Floor}_{\mathrm{MachC}}(\theta)$, $u_{\mathrm{eff}}(\theta)$ | 精确结构粗糙度地板 $\inf\{s > 0 : v_2^*(s;\mathcal{V}_\theta) > 0\}$；有效比值 $u_{\mathrm{eff}}(\theta) := (1-\theta)/\mathrm{Floor}_{\mathrm{MachC}}(\theta)$ | §§5, 7 |
| $\theta_{1/10}^*$, $\theta_{1/20}^*$ | $\mathrm{Floor}_{\mathrm{MachC}}(\theta)$ 精确穿越 $1/10$ 与 $1/20$ 的临界分布水平 | §5 |
| $\mathcal{S}(H, m, C-1)$, $B(z)$ | 部件落于 $\{m,\dots,C-1\}$ 的光滑核分拆集（基数 $d:=|\mathcal{S}|$）；截断至次数 $< C$ 的乘性生成多项式 | §7 |
| $\rho(u)$, $\omega(u)$, $u_{\mathrm{crit}}$ | 经典 Dickman 与 Buchstab 函数；方程 $u\omega(u)=2$ 的唯一精确超越根 $u_{\mathrm{crit}} = 3.565846621968\ldots$ | §§5, 7 |
| $h_u(w)$, $\alpha(u)$, $\tilde{\rho}_u$, $G_{\tilde{\rho}}$, $\Lambda(\tilde{\rho})$ | 光滑核 Liouville 存活函数及其更新指数根 $\alpha(u)$；支于 $[2/u,1]$ 的半 Dickman 概率密度、更新密度与指数增长率 $\Lambda(\tilde{\rho}) := \sup_{v\ge 2/u}\frac{\ln(2G_{\tilde{\rho}}(v))}{v}$ | §7 |

---

# 第一编：全维 $\mathrm{PD}(\kappa)$ 奇偶相变曲线、Linnik $\mathrm{PD}(1/2)$ 裂隙与振幅极点律

## §1. Linnik $\mathrm{PD}(1/2)$ 奇偶裂隙的精确解剖 (`[T]+[C]+[X]+[N]`)

### 1.1 精确 Abel–Beta 卷积桥与“朴素 5 行 Iwaniec 破壁”证伪（定理 1.1）

**定理 1.1（World 1 $\leftrightarrow$ World 2 精确 Abel–Beta 卷积恒等式与朴素 $W_{\mathrm{RI}}^-$ 破壁证伪 `[T]+[C]+[X]`）.**
*设 $0 < \kappa < 1$，令 $W(\pi) = \sum_{\sigma(S) \le r} \lambda(S)\,\mathrm{mult}(S, \pi) \in \mathcal{V}_{r/L}$ 为任意除子测试权。记其非归一化 $\mathrm{Ewens}(\kappa, L)$ 期望 $g_\kappa(L) := \sum_{\pi \vdash L} w_\kappa(\pi) W(\pi)$，以及平坦标准筛累计期望 $E_1(m) := \sum_{\sigma(S) \le \min(m, r)} \lambda(S) w_\kappa(S)$。则：*
1. *（精确卷积恒等式）由 $(1-x)^{-1} = (1-x)^{-\kappa}(1-x)^{-(1-\kappa)}$，把 $\mathrm{Ewens}(\kappa)$ 嵌入平坦环境测度 $\mathrm{Ewens}(1)$ 得 $E_1(L) = (Z_{1-\kappa} * g_\kappa)(L)$。两端与 $(1-x)^{+(1-\kappa)} = \sum_{d \ge 0} a_{1-\kappa}(d) x^d$（其中 $a_{1-\kappa}(0)=1$，且对一切 $d \ge 1$ 有 $a_{1-\kappa}(d) = (-1)^d \binom{1-\kappa}{d} < 0$）卷积，得精确恒等式：*
   $$g_\kappa(L) \;=\; \sum_{m=0}^{L} a_{1-\kappa}(L - m)\, E_1(m) \;=\; E_1(L) \;-\; \sum_{m=0}^{L-1} \bigl|a_{1-\kappa}(L - m)\bigr|\, E_1(m).$$
   *在连续极限（$r = \theta L$，$t = m/L$，$E_1(m)$ 在 $m \ge \theta L$ 上恒定）下化为：*
   $$\frac{\mathbb{E}_{\mathrm{PD}(\kappa)}[W]}{p_p} \;\propto\; (1-\theta)^{\kappa-1}\,E_1(\theta) \;-\; (1-\kappa)\int_0^\theta (1-t)^{\kappa-2}\,E_1(t)\,dt.$$
2. *（证伪朴素 5 行 Iwaniec 破壁）尽管半维 Rosser–Iwaniec 下界筛 $W_{\mathrm{RI}}^-(\theta, \frac{1}{2}; \beta = 1)$ 属于 $\mathcal{V}_\theta$，满足 $W_{\mathrm{RI}}^-(P_1)=1$、$W_{\mathrm{RI}}^-(\mathrm{comp}) \le 0$，并在平坦标准筛（World 1）中对任意 $\theta > \frac{1}{2}$ 均给出 $E_1(\theta) \sim c\sqrt{2\theta-1} > 0$，但其在 $t \in (0,\theta)$ 上的累计剖面 $E_1(t) > 0$ 使 Landau 记忆负积分 $-(1-\kappa)\int_0^\theta (1-t)^{\kappa-2}E_1(t)\,dt$ 严格为负且达 $\Theta(1)$ 量级，彻底压垮 $\theta = \frac{1}{2}^+$ 附近的 $O(\sqrt{2\theta-1})$ 主信号。直接对 $\mathrm{PD}(1/2)$ 执行 2-ULP 向外舍入区间下界认证，在 $\theta = 0.500, 0.505, 0.510$ 处均严格证出 $L_2^{\mathrm{lo}}(\frac{1}{2}; \theta, 1) > 1$：*
   - *$\theta = 0.500$：$L_2^{\mathrm{lo}} = 1.16516 > 1 \implies \mathbb{E}_{\mathrm{PD}(1/2)}[W_{\mathrm{RI}}^-]/p_p < -0.16516 < 0$；*
   - *$\theta = 0.505$：$L_2^{\mathrm{lo}} = 1.07909 > 1 \implies \mathbb{E}_{\mathrm{PD}(1/2)}[W_{\mathrm{RI}}^-]/p_p < -0.07909 < 0$；*
   - *$\theta = 0.510$：$L_2^{\mathrm{lo}} = 1.01553 > 1 \implies \mathbb{E}_{\mathrm{PD}(1/2)}[W_{\mathrm{RI}}^-]/p_p < -0.01553 < 0$。*
   *故未修饰的 Iwaniec 半维下界筛**不能**证明 $\theta_{\mathrm{force}}^{\mathrm{PD}(1/2)} = \frac{1}{2}$。*

*证明.* 第 (1) 部分的生成函数关系 $\sum_{L \ge 0} E_1(L) x^L = (1-x)^{-(1-\kappa)} \sum_{L \ge 0} g_\kappa(L) x^L$ 来自把每个分拆 $\pi \vdash L$ 按标记子集 $S \subseteq \pi$ 拆分：补集 $\pi \setminus S$ 的 $\mathrm{Ewens}(\kappa)$ 权重之和恰为 $Z_\kappa(L-\sigma(S))$，而平坦求和把 $Z_\kappa$ 替换为 $Z_1 \equiv 1$，故差因子为 $(1-x)^{-1}/(1-x)^{-\kappa} = (1-x)^{-(1-\kappa)}$；经 [verify.py](verify.py) `[I.1]` 对 $\kappa \in \{1/2, 1/3, 2/3\}$、$L \in \{6, 8, 10\}$ 及 $W_{\mathrm{Mob}}, W_{\mathrm{RI}}^-$ 全部精确有理核验 `0/1` 误差。连续极限由 $Z_\kappa(L) \sim L^{\kappa-1}/\Gamma(\kappa)$ 与分部求和导出。第 (2) 部分通过把 $L_2(\frac{1}{2};\theta, 1)$ 积分区间剖分为严格内含网格并对每格按向内端点（上界取下、下界取上）以 2-ULP 向下舍入求和完成零缺口认证（`[I.1]`）。 $\blacksquare$

### 1.2 大 $L$ 有限尺度变号警示、$W_{\mathrm{Mob}}$ 守恒与收紧零缺口区间（定理 1.2）

由强线性规划对偶，$V_{\max}(\kappa, L, r) = 1 - \max\{\sum_{\pi\neq P_1}\delta_\pi : y_0 + \delta \ge 0,\; \delta \perp \mathcal{V}_r\}$，故 $V_{\max} > 0 \iff$ 无素数原函数不可行。在 $\theta = \frac{1}{2}$ 处，因互补对称 Möbius 权 $W_{\mathrm{Mob}} \in \mathcal{V}_{L/2}$ 在一切偶数部合数上恒零，每个零除子扰动 $\delta \in \mathcal{V}_{L/2}^\perp$ 均精确满足 **$W_{\mathrm{Mob}}$ 守恒恒等式**（在 $L = 4, 6, 8, 10$ 精确有理最优原解上 `0/1` 误差）：
$$\sum_{\pi \neq P_1} \delta_\pi \;=\; \sum_{\pi \neq P_1} \delta_\pi\, W_{\mathrm{Mob}}(\pi) \;=\; \sum_{\pi \in P_3} \delta_\pi W_{\mathrm{Mob}}(\pi) \;+\; \sum_{\pi \in P_5} \delta_\pi W_{\mathrm{Mob}}(\pi) \;+\; \sum_{\pi \in P_7} \delta_\pi W_{\mathrm{Mob}}(\pi) + \cdots.$$
尽管 $P_3$ 仅贡献至多 $2\tilde{\mu}_{1/2}(T_3) = \frac{\pi^2}{24} \approx 0.4112$，但 $W_{\mathrm{Mob}}$ 在 $P_5$ 上可达 $+6$（在 $P_7, P_9$ 上更大），使大 $L$ 最优原解可从高奇层汲取正质量并由 $P_3\setminus T_3 \to P_2$ 补偿。

精确有理（$L = 4\dots 12$）与高精度缩放单纯形（$L = 14\dots 22$，相对残差 `< 1e-12`）实算揭示强烈的**有限尺度衰减警示**：
- 在 $\kappa = \frac{1}{2}$ 上，$V_{\max}(\frac{1}{2}, L, \frac{L}{2})$ 从 $L=4$ 的 **`+0.750000`**（`3/4`）单调跌至 $L=6$ (`85/128 = +0.6641`)、$L=8$ (`35/64 = +0.5469`)、$L=10$ (`7441/16384 = +0.4542`)、$L=14$ (`+0.3379`)、$L=18$ (`+0.2459`)、$L=22$ (**`+0.1716`**），在 $L = 14\dots 22$ 上紧贴拟合曲线 $-0.49 + 3.10/\sqrt{L}$（偏差 $\le 0.005$）；
- 在 $\kappa = 0.55$ 上，[verify.py](verify.py) `[I.1]` 直接目击**有限尺度变号**：$L=16$ 时 $V_{\max}(0.55, 16, 8) = \mathbf{+0.07649 > 0}$，而 $L=20$ 时翻负为 $V_{\max}(0.55, 20, 10) = \mathbf{-0.02253 < 0}$（并构造出残差 `1.7e-14` 的显式无素数存活解）。因此仅靠 $L \le 22$ 的有限不可行性**不能**推出连续极限 $\theta_{\mathrm{force}}^{\mathrm{PD}(1/2)} = \frac{1}{2}$。

**定理 1.2（$\mathrm{PD}(1/2)$ 收紧零缺口连续区间 `[T]+[C]+[N]`）.**
*利用 $\mathcal{D}_{2j}(\theta, 1)$ 上的锐界（$x_{2j} < \frac{\theta}{2j-1}$，$1 - s_{2j} > 1 - \frac{2j}{2j-1}\theta$，$u > \frac{3(1-\theta)}{\theta} - 1$）与小 $u$ 区间 $(0, 0.05]$ 上的解析收缩下界（将 $\rho_{2,\mathrm{hi}}$ 从 `0.4184` 压紧至 **`0.3304`**，$L_{\ge 8}^{\mathrm{ub}}$ 压紧至 **`0.008809`**），2-ULP 真区间算子 $\mathcal{K}_{1/2, 1}$ 在 $\theta = 0.5375 = 43/80$ 处认证：*
$$L_2^{\mathrm{hi}} = 0.807711,\quad L_4^{\mathrm{ub}} = 0.153804,\quad L_6^{\mathrm{ub}} = 0.028581,\quad L_{\ge 8}^{\mathrm{ub}} = 0.008809 \implies \mathrm{MARGIN}_{\mathrm{lo}} = \mathbf{+0.001095 > 0}.$$
*结合 $\theta < 1/2$ 处通用 $R_2(\theta)$ 无素数原函数下界，无条件（零抽样缺口、零求积缺口、零未证尾项）成立：*
$$\mathbf{0.5000 \;\le\; \theta_{\mathrm{force}}^{\mathrm{PD}(1/2)} \;\le\; 0.5375}.$$
*（诚实开放问题 `[N]`：在 $(0.5000, 0.5375]$ 内究竟是更优非 Rosser–Iwaniec 连续筛将其闭合至 $1/2^+$，还是 $-0.49+3.10/\sqrt{L}$ 趋势在 $L \approx 40$ 附近翻负给出严格大于 $1/2$ 的真连续存活解，仍开放。）* $\blacksquare$

---

## §2. 全维连续 $\kappa$ 相变曲线 $\theta_{\mathrm{force}}^{\mathrm{PD}(\kappa)}$（$\kappa \in (0, 2]$）(`[T]+[C]+[X]`)

### 2.1 广义一维正压缩算子 $\mathcal{K}_{\kappa, \beta}$（定理 2.1）

**定理 2.1（适用于一切 $\kappa \in (0, 1)$、$\beta \ge 1$ 的广义正算子因子分解 $\mathcal{K}_{\kappa, \beta}$ `[T]+[C]`）.**
*在 $2j$ 重 Rosser–Iwaniec 余项域 $\mathcal{D}_{2j}(\theta, \beta)$（$\frac{1}{2} > x_1 > \dots > x_{2j} > 0$，$s_{2r-1}+(\beta+1)x_{2r} \le \theta\;\forall r < j$，$s_{2j-1}+(\beta+1)x_{2j} > \theta$，$1-s_{2j} \ge x_{2j}$）上：*
1. *（全局锐界与 $\beta \ge 2$ 消极点）由 $(2j-2+\beta)x_{2j-2} < s_{2j-3}+(\beta+1)x_{2j-2} \le \theta$ 得 $x_{2j} < \frac{\theta}{2j-2+\beta}$，从而*
   $$s_{2j} \;=\; \bigl(s_{2j-3} + (\beta+1)x_{2j-2}\bigr) + \bigl(x_{2j-1} + x_{2j} - \beta x_{2j-2}\bigr) \;<\; \theta\!\left(1 + \frac{\max(0, 2-\beta)}{2j-2+\beta}\right) =: s_{2j}^{\mathrm{ub}}(\theta, \beta).$$
   *特别地，**对一切 $\beta \ge 2$ 恒有 $s_{2j}^{\mathrm{ub}}(\theta, \beta) = \theta < 1$**，彻底消除 $\theta < 1$ 处的尾项奇性！且一切 $\beta \ge 1$ 皆满足 $s_{2j-1} < \theta$，故 $R_m = \theta - s_m > 0$（$m \le 2j-1$）。*
2. *（精确一维正算子分解）在尺度不变坐标 $t_m = x_m / R_{m-1}$ 与 $w = t_{2r}/(1-t_{2r}) \in (0, 1/\beta]$ 下，令 $I_\kappa(a,b) := \int_a^b \frac{dt}{t(1-t)^\kappa}$、$\psi_{0,\kappa,\beta}(u) := \kappa\int_{1/(\beta+2)}^u \frac{(\beta+1)^\kappa - ((1-t)/t)^\kappa}{t(1-t)^\kappa}\,dt$，定义正算子*
   $$(\mathcal{K}_{\kappa,\beta}\psi)(u) \;:=\; \kappa^2 \int_0^{1/\beta} \frac{\psi(w)}{w(1+w)^{1-\kappa}}\,\mathbf{1}_{\frac{w}{1+2w}<u}\,I_\kappa\!\left(\frac{w}{1+2w},\, u\right) dw.$$
   *则对一切 $j \ge 2$ 均有*
   $$L_{2j}(\kappa; \theta, \beta) \;\le\; C_u\,\theta^{-\kappa}\,\bigl(1 - s_{2j}^{\mathrm{ub}}(\theta, \beta)\bigr)^{\kappa-1}\,\bigl(\mathcal{K}_{\kappa,\beta}^{j-1}\psi_{0,\kappa,\beta}\bigr)\!\left(\min\!\left(1, \frac{z}{\theta}\right)\right).$$
   *由精确原函数 $h_\kappa(W) = \frac{(1+W)^{\kappa+1}-1}{\kappa+1} - \frac{(1+W)^\kappa - 1}{\kappa} \le \frac{1}{2}W^2$，在 $(0, u_0]$（$u_0 < \frac{1}{2}$）上成立零缺口解析收缩界 $\frac{(\mathcal{K}_{\kappa,\beta}w^2)(u)}{u^2} \le \frac{\kappa^2}{4(1-u)^\kappa(1-2u)^2}$；再由 $\mathcal{K}_{\kappa,\beta}^3 \psi_0 \equiv 0$ 于 $[0, \frac{1}{\beta+8}]$，当 $\rho_{2,\mathrm{hi}} < 1$ 时尾和 $\sum_{j=4}^\infty L_{2j}$ 精确几何收敛。* $\blacksquare$

### 2.2 显式 $T_3(\theta) \to P_2(\theta)$ 有界连续存活解下界（定理 2.2）

**定理 2.2（$\kappa > \frac{\sqrt{6}}{\pi}$ 的显式有界连续无素数存活解 `[T]+[C]`）.**
*对任意 $\theta \in [\frac{1}{2}, \frac{2}{3})$，记中央三素数单纯形 $T_3(\theta) := \{(x_1, x_2, x_3) \in P_3 : \max_i x_i < 1-\theta\}$ 与双素数带 $P_2(\theta) := \{(x, 1-x) \in P_2 : x < 1-\theta\}$。在 $T_3(\theta)$ 上任意两部之和均 $> \theta$（故不存在 $\ge 2$ 部子集和 $\le \theta$）；在 $P_2(\theta)$ 上唯一非空真除子 $\le \theta$ 为单部 $\{x\}$。在 $T_3(\theta)$ 上施加 $\delta = -1$ 并在 $P_2(\theta)$ 上配置精确匹配的单部密度 $\delta_{P_2}(x, 1-x) = \kappa\ln\frac{1-\theta}{\theta-x}$（$x \in (2\theta-1, 1-\theta)$），使全部 $\sigma(S) \le \theta$ 除子矩恒为零，同时净增合数质量：*
$$\Delta_{T_3 \to P_2}(\kappa, \theta) \;=\; 2\kappa^2 J_3(\theta), \qquad J_3(\theta) \;:=\; \frac{1}{3}\int_{2\theta-1}^{1-\theta}\frac{\ln\frac{1-\theta}{\theta-x}}{x(1-x)}\,dx, \qquad J_3\!\left(\tfrac{1}{2}\right) \;=\; \frac{\pi^2}{12}.$$
*当 $2\kappa^2 J_3(\theta) > 1$（对一切 $\kappa > \frac{\sqrt{6}}{\pi} \approx 0.779697$ 在 $\theta = \frac{1}{2}^+$ 严格成立）时，缩比或截断至 $T_3^\eta$ 即得 $1 + \mathcal{V}_\theta^{\perp,\mathrm{PD}(\kappa)}$ 中的显式有界 $L^\infty$ 无素数密度，从而*
$$\theta_{\mathrm{force}}^{\mathrm{PD}(\kappa)} \;\ge\; J_3^{-1}\!\left(\frac{1}{2\kappa^2}\right) \;>\; \frac{1}{2} \qquad \Bigl(\forall\,\kappa \in \bigl(\tfrac{\sqrt{6}}{\pi},\, 1\bigr)\Bigr).$$

*证明.* 在 $x \in (2\theta-1, 1-\theta)$ 处，固定首部 $x$ 后 $T_3(\theta)$ 的内层积分为 $\frac{1}{2}\int_{\theta-x}^{1-\theta}\frac{dy}{y(1-x-y)} = \frac{1}{1-x}\ln\frac{1-\theta}{\theta-x}$；乘以 $T_3$ 的 $3$ 倍单部重数再配以 $P_2(\theta)$ 密度 $\kappa\ln\frac{1-\theta}{\theta-x}$ 后，所有单部测试函数 $\phi(x)$ 的矩精确抵消。合数净增质量为 $\kappa^2\int_{2\theta-1}^{1-\theta}\frac{\ln\frac{1-\theta}{\theta-x}}{x(1-x)}\,dx - \frac{1}{3}\kappa^2\int_{2\theta-1}^{1-\theta}\frac{\ln\frac{1-\theta}{\theta-x}}{x(1-x)}\,dx = 2\kappa^2 J_3(\theta)$。在 $\theta = \frac{1}{2}$ 处，拆 $\frac{1}{x(1-x)} = \frac{1}{x} + \frac{1}{1-x}$ 化为 $\frac{1}{3}(\mathrm{Li}_2(1) + \frac{\pi^2}{12}) = \frac{\pi^2}{12}$，故 $2(\frac{6}{\pi^2})(\frac{\pi^2}{12}) = 1$ 精确取等。 $\blacksquare$

### 2.3 全维四区 $\theta_{\mathrm{force}}^{\mathrm{PD}(\kappa)}$ 总相图与 $\kappa = 2$ 升级 `4/3` 存活解（定理 2.3）

**定理 2.3（超临界锁死 $\kappa \ge 1$ 及 $\kappa = 2$ 升级 `4/3` 存活解 `[T]+[C]+[X]`）.**
*对一切 $\kappa \ge 1$，定义 $f_{\mathrm{par}}^{(\kappa)}(\pi) := 1 - (-1/\kappa)^{\ell(\pi)-1} \in [0, 1 + 1/\kappa]$。其在素数顶点 $f_{\mathrm{par}}^{(\kappa)}(P_1) = 0$，且其与 $1$ 的差值在 $\mathrm{Ewens}(\kappa, L)$ 上对全部 $\sigma(S) \le L - 2$ 除子精确正交，故 $\theta_{\mathrm{force}}^{\mathrm{PD}(\kappa)} \equiv 1$ 恒成立，证伪朴素全局恒等式 $\theta_{\mathrm{force}}^{\mathrm{PD}(\kappa)} \equiv \beta_\kappa/2$（当 $\kappa > 1$ 时 $\beta_\kappa/2 > 1$）。进一步，在 $\kappa = 2$ 处，双模态原函数*
$$f_2^*(\pi) \;:=\; 1 - \frac{4}{3}\!\left(-\frac{1}{2}\right)^{\ell(\pi)-1} + \frac{1}{3}(-1)^{\ell(\pi)-1} \;\in\; \left[0,\, \frac{4}{3}\right]$$
*满足 $f_2^*(P_1) = 0$，且其补生成级数余项 $[x^M](1-x)$ 与 $[x^M](1-x)^2$ 对一切 $M \ge 3$ 恒零，从而对全部 $\sigma(S) \le L - 3$ 除子（$\theta \to 1^-$）精确正交，无条件证出 $M_{+,U}^*(2, 1^-) \le \frac{4}{3}$。* $\blacksquare$

完整四区认证相图（全部数值由 [verify.py](verify.py) `[I.2]` 经真区间 2-ULP 与精确 $\mathbb{Q}$ 认证）：

| $\kappa$ | $\beta_\kappa^{\mathrm{RI}}/2$ | 认证 $\mathcal{K}_{\kappa,\beta}$（$\beta, \rho_{2,\mathrm{hi}}, \mathrm{MARGIN}_{\mathrm{lo}}$） | 认证 $\theta_{\mathrm{force}}^{\mathrm{PD}(\kappa)}$ 区间 `[LB, UB]` | 四区精确归属 |
| :---: | :---: | :--- | :---: | :--- |
| **`0.25`** | `0.50000` | `0.5000` (`1.00, 0.0675, +0.7507`) | **`[0.5000, 0.5000]` 精确** | **区 I：精确平坦底**（$\equiv \beta_\kappa/2$） |
| **`1/3`** | `0.50000` | `0.5000` (`1.00, 0.1282, +0.4842`) | **`[0.5000, 0.5000]` 精确** | **区 I：精确平坦底**（$\equiv \beta_\kappa/2$） |
| `0.40` | `0.50000` | `0.5000` (`1.00, 0.1948, +0.1439`) | **`[0.5000, 0.5000]` 精确** | **区 I：精确平坦底**（$\equiv \beta_\kappa/2$） |
| `0.42` | `0.50000` | `0.5000` (`1.00, 0.2183, +0.0106`) | **`[0.5000, 0.5000]` 精确** | **区 I：精确平坦底**（$\equiv \beta_\kappa/2$） |
| **`0.50`** | `0.50000` | `0.5375` (`1.00, 0.3304, +0.0011`) | **`[0.5000, 0.5375]`** | **区 II：窄 Landau 过渡带** (`[N]`) |
| `0.60` | `0.55212` | `0.6380` (`1.35, 0.3796, +0.0066`) | `[0.5000, 0.6380]` | **区 II：严格破壁 `< 1`** |
| **`2/3`** | `0.61211` | `0.7200` (`1.55, 0.4288, +0.0032`) | `[0.5000, 0.7200]` | **区 II：严格破壁 `< 1`** |
| **`0.75`** | `0.69906` | `0.8280` (`1.90, 0.4730, +0.0180`) | `[0.5000, 0.8280]` | **区 II：严格破壁 `< 1`** |
| `0.80` | `0.75538` | `0.8920` (`2.05, 0.5167, +0.0167`) | **`[0.5010, 0.8920]`** | **区 III：严格 `> 1/2` 且 `< 1`**（$T_3$ 下界） |
| `0.85` | `0.81399` | `0.9850` (`2.30, 0.5423, +0.0251`) | **`[0.5060, 0.9850]`** | **区 III：严格 `> 1/2` 且 `< 1`**（$T_3$ 下界） |
| `0.90` | `0.87449` | — | `[0.5118, 1.0000)` | **区 III：严格 `> 1/2`**（$T_3$ 下界） |
| `0.95` | `0.93676` | — | `[0.5175, 1.0000)` | **区 III：严格 `> 1/2`**（$T_3$ 下界） |
| **`1.00`** | `1.00000` | — | **`[1.0000, 1.0000]` 精确锁** | **区 IV：临界锁死**（$M^* \le 2$） |
| **`1.50`** | `1.68301` | — | **`[1.0000, 1.0000]` 精确锁** | **区 IV：锁死 $\equiv 1 \neq \beta_\kappa/2$** (`[X]`) |
| **`2.00`** | `2.41699` | — | **`[1.0000, 1.0000]` 精确锁** | **区 IV：锁死 $\equiv 1 \neq \beta_\kappa/2$**（$f_2^* \le 4/3$） |

---

## §3. 奇偶振幅极点律 $M_{+,U}^*(\kappa, \theta)$ 与极点消失阈值（定理 3.1）(`[T]+[C]`)

**定理 3.1（$\mathrm{PD}(\kappa \le 0.42)$ 连续 $\Theta(\varepsilon^{-1})$ 极点律、World 1 精确 $\sqrt{2}\varepsilon^{-1/2}$ 对照与 $\kappa > \frac{\sqrt{6}}{\pi}$ 极点消失 `[T]+[C]`）.**
1. *（$\mathrm{PD}(\kappa \le 0.42)$ 的连续 $\Theta(\varepsilon^{-1})$ 极点律）在 $\theta = \frac{1}{2} - \varepsilon$（$\varepsilon \downarrow 0^+$）处取截断 $z = \theta$ 的权 $W_{\mathrm{RI}}^-(\theta, \theta; 1) \in \mathcal{V}_\theta$，其全部正合数支撑严格孤立于粗糙半素数带 $R_2(\theta)$（值恒 $+1$，质量 $\mu_\kappa(R_2(\theta)) = \kappa\ln\frac{1-\theta}{\theta} = 4\kappa\varepsilon + O(\varepsilon^3)$），而 $\mathbb{E}[W]/p_p \ge V_0(\kappa,\varepsilon) + \mu_\kappa(R_2(\theta))$（$V_0(\kappa,\varepsilon) \to V_0(\kappa) > 0$）。联立原对偶极小极大与 $R_2(\theta)$ 显式原函数，经修复 `iv_pow_pos` 角点舍入的 2-ULP 真区间算子 $\mathcal{K}_{\kappa,1}$ 严格认证（`[I.3]`）：*
   $$1 + \frac{V_0(\kappa, \varepsilon)}{\kappa\ln\frac{1-\theta}{\theta}} \;\le\; M_{+,U}^*\!\left(\kappa,\, \tfrac{1}{2}-\varepsilon\right) \;\le\; 1 + \frac{1}{\kappa\ln\frac{1-\theta}{\theta}} \qquad\Longrightarrow\qquad M_{+,U}^*\!\left(\kappa,\, \tfrac{1}{2}-\varepsilon\right) \;=\; \Theta_\kappa(\varepsilon^{-1}).$$
   *在 $\kappa = \frac{1}{4}, \frac{1}{3}, 0.40, 0.42$ 处实测真区间：`0.25` 于 $\varepsilon=0.01$ 得 `[76.02, 100.99]`（`UB/LB = 1.329`）；`1/3` 得 `[37.15, 75.99]`；`0.40` 得 `[9.67, 63.49]`；`0.42` 于 $\varepsilon=0.01, 0.002$ 得 `LB = 1.2329, 2.7545 > 1`。*
2. *（World 1 平坦半维筛精确 $\sqrt{2}\,\varepsilon^{-1/2}$ 对照）在平坦半维标准筛（$\kappa = \frac{1}{2}$）于 $\theta = \frac{1}{2}-\varepsilon$、$z = \frac{1}{2}-c\varepsilon$（$s=\theta/z = 1+2(c-1)\varepsilon+O(\varepsilon^2)$，$u=1/z=2+4c\varepsilon+O(\varepsilon^2)$）上，精确 Buchstab 粗糙半素数比值为*
   $$\frac{f_{1/2}(s)}{\omega_{1/2}(u) - \sqrt{2/u}\,\omega_{1/2}(2)} \;=\; \frac{4\sqrt{u/s}\,\ln(\sqrt{s}+\sqrt{s-1})}{\int_2^u \frac{dt}{\sqrt{t(t-1)}}} \;\sim\; \frac{2\sqrt{2(c-1)}}{c\sqrt{\varepsilon}},$$
   *在 $c = 2$（$z = \frac{1}{2}-2\varepsilon$）处取极大并精确趋向 **$\frac{\sqrt{2}}{\sqrt{\varepsilon}} \approx \frac{1.4142}{\sqrt{\varepsilon}}$**（爆破指数由 `-1` 变为 `-1/2`）。*
3. *（$\kappa > \frac{\sqrt{6}}{\pi}$ 时 $\theta = \frac{1}{2}$ 极点彻底消失）对一切 $\kappa > \frac{\sqrt{6}}{\pi}$，截断至 $T_3^\eta := T_3(\frac{1}{2}+\eta)$（选取满足 2-ULP 严格下界 $2\kappa_{\mathrm{lo}}^2 J_3^{\mathrm{lo}}(\frac{1}{2}+\eta) \ge 1$ 的最大有理 $\eta$）给出 $\theta = \frac{1}{2}$ 处无缺口有限上界 $M_{+,U}^*(\kappa, \frac{1}{2}) \le 1 + \kappa\ln\frac{1/2-\eta}{2\eta} < \infty$。2-ULP 向外舍入严格认证（`[I.2]`）：*
   - *$\kappa = 0.80$：$M_{+,U}^*(0.80, \tfrac{1}{2}) \le \mathbf{5.5974}$；*
   - *$\kappa = 0.85$：$M_{+,U}^*(0.85, \tfrac{1}{2}) \le \mathbf{4.1218}$；*
   - *$\kappa = 0.90$：$M_{+,U}^*(0.90, \tfrac{1}{2}) \le \mathbf{3.7003}$；*
   - *$\kappa = 0.95$：$M_{+,U}^*(0.95, \tfrac{1}{2}) \le \mathbf{3.4661}$。* $\blacksquare$

---

## §4. Linnik 问题与 $m$ 次阿贝尔范数型的算术推论（定理 4.1）(`[T]+[C]+[X]`)

**定理 4.1（$m$ 次阿贝尔范数型维数守恒律与 Linnik $m=2$ 分裂奇偶唯一性 `[T]+[C]+[X]`）.**
*设 $K/\mathbb{Q}$ 为 $m$ 次循环阿贝尔扩张（$m \ge 2$），完全分裂素数集 $\mathcal{P}_{\mathrm{split}}$ 的 Chebotarev 密度为 $\kappa = \frac{1}{m}$（含 $m=2$ 的 Linnik 问题 $N = p + x^2 + dy^2$、三次与四次范数型）。则：*
1. *（$m=2$ 与 $m \ge 3$ 的内禀二分）未加权纯分裂整数服从 $\mathrm{PD}(1/m)$。由定理 2.1，对一切 $m \ge 3$（$\kappa = \frac{1}{3}, \frac{1}{4}, \dots \le 0.42$）均已精确达到 $\theta_{\mathrm{force}}^{\mathrm{PD}(1/m)} \equiv \frac{1}{2}$ 且呈现连续 $\Theta(\varepsilon^{-1})$ 振幅极点，而 Linnik $m=2$ 落入窄 Landau 畸变带 $[0.5000, 0.5375]$。*
2. *（普适范数重数抬升与环境守恒）按理想范数表示数 $r_K(n) \propto m^{\omega_{\mathrm{split}}(n)}$ 加权恒有 $m^{\ell(\pi)} w_{1/m}(\pi) \equiv w_1(\pi)$（将 $\mathrm{PD}(1/m)$ 精确抬回 $\mathrm{PD}(1)$，恢复 $\theta_{\mathrm{force}}=1, M^*=2$ 锁死）；环境嵌入 $\mathrm{PD}_{\mathrm{split}}(1/m) \times \mathrm{PD}_{\mathrm{non\text{-}split}}(1-1/m) = \mathrm{PD}(1)$ 满足全 Liouville 敌手 $1 + (-1)^{\ell(\pi_S)+\ell(\pi_I)}$ 对全部 $\le L-2$ 着色除子对精确正交（$L=6$ 时全 `38/38` 对误差 `0/1`）。*
3. *（Linnik $m=2$ 的唯一性）在环境空间 $\mathrm{PD}(1/m) \times \mathrm{PD}(1-1/m)$ 上，仅分裂 Liouville 期望 $\mathbb{E}[(-1)^{\ell(\pi_S)}] = [x^L](1-x)^{2/m-1} = (-1)^L \binom{2/m-1}{L}$ 对所有 $L \ge 1$ 恒为零**当且仅当 $m = 2$**。在 $L = 6$ 上校验全部 `74` 个 $\le L-1$ 着色除子（`[I.4]`）：$m = 2$ 对 **`74/74`** 个着色除子精确正交，而 $m = 3, 4, 5$ 为 **`0/74`**（$E_0 = +0.11096, +0.22559, +0.32148$）。* $\blacksquare$

---

# 第二编：Machine-C 全相图、三类结构修正与半 Dickman 更新抬升

## §5. Machine-C 对偶等价、精确临界门槛与全相图 (`[T]+[C]`)

### 5.1 精确对偶等价与离散 `Ewens(H)` 修补公式（定理 5.1）

**定理 5.1（Machine-C $\iff$ 非负障碍高度等价与精确离散 `Ewens(H)` 公式 `[T]+[C]`）.**
*设 $\mathcal{V} \subseteq L^\infty(\mathcal{T}_s)$ 为任意含常函数 $\mathbf{1}$ 的闭子空间（$s > 0$）。则：*
1. *（原始–对偶缺口恒等式）因 $\mu_s(\mathcal{T}_s) < \infty$，由 Hahn–Banach 与 Banach–Alaoglu 弱-$*$ 紧性严格成立：*
   $$v_2^*(s; \mathcal{V}) \;:=\; 1 - \inf_{\substack{V \in \mathcal{V}\\ V(\pi)=1}} \|V\|_{L^1(\mathcal{T}_s\setminus\{\pi\})} \;=\; 1 - \sup_{\substack{\delta \in \mathcal{V}^\perp\\ \|\delta|_{\mathrm{comp}}\|_\infty \le 1}} \bigl(-\delta(\pi)\bigr).$$
2. *（高度等价）因 $\mathbf{1}\in\mathcal{V}$ 强制 $M_{+,U}^* > 1$（$U^* > 0$），恒有精确等价：*
   $$v_2^*(s; \mathcal{V}) \;\le\; 0 \quad\Longleftrightarrow\quad M_{+,U}^*(s; \mathcal{V}) \;\le\; 2.$$
3. *（精确离散 `Ewens(H)` 桥——全 $H \ge 3$ 有效）在 $\mathcal{T}_{H,1}$（$m=1$，$K = H-3$，$C=3$）上，对称盒 Machine-C 缺口对**一切整数 $H \ge 3$**（不分奇偶！）精确等于：*
   $$v_2^*(H, 1, H-3) \;=\; -\frac{1}{2^{H-2} - 1} \;<\; 0 \qquad (\forall\, H \ge 3),$$
   *而单侧非对称非负高度则因拆分奇偶 $k \le H$ 给出 $M_{+,U}^*(H, 1, H-3) = 2 - \frac{2}{2^{H-1} - \mathbf{1}_{2\mid H}}$。*

*证明.* (1)–(2) 令 $f = 1 + \delta \in 1 + \mathcal{V}^\perp$ 满足 $f(\pi)=0$ 与 $0 \le f|_{\mathrm{comp}} \le 1 + U$，即 $\delta(\pi)=-1$ 且 $-1 \le \delta|_{\mathrm{comp}} \le U$，故 $v_2^* \le 0 \iff U^* \le 1 \iff M_{+,U}^* \le 2$。
(3) 在 $m=1, C=3$ 上，$\delta_{\mathrm{Liou}}(\lambda) = (-1)^k$ 与 $H_2(\lambda) = (-1)^k (2^k - 2) 2^{-H}$ 均属于 $\mathcal{V}_{H-3}^\perp$（分别由截断生成多项式 $1-z$ 与 $(1-z/2)^2$ 抬升）。在**对称盒** $-1 \le \alpha - \beta(2^k-2)2^{-H} \le 1$（$k \in \{2,\dots,H\}$）中，极值恒取于 $k=2$ 与 $k=H$（与 $H$ 的奇偶性无关！），解得 $\beta = \frac{2^{H-1}}{2^{H-2}-1}$、$\alpha = 1 + \frac{1}{2^{H-2}-1}$，从而 $v_2^* = 1 - \alpha = -\frac{1}{2^{H-2}-1}$。在 [verify.py](verify.py) `[II.1]` 中经精确 `Fraction` 单纯形在 $H = 6\dots 12$（`-1/15, -1/31, -1/63, -1/127, -1/255, -1/511, -1/1023`）及 $H=6\dots 10$ 非对称高度上全部 `0/1` 核验。 $\blacksquare$

### 5.2 精确临界门槛 $\theta_{1/10}^*$、$\theta_{1/20}^*$ 与 12 点零偏全相图（经 `4/5` 切片与有限-$c$ 修补）

取 $H = 10m - 5$ 使 $s_{\mathrm{mid}} = (m-\frac{1}{2})/(10m-5) \equiv 0.100000$ 严格落于 `1/10` 边界（取 $m=2, H=30$ 使 $s_{\mathrm{mid}} \equiv 0.050000$ 严格落于 `1/20` 边界）。原对偶认证求解器（`[II.2]`）确立：
- **破 `1/10` 精确门槛 $\theta_{1/10}^* \approx 0.645\text{–}0.649 > 5/8$**：$m=3$ 给 `0.6428`，$m=4$ 给 **`0.6456`**（加全 Oracle-$y$ 仍于 $\theta=0.6429$ 保持 $v_2^* = -0.00230 < 0$，得 **`0.6439 > 5/8`**），$m=5$（$H=45, K=28$）于 $\theta = 0.6333 > 5/8$ 认证 $v_2^* = -0.01477 < 0$（指向 `0.6486`）。即标准 Machine-C 即使加满全阶 $j=\infty$、全 Ramanujan 与 Oracle-$y$，仍比 `5/8 = 0.6250` 色散天花板高出 `+0.020` 至 `+0.024`。
- **破 `1/20` 精确门槛 $\theta_{1/20}^* \approx 0.793$**：在 `(2, 30, 23..24)` 上原对偶严格认证 $v_2^* = -0.00212 \to +0.00527$，得 **$\theta_{1/20}^* = 0.7929\text{–}0.7932 \in (0.7833, 0.8167)$**。
- **修净 $\theta = 4/5 = 0.8000$ 精确切片**：在真正横跨精确 `0.8000` 的 $m=2$ 网格（`H=30`: $v_2(0.8000) > 0$；`H=32`: $v_2(0.8000) < 0$）上插值得 **`Floor(4/5) = 0.0476–0.0478`（实算 `0.04772`）**、**`u_eff(4/5) = 4.18–4.20`（实算 `4.1912`）**，彻底消除旧稿 `(2,27,21)..(2,30,23)` 两侧均 `< 0.80` 导致的偏置。

**12 点零偏主相图 $\mathrm{Floor}_{\mathrm{MachC}}(\theta)$（整合自洽有限-$c$ 下界与升级 `3.06` 上界 `[T]+[C]`）：**

| $\theta$ | $c = 1-\theta$ | 网格 / 解析认证方法 | $\mathrm{Floor}_{\mathrm{MachC}}(\theta)$ | $u_{\mathrm{eff}}(\theta) = c/s$ | 状态与标记 |
| :---: | :---: | :--- | :---: | :---: | :--- |
| $1/2$ | `0.5000` | `(5,29)..(5,31)` 精确零偏 | **`0.14521`** | `3.4432` | `> 1/10` `[C]` |
| $4/7$ | `0.4286` | `(4,27)..(4,29)` 零偏 | **`0.12170`** | `3.5216` | `> 1/10` `[C]` |
| $153/256$ | `0.4023` | `(4,29)..(4,31)` 零偏 | **`0.11460`** | `3.5108` | `> 1/10` `[C]` |
| $8/13$ | `0.3846` | `(4,30)..(4,33)` 零偏（双端略偏上） | **`0.10944`** | `3.5144` | `> 1/10` `[C]` |
| $5/8$ | `0.3750` | `(4,31)..(4,33)` 零偏（`+Ora-y` 仍 `> 1/10`） | **`0.10691`** | `3.5076` | **`> 1/10` `[C]`** |
| $2/3$ | `0.3333` | `(4,35)..(4,37)` 零偏 | **`0.09357`** | `3.5623` | `< 1/10` `[C]` |
| $3/4$ | `0.2500` | `(2,22)..(2,26)` 零偏（$m=3$ 核对 `3.784`） | **`0.06603`** | `3.7863` | `< 1/10` `[C]` |
| **`4/5`** | `0.2000` | **`H=30..32` 精确 `0.8000` 切片（修净）** | **`0.0476–0.0478`** (`0.04772`) | **`4.18–4.20`** (`4.191`) | `< 1/20` `[C]` |
| `5/6` | `0.1667` | 自洽半 Dickman / 单调上界 | **`[0.01985, 0.0500]`** | `[3.33, 8.40]` | `< 1/20` `[T]+[C]` |
| `7/8` | `0.1250` | 自洽半 Dickman / 升级 $V^{(1-c,1)}$ | **`[0.01345, 0.0408]`** | `[3.06, 9.29]` | 严格 `> 0` `[T]+[C]` |
| `9/10` | `0.1000` | 自洽半 Dickman / 升级 $V^{(1-c,1)}$ | **`[0.00959, 0.0327]`** | `[3.06, 10.43]` | 严格 `> 0` `[T]+[C]` |
| `19/20` | `0.0500` | 自洽半 Dickman / 升级 $V^{(1-c,1)}$ | **`[0.00326, 0.0163]`** | `[3.06, 15.34]` | 严格 `> 0` `[T]+[C]` |

---

## §6. Machine-C 三类结构修正的完备分类 (`[T]+[C]+[X]`)

### 6.1 修正 (i)：非对称 $(x, y)$-加权（定理 6.1）

**定理 6.1（双边非对称任意秩不变定理 `[T]`）.**
*设 $\mathcal{V}^{(1)} \subseteq L^\infty(\mathcal{T}_{s_1})$ 与 $\mathcal{V}^{(2)} \subseteq L^\infty(\mathcal{T}_{s_2})$ 为含 $\mathbf{1}$ 的闭可观测空间，$\mathcal{T}(\mathcal{V}^{(1)}, \mathcal{V}^{(2)}) := \mathcal{V}^{(1)}\otimes L^\infty(\mathcal{T}_{s_2}) + L^\infty(\mathcal{T}_{s_1})\otimes\mathcal{V}^{(2)}$ 为全部任意秩（对称或非对称）双线性筛核空间。只要*
$$\bigl(M_{+,U}^*(s_1;\mathcal{V}^{(1)}) - 1\bigr)\,\bigl(M_{+,U}^*(s_2;\mathcal{V}^{(2)}) - 1\bigr) \;\le\; 1,$$
*即存在显式非负二维障碍核 $M(x, y) \ge 0$，满足 $M(\pi, \pi) = 0$ 且对一切 $\Phi \in \mathcal{T}(\mathcal{V}^{(1)}, \mathcal{V}^{(2)})$ 精确有 $\langle \Phi, M - 1 \rangle = 0$。*

*证明.* 由弱-$*$ 紧性分别在 $\mathcal{T}_{s_i}$ 上取到极值 $f_i \in 1 + (\mathcal{V}^{(i)})^\perp$ 使 $f_i(\pi) = 0$ 且 $0 \le f_i \le M_i^* := M_{+,U}^*(s_i; \mathcal{V}^{(i)})$，令 $\delta_i = f_i - 1 \in (\mathcal{V}^{(i)})^\perp$（$\delta_i(\pi) = -1$，$-1 \le \delta_i \le U_i^* := M_i^* - 1$），置 $M(x, y) := 1 - \delta_1(x)\delta_2(y)$。则 $M(\pi,\pi)=0$，在 $[-1,U_1^*]\times[-1,U_2^*]$ 上 $\max(\delta_1\delta_2) = \max(1, U_1^*U_2^*) = 1 \implies M \ge 0$，且对任意 $\sum u_r\otimes g_r + \sum h_t\otimes v_t \in \mathcal{T}(\mathcal{V}^{(1)}, \mathcal{V}^{(2)})$ 逐项正交归零。 $\blacksquare$

在 `[II.3]` 中认证：(a) 在 `(4, 36, 5/8)`（$s = 0.09722 < 1/10$）上紧容差得 $M_{+,U}^* = 1.970243 \implies (M_{+,U}^* - 1)^2 = 0.94137 \le 1$，故**等空间非对称加权 100% 不变**；(b) 非对称粗糙度 $s_1 < s_2 < a$ 与非对称尺度 $p_2 \sim X^\beta$（精确有理恒等式 $(1-h_2)/s_2 \equiv (1-a)/(2a)$ 而 $p_1$ 水平收缩）均严格更差；(c) 仅当一侧越过 $\theta_{1/10}^*$（如 `(0.5694, 0.6806)`，$K=24$ 于 $U=10^4$ 认证 $v(10^4) = +0.0339 > 0 \implies M_{24} = +\infty$）才打破 `1/10`，但解析上被两端共享的 `5/8` 色散天花板封锁（`[X]`）。

### 6.2 修正 (ii)：Harman Type-II 频带注入 $[1/2-\delta, 1/2+\delta]$（`[T]+[C]+[X]`）

注入 $[X^{1/2-\delta}, X^{1/2+\delta}]$ 区间除子的精确 Type-II 渐近会把一切含该区间子集和的合数分拆钉死为 $\delta(\lambda) = 0$。采用奇数 $H$（`H=35`，半整数 $H/2=17.5$ 彻底避免偶 $H$ 零带宽误钉陷阱）在 `[II.3]` 上认证：在 `(4, 35, K=21)`（$s=0.10000$ 精确，$\theta=0.6143 < 5/8$）上注入 `[17..18]`（$\delta_{\mathrm{eff}}=0.0286$，钉死 `159/310` 个合数分拆），双侧 $v_2^*$ 由 `-0.03240` 暴涨至 **`+0.47898`**；更在 $U = 10^4$ 上认证 $v(10^4) = \mathbf{+0.28226 > 0}$（恒定不衰减），确立真无界 **$M_H = +\infty$**。对任意秩非负二维障碍 $M(x, y) \ge 0$ 取切片 $f_2(y) := M(\pi, y) \in 1 + \mathcal{V}_H^\perp$（$f_2(\pi)=0, f_2 \ge 0$），即证明**即使仅单侧 Harman Type-II 注入也彻底击杀一切任意秩二维非负障碍**（且带宽越过临界值后直抵 $\mathrm{Floor}=0$）。但在固定偶数真素数上，实现 Type-II 双线性相消仍受 Vaughan $N^{1/2}$ $L^1$-Fourier 壁垒与 $\chi_M$-锁封锁（`[X]`）。

### 6.3 修正 (iii)：高阶 $P_3/P_4$ 双线性交叉约束三分法（定理 6.2）

**定理 6.2（交叉除子积鸽笼不变性 `[T]`）.**
*任何满足 $\sigma(D_1) + \sigma(D_2) \le 2\theta$ 的可分离交叉除子积 $\Phi_{D_1}(x)\Phi_{D_2}(y)$ 必有 $\min(\sigma(D_1), \sigma(D_2)) \le \theta$，从而属于 $\mathcal{T}(\mathcal{V}_\theta)$，令 $\mathrm{Floor}_{\mathrm{MachC}}(\theta)$ **100% 不变**。* $\blacksquare$

超出除子积后，高阶约束按以下两层清晰分裂（均于 `[II.3]` 经原对偶紧容差认证）：
1. **单侧补拆分 `V4` / `V3`（`(4, 36, 5/8)`）**：空标记 `V4`（`v2* = -0.01123 < 0`）、6 阶矩 `V3`（$y_3 \approx 0.20$: `-0.01122 < 0`）乃至 Young 4 阶矩 `V3`（`m_sum <= 9`, $y_e = 0.2639$: 紧容差 `gap < 2e-5` 认证 $v_2^* \in [-0.000336, -0.000333] < 0$）全部仍被封锁于 `> 1/10`；直至 **`m_sum <= 10`**（$y_e = 0.2917$, $v_2^* = +0.00582 > 0$）才越过锐门槛 **$y_3^* \approx 0.2654$**（超越现有 4/6 阶矩色散能力 `[X]`）。
2. **真正二维超阈值标量双线性交叉渐近 $P_k \otimes P_\ell$**：在精确 $s = 1/10$ 网格 `(2, 15, 9)`（$\theta = 0.6333 > 5/8$）上直接求解覆盖全部 `860` 个非 $(\pi,\pi)$ 对的全秩对称矩阵 $X \in \mathbb{R}^{14\times 14}$（$D = 105$ 维）精确二维 LP，原对偶证书给出：
   - 基线（无交叉约束）：$M^*(\pi,\pi) \in [-0.0194, -0.0184] < 0$（封锁 `> 1/10`）；
   - 加入标量 `$P_2\otimes P_2$`：`+0.670 > 0`；`$P_3\otimes P_3$`：`+0.219 > 0`；`$P_4\otimes P_4$`：`+0.004–0.0054 > 0`；哥德巴赫对称 `$P_3\otimes P_4 + P_4\otimes P_3$`：`+0.057–0.059 > 0`（**全部击破 `1/10`！** 附注：孤立非对称 $P_3\otimes P_4$ 因 $|\cos(q_3, q_4)| = 0.8941 < 1$ 可被反对称 $X$ 吸收，哥德巴赫对称性使对称 $X$ 不失一般性）。解析上，控制固定偶数的无奇偶歧义 $P_k\otimes P_\ell$ 移位相关性与二元素数对相关性同等困难（`[X]`）。

---

## §7. 光滑核定理、修补版半 Dickman 更新抬升与升级版渐近界 (`[T]+[C]+[N]`)

### 7.1 光滑核精确参数化定理（定理 7.1——含截断多项式 $B(z)$ 修补）

**定理 7.1（光滑核线性同构与截断生成多项式抬升公式 `[T]+[C]`）.**
*在离散单纯形 $\mathcal{T}_{H,m}$（Type-I 截断 $K$，光滑核门槛 $C := H - K$）上，设 $\mathcal{S} = \mathcal{S}(H, m, C-1)$ 为部件落于 $\{m,\dots,C-1\}$ 的分拆集。则：*
1. *（零相容性约束同构）限制映射 $\delta \mapsto \delta|_{\mathcal{S}}$ 是线性同构 $\mathcal{V}_K^\perp(\mathcal{T}_{H,m}) \xrightarrow{\sim} \mathbb{R}^{\mathcal{S}}$，故精确维数 **$\dim \mathcal{V}_K^\perp(\mathcal{T}_{H,m}) \equiv |\mathcal{S}(H, m, C-1)|$**（在 `[II.1]` 中对含 $K=0$、$C \le m$ 的 7 组情形精确 `Fraction` 高斯消元验证）。*
2. *（显式向上递推与截断生成多项式 $B(z)$ 公式）每个 $\delta \in \mathcal{V}_K^\perp$ 由光滑核初值通过最大部 $y \ge C$ 向上递推唯一决定：*
   $$\delta(\mu \cup \{y\}) \;=\; -y \sum_{\substack{\tau \vdash y,\; \min(\tau)\ge m\\ \tau \neq (y)}} w_{\mathrm{rel}}(\tau)\,\delta(\mu \cup \tau).$$
   *对乘性光滑核初值 $\delta(\lambda) = \prod_{j\in\lambda} a_j$（$\lambda \in \mathcal{S}$），记 $A(z) := \exp\bigl(\sum_{j=m}^{C-1}\frac{a_j}{j}z^j\bigr)$ 并将其**截断至次数 $< C$** 为多项式*
   $$B(z) \;:=\; \sum_{n=0}^{C-1} \bigl([z^n] A(z)\bigr)\, z^n.$$
   *则全部大部 $y \ge C$ 的抬升权重与素数顶点值严格满足：*
   $$p_y \;=\; y\,[z^y] \ln B(z) \quad (\forall\, y \ge C), \qquad \delta(\pi) \;=\; H\,[z^H] \ln B(z).$$
3. *（自动 $\emptyset$-正交）因为 $\exp\bigl(\sum_{j=m}^{C-1}\frac{a_j}{j}z^j\bigr)\cdot\exp\bigl(+\sum_{y \ge C}\frac{p_y}{y}z^y\bigr) = \exp(\ln B(z)) = B(z)$ 是次数 $< C \le H$ 的多项式，其 $[z^H]$ 系数恒为零，故每个抬升 $\delta \in \mathcal{V}_K^\perp$ 自动满足 $\langle \mathbf{1}, \delta \rangle = 0$。* $\blacksquare$

### 7.2 $u_{\mathrm{eff}}(\theta)$ 非单调性起源与精确根 $u_{\mathrm{crit}}$

- **$\theta = 0$（$c = 1$）**：无非平凡 Type-I 约束，合数恒 $+1$ 最优至 $\mu_s(\mathcal{T}_s\setminus\{\pi\}) = 1 \iff u\omega(u) = 2$。经 160 点复合 GL8 与独立 RK4 均核对至 12 位小数（`[II.1]`）：**$u_{\mathrm{eff}}(0) = u_{\mathrm{crit}} = 3.565846621968\ldots$**（严格异于 $2e^\gamma = 3.562144835980\ldots$）。
- **$\theta = 1/2$ 下探至 `3.448 < u_crit` 与 $\theta > 2/3$ 单调攀升**：$\theta = 1/2$ 处中央三素数三角形 $P_3^{\mathrm{avoid}} = \{\alpha_i < 1/2\}$ 落于光滑核内部形成奇偶缓冲，拉低 $u_{\mathrm{eff}}$；越过 $\theta = 2/3$（$c < 1/3$）后光滑核部件数 $\ge \lceil 1/c \rceil \ge 4$，Liouville 存活衰减推动 $u_{\mathrm{eff}}$ 从 `3.562` 攀升至 `3.786`（$3/4$）、`4.191`（$4/5$）。

### 7.3 修补版半 Dickman 双零更新抬升与严格非归零（定理 7.2）

**定理 7.2（严格非归零与修补版半 Dickman 双零更新抬升 `[T]+[C]`）.**
*固定 $u \ge 10$ 与 $s = c/u$，将对数因子按 $1/c$ 重标使光滑核区间 $[s, c]$ 变为 $[1/u, 1]$，总和变为 $V = 1/c$。定义支于 $[2/u, 1]$ 的半 Dickman 概率密度 $\tilde{\rho}_u$：在 $[2/u, 0.40]$ 上解 Volterra 方程 $G_{\tilde{\rho}}(v) \equiv \frac{1}{2}$，在 $[0.40, 1]$ 上取 $1/v$-加权凸包 $\tilde{\rho}_u(v) = \kappa_u/v$ 承接余量 $Q_{\mathrm{rem}}(u)$。将其缩放到 $[1/u, 1/2]$ 得 $\tilde{\mu}_u(v) := 2\tilde{\rho}_u(2v)$（使卷积 $\tilde{\mu}_u * \tilde{\mu}_u$ 严格支于 $[2/u, 1] \subseteq [0,1]$，零粗糙度泄漏），由光滑核乘性抬升构造*
$$F_1(\lambda) := (-1)^k \prod_{r=1}^k G_{\tilde{\rho}}(2 v_r), \qquad F_2(\lambda) := (-2)^k \prod_{r=1}^k G_{\tilde{\rho}}(2 v_r), \qquad H_2 := F_2 - 2 F_1 = (-1)^k (2^k - 2) \prod_{r=1}^k G_{\tilde{\rho}}(2 v_r).$$
*则 **$H_2(\pi) = 0$**，且对 $\delta := \alpha\,\delta_{\mathrm{Liou}}^{(s,c)} - \beta\,H_2 \in \mathcal{V}_{1-c}^\perp(\mathcal{T}_s)$（取 $\beta = e^{-2\Lambda(\tilde{\rho}_u)/c}$、$\alpha = 1 + \frac{1}{2}\beta$）：*
1. *（凸组合闭合与双零护栏）对一切 $y > 1$，$G_{\tilde{\rho}}(y) = \int_{2/u}^1 G_{\tilde{\rho}}(y-t)\tilde{\rho}_u(t)\,dt$ 为前值凸组合，故全局极值 $\inf_{y \ge 2/u} G_{\tilde{\rho}}(y)$ 与 $\sup_{y \ge 2/u} \frac{\ln(2G_{\tilde{\rho}}(y))}{y}$ 严格取自紧区间 $[2/u, 1]$！高分辨核验 $G_{\min} = 0.50000 \ge \frac{1}{2}$ 且 $2\Lambda(\tilde{\rho}_{160}) = 1.86247 < 1.87$，从而对一切 $k \ge 2$ 合数满足 $\frac{1}{2} \le (2^k - 2)\prod_{r=1}^k G_{\tilde{\rho}}(2v_r) \le e^{2\Lambda/c}$，保证 $\|\delta|_{\mathrm{comp}}\|_\infty \le 1$ 且 $-\delta(\pi) = \bigl(1 + \frac{1}{2} e^{-2\Lambda/c}\bigr) h_u(u/c)$。*
2. *（修补后的光滑核 Liouville 存活下界）真实存活函数 $h_u(w)$ 在 $[0,1)$ 恒 $0$、$[1,u]$ 恒 $1$，在 $w > u$ 上满足 $h_u(w) = \int_1^{\min(u, w-1)} \frac{\rho(t-1)}{t} h_u(w-t)\,dt$。由 $[1, u+1]$ 上的精确值 $h_u(w) = 1 - \rho(w-1) \ge 1 - \rho(u-1)$ 出发对 $\lfloor w \rfloor$ 归纳，严格证出全局下界：*
   $$h_u(w) \;\ge\; \bigl(1 - \rho(u - 1)\bigr)\,e^{-\alpha(u)(w - 1)} \qquad (\forall\, w \ge 1), \qquad \alpha(u) \;\le\; \frac{\rho(u)}{\int_0^{u-1}\rho(x)\,dx},$$
   *其中 $\alpha(u) > 0$ 为 $\int_1^u e^{\alpha(u)t}\frac{\rho(t-1)}{t}\,dt = 1$ 的唯一正根。*
3. *（严格非归零与多项式乘对数下界率）凡满足 $-\ln(1-\rho(u-1)) + \alpha_{\mathrm{ub}}(u)(u/c - 1) \le \ln\bigl(1 + \frac{1}{2} e^{-2\Lambda(\tilde{\rho}_u)/c}\bigr)$ 即证 $v_2^*(c/u; \mathcal{V}_{1-c}) \le 0$。联立精确 Wheeler 正幂级数 Dickman $\rho(u)$，自洽给出有限-$c$ 下界 **`5/6: 0.01985`、`7/8: 0.01345`、`9/10: 0.00959`、`19/20: 0.00326`**；当 $c \to 0^+$ 时因 $\rho(u-1) \ll \alpha(u) u/c$，由 $\rho(u) = u^{-u(1+o(1))}$ 反演即得对一切 $c \in (0, 1/2]$ 严格成立：*
   $$\mathrm{Floor}_{\mathrm{MachC}}(1 - c) \;\ge\; \frac{c^2\,\ln(1/c)}{1.87 + o(1)} \;>\; 0, \qquad u_{\mathrm{eff}}(1 - c) \;\le\; \frac{1.87 + o(1)}{c\,\ln(1/c)}.$$ $\blacksquare$

### 7.4 升级版补对偶 Poisson–Dickman 极限（定理 7.3）与主平衡方程开放缺口

**定理 7.3（补对偶 $c \to 0^+$ 极限与 `3.06` 升级上界 `[T]+[C]`）.**
*对任意固定 $u > 1$，考察两个属于 $\mathcal{V}_{1-c}(\mathcal{T}_{c/u})$ 且在素数顶点取 $1$ 的线性权：*
1. *（升级权 $V^{(1-c,1)}$）$V^{(1-c, 1)}(\lambda) := \sum_{\sigma(m) \le 1-c} (-1)^{|m|}(1 - \sigma(m))$ 在合数上精确恒等于 $(-1)^{|\lambda|+1} c \sum_{S \subseteq \Pi,\;\sum y < 1} (-1)^{|S|}\sum_{y \in S} y$（有限单纯形 $H=20, m=2, K=16$ 误差 `< 1e-13`），当 $\Pi = \emptyset$ 时恒为零。在 $c \to 0^+$ 下其 $L^1$ 范数收敛至*
   $$\lim_{c \to 0^+} \bigl\|V^{(1-c,1)}\bigr\|_{L^1(\mathcal{T}_{c/u}\setminus\{\pi\})} \;=\; e^{-\gamma}\,u\,\mathbb{E}_{\Pi \sim \mathrm{PPP}([1/u, 1],\,dx/x)}\!\left[\left|\sum_{\substack{S \subseteq \Pi\\ \sum y < 1}} (-1)^{|S|}\sum_{y \in S} y\right|\right],$$
   *经精确 $k=0,1,2$ 解析积分配分层 $k \ge 3$ 估值（`[II.2]`），该极限在 **`u ~ 3.069`** 越过 `1`（$u=3.06$ 处 $< 1 < u=3.07$），无条件强化上界至：*
   $$\liminf_{\theta \to 1^-} u_{\mathrm{eff}}(\theta) \;\ge\; 3.06, \qquad \mathrm{Floor}_{\mathrm{MachC}}(1 - c) \;\le\; \frac{c}{3.06 - o(1)}.$$
2. *（Selberg 对照权 $V_{\mathrm{Sel}}^{(1-c)}$）$\frac{1}{1-c}\sum_{\sigma(m)\le 1-c}(-1)^{|m|}(1-c-\sigma(m))$ 的补极限对应 $\sum_{S\subseteq \Pi,\;\sum y < 1}(-1)^{|S|}(1-\sum y)$，在 **`u ~ 2.514`** 越过 `1`（$u=2.51$ 处 $< 1$），对应对照上界 $\frac{c}{2.51 - o(1)}$。* $\blacksquare$

**主平衡方程与诚实开放问题 `[N]`**：将光滑核衰减 $1 - h_u(u/c) \sim 1 - e^{-\alpha(u)u/c}$ 与零粗糙度奇偶亏空 $\Delta_0(c) := 2 - M_{+,U}^*(0^+; \mathcal{V}_{1-c})$ 对齐得 $\alpha(u_{\mathrm{eff}})\,u_{\mathrm{eff}}/c \asymp \Delta_0(c)$。在修净后的 $\theta = 4/5$ 精确 `0.8000` 切片（$u_{\mathrm{eff}} = 4.191$）上，比值 $(\alpha_{\mathrm{ub}} u_{\mathrm{eff}}/c)/c^2$ 从 $\theta=3/4$ 的 `1.148` 跌至 **`0.89–0.92`**（`0.902`），故不存在平坦 `1.12–1.15` 高原；最终判定 $\lim_{\theta\to 1^-} u_{\mathrm{eff}}(\theta) = +\infty$ 抑或收敛至有限大常数 $u_\infty > 4.4$ 仍需在任意大固定 $u$ 上构造 $c \to 0^+$ 时 $\|V\|_{L^1} < 1$ 的显式原筛权，作为明确的开放问题留待后续研究。
