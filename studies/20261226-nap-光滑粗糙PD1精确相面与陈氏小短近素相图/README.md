# 光滑粗糙 PD(1) 精确相面与陈氏小短近素相图（SV-113）

2026-12-26 · 作者 `nap` · [专题复算脚本](verify.py)

**整数二元哥德巴赫猜想（$1+1$）尚未证明，逐偶数筛法奇偶壁垒（$w_- = 1 - \lambda\otimes\lambda$）尚未打破。**

本专题整合四条经独立敌对反审修订后的纯数学分析与离线计算线，统一刻画移位素数 $\{N - p\}$ 上**光滑性（$P^+(N - p) \le N^\alpha$）与粗糙性（$P^-(N - p) > N^\beta$）的精确信息论相面**，并给出**近素陈氏筛（$N = p + P_2,\; P^-(P_2) > N^\beta$）**、**小素数陈氏筛（$p_1 \le N^\phi$）**、**平衡短区间陈氏筛（$|p - N/2| \le N^\phi$）**、**已证 GRH 几乎所有小素数哥德巴赫例外集**与**非对称 Lemoine 2-进不对称性**的零抽样缺口定向区间与精确有理认证。文中全部已反审修订（含光滑 $L^\infty$ 密度补证、Lichtman `arXiv:2309.08522` 命题 6.6 的已发表与条件口径严格隔离、Richert $P_2/P_3$ 放开 $\gamma < \theta$ 重算、去上限小素数 `S1` 重算、五段 GRH 证明的边界光滑化补丁及短区间 2026 年 12 月预印本前沿）均已落地且零被证伪断言。

> **2026 学术基线说明：** 经典黎曼猜想（RH）与 $\mathrm{GL}(1)$ 狄利克雷广义黎曼猜想（GRH）已于 2026-11-20 由 Levent Alpöge 以 Lean 4 形式化证明并通过 Lean FRO 标准公理验真（传统期刊同行评审进行中）。下文因此将素数算术级数分布水平 $\theta = 1/2$ 与短区间水平 $\theta(\phi) = \phi - 1/2$ 作为既成基线，同时严格区分连续/有限划分模型（$\mathrm{PD}(1)$、`Ewens(L)`）、已发表输入（`[PUB]`）、条件输入（`[CND]`）与未评审预印本前沿。

| 板块 | 核心已认证结论 | 敌对反审关键修订与边界 |
| :--- | :--- | :--- |
| **一、光滑粗糙 $\mathrm{PD}(1)$ 精确相面** | 对所有 $\theta \in (0, 1)$ 与 $C \in (1/\ln 2,\, 2]$，精确等式 $\alpha_{\min}^{\mathrm{PD}(1)}(\theta;\, f \le C) = (1 - \theta)e^{-1/C}$；无上界 $\alpha_{\min}^{\mathrm{PD}(1)}(\theta)$ 在 $\theta = 1/2$ 处发生精确一阶跃变（$1/2 \to \frac{1}{2\sqrt{e}} \approx 0.303265$，跃差 `0.196735`）；`Ewens(L)` 充要刻画与四角 $O(L^{-2})$ Liouville 对偶 | $\theta < 1/2$ 改用有界 $L^\infty_+$ 密度替代奇异原子测度；$f \le C$ 升级为全 $\theta \in (0,1)$ 精确等式并消去 $\theta=1/2$ 跃变；四角渐近显式排除 $u \in \{1, 2\}$；实数坩埚严格区分双线性自哥猜与线性移位粗糙度 |
| **二、近素陈氏 $\beta_{\max}$ 与精确 `Fraction` 奇偶钳夹** | 无条件 BV / 已证 GRH `(1/2, 1/2)` `PartP4` 认证 $\beta_{\max}(1/2) \ge 0.1670 > 1/6$（优化 $g_1 = 0.234$ 达 **`>= 0.1680`**）；$\theta \ge 2/3$ 击穿线性筛上限 $\theta/2$（`0.3398, 0.3883, 0.4126, 0.4588, 0.4995`）；$\theta < 1/2$ 精确坍缩 $\beta_{\mathrm{Chen}}^{\mathrm{PD}(1)}(\theta) = 0$；`Ewens(8..16)` 8/8 精确 `Fraction` Farkas 钳夹对偶 | **撤回** `DirSw >= 0.2927` 的 `[PUB]` 宣称：在 Lichtman `arXiv:2309.08522` 命题 6.6 下，严格 `[PUB]` `DirSw` 仅证 **`>= 0.2389`**，一步 `BuchSw` 证 **`>= 0.2627`**（乐观天花板 `<= 0.2685`）；`0.2927` 仅属平坦水平 `153/256` 下的 `[CND]` 标杆；全部下界严格向下截断；Selberg 特征界限定于 $\beta \ge 1/3$ |
| **三、小素数 / 短区间陈氏相图、GRH 例外集与 Lemoine** | 零抽样缺口 2D 盒子认证最优 Richert $P_2 \in [0.53544, 0.53664]$、$P_3 \in [0.353050, 0.353270]$（$\phi \in [0.853050, 0.853270]$）、短区间陈氏 `[0.972646, 0.972802]`、去上限满 EH `S1 <= 0.54665`、`S2 <= 0.36310`；五段已证 GRH $E(X; H)$ 与 `99,999` 偶数 $p_{\min}$ / `49,997` 奇数 Lemoine `2x` 2-进不对称普查 | 撤回硬编码 $\gamma = \theta$ 的 Richert 旧下界与设帽 `S1` 旧下界；已证 GRH 下 `S1` 有效域扩至全 $\phi > 1/2$；五段 GRH 证明补入光滑截断 $\tilde{S}_{2X}$ 消除 Gallagher 上端点误差；单列 2026 年 12 月未评审预印本 `hexagon:2612.01170`（`0.955285`）与 `zenodo:24910539`（`0.969`） |

---

## 0. 记号与约定

| 符号 | 含义与口径约定 | 出现位置 |
| :--- | :--- | :---: |
| $\mathrm{Ewens}(L),\; \mathrm{PD}(1)$ | 整数划分 $\pi \vdash L$ 上的均匀轮换测度 $P_L(\pi) = \prod_j (j^{m_j} m_j!)^{-1}$；连续 Poisson–Dirichlet(1) 极限空间 | §1–§3 |
| $\sigma(S),\; D_S(\pi),\; \mathcal{V}_r^{(L)},\; \mathcal{V}_\theta$ | 子多重集和 $\sum_{x \in S} x$；多重组合计数 $\binom{\pi}{S}$；由 $\sigma(S) \le r$ 或 $\sigma(S) \le \theta$ 张成的线性观测空间 | §1–§2 |
| $\lambda(\pi),\; \lambda(n),\; w_\pm$ | 划分 Liouville 符号 $(-1)^{|\pi|}$ 与整数 $(-1)^{\Omega(n)}$；奇偶敌手 $w_- = 1 + \lambda$（消素数）与 $w_+ = 1 - \lambda$ | 全文 |
| $\rho(u),\; \omega(u)$ | Dickman 光滑函数（$u\rho'(u) = -\rho(u-1)$）与 Buchstab 粗糙函数（$(u\omega(u))' = \omega(u-1)$） | 全文 |
| $\mathcal{F}_{\mathrm{sm}}(\theta, \alpha),\; \alpha_{\min}^{\mathrm{PD}(1)}(\theta;\, f \le C)$ | 消去所有 $x_1(\pi) \le \alpha$ 划分的非负保矩密度集（可选上界 $f \le C$）及其不可行下确界阈值 | §1 |
| $C_2,\; C(N),\; \mathfrak{S}(N),\; U(N),\; H_N$ | 孪生素数常数 $C_2 \approx 0.6601618$；$C(N) = C_2\prod_{p \mid N,\, p > 2}\frac{p-1}{p-2}$；$\mathfrak{S}(N) = 2C(N)$；$U(N) = \mathfrak{S}(N)\frac{N}{(\log N)^2} = 2H_N$ | §2–§3 |
| $\widetilde{F}(s),\; \widetilde{f}(s),\; F_{\mathrm{norm}},\; f_{\mathrm{norm}}$ | 归一线性筛函数 $\widetilde{F} = e^{-\gamma} F = 2F_{\mathrm{norm}}$、$\widetilde{f} = e^{-\gamma} f = 2f_{\mathrm{norm}}$（$F_{\mathrm{norm}}(s) = 1/s$ 于 $(0, 3]$；$f_{\mathrm{norm}}(s) = \ln(s-1)/s$ 于 $[2, 4]$） | §2–§3 |
| $S_2(\beta),\; r_{1+2}^{(\beta)}(N),\; C_{\mathrm{True}},\; C_{w_-}$ | $\beta$-粗糙半素数 $\{q_1 q_2 : N^\beta < q_1 \le q_2\}$；近素陈氏计数；渐近密度 $1 + \ln\frac{1-\beta}{\beta}$ 与 $2\ln\frac{1-\beta}{\beta}$ | §2 |
| $\phi,\; \theta_{\mathcal{A}},\, \theta_{\mathcal{B}},\, \theta_{\mathcal{B}}^{\mathrm{rel}}$ | 小素数/短区间指数 $H = N^\phi$；$\mathcal{A}$ 与切换集 $\mathcal{B}$ 的绝对分布水平；相对切换水平 $\theta_{\mathcal{B}}^{\mathrm{rel}} = \theta_{\mathcal{B}}/\phi$ | §3 |
| $E(X; H),\; p_{\min}(N),\; p_{1,\min}^{\mathrm{Lem}},\, p_{2,\min}^{\mathrm{Lem}}$ | $(X, 2X]$ 中无 $p_1 \le H$ 哥德巴赫表示的偶数个数；最小哥猜素数；Lemoine $p_1 + 2p_2 = N$ 的最小 $p_1, p_2$ | §3 |

---

## 一、光滑粗糙 $\mathrm{PD}(1)$ 精确相面与四角 Liouville 对偶

二元哥德巴赫要求移位素数 $N - p$ 满足**粗糙条件** $P^-(N - p) > N^{1/2}$，在直至满 Elliott–Halberstam（$\theta = 1^-$）的整个区间上均被 $w_- = 1 + \lambda$ 彻底奇偶锁死。将方向反转为**光滑移位素数** $P^+(N - p) \le N^\alpha$ 后，信息论相面不仅没有奇偶壁垒（$\theta = 1^-$ 时 $\alpha_{\min} = 0^+$），而且在离散 `Ewens(L)`、连续 $\mathrm{PD}(1)$ 与有界密度（Brun–Titchmarsh 上界 $f \le C$）三种设定下均可完全精确求解。

### 1.1 定理 1.1：有界密度（Brun–Titchmarsh $C$）精确等式相面

设 $\mathcal{F}_{\mathrm{sm}}(\theta, \alpha;\, f \le C) := \{ f \in L^\infty_+(\mathrm{PD}(1)) : 0 \le f \le C,\; f \in 1 + \mathcal{V}_\theta^\perp,\; f(\pi) = 0 \text{ 对一切 } x_1(\pi) \le \alpha \}$。

**定理 1.1（全 $\theta \in (0, 1)$ 精确 Brun–Titchmarsh $C$ 光滑相面）：** 对**一切** $\theta \in (0, 1)$ 与一切 $C \in \bigl(\frac{1}{\ln 2},\; 2\bigr]$（其中 $\frac{1}{\ln 2} \approx 1.442695$），有**精确等式**：
$$
\alpha_{\min}^{\mathrm{PD}(1)}(\theta;\; f \le C) \;=\; (1 - \theta)\,e^{-1/C}.
$$

**证明要点与双向边界锐度：**
1. **下界构造（乘性 Volterra 幸存者 $f_{\alpha, C}$）：** 对任意 $\alpha \le (1 - \theta)e^{-1/C}$，令 $\gamma := C - 1 \in (0, 1]$，$u_0 := \alpha e^{1/C} \le 1 - \theta < 2\alpha$。定义 $c_C(v) = +1$（$0 < v \le 1$），$c_C(v) = -\gamma$（$1 < v \le e^{1/C}$），并对 $v > e^{1/C}$ 递推 $c_C(v) = \int_1^{e^{1/C}} c_C(v - y)\,\frac{C\,dy}{y}$。因为核 $\frac{C\,dy}{y} > 0$ 积分为 $1$，归纳得 $c_C(v) \in [-\gamma, 1]$，且区间的四个角点满足 $(-\gamma)^2 \le 1$，故乘积 $h_{\alpha, C}(\pi) := \prod_{x \in \pi} c_C(x/\alpha) \in [-\gamma, 1]$，进而 $f_{\alpha, C}(\pi) := 1 - h_{\alpha, C}(\pi) \in [0, C]$ 处处成立并在 $\{x_1 \le \alpha\}$ 恒为零。记 $M_h(u) := \mathbb{E}_{\mathrm{PD}(u)}[h_{\alpha, C}]$，由于 $u_0 < 2\alpha$，在 $[\alpha, u_0]$ 上恰为 $M_h(u) = 1 - C\ln(u/\alpha)$ 并命中 $M_h(u_0) = 0$。对 $u > u_0$，将 $F(u) := \int_{u - u_0}^u c_C(z/\alpha) M_h(u - z)\,dz$ 利用 Lipschitz 函数 $M_h(t) = 1 + \int_0^t M_h'(w)\,dw$ 作 Fubini 交换（**无需对不连续核 $c_C$ 求导**），直接得 $F(U) - F(u_0) \equiv 0$；再由迭代 $|M_h(u)| \le ((u - u_0)/u_0)^n / n! \to 0$ 得 $M_h \equiv 0$ 于 $[u_0, \infty)$。由 $\mathrm{PD}(1)$ Palm 残余律即证 $f_{\alpha, C} \in \mathcal{F}_{\mathrm{sm}}(\theta, \alpha;\, f \le C)$。
2. **区间 $(1/\ln 2,\, 2]$ 两端锐度：** 若 $C > 2$，含两个落入 $(\alpha, \alpha e^{1/C}]$ 部件的划分使 $f_{\alpha, C} = 1 - (C - 1)^2 < 0$（如 $C = 2.05$ 给 `-0.1025`）；若 $C \le 1/\ln 2$，则 $u_0 \ge 2\alpha$ 使延迟项在 $(2\alpha, u_0]$ 打破 $M_h(u - \alpha) = 1$，留下 $M_h(u_0) = C^2\int_2^{e^{1/C}} \frac{\ln(t-1)}{t}\,dt > 0$（如 $C = 1.25$ 给 `+0.01725`）。
3. **上界证明（4 行 Palm 并界，适用于全 $\theta \in (0, 1)$ 与所有 $C > 0$）：** 任取 $\alpha > (1 - \theta)e^{-1/C}$ 与满足 $0 \le f \le C$ 的 $f \in \mathcal{F}_{\mathrm{sm}}(\theta, \alpha)$。令 $W_+(\pi) := \#\{R \subset \pi^{(\ge \epsilon)} : \max(R) \le \alpha,\; \sigma(R) \in [\theta - \delta - \epsilon, \theta - \epsilon]\} \in \mathcal{V}_\theta$，并记 $Q(\pi) := \sum_{R \text{ in } W_+} \#\{x \in \pi \setminus R : x > \alpha\}$。在一切非光滑划分（$x_1(\pi) > \alpha$）上必有 $x_1(\pi) \in \pi \setminus R$，故 $W_+(\pi) \le Q(\pi)$ 逐点成立，从而
$$
\mathbb{E}_{\mathrm{PD}(1)}[W_+] \;=\; \mathbb{E}_f[W_+] \;\le\; C\,\mathbb{E}_{\mathrm{PD}(1)}[Q] \;\le\; C\max\!\left(0,\; \ln\frac{1 - \theta + \delta + \epsilon}{\alpha}\right)\mathbb{E}_{\mathrm{PD}(1)}[W_+].
$$
由于 $C\ln((1 - \theta)/\alpha) < 1$ 且 $\mathbb{E}[W_+] > 0$，取足够小 $\delta, \epsilon$ 即得矛盾。

**结构推论：** 一旦施加任何经典 Brun–Titchmarsh 上界 $f \le 2$，无上界相面在 $\theta = 1/2$ 处的一阶跃变**完全消失**，整条曲线平滑延续为 $\frac{1 - \theta}{\sqrt{e}}$。脚本在 `Ewens(7, 9, 10)` 的 $r < L/2$ 处以精确有理规划认证了 $f \le 2$ 立刻击溃 Sticky-Atom 跃变（如 $L = 10, r = 3$ 临界 $s$ 从无上界 `7` 骤降至 `<= 5`）。

### 1.2 定理 1.2：无上界连续相面、$\theta = 1/2$ 一阶跃变与离散 `Ewens(L)` 充要刻画

**定理 1.2（无上界连续 $\mathrm{PD}(1)$ 光滑相曲线）：** 在 $L^\infty_+(\mathrm{PD}(1))$ 密度空间内，对全部 $\theta \in (0, 1)$ 精确成立：
$$
\alpha_{\min}^{\mathrm{PD}(1)}(\theta) \;=\; \begin{cases} 1 - \theta, & \theta \in (0, 1/2), \\[6pt] \dfrac{1 - \theta}{\sqrt{e}}, & \theta \in (1/2, 1), \\[8pt] 0^+, & \theta = 1^-. \end{cases}
$$
- **$\theta \in (0, 1/2)$ 的 $L^\infty_+$ 光滑化构造（反审补证）：** 奇异测度 $\delta_{1-\theta} \cup \theta\,\mathrm{PD}(1)$ 不关于 $\mathrm{PD}(1)$ 绝对连续；将最大部平滑分布于区间 $(\max(\alpha, 1/2), 1 - \theta)$ 得有界非负密度
  $$
  f_{\theta, \alpha}(\pi) \;=\; \frac{\mathbf{1}_{x_1(\pi) \in (\max(\alpha, 1/2),\; 1 - \theta)}}{\ln\!\bigl((1 - \theta)/\max(\alpha, 1/2)\bigr)} \;\in\; \mathcal{F}_{\mathrm{sm}}(\theta, \alpha) \cap L^\infty_+(\mathrm{PD}(1)),
  $$
  既严格留在密度空间内，又解释了为何当 $\alpha \uparrow 1 - \theta$ 或 $\theta \uparrow 1/2^-$ 时 $\|f_{\theta, \alpha}\|_\infty \to \infty$（因而受 $f \le C$ 约束时必然瓦解）。匹配上界由 2 行单部对偶见证 $W_{\theta, \alpha}(\pi) = \sum_{x \le \theta} x - (1 - \alpha) \in \mathcal{V}_\theta$ 给出。
- **$\theta \in (1/2, 1)$ 的有限子集对偶见证：** 取尺度层级 $0 < \epsilon = \delta^4 \ll \eta = \delta^2 \ll \delta \ll 2\theta - 1$，记 $\tau_\epsilon(\pi) := \sum_{x < \epsilon} x$，构造 $W_{\mathrm{final}} := W_+ - W_- - P \in \mathcal{V}_\theta$（其中 $W_\pm$ 计数 $\pi^{(\ge \epsilon)}$ 中不交有限子集对 $(R, S)$，$P = \frac{1}{\eta}W_+\tau_\epsilon$）。其 Palm 惩罚期望 $\mathbb{E}_{\mathrm{PD}(1)}[P] = \frac{\epsilon}{\eta}\mathbb{E}_{\mathrm{PD}(1)}[W_+]$ 精确消去 $(1 - \sigma(R \cup S))$，并在全部非光滑划分上逐点满足 $W_{\mathrm{final}}(\pi) \le 0$（脚本对 5 组极端参数共 `250/250` 随机非光滑划分零反例，并在 `Ewens(10)` 精确有理认证 Palm 恒等式）。
- **$\theta = 1/2$ 一阶跃变与文献信息论定位：** 左极限 $\alpha_{\min}(1/2^-) = 0.500000$，右极限 $\alpha_{\min}(1/2^+) = \frac{1}{2\sqrt{e}} = \mathbf{0.30326533\dots}$，一阶跃降高度 $\Delta\alpha = \frac{\sqrt{e} - 1}{2\sqrt{e}} = \mathbf{0.19673467\dots}$。因为乘性 Volterra 幸存者天然满足 $0 \le f_\alpha \le 2$，由此精准刻画移位素数光滑性经典纪录：

| 文献 / 基准 | 指数 $\alpha$ | 所需水平 $\theta_{\mathrm{req}} = 1 - \alpha\sqrt{e}$ | $\mathrm{PD}(1)$ 信息论解读 |
| :--- | :---: | :---: | :--- |
| 开 BV 极限（$\theta = 1/2^-$，无 BT 上界） | `0.500000` | `0.500000^-` | 无界密度 $f_{\theta, \alpha}$ 锁定 |
| **Friedlander (1989)**（BV $\theta = 1/2$） | **`0.3033`** | **`0.500000^+`** | **精确触达 $\frac{1}{2\sqrt{e}} = 0.303265$（$\mathcal{V}_{1/2}$ + $C=2$ 信息论最优）** |
| **Baker–Harman (1998)**（*Acta Arith.* 83.4） | `0.2961` | `0.511814` | 突破 $1/2$ 地板，必须动用 $\theta > 1/2$ 或 $C < 2$ |
| **Lichtman (2022, `arXiv:2211.09641`)** | **`0.2844`** | **`0.531104`** | 四线性 AP 水平 $\theta = 17/32 = 0.531250$ |
| **$\mathrm{PD}(1)$ 精确地板（$\theta = 17/32$）** | **`0.284311`** | **`0.531250`** | **Lichtman 距信息论精确地板仅差 `0.00009`（`0.03%`）** |
| 满 Elliott–Halberstam（$\theta = 1^-$） | `0^+` | `1^-` | 光滑性零奇偶壁垒 |

**定理 1.3（离散 `Ewens(L)` 充要刻画与唯一精确平局）：** 对任意 $L \ge 2$、$1 \le r \le L - 1$ 与 $1 \le s \le L$，
$$
\mathcal{F}_{\mathrm{sm}}^{(L)}(r, s) = \emptyset \iff \begin{cases} s \ge L - r, & r < L/2, \\[4pt] \mathbb{P}_{\mathrm{Ewens}(L - r)}(\max \le s) > \dfrac{1}{2}, & r \ge L/2. \end{cases}
$$
对一切 $u_0 \ge 1$ 与 $1 \le s \le u_0$，等式 $\mathbb{P}_{\mathrm{Ewens}(u_0)}(\max \le s) = 1/2$ **当且仅当 $(u_0, s) = (2, 1)$**（由调和尾和 $H_{u_0} - H_s$ 的唯一最高 2-进赋值分母证得，脚本穷举验证至 $u_0 = 250$）；此时离散乘性 Volterra 序列 $c_m = (-1)^{m-1}$ 精确退化为 $f = 1 - (-1)^L \lambda$。脚本在 $L = 2..8$ 上完成全部 `168/168` 精确有理 Phase-I 单纯形/Farkas 校验，并在 $L = 2..18$ 完成 `1938/1938` 构造性原对偶证书认证。

### 1.3 定理 1.4：四角 Liouville 对偶、中带奇偶锁与实数坩埚

**定理 1.4（四角精确生成函数对偶与跳跃点限定）：** 由恒等式 $\exp(-\sum_{j=1}^s z^j/j) = (1 - z)\exp(+\sum_{j>s} z^j/j)$，对一切 $L \ge 1, s \ge 1$（约定 $\mathbb{P}_0 = 1$）精确成立：
$$
\mathbb{E}_{\mathrm{Ewens}(L)}[\lambda\,\mathbf{1}_{\max \le s}] \;=\; \Delta_L\,\mathbb{P}_{\mathrm{Ewens}(L)}(\min > s), \qquad
\mathbb{E}_{\mathrm{Ewens}(L)}[\lambda\,\mathbf{1}_{\min > s}] \;=\; \Delta_L\,\mathbb{P}_{\mathrm{Ewens}(L)}(\max \le s).
$$
令 $u = L/s$：
- 对**一切 $u \in (1, 2) \cup (2, \infty)$**（**必须显式排除 $u = 1$ 与 $u = 2$**），带号光滑偏置的首阶非零项落于 **$O(L^{-2})$**：$\mathbb{E}_L[\lambda\,\mathbf{1}_{\max \le s}] \sim \omega'(u)/s^2$，其中 $\omega'(u)$ 满足微分 Buchstab 方程 $u\omega''(u) + 2\omega'(u) = \omega'(u - 1)$ 并绕零振荡。在排除点 $L = s + 1$（$u = 1 + 1/s$）处精确等于 $+1/(s+1) = O(L^{-1})$；在 $u = 2$ 处 $s^2\mathbb{E}_L$ 从 $-1/4$ 跳至 $+1/4$。因此在连续极限中 $w_- = 1 + \lambda$ 保留 **$100\%$** 的 Dickman 光滑质量。
- 相反，粗糙性的带号偏置 $-\rho(u - 1)/L$ 与主项 $u\omega(u)/L$ 同阶，给出精确 $w_-$ 存活率 $1 - \frac{\rho(u - 1)}{u\omega(u)}$，在哥德巴赫粗糙带 $u \in [1, 2]$ 恒为零。

**中带半光滑奇偶锁二分（修订精确表述）：** 对半光滑带 $\{\beta < P^- \le P^+ \le \alpha\}$（$0 \le \beta < \alpha \le 1$），定义连续允许部数集 $K(\beta, \alpha) := \bigl((1/\alpha, 1/\beta) \cap \mathbb{Z}\bigr) \cup (\{1\} \text{ 若 } \alpha = 1)$。在非空前提 $K(\beta, \alpha) \ne \emptyset$ 下（排除如 $(1/3, 1/2)$ 这类零测空带）：若 $K \subset 2\mathbb{Z} + 1$ 则被 $w_-$ 锁死（如哥猜带 $(1/2, 1]$ 与 $(1/4, 1/2)$），若 $K \subset 2\mathbb{Z}$ 则被 $w_+$ 锁死（如 $(1/3, 2/3)$），若兼含奇偶则奇偶自由（纯光滑 $\beta = 0$ 恒自由；离散 `Ewens(L)` 另须计入边界整数 $k = 1/\alpha$）。

**实数光滑粗糙坩埚与反极性奇异级数（$N \le 200{,}000$）：**
- **线性与双线性严格分列：** 在 $N = 200{,}000$ 上，删点/翻转零哥猜敌手 `Adark`、`Sglob`、`fflip` 的**双线性自哥猜计数** $r_f(N) = \sum f(a)f(N-a)$ 均为 `0.0000`，但在**线性移位素数粗糙度** $\sum f(a)\mathbf{1}_{N-a \in \mathbb{P},\, N-a > \sqrt{N}} / \sum f$ 上分别保留 `0.0850`（`54%`）、`0.0788`（`50%`）与 `0.1573`（`100%`），唯独移位 Liouville 敌手 `w-_sh` 坍缩至 `0.0000`；而在光滑带 $\alpha \in [0.20, 0.60]$ 上全部敌手均保留 `TRUE` 约 `94%–112%` 的光滑密度。
- **反极性局部光滑奇异级数：** 设 $\sigma = \sigma(N, y)$ 为 Hildebrand–Tenenbaum 鞍点，逐素数 $q$-进赋值局部因子（已对 $q \in \{2, 3, 5, 7\}$ 穷举 $\bmod\, q^5$ 核验至 $10^{-12}$）为
  $$
  \delta_q(N; \sigma) \;=\; \begin{cases} \dfrac{1 - q^{-\sigma}}{1 - q^{-1}} < 1, & q \mid N, \\[8pt] \dfrac{q(q - 2 + q^{-\sigma})}{(q - 1)^2} > 1, & q \nmid N. \end{cases}
  $$
  因为 $\sigma < 1$，小素因子 $q \mid N$ **放大**哥猜奇异级数 $\mathfrak{S}(N)$，却**压制**移位光滑性。在 $\alpha = 0.25$（$y = 21$）处，$N = 199{,}980 = 2^2\cdot 3^2\cdot 5\cdot 11\cdot 101$（整除 $y \le 21$ 内 8 个素数中的 4 个）使 $\mathfrak{S}(N)$ 相对 $199{,}996$ 提升 `2.99x`，却将实测光滑密度压低 **`9.32x`**（`0.00189` 对 `0.01763`）；改用 $N$-互素鞍点并补全 $q > y$ 收敛 Euler 尾积后，四个测试偶数的 `Obs/Pred_cop` 全部落于一致窄带 `0.866–0.935`。

---

## 二、经反审修订的近素陈氏 $\beta_{\max}$ 与精确 `Fraction` 奇偶钳夹

近素陈氏问题考察 $N = p + P_2$ 且 $P^-(P_2) > N^\beta$（即 $N - p \in P_1 \cup S_2(\beta)$）。所有筛法下界均处于 Selberg 奇偶包络 $C_{w_-}(\beta) = 2\ln\frac{1 - \beta}{\beta}$（以 $U(N)$ 为单位）内部；所有汇报下界均采用严格向下截断 $\lfloor 10^4 x \rfloor / 10^4$，避免四舍五入上跳。

### 2.1 无条件 BV / 已证 GRH 破 $1/6$ 与 Lichtman 命题 6.6 `[PUB]` 关键修订

1. **基准核验与无条件 `(1/2, 1/2)` `PartP4` 认证：** 定向单调线性筛与 Buchstab 引擎（`den = 2000`，2-ULP 外向舍入）复现 Halberstam–Richert (1974) 第 11 章基准于 `[0.687964, 0.691070] H_N`（包住经典 `0.689516`）。在无条件 Bombieri–Vinogradov / 2026 已证 GRH 水平 `(1/2, 1/2)` 下，部分带精确 $P_4$ 加权陈氏筛（$\gamma_1$ 满足 $4\gamma_1 + \beta \ge 1$，迫使所有 $P_{\ge 5}$ 至少含 $r \ge 2$ 个中带因子从而权重 $1 - r/2 \le 0$）：
   - 于 $g_1 = 0.242$ 认证 **$\beta_{\max}(1/2) \ge 0.1670 > 1/6$**（定向下界 `+0.000353`，精确 `+0.004116`）；
   - 于更优截点 $g_1 = 0.234$（$4g_1 + \beta = 1.104 > 1$）进一步认证 **$\beta_{\max}(1/2) \ge \mathbf{0.1680} > 1/6$**（定向下界 `+0.000734`，真极值约 `0.1688`）。
2. **关键反审修订（严禁将 `DirSw >= 0.2927` 标为 `[PUB]`）：**
   零 $T_2$ 直接切换筛 `DirSw` 虽消去了移动除子子筛 $T_2 = \frac{1}{2}\sum_q S(\mathcal{A}_q, N^\beta)$，但**并不能**在 $T_1 = S(\mathcal{A}, N^\beta)$ 上无条件套用平坦水平 `153/256`！逐条核对 Lichtman [`arXiv:2309.08522`](https://arxiv.org/abs/2309.08522)（定义 1.3–1.4、定理 1.7、命题 6.6 式 (6.2) 与 (6.4)）并用精确 `Fraction` 验证如下三重障碍：
   - **三良分解素因子上限：** 定理 1.7 的 `153/256` 仅适用于**三良分解权**（`triply well-factorable`），取 $Q_1 = Q_2 = Q_3 = Q^{1/3}$ 强制支撑内全部素因子 $\le N^{51/256} \approx N^{0.199219}$，无法筛除 $(N^{51/256}, N^{0.2927}]$ 内的半素数。
   - **双良分解下筛 $\widetilde{\lambda}^-$ 越界退化：** Iwaniec 线性下筛权仅属双良分解类 $\mathcal{D}^{\mathrm{well}}$，显式活跃三素除子 $(0.290, 0.150, 0.075) \in \mathcal{D}^{\mathrm{well}}(N^{153/256})$ 具有 $d = N^{0.515} > N^{1/2}$，而命题 6.6 式 (6.2) 在 $t_1 > \mu_1 = 25/128$ 仅给
     $$
     \boldsymbol{\vartheta}_1(t_1) \;=\; \frac{57}{64} - \frac{3}{2} t_1,
     $$
     它在 $t_1 = 25/96 \approx 0.260417$ 跌至 `1/2`，在 `0.2927` 处跌至 **`18063/40000 = 0.451575 < 1/2`**。
   - **式 (6.4) 鞍点亏缺：** 即使限制 $t_1 \le 25/128$，命题 6.6 式 (6.4) 仍有精确有理鞍点下确界
     $$
     \inf_{0 \le t_3 \le t_2 \le t_1 \le 25/128} \boldsymbol{\vartheta}_1(t_1, t_2, t_3) \;=\; \mathbf{\frac{249}{448}} \approx 0.555804 \qquad \text{于 } \Bigl(\frac{25}{224},\, \frac{25}{224},\, \frac{25}{224}\Bigr),
     $$
     相对 `153/256` 存在精确亏缺 `75/1792 = 0.041853`。

   因此，经严格隔离的已发表 `[PUB]` 与条件 `[CND]` 界如下：

| 分布输入情景 | 口径 | 筛架构 | 向下截断认证 $\beta_{\max}$ | 备注 |
| :--- | :---: | :---: | :---: | :--- |
| **BV / 已证 GRH `(1/2, 1/2)`** | **`[PUB]`** | `PartP4` | **`>= 0.1680`** | `g_1 = 0.234`（`g_1 = 0.242` 给 `>= 0.1670 > 1/6`） |
| **Lichtman Prop. 6.6 + BV `1/2`** | **`[PUB]`** | 平坦 `DirSw` | **`>= 0.2389`** | 于 `0.2500` 与 `0.2927` 严格失败 |
| **Lichtman Prop. 6.6 + BV `1/2`** | **`[PUB]`** | 1-步 `BuchSw` | **`>= 0.2627`** | 乐观天花板（$t \le \frac{25}{128}$ 放宽至 `153/256`）**`<= 0.2685`** |
| 假设平坦双良分解 `(153/256, 1/2)` | `[CND]` | `DirSw` | `>= 0.2927` | 严格条件标杆（紧致 Stieltjes $P_3$ 认证 `+0.00152`） |
| 条件 $\mathrm{GL}(2)$ `(8/13, 1/2)` / 对称 | `[CND]` | `DirSw` / `BuchSw` | `>= 0.3044` / `>= 0.3059` | 严格条件标杆 |
| 对称 `(2/3, 2/3)` / `(3/4, 3/4)` | `[CND]` | `OptW` | **`>= 0.3398`** / **`>= 0.3883`** | **击穿 $\theta/2$（`1/3`、`3/8`）** |
| 对称 `(4/5, 4/5)` / `(9/10, 9/10)` | `[CND]` | `OptW` / `BuchSw` | **`>= 0.4126`** / **`>= 0.4588`** | **击穿 $\theta/2$（`2/5`、`9/20`）** |
| 满 EH `(0.999, 0.999)` | `[CND]` | `BuchSw` / `DirSw` | **`>= 0.4995`** / `>= 0.4994` | `BuchSw` 在 $\beta = \theta/2 = 0.4995$ 具精确正盈余 `+0.000999` |

*(修订后的 `[PUB]` 严格 Prop. 6.6 $C_{\mathrm{Chen}}(\beta)$：$0.10 \mapsto 0.3784$、$0.125 \mapsto 0.2874$、$1/6 \mapsto 0.2766$、$0.20 \mapsto 0.5142$、$0.25 \mapsto 0.2305$、$0.28 \mapsto 0.0000$。)*

### 2.2 定理 2.1：击穿 $\theta/2$（$\theta \ge 2/3$）与奇偶包络精确饱和

1. **击穿线性筛上限 $\theta/2$：** 对称水平 $\theta_{\mathcal{A}} = \theta_{\mathcal{B}} = \theta$ 下，切换 Buchstab 上界 $U_{\mathrm{sw}}(t) = \frac{2}{\theta t}\omega(\frac{1-t}{t})$ 在 $t = \theta/2$ 严格低于直接线性筛上界 $U_{\mathrm{dir}}(t) = \frac{2}{\theta - t}$ 当且仅当 $\frac{1}{\theta}\omega(\frac{2}{\theta} - 1) < 1$，精确临界根为 **$\theta_{\mathrm{crit}} = 0.563914$**。一旦 $\theta \ge 2/3$ 且 $\beta \ge 1/3$，三素积集合 $P_{\ge 3}(\beta) = \emptyset$，由精确 Buchstab 对消立得 `BuchSw` 与 `OptW` 在 $\beta = \theta/2$ 处严格为正，从而将 $\beta_{\max}(\theta)$ 全线推过 $\theta/2$（上表 5 个里程碑全部经定向区间认证）。
2. **奇偶包络关键交点与满 EH 精确饱和：** 真实密度 $C_{\mathrm{True}}(\beta) = 1 + \ln\frac{1-\beta}{\beta}$ 与奇偶包络 $C_{w_-}(\beta) = 2\ln\frac{1-\beta}{\beta}$ 满足：
   - 交叉点 $\beta_{\mathrm{cross}} = \frac{1}{1 + e} \approx \mathbf{0.268941}$（$\beta < \beta_{\mathrm{cross}}$ 时 $C_{w_-} > C_{\mathrm{True}}$）；
   - 素数单位截断 $\beta_{1.0} = \frac{1}{1 + \sqrt{e}} \approx \mathbf{0.377541}$（$\beta > \beta_{1.0}$ 时任何奇偶锁死筛法即便满 EH 也无法达到 `1.000 U(N)`）；
   - **满 EH 精确饱和恒等式：** 对一切 $\beta \in [1/3, 1/2)$，单阶段纯线性筛在 $\theta \to 1^-$ 处与 $w_-$ 上界**零缝隙重合**：
     $$
     \frac{1}{\beta}\widetilde{f}\!\left(\frac{1}{\beta}\right) \;\equiv\; 2\ln\!\left(\frac{1 - \beta}{\beta}\right) \;=\; C_{w_-}(\beta) \;=\; 8\!\left(\frac{1}{2} - \beta\right) + O\!\left(\left(\frac{1}{2} - \beta\right)^3\right).
     $$

### 2.3 定理 2.2：次 GRH 精确坍缩与精确 `Fraction` Farkas 奇偶钳夹放大律

1. **次 GRH 精确坍缩（$\theta < 1/2$）：** 令 $\bar{f}_\theta(\mathbf{x}) := \frac{2\,\mathbf{1}_{\Omega(\mathbf{x})\text{ 奇}}}{1 - 2\theta}\sum_{\theta < x_i < 1 - \theta} x_i$。该显式有界密度满足 $0 \le \bar{f}_\theta \le \frac{2}{1 - 2\theta}$，在全部 $P_1 \cup P_2$ 上恒为零，且保持全部 $\sigma(S) \le \theta$ 的 Type-I 矩，故 **$\beta_{\mathrm{Chen}}^{\mathrm{PD}(1)}(\theta) = 0$ 对一切 $\theta \in (0, 1/2)$ 成立**（脚本在 `Ewens(8..16)` 上 `5/5` 精确有理认证并在 $N = 50{,}000$ 实整数上核验除子和比值在 `[0.86, 1.14]` 内）。这说明在已证 GRH 水平 $\theta = 1/2^-$，纯一维除子和 $\mathcal{V}_{1/2^-}$ 本身连任意 $\beta > 0$ 都无法强迫，陈氏双线性切换是产生 $\beta \ge 0.1680$ 的严格必要结构。
2. **连续 Selberg 特征界（适用域限定）：** 求解 6 次多项式广义特征值问题 $B_{ab} = \frac{H_a + H_b - H_{a+b} + 1/(a+b+1)}{a+b+1}$ 对 $A_{ab} = \frac{1}{a+b+1}$ 给 $\lambda_{\min} = 0.711774$ 与 $\beta/\theta = \frac{e^{1-\lambda_{\min}}}{2 + e^{1-\lambda_{\min}}} = \mathbf{0.400131}$。须注意权重 $(1 - \sum_{u < \beta} 1)\Lambda_P^{(z)2}$ 直接界定的是 $\beta$-粗糙集 $\Omega_\beta$，仅当 $\beta \ge 1/3$（即 $\theta \ge 0.8331$）时 $\Omega_\beta$ 才等同于 $P_1 \cup S_2(\beta)$。
3. **精确奇偶钳夹对偶放大律：** 对任意 $\theta < 1$ 与 $\beta \in (0, 1/2)$，任何满足 $\mathbb{E}[W] > 0$ 且在 $(P_1 \cup S_2(\beta))^c$ 上非正的对偶见证 $W \in \mathcal{V}_\theta$，与 $w_\pm = 1 \mp \lambda \in 1 + \mathcal{V}_\theta^\perp$ 配对立得：
   $$
   \frac{W(P_1)}{\mathbb{E}[W]} \;\ge\; \frac{1}{2}, \qquad \frac{\sup_{S_2(\beta)} W}{\mathbb{E}[W]} \;\ge\; \frac{1}{C_{w_-}(\beta)} \;\sim\; \frac{1}{8\bigl(\frac{1}{2} - \beta\bigr)} \;\longrightarrow\; +\infty \quad (\beta \to 1/2^-).
   $$
   脚本通过精确有理整数升级，在 `Ewens(8, 10, 12, 14, 16)` 上认证了全部 **`8/8` 零容差精确 `Fraction` Farkas 钳夹对偶**（其中 $s = L - 2$ 在 $L = 8, 10, 12$ 上以解析见证 $W^*(L) = 1/2,\; W^*(L/2, L/2) = L/4$ 精确双取等），同时在 $N \in \{4096, 16384, 65536, 200000\}$ 核验全部 `40/40` 实整数 $r_{P,P}$ 与 $r_{P, S_2(\beta)}$ 计数（在 $N = 200{,}000$，$\beta$ 从 `0.10` 推至 `0.48` 时 $r_{P,P} = 2834$ 锚定 `TRUE/U` 于 `1.221`，而 $r_{S_2}$ 从 `4183` 萎缩至 `51`，`w_-/U` 从 `3.540` 坍缩至 `0.043`）。

---

## 三、经反审修订的小素数 / 短区间陈氏相图、已证 GRH 例外集与 Lemoine 不对称性

### 3.1 零抽样缺口 2D 盒子认证：最优 Richert $P_2/P_3$、小素数与短区间陈氏相图

反审指出原脚本在 Richert 加权筛中硬编码 $\gamma = \theta_{\mathcal{A}}$ 严格次优：在尾部积分 $\int_{u_s}^\gamma \frac{1 - u/\gamma}{u(\theta - u)}\,du = \frac{1}{\theta}\ln\frac{\gamma}{u_s} + (\frac{1}{\gamma} - \frac{1}{\theta})\ln\frac{\theta - \gamma}{\theta - u_s}$ 中，$\gamma \to \theta^-$ 的左导数为 $+\infty$，而 $\lambda(\gamma) = (r + 1 - 1/\gamma)^{-1}$ 斜率有限，故取 $\gamma < \theta$ 必然严格改进阈值。结合 $v = u/\alpha$ 与精确闭式偏导的**零抽样缺口 2D 中心中值定理（Centered-MVT）区间分支定界**，认证如下全部相界：

1. **最优 Richert 无切换界（$\gamma < \theta$）：**
   - **Richert $P_2 \in [0.53544,\; 0.53664]$**（`655` 个 2D 盒子，$\alpha = 0.111, \gamma = 0.502$），将 Lichtman 尺度推破 `0.90` 至 `0.89791`（$\mathrm{GL}(2)$ `8/13` 为 `0.87204`）；
   - **Richert $P_3 \in [0.353050,\; 0.353270]$**（`593` 个 2D 盒子，$\alpha = 0.069, \gamma = 0.3481$；并在旧下界 `0.354359` 给出 `+0.0638 > 0` 显式反例），对应平衡短区间 **$\phi_{P_3}^{\mathrm{Rich}} \in [0.853050,\; 0.853270]$** 与无条件 BV 小素数 Richert $P_3$ 区间 **`[0.70610, 0.70654]`**。
2. **小素数陈氏筛（$N = p_1 + P_2,\; p_1 \le N^\phi$）精确 $\phi$-因子切换与去上限 `S1`：**
   小素数移位集 $\mathcal{A} = \{N - p : p \le N^\phi\}$ 具无条件 BV 水平 $\theta_{\mathcal{A}} = \theta_0\phi$（$\theta_0 = 1/2$ 对一切 $\phi \in (0, 1]$ 成立；$\theta_0 > 1/2$ 移至 $|a| = N = X^{1/\phi} > X$ 属条件口径），切换集 $\mathcal{B}$ 具相对水平 $\theta_{\mathcal{B}}^{\mathrm{rel}} = \theta_{\mathcal{B}}(\phi)/\phi$。在 **2026 已证 GRH** 下，Perron 围道移至 $\mathrm{Re}(s) = 1/2 + \varepsilon$ 使 `S1`（$\theta_{\mathcal{B}} = \phi - 1/2$）对**一切 $\phi > 1/2$** 均有效（$\phi > 2/3$ 仅限无条件短区间 BV；$\phi \le 1/2$ 的平方因子误差 $q^2 \mid (N-p)$ 在 $\phi > 1/3$ 用初等 $O(N^{\phi-\alpha} + N^{1/3})$，在 $\phi > 1/5$ 用 Filaseta–Trifonov）。
   - 平坦 BV/GRH `S1` 认证 **`[0.94572, 0.94649]`**（加微弱 $\Delta\theta_{\mathcal{B}} = +0.010$ 落至 **`[0.94068, 0.94144]`**），从第一性原理精准还原 Cai (2002, `0.95`) $\to$ Li–Cai (2011, `0.945`) $\to$ Cai (2015, `0.941`) $\to$ Runbo Li (2024, `0.9409`) 的演进曲线。
   - **解除人工 $\alpha \le 0.19$ 与 $\beta \le 1/3$ 上限后**（$\beta \ge 1/3$ 时 $J_2 = J_4 = 0$ 精确成立）：Lichtman 尺度 `S1` 降至 **`<= 0.82467`**，$\mathrm{GL}(2)$ `8/13` `S1` 降至 **`<= 0.80579`**，**满 EH `S1` 骤降至 `<= 0.54665`**（$\alpha = 0.102, \beta = 0.430$）。由此澄清满 EH 下的真实层级：**最优对数权 Richert $P_2$（`0.53664`）$<$ 去上限 `S1` 陈氏切换（`0.54665`，下界 $> 0.5450$）$<$ 零切换常权 Kuhn（`0.55750`）**；而满短区间 EH `S2`（$\theta_{\mathcal{B}}^{\mathrm{rel}} = 1^-$）触底 $\beta = 1/4$ 认证 **`[0.36163, 0.36310]`**。
3. **平衡短区间陈氏筛（$|p - N/2| \le N^\phi$）、后 GRH 短区间 BV 悖论与 2026 年 12 月前沿：**
   固定中点 $x = N/2$ 上，Type-I + 已证 GLH 与 Type-II + 混合大筛法均严格坍缩于 $\theta_{\mathrm{GRH}}(\phi) = \phi - 1/2$。因为无条件 Perelli–Pintz–Salerno (1985) / Timofeev (1987) 在 $\phi > 3/5$ 区间已达 $\phi - 1/2$，已证 GRH 在陈氏窗口 $[0.85, 1]$ 并不提升平坦 BV 水平，其决定性跃升落在亚 Huxley 窗口 $\frac{1}{2} < \phi \le \frac{3}{5}$。零抽样缺口 2D 盒子认证（$\alpha \le 0.03$ 由解析因子 $\frac{1}{2}\ln(0.25/0.03) = 1.0601 > 1$ 全局排除）：
   - **Tier 1（经典 $\beta = 1/3$）：** $\phi \in [0.975962,\; 0.976088]$（`71` 盒）；
   - **Tier 2（广义 $\alpha + 3\beta \ge 1$）：** $\phi \in [0.972739,\; 0.972876]$（`691` 盒，贴合 Salerno–Vitolo 1993 *Note Mat.* 13 的 `0.9729`）；
   - **Tier 3（自由 $\beta$，$P_3 + P_4$ 切换 $\alpha + 4\beta \ge 1$）：** $\phi \in [\mathbf{0.972646},\; \mathbf{0.972802}]$（`1565` 盒）。
   - **同行评审纪录与未评审预印本严格分列：** 经同行评审的无条件纪录为 Wu (2004, *Acta Arith.* 114.3) 的 **`0.971`**（沿革：Ross 1978 `0.98` $\to$ Wu 1990 `0.974` $\to$ Salerno–Vitolo 1993 `0.9729` $\to$ Wu 1994 *JLMS* `0.973` $\to$ Cai–Lu 1999 `0.972` $\to$ Wu 2004 `0.971`，依托陈氏双筛与 Buchstab 迭代组合省量）；2026 年 12 月**未评审预印本前沿**包括 **`hexagon:2612.01170`**（声称双侧短区间陈氏达 `0.955285`）与 **`zenodo:24910539`**（Yi Yu，经短区间 BFI $x^{0.4737}$ 声称 `0.969`），此处明确标为未评审预印本。
4. **$\mathrm{PD}(1)$ 交叉点与 Matomäki–Radziwiłł 固定 $N$ 退耦障碍：**
   以精度 `S = 6000` 外向区间 $\omega(u)$ 认证：平衡短区间交叉点 $\phi^* \in [0.773318, 0.773428]$（条件）、$\phi_{\mathrm{rough}}^* \in [0.723097, 0.723187]$（无条件）；小素数 6 位严格外向交叉点 $\phi^* \in [0.546636, 0.546856]$、$\phi_{\mathrm{rough}}^* \in [0.446194, 0.446374]$。同时在固定 $N$ 移位素数上，Ramaré 分解遭遇双路退耦墙：路径 A 的 Plancherel–Fejér 恒等式（$N = 256$ 独立 $O(N^2)$ 慢 DFT 核验误差 `< 1e-12`）无法抑制奇偶敌手 $w_-$ 的线性爆发 $\sim (1 - \frac{H}{3N})\frac{H}{\log N}$（在 $N = 200{,}000$ 邻域 21 点中位比为 `16,114x`、理论值 $\frac{2}{3}\pi(200000) \approx 11{,}989\times$、短窗 $H = 4096$ 稳定为 `394.7x`，单点 $N = H = 200{,}000$ 偶发随机游走下探使该点放大至 `122,073x`；逐对实权 $(1 + \lambda)\lambda$ 与常数替代 $a_{w_-} = +1$ 主项相同但在次阶打破 $w_- = w_+$ 对称；`f_flip^rand` 的零全局偏置要求 $N/2$ 为合数）；路径 B 以 Dirichlet 特征分离 $p_1 m = N - p$ 必取导子 $q > N$，直接撞上 `A5` Parseval 墙 $\mathrm{RMS}/\sqrt{\pi(N)} = \sqrt{\frac{q-1}{q-2}(1 - \frac{\pi(N)}{q-1})} = 0.9288$（$N = 4096, q = 4099$），GRH 零杠杆。

### 3.2 定理 3.1：五段已证 GRH 例外集 $E(X; H)$（含两行光滑截断补丁）

**定理 3.1（2026 已证 $\mathrm{GL}(1)$ GRH 下的多对数几乎所有小素数哥德巴赫）：** 记 $R(N; H) = \sum_{n \le H}\Lambda(n)\Lambda(N - n)$，$E(X; H) = \#\{N \in (X, 2X]\text{ 偶} : p_{\min}(N) > H\}$。为消除尖截断 $S_{2X}(\alpha) = \sum_{n \le 2X}\Lambda(n)e(n\alpha)$ 在 Gallagher 引理中留下的上端点跳变项 $2\delta|\psi(2X, \chi) - \delta_{\chi_0}\cdot 2X|^2 \ll \delta X(\log qX)^4$（**反审必补两行修补**）：取光滑函数 $\eta \in C^\infty([0, \infty))$ 满足 $\eta \equiv 1$ 于 $[0, 2]$ 且 $\mathrm{supp}\,\eta \subset [0, 3]$，以 $\tilde{S}_{2X}(\alpha) := \sum_{n \ge 1}\eta(n/X)\Lambda(n)e(n\alpha)$ 替换 $S_{2X}$。对一切 $N \in (X, 2X]$ 与 $H \le X$，圆法积分 $R(N; H) = \int_0^1 S_H(\alpha)\tilde{S}_{2X}(\alpha)e(-N\alpha)\,d\alpha$ **逐点恒等不变**，上端点跳变彻底消除，下端点 $x \in (-h, 0)$ 由 Cramér $L^2$ 定理界为 $O((\log 2q)^2) \ll \delta X(\log qX)^2$。

取 $L = (\log\log X)^2$、$U = Q L = H^{1/2}(\log X)^{-1/4}$、$R = H / U$，按 5 段（9 个子项的精确 `Fraction` 指数均已在脚本中双向核验）分摊主弧奇异级数尾、主弧交叉项（Proved GRH + Selberg–Gallagher 方差）与劣弧 Parseval，对一切 $2 \le H \le X$ 无条件（基于 2026 已证 GRH）证得：
$$
E(X; H) \;\ll\; \frac{X(\log X)^{5/4}(\log H)^5}{H^{1/2}} \;+\; \frac{X(\log X)^2 \log H}{H}.
$$
- **推论 3.1a（多对数几乎所有界）：** 对任意 $\Phi(X) \to \infty$，几乎所有偶数 $N \in (X, 2X]$ 满足 $p_{\min}(N) \le \Phi(X)(\log X)^{5/2}(\log\log X)^{10}$。
- **推论 3.1b（幂次例外集）：** 对固定 $\phi \in (0, 1]$，$E_\phi(X) \ll X^{1 - \phi/2}(\log X)^{25/4}$，在 $\phi = 1$ 无缝衔接 Hardy–Littlewood–Goldston 的 $X^{1/2 + o(1)}$ GRH 墙（同时解释为何单变量素数间隙的朴素 Selberg 估计 $X^{1-\phi}(\log X)^2$ 对双素数小素数问题失效）。

### 3.3 有限普查：`99,999` 偶数 $p_{\min}(N)$ 与 `49,997` 奇数 Lemoine `2x` 2-进不对称

1. **全量 `99,999` 偶数 $p_{\min}(N)$ 普查（$N \in [4, 200{,}000]$）：** 零反例，共 19 阶纪录冠军，最高纪录为 **$p_{\min}(194{,}470) = 383$**（占 Cramér–Granville 渐近包络 $C_2^{-1}(\ln X)^2\ln\ln X \approx 561.5$ 的 `0.682x`；有限 $N$ Poisson 期望超越数 `E[# > 383]` 用全体素数 $\pi(y)$ 为 `2.53`，剔除 $p = 2$ 用奇素数 $\pi(y) - 1$ 为 `2.88`）。按 $N \bmod 6$ 分层呈现强烈模阻塞不对称：
   - $N \equiv 0 \pmod 6$：均值 **`12.55`**，最大值 **`113`**，$N > 30$ 后**零冠军**（仅阻 $p = 3$ 且对全部 $p \ge 5$ 施加 $2\times$ 局部增益）；
   - $N \equiv 2 \pmod 6$：均值 **`20.11`**，最大值 `331`（阻断 $p = 5$ 及一切 $2 \bmod 3$ 素数）；
   - $N \equiv 4 \pmod 6$：均值 `16.55`，最大值 **`383`**（保留 $p = 3, 5$ 但阻断 $p = 7$ 及一切 $1 \bmod 3$ 素数）。
2. **非对称线性哥德巴赫 $a p_1 + b p_2 = N$ 与 Lemoine（$p_1 + 2 p_2 = N$）`2x` 2-进不对称：**
   脚本穷举核验全部 `205/205` 精确有理局部 Euler 因子，确认 $\mathfrak{S}_{a, b}^{\mathrm{loc}}(N) = 2C_2\prod_{q \mid abN,\, q > 2}\frac{q - 1}{q - 2}$ 与 Jacobian $1/(ab)$（给 Lemoine 精确半哥猜恒等式 $\mathfrak{C}_{1, 2}(N) = \frac{1}{2}\mathfrak{S}_{1, 1}(2N)$），并确认奇偶敌手 $w_-^{(a, b)} = 1 - \lambda(p_1)\lambda((N - a p_1)/b)$ 在 `(1, 2), (1, 3), (2, 3), (1, 5)` 上精确恒为零（固定互素 $(a, b)$ 保持 $\mathrm{PD}(1)$ 相面与色散水平严格不变）。全量 `49,997` 奇数 Lemoine 普查（$N \in [7, 99{,}999]$）揭示鲜明 2-进不对称：
   - **最小 $p_1$：** $p_1 \equiv N \pmod 4$ 使 $(N - p_1)/2$ 为偶数，确定性阻断一半素数，均值 **`32.28`**，最大 **`709`**（$N = 93{,}167$，服从加倍包络 $2C_2^{-1}(\ln X)^2\ln\ln X$）；
   - **最小 $p_2$：** $N - 2p_2$ 自动为奇数，零 2-进阻断，均值 **`12.73`**（剔除 $p_2 = 2$ 后均值 `15.27`），最大 **`277`**（$N = 96{,}157$，与 $[4, 10^5]$ 哥猜最大 `293` 同级）；
   - 实测不对称比：**均值 `2.536x`、最大值 `2.560x`**。

---

## 四、离线复算与证据边界

在专题目录运行纯 Python 3.12+ 标准库离线复算脚本（零外部依赖、零网络、零 Lean 形式化）：

```bash
py -3 -E -S -B -X utf8 verify.py
```

脚本按三组套件执行并断言全部核心定理与数值（实测约 `13–14s`，`EXIT=0`）：
1. **Suite 1（光滑粗糙 $\mathrm{PD}(1)$ 精确相面）：** 连续 Volterra 收敛与 $C \in (1/\ln 2, 2]$ 两端锐度、$\theta = 1/2$ 跃变与 Lichtman `17/32` 对照、精确有理 $C = 2$ 上界消跃变（`Ewens(7, 9, 10)`）、`250/250` 非光滑划分对偶压测与 `Ewens(10)` 精确 Palm、`168/168` 精确有理单纯形（$L = 2..8$）+ `1938/1938` 构造性证书（$L = 2..18$）+ 唯一平局 `(2, 1)`、`90/90` 精确有理四角对偶、$q$-进局部公式（$10^{-12}$）、线性/双线性分列与 `9.32x` 反极性奇异级数。
2. **Suite 2（近素陈氏 $\beta_{\max}$ 与精确 `Fraction` 奇偶钳夹）：** HR74 基准与无条件 `(1/2, 1/2)` `PartP4`（`0.1670` 与 `0.1680 > 1/6`）、Lichtman `arXiv:2309.08522` 命题 6.6 精确有理审计（`[PUB]` `DirSw >= 0.2389`、`BuchSw >= 0.2627`、天花板 `<= 0.2685` 与 `[CND]` 平坦 `0.2927`、`8/13 -> 0.3044`）、击穿 $\theta/2$（`0.3398, 0.3883, 0.4126, 0.4588, 0.4995`）、满 EH 精确饱和、次 GRH 坍缩（`5/5` 精确有理 + 实整数 $\bar{f}_\theta$）、Selberg 特征界（`0.400131`）、`8/8` 零容差精确 `Fraction` Farkas 钳夹对偶（`Ewens(8..16)`，含 $s = L - 2$ 精确双取等）及 `40/40` 实整数近素坩埚计数。
3. **Suite 3（小素数 / 短区间陈氏、五段 GRH 与有限普查）：** 零抽样缺口 2D 中心 MVT 盒子认证（总计 `3,575` 盒：Richert $P_2$ `655` 盒、Richert $P_3$ `593` 盒、短区间陈氏三档 `71 / 691 / 1565` 盒）、去上限小素数 `S1`（含满 EH `<= 0.54665` 与 `S2 <= 0.36310`）、高精度 `S = 6000` $\mathrm{PD}(1)$ 交叉点、`9/9` 精确有理五段 GRH 指数、独立 $O(N^2)$ DFT Plancherel（`1e-12`）与 `A5` Parseval 墙（`0.9288`）、`99,999` 偶数 $p_{\min}$ 全量普查、`205/205` 局部 Euler 因子与 `49,997` 奇数 Lemoine 普查。

**证据边界重申：** 本专题的连续/离散 $\mathrm{PD}(1)$/Ewens 证书认证的是理想化除子观测模型中的信息论边界，线性/切换筛定向盒子认证的是给定分布水平假设下的组合筛函数下界，有限普查覆盖至 $N \le 200{,}000$；三者均不构成整数固定偶数 $1+1$ 哥德巴赫猜想的证明。
