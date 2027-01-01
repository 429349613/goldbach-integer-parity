# 无 ε 二次大筛变分压至 8 以下、函数域常数 1 超度量二次大筛、高阶极点-对合壁垒与超椭圆 L 函数显式矩

2027-01-01 · 作者 `nap` · [独立复算脚本](verify.py) · [Jiang–Lau–Tang 原文核查与变分压紧文献卡](../../references/20270101-nap-JiangLauTang无ε二次大筛原文核查与变分压紧.md)

**逐偶数整数二元哥德巴赫猜想（$1+1$）仍未证明。** 本专题中的无 $\varepsilon$ 二次大筛变分压紧（`25` $\to$ `7.998843 < 8.00`）、奇特征函数域 $\mathbb{F}_q[T]$ 精确常数-1 超度量二次大筛、高阶（$r \ge 3$）超度量界以及超椭圆 $L$ 函数显式无 $\varepsilon$ 矩与中心零点界均为**可复用的解析数论工具（`L1/tool`）**，本身**不能**推出固定偶数 $1+1$。相反，本文在 `SV-124` 原子 I 与 `M5` 固定偶数反射问题上证明了精确的**四重结构障碍**，明确界定了二次大筛引擎向固定偶数加法移位迁移的能力边界。

**2026 学术基线：** 经典黎曼猜想（RH）与狄利克雷广义黎曼猜想（GRH）已由 Levent Alpöge 于 2026-11-20 用 Lean 形式化证明并通过 Lean FRO 机械验真（传统期刊同行评审仍在进行中）；整数 $\mathbb{Z}$ 上平均意义的两点及固定移位任意阶普通 Chowla 猜想亦已有公开预印本与 Lean 形式化。本文所有不等式均完全初等、无 GRH 依赖、无 $(MN)^\varepsilon$ 损失，且经过独立敌对审计并已逐项吸收全部数学修补。

| 模块 | 核心可核验定理与定量结论 | 证据层级 | 反审修补状态与适用边界 |
| :--- | :--- | :---: | :--- |
| **§1 整数 $\mathbb{Z}$ 变分压紧与地板** | 消去 Gamma 核 $Z_\infty$（$\nu_\infty = g_B * j_2 > 0$ 全实轴严格正性）+ 3 行闭式两原子 RKHS 包络，将 Jiang–Lau–Tang 常数 `25` 压至 **`FULL <= 7.998843 < 8.00`**（单类 $n\equiv a\pmod 4$: `<= 3.999422 < 4.00`）、**`ODD_M <= 6.3323 < 6.34`**（双单类 `<= 3.1648 < 3.17`）、**`M << N <= 4.535865 < 4.54`**；证有限 Hermite 必变号（定理 A-I）与 120 区间单调认证全局地板 **`>= 2.5151 / >= 2.9380 / >= 3.3722`**（对任意高秩 PSD 乘子 $\Psi \succeq 0$ 亦成立） | `[T]` / `[C]` / `[X]` | 已修补：单类 $n\equiv a\pmod 4$ 配任意奇 $m$ 不可用 `3.17` 或 `6.55`；补全定理 A-I 在 $s=1/2$ 全纯性与 $\zeta(\rho-1)\ne 0$ 函数方程；修正引理 A-III.1 右尾导数首项 `3`（真界 `-5.67 < 0`）；将定理 A-IV 下界修正至 120 区间认证值（连续极小 `[3.410285, 3.410484] < 3.4105`） |
| **§2 固定偶数 $m+n=N$ 四重障碍** | 证精确移位 Poisson 对偶与四重结构障碍（$N/Y = 0.10$ 即失 PSD，$N/Y = 0.20$ 对角元转负）；证 $K_N(m,n)=\mu^2(m)\mu^2(n)\chi_q(N-mn)$ 的秩-1 / Jacobi 谱二分；证 `M5` 二次切片无 $\varepsilon$ 界 $\ll N^{3/2-\nu} L (\log\log N)^2$，但 `96.9%–98.9%` 的 AP 方差在非二次特征 | `[T]` / `[X]` / `[N]` | 已修补：$\mu^2(m)=1$ 下 $p^2\mid(N-m)$ 精确密度为 **`1/(p^2-1)`（凡 $p^2\nmid N$）** 与 **`0`（凡 $p^2\mid N$）**；补全 $K_N$ 的 $a=0,b=0$ 边界证明 $M_q^2 = \mathrm{diag}(q, qI_{q-1}-vv^{\mathsf T})$ |
| **§3 奇特征 $\mathbb{F}_q[T]$ 常数-1 QLS** | 10 行初等证明：对一切奇素数幂 $q=p^k$ 与 $d_1,d_2\ge 0$，$\sum_{r\in\mathcal{H}_{d_1}\cup\mathcal{H}_{d_1-1}}|\sum_{n\in\mathcal{H}_{d_2}} a_n(\frac{r}{n})|^2 \le C_{d_1,d_2}\|a\|_2^2$，其中 **$C_{d,d} = q^d$**（对角常数 $1/2$）、**$C_{d_1,d_2} = q^{d_1}+q^{d_2}$**（$d_1\ne d_2$）；对一切 **$d_2 \ge 2$** 证零松弛精确有理饱和（$\mathbb{F}_5, \mathbb{F}_7, \mathbb{F}_3$ 零浮点验真） | `[T]` / `[N]` | 已修补：统一约定 $\deg(0) := -\infty$ 消除空和表述矛盾；精确饱和定理严格限定于 **`d_2 >= 2`**，并单列 **`d_2 = 1`** 边界律（$H_1=q\|a\|_2^2$ 饱和，但 $R_2=(q+1)\|a\|_2^2\ne 0$ 迫使 $H_2=(q^2-q-1)\|a\|_2^2 < q^2\|a\|_2^2$） |
| **§4 高阶 $r \ge 3$ 超度量大筛与极点壁垒** | 证一切 $r\mid(q-1)$（含特征 2 的 $\mathbb{F}_4, r=3$）的精确可分幺正 DFT 对偶与 1 行公因子 SOS（定理 B-I）；证普适**极点-对合不可能性**（定理 B-II）；证闭式 Patterson 下界 $q(q^2-2q+2)$ 于 $(2,2)$（定理 B-III）；证空对偶常数-1（$\max\ge 2\min-1$）与修补后的尖锐无 $\varepsilon$ 三次/四次大筛 $q^{d_1}+O(q^{1/3}(d_2+1)q^{\frac23(d_1+d_2)})$ | `[T]` / `[X]` / `[N]` | 已修补：彻底移除被双重证伪的四次“零对数因子 / $C_4(q)\le 144$”断言，给出饱和三元组重数爆破与 $\mathcal{H}_6\times\mathcal{I}_4$ 解析反例族 $\lambda_{\max}\ge (\frac14 q^{1/3}-O(q^{-2/3}))q^{20/3}$；将定理 B-I 互反符号改用特征无关的 $\omega_r(-1)^{D^2}$ |
| **§5 超椭圆 $L$ 函数显式无 $\varepsilon$ 矩与零点** | 对一切奇素数幂 $q\ge 3$ 与亏格 $g\ge 1$，给出完全显式无 $\varepsilon$ 的多阶/非无平方因子 QLS（定理 C-I）、中心二阶与四阶矩 $\mathcal{M}_2 \ll_q q^{2g+1}(g+2)^4$ 与 $\mathcal{M}_4 \ll_q q^{2g+1}(g+3)^{11}$（定理 C-II，对照多达 $14{,}406$ 条曲线精确穷举在 `1.16x–4.46x` / `3.8x–13.3x` 内），以及 Fejér 临界圆素数和方差与 $O(g R^{-3} q^{2g+1})$ 中心高阶零点界（定理 C-III） | `[T]` / `[N]` | 全部三条定理及精确 `Fraction` Fejér 范数、Newton 幂和显式公式、偶素数幂项非正丢弃均零缺陷通过独立复核 |

**证据层级约定：** `[T]` 完整无条件解析证明；`[C]` 离线确定性数值/区间/求积认证；`[N]` 确定性精确有理或有限穷举验算；`[X]` 已证结构性障碍、反例或证伪边界。

---

## 0. 记号与约定总表

遵循 Polymath8（`arXiv:1402.0811`）单义消歧惯例，下表每个符号在全文保持唯一含义；在函数域多项式环中统一采用标准次数约定 **$\deg(0) := -\infty$**。

| 符号 | 含义 / 约定 | 所在节 |
| :--- | :--- | :---: |
| $M, N, N_2$ | 整数尺度参数 $\ge 1$（$m \sim M$ 表示 $M \le m < 2M$），平衡比 $\theta := M/(M+N) \in [0, 1]$；§2 中 $N$ 专指固定偶数哥德巴赫中心，$N_2$ 为二进序列长度 | §1, §2 |
| $\sum^{\flat}$ | 仅对正无平方因子整数（$\mu^2 = 1$）求和 | §1, §2 |
| $\left(\frac{a}{n}\right),\; \left(\frac{f}{n}\right)_r$ | 奇数 $n \ge 1$ 上的 Jacobi 符号（$\left(\frac{a}{1}\right)=1$，对 $n>1$ 有 $\left(\frac{0}{n}\right)=0$）；函数域上由 Euler 准则定义的多项式二次与 $r$ 次剩余符号（$r \mid (q-1)$） | §1–§5 |
| $e(t),\; e_{\mathbb{F}_q}(A/B)$ | 加法特征 $e(t) := e^{2\pi i t}$ 与 $e_{\mathbb{F}_q}(A/B) := \psi(\mathrm{res}_\infty(A/B))$，其中 $\psi(x) := e(\mathrm{Tr}_{\mathbb{F}_q/\mathbb{F}_p}(x)/p)$ | §1–§4 |
| $\widehat{f},\; \widetilde{f},\; W$ | 连续 Fourier 变换 $\widehat{f}(y) = \int_{\mathbb{R}} f(x)e(-xy)\,dx$、Mellin 变换 $\widetilde{f}(s) = \int_0^\infty f(x)x^{s-1}\,dx$ 及平方反卷积 $W(x) = \sum_{b\ge 1}\frac{\varphi(b)}{b} f(b^2 x)$ | §1 |
| $G(s),\; \xi(s),\; J(x)$ | $G(s) := \pi^{-s/2}\Gamma(s/2)$、完备 zeta 函数 $\xi(s) := \frac12 s(s-1)G(s)\zeta(s)$ 及正核 $J(x) := x(x\omega(x))''$（$\int_0^\infty J(x)x^{s-1}\,dx = \xi(s)$） | §1 |
| $Z_{\mathrm{JLT}},\; Z_\beta,\; Z_\infty$ | $Z_{\mathrm{JLT}}(s) = 2(2\sqrt{\pi})^{-s}\Gamma(\frac32+s)\Gamma(1-\frac{s}{2})\xi(2s)\xi(3-2s)$，$Z_\beta(s) = Z_{\mathrm{JLT}}(s)/(\Gamma(\frac34+\frac{s}{2})\Gamma(\frac54-\frac{s}{2}))$，$Z_\infty(s) = Z_{\mathrm{JLT}}(s)/(\Gamma(\frac32+s)\Gamma(\frac52-s))$ | §1.2–§1.3 |
| $\rho_1,\; \mu_0,\; \theta_0(t)$ | 普适常数 $\rho_1 := \frac{\zeta(2)}{2\zeta(3)} = \frac{\pi^2}{12\zeta(3)} \approx 0.68421639$、$\mu_0 := \widetilde{W}_0'(\frac12)/\widetilde{W}_0(\frac12) \approx -0.39173839$ 及临界线锁相角 $\theta_0(t) := \arg\widetilde{W}_0(\frac12+it)$ | §1.2, §1.4 |
| $G_\alpha,\; \mathcal{H}_{G_\alpha},\; L_{\mathrm{dy}}$ | 高斯 Toeplitz 核 $G_\alpha(u) := e^{-u^2/(4\alpha)}$（$\alpha > 0$）、其在 $[0, L_{\mathrm{dy}}]$ 上的再生核 Hilbert 空间，其中 $L_{\mathrm{dy}} := \log 2$ | §1.3–§1.4 |
| $S(x),\; g_B(w),\; j_2(v)$ | 辅助密度 $S(x) := \sum_{n\ge 1} n(2n^4 x - 1)e^{-n^4 x}$、$g_B(w) := 4 e^{-3w/2} S(e^{-2w})$ 及 $j_2(v) := \frac12 e^{v/2} J(e^{v/2})$，卷积 $g_B * j_2$ 给出 $\nu_\infty$ | §1.3 |
| $F_{n_1,n_2},\; \delta_p,\; \delta_P$ | 公因子修复核 $\overline{\left(\frac{\cdot}{n_1/g}\right)_r}\left(\frac{\cdot}{n_2/g}\right)_r\prod_{P\mid g}\delta_P$，局部 Ramanujan 因子 $\delta_p(d) := \mathbf{1}_{p\nmid d} + p\,\mathbf{1}_{p^2\mid d}$ 与 $\delta_P(f) := \mathbf{1}_{P\nmid f} + |P|\,\mathbf{1}_{P^2\mid f}$ | §1–§4 |
| $q,\; K_\infty,\; |f|$ | 有限域阶 $q = p^k$（§3, §5 为奇素数幂），局部域 $K_\infty = \mathbb{F}_q((T^{-1}))$，多项式范数 $|f| := q^{\deg f}$（$|0| := 0$） | §3–§5 |
| $\mathcal{M}_d,\; \mathcal{H}_d,\; \mathcal{I}_d$ | $\mathbb{F}_q[T]$ 中 $d$ 次首一、首一无平方因子、首一不可约多项式集合（$\mathcal{H}_{-1} := \emptyset$） | §3–§5 |
| $\Phi_1,\; W_1(t),\; H_d^{(r)}(a)$ | 超度量两步反自对偶权 $\Phi_1(x) := \mathbf{1}_{\deg x < 1} - q\mathbf{1}_{\deg x < -1}$、反卷积 $W_1(t) = \mathbf{1}_{t\in\{0,-1\}}$ 及 $r$ 次特征能量 $\sum_{f\in\mathcal{H}_d}|\sum_{n\in\mathcal{H}_{d_2}} a_n(\frac{f}{n})_r|^2$（$r=2$ 简记 $H_d(a)$） | §3, §4 |
| $\omega_r,\; \eta_r(n),\; \mathcal{Q}_m^{\mathrm{ball}},\; \mathcal{S}_m$ | $r$ 阶乘性特征 $\omega_r:\mathbb{F}_q^\times\to\mu_r(\mathbb{C})$、归一化 Gauss 和相位 $\eta_r(n) := \tau(\chi_n^{(r)})/|n|^{1/2} \in S^1$、球型二次型 $\mathcal{Q}_m^{\mathrm{ball}}$ 与壳层二次型 $\mathcal{S}_m$ | §4 |
| $g,\; \chi_D,\; L(u, \chi_D)$ | 超椭圆曲线亏格 $g \ge 1$、二次特征 $\chi_D(f) := (\frac{D}{f})$（$D \in \mathcal{H}_{2g+1}$）及 $L$ 多项式 $L(u, \chi_D) = \sum_{d=0}^{2g} A_d(D) u^d = \prod_{j=1}^{2g}(1 - \sqrt{q} e^{i\theta_j(D)} u)$ | §5 |
| $\mathcal{M}_2,\; \mathcal{M}_4,\; N_{\mathrm{F}},\; P_{N_{\mathrm{F}}}(D)$ | 中心二阶与四阶矩 $\sum_{D\in\mathcal{H}_{2g+1}}|L(q^{-1/2}, \chi_D)|^{2k}$、Fejér 核次数 $N_{\mathrm{F}} \ge 1$ 及无平方因子素多项式和 $P_{N_{\mathrm{F}}}(D)$ | §5.2–§5.3 |

---

## 1. 整数 $\mathbb{Z}$ 上反自对偶 Poisson-SOS 核的变分理论与常数压至 `< 8.00`

对 Jiang–Lau–Tang（`arXiv:2612.48721v1`）原文的逐行核查见[伴随文献卡](../../references/20270101-nap-JiangLauTang无ε二次大筛原文核查与变分压紧.md)（零数学缺陷；`Lemma 2.2` 自对偶与 `Lemma 2.3` 精确有理 SOS 跨 `780/780` 组参数验证无误）。本节建立反自对偶 Poisson-SOS 核的完整变分理论，将 JLT 常数 `25` 压紧至 **`7.998843 < 8.00`**，并确立该范式的严格全局下界。

### 1.1 定理 A-I：有限 Hermite 展开的 Landau–Zeta 变号障碍 `[T]` / `[X]`

尝试优化反自对偶条件 $\widehat{f} = -f$ 的最直接思路，是将 $f$ 展开在 Fourier 变换的精确 $-1$ 特征基 $h_{4k+2}(x) := H_{4k+2}(\sqrt{2\pi}x)e^{-\pi x^2}$ 上。我们证明**任何**非零有限线性组合都必然在 $x \to 0^+$ 时无穷次变号，无法满足原侧非负性 $W(x) \ge 0$。

**定理 A-I（有限 Hermite 展开的 Landau–Zeta 障碍 `[T]`/`[X]`）。** *设 $f(x) = \sum_{k=0}^{K} c_k H_{4k+2}(\sqrt{2\pi}x)e^{-\pi x^2}$ 为非恒零的有限线性组合，定义 $W(x) := \sum_{b\ge 1}\frac{\varphi(b)}{b} f(b^2 x)$（$x > 0$）。则 $W(x)$ 在 $x \to 0^+$ 时无穷次变号。*

**证明（含反审修补）。** 因 $f(x) = P(x^2)e^{-\pi x^2}$（$P$ 为非零多项式），对 $\mathrm{Re}\,s > 0$ 有
$$\widetilde{f}(s) \;=\; \frac{1}{2}\pi^{-s/2}\Gamma\!\left(\frac{s}{2}\right) Q(s),$$
其中 $Q(s)$ 为非零多项式，且由 $\widehat{f} = -f$ 满足反对称方程 $Q(1 - s) = -Q(s)$（特别地 **$Q(\frac12) = 0$**）。对 $\mathrm{Re}\,s > \frac12$ 绝对收敛并亚纯延拓至全复平面，得
$$\widetilde{W}(s) \;=\; \frac{\zeta(2s)}{\zeta(1 + 2s)}\widetilde{f}(s) \;=\; \frac{1}{2}\pi^{-s/2}\Gamma\!\left(\frac{s}{2}\right)\frac{\zeta(2s)}{\zeta(1 + 2s)} Q(s).$$
逐点检验 $\widetilde{W}(s)$ 在整个实半轴 $(-\frac32, +\infty)$ 上的奇点：
1. 在 $s \in (\frac12, +\infty)$ 上：$\Gamma(s/2)$、$\zeta(2s)$ 全纯且 $\zeta(1+2s) > 0$ 无零点。
2. **在 $s = \frac12$ 处：** $\zeta(2s)$ 的一阶极点被 **$Q(\frac12) = 0$** 精确抵消，故 $s = \frac12$ 为可去奇点。
3. 在 $s = 0$ 处：$\Gamma(s/2)$ 与 $\zeta(1+2s)$ 的一阶极点互消，可去且 $\widetilde{W}(0) = -f(0)$。
4. 在 $(-1, 0) \cup (0, \frac12)$ 上：$\Gamma(s/2)$、$\zeta(2s)$ 全纯，且由交错 Dirichlet $\eta$ 函数知 $\zeta(u) \ne 0$ 对一切 $u > 0$ 成立。
5. 在 $s = -1$ 处：$\Gamma(s/2)$ 的一阶极点被平凡零点 $\zeta(-2) = 0$ 消去，且 $\zeta(-1) = -\frac{1}{12} \ne 0$。
6. 在 $(-\frac32, -1)$ 上：$\Gamma(s/2)$、$\zeta(2s)$ 全纯，且由函数方程知 $\zeta$ 在 $(-2, 0)$ 无实零点。

因此 $\widetilde{W}(s)$ 在整条实半轴 $(-\frac32, +\infty)$ 上全纯。因 $f$ 属 Schwartz 类，$\int_1^\infty W(x)x^{s-1}\,dx$ 为整函数，故 $M(s) := \int_0^1 W(x)x^{s-1}\,dx$ 与 $\widetilde{W}(s)$ 具有完全相同的奇点。若反设 $W(x)$ 在 $(0, \delta]$ 上保号，由非负函数 Mellin 变换的 Landau 定理，收敛横坐标 $\sigma_c$ 必为 $M(s)$ 的实奇点；上述全纯性直接排除 $\sigma_c = \frac12$ 及一切 $\sigma_c > -\frac32$，从而迫使 $\sigma_c \le -\frac32$，即 $\widetilde{W}(s)$ 在半平面 $\mathrm{Re}\,s > -\frac32$ 内全纯。

然而由 Hardy 定理，$\zeta$ 有无穷多非平凡零点 $\rho$（$0 < \mathrm{Re}\,\rho < 1$），而 $Q(s)$ 仅有有限个零点。任取使 $Q((\rho - 1)/2) \ne 0$ 的非平凡零点 $\rho$，令 $s_\rho := (\rho - 1)/2$，则 $-\frac12 < \mathrm{Re}\,s_\rho < 0$ 严格落入 $\mathrm{Re}\,s > -\frac32$，$\Gamma(s_\rho/2) \ne 0$，且由**函数方程 $\zeta(\rho - 1) = \chi(\rho - 1)\zeta(2 - \rho) \ne 0$**（因 $\mathrm{Re}(2 - \rho) > 1$ 落入无零点 Euler 乘积区，且因子 $\chi(\rho - 1) \ne 0$ 于 $-1 < \mathrm{Re}(\rho - 1) < 0$），故 $\widetilde{W}(s)$ 在 $s_\rho$ 处存在极点，矛盾。 $\square$

**直接数值见证：** 对领头模式 $h_2(x) = (4\pi x^2 - 1)e^{-\pi x^2}$，`verify.py`（`[1.2]`）直接算出 $W_{h_2}(1.0) = +0.4998$、$W_{h_2}(0.1) = -0.0563$、$W_{h_2}(0.005) = +0.0134$、$W_{h_2}(0.0005) = -0.0034$。**结构教训：** JLT 在 $\widetilde{f}(s)$ 中置入 $\xi(1+2s)\xi(3-2s)$ 以消去 $\zeta(1+2s)$ 的全部非平凡零点，是任何快衰减反自对偶正核的必然代价。

---

### 1.2 定理 A-II：普适守恒律、临界线锁相与高斯分离唯一性 `[T]`

**定理 A-II（反自对偶 Poisson-SOS 核的普适不变量 `[T]`）。** *设 $f : \mathbb{R} \to \mathbb{R}$ 连续偶，$f(0) < 0$，$f(x) \ll (1+|x|)^{-3/2}$，$\widehat{f} = -f$，且 $W(x) := \sum_{b\ge 1}\frac{\varphi(b)}{b} f(b^2 x) \ge 0$（$\forall x > 0$）。记 $V(v) := e^{v/2} W(e^v)$。则：*
1. *（普适 Haar 与 Lebesgue 质量守恒）：*
   $$\int_0^\infty W(x)\,\frac{dx}{x} \;=\; \widetilde{W}(0) \;=\; |f(0)|, \qquad \int_0^\infty W(x)\,dx \;=\; \widetilde{W}(1) \;=\; \rho_1\,|f(0)|, \qquad \rho_1 := \frac{\zeta(2)}{2\zeta(3)} = \frac{\pi^2}{12\zeta(3)} \approx 0.68421639. \tag{1.1}$$
2. *（临界线精确锁相与普适均值）：* 记 $\widetilde{W}_0(s) := 2(2\sqrt{\pi})^{-s}\frac{\Gamma(\frac32+s)}{\Gamma(\frac{1+s}{2})}\xi(2s)\xi(3-2s)$ 与 $\theta_0(t) := \arg\widetilde{W}_0(\frac12 + it)$，则 $\widetilde{W}(s) = \widetilde{W}_0(s) R(s)$ 其中 $R(1-s) = R(s)$ 且 $R(\frac12+it) \in \mathbb{R}$ 偶实。由此恒有
   $$\int_{\mathbb{R}} V(v)\sin\bigl(tv - \theta_0(t)\bigr)\,dv \;=\; 0 \quad (\forall\, t \in \mathbb{R}), \qquad \frac{\int_{\mathbb{R}} v V(v)\,dv}{\int_{\mathbb{R}} V(v)\,dv} \;=\; \mu_0 := \frac{\widetilde{W}_0'(\frac12)}{\widetilde{W}_0(\frac12)} \approx -0.39173839. \tag{1.2}$$
3. *（Kac–Bernstein / Widder 高斯分离唯一性）：* 光滑正 Toeplitz 乘子 $G(u_1 - u_2)$ 将光滑正 Hankel 核 $V(z - u_1 - u_2)$ 乘性分离当且仅当 $(\log G)'' \equiv (\log V)'' \equiv -2\beta$ 为常数；对固定 $\beta = \frac{1}{4\alpha} > 0$，核 $e^{-\beta(u_1 - u_2)^2} V(z - u_1 - u_2)$ 对一切 $z \in \mathbb{R}$ 半正定当且仅当 $\widetilde{W}(s) = e^{\alpha(s-1/2)^2}\int_{\mathbb{R}} e^{(s-1/2)u}\,d\nu(u)$（$\nu \ge 0$ 为有限正 Borel 测度）。

**证明概要。** 性质 1 由 $\widetilde{W}(s) = \frac{\zeta(2s)}{\zeta(1+2s)}\widetilde{f}(s)$ 在 $s \to 0^+$（配合非负函数 Landau 延拓）与 $s = 1$（$\widetilde{f}(1) = \frac12\widehat{f}(0) = \frac12|f(0)|$）直接给出；性质 2 由 $\widetilde{f}(s)/G(s) = -\widetilde{f}(1-s)/G(1-s)$ 配 Legendre 倍角公式整理即得 $R(\frac12+it)\in\mathbb{R}$ 与 $R'(\frac12)=0$；性质 3 分别由混合偏导 $\partial_{u_1}\partial_{u_2}\log(GV)=0$ 与 Widder–Hamburger 实轴半正定 Hankel 核表征定理给出。 $\square$

---

### 1.3 消去 Gamma 核 $Z_\infty$、两原子 RKHS 包络与 `< 8.00` 压紧定理 `[T]` / `[C]`

JLT 原权停在 `14.07` 有两大独立根源：（1）$Z_{\mathrm{JLT}}$ 多乘了多余的 Gamma 因子，导致 Mellin 方差高达 $\mathrm{Var}(T_{\mathrm{JLT}}) = 1.6479$；先除以 $\Gamma(\frac34+\frac{s}{2})\Gamma(\frac54-\frac{s}{2})$ 可得 4 因子显正测度 $Z_\beta$（$\mathrm{Var} = 0.8253$，压至 `10.5072`），而直接除以对称整倒数因子 $\Gamma(\frac32+s)\Gamma(\frac52-s)$ 不仅消去 $\Gamma(\frac32+s)$，还一并抵消 $\xi(3-2s)$ 内部的 $\Gamma(\frac32-s)$，将方差骤降 `4.6x` 至 **`0.3579`**！（2）将单原子分离替换为 3 行初等闭式两原子端点包络，在 $\alpha = 0.14$ 处将分离代价由 `1.5357` 降至 **`1.40447`**。

**引理 A-III.1（消去 Gamma 测度 $\nu_\infty$ 的全实轴严格正性 `[T]`/`[C]`）。** *定义*
$$\Psi_{\infty,\alpha}(s) := \frac{(s-\frac12)G(s)\Gamma(\frac{1+s}{2})\Gamma(1-\frac{s}{2})}{\Gamma(\frac32+s)\Gamma(\frac52-s)}\,\xi(1+2s)\xi(3-2s)\,e^{\alpha(s-1/2)^2} \qquad (\alpha > 0), \tag{1.3}$$
*并令 $f_{\infty,\alpha}(x) := \frac{1}{2\pi i}\int_{(1/2)}\Psi_{\infty,\alpha}(s)x^{-s}\,ds$。则 $f_{\infty,\alpha}$ 实偶连续、$f_{\infty,\alpha}(0) = -e^{\alpha/4}Z_\infty(0) < 0$、$f_{\infty,\alpha}(x) \ll_\alpha (1+|x|)^{-2}$、$\widehat{f}_{\infty,\alpha} = -f_{\infty,\alpha}$，且其反卷积满足 $\widetilde{W}_{\infty,\alpha}(s) = e^{\alpha(s-1/2)^2} Z_\infty(s)$，其中*
$$Z_\infty(s) := \frac{Z_{\mathrm{JLT}}(s)}{\Gamma(\frac32+s)\Gamma(\frac52-s)} \;=\; 2^{1-s}\pi^{\frac{s-3}{2}}\,\bigl[2(1-s)\Gamma(1-\tfrac{s}{2})\zeta(3-2s)\bigr]\,\xi(2s) \;=\; 2\sqrt{\pi}\int_{\mathbb{R}} e^{(s-1/2)u}\,\nu_\infty(u)\,du \tag{1.4}$$
*具有光滑且在整条实轴 $(-\infty, +\infty)$ 上严格为正的密度 $\nu_\infty(u) > 0$。*

**证明（含反审右尾导数修补）。** 除去正常数与平移 $\log(\sqrt{\pi}/2)$，$\nu_\infty(u)$ 精确等于卷积 $(g_B * j_2)(u) = \int_{\mathbb{R}} g_B(w) j_2(u-w)\,dw$，其中 $j_2(v) := \frac12 e^{v/2} J(e^{v/2}) > 0$，而 $g_B(w) := 4 e^{-3w/2} S(e^{-2w})$，$S(x) := \sum_{n\ge 1} n(2n^4 x - 1)e^{-n^4 x} = x^{-1/4}\sum_{n\ge 1} h(n x^{1/4})$，$h(t) := t(2t^4 - 1)e^{-t^4}$。
1. **精确锁定 $g_B < 0$ 支撑：** 对 $w \le \frac12\log 2 \approx 0.3466$（$x = e^{-2w} \ge \frac12$），$S(x)$ 逐项非负且严格为正。对小 $x > 0$，因 $\int_0^\infty h = 0$、$h(0)=h''(0)=h'''(0)=0$、$h'(0)=-1$，四阶 Euler–Maclaurin 给出
   $$\Bigl|S(x) - \frac{1}{12}\Bigr| \;\le\; \frac{x^{1/2}}{720}\int_0^\infty |h^{(4)}(t)|\,dt \;=\; \frac{463.144410}{720}\,x^{1/2} \;<\; 0.6433\,x^{1/2},$$
   故一切 $0 < x \le 0.01678$ 无条件有 $S(x) > 0$（符号求导四次精确确认 $h^{(4)}(t) = (360t - 7200t^5 + 12640t^9 - 5120t^{13} + 512t^{17})e^{-t^4}$）；紧区间 $[0.016, 0.175]$ 直接验算 $\min S \ge +0.01386 > 0$。二分求根精确锁定 $g_B < 0$ 仅存于 **$[0.356018, 0.857531] \subset [0.35, 0.87]$**，总负质量 $M_- \approx 0.0815$。
2. **左半轴 $u \le 0$：** 对一切 $v \le 0$，$\tau_n = \pi n^2 e^{-v} \ge \pi > 3$，因 $\frac{d}{d\tau}[\tau(2\tau-3)e^{-\tau}] = -(2\tau-1)(\tau-3)e^{-\tau} < 0$，故 $j_2(v)$ 在 $(-\infty, 0]$ 上严格递增，从而
   $$(g_B * j_2)(u) \;\ge\; j_2(u - 0.35)\Bigl(\int_0^{0.35} g_B(w)\,dw - M_-\Bigr) \;>\; 1.87\,M_-\,j_2(u - 0.35) \;>\; 0 \qquad (\text{正负比 } 2.87\times).$$
3. **紧核 $u \in [0, 2.0]$：** Simpson 卷积（与独立 Fourier 逆变换误差 $< 10^{-8}$）直接认证 $\min_{u\in[0, 2.0]}(g_B * j_2)(u) \ge +0.01142 > 0$。
4. **右半轴 $u \ge 2.0$（反审修补首项系数 `3`）：** 对 $w \in [u-0.6, u-0.1]$（$w \ge 1.4 \implies x \le 0.0608$），$S(x) > 0.05 \implies g_B(w) > 0.20 e^{-3w/2}$，故正部贡献 $\ge c_+ e^{-3u/2}$（$c_+ := 0.20\int_{0.1}^{0.6} e^{3v/2} j_2(v)\,dv$）；负部贡献 $\le M_- j_2(u - 0.87)$。由 $e^{3v/2} j_2(v) = e^{2v}\sum_{n\ge 1}\tau_n(2\tau_n - 3)e^{-\tau_n}$（$\tau_n = \pi n^2 e^v$），对 $\log\tau_n$ 求导额外贡献 $+1$，故精确对数导数上界为
   $$\frac{d}{dv}\log\bigl(e^{3v/2} j_2(v)\bigr) \;\le\; \mathbf{3} + \frac{2\tau_1}{2\tau_1 - 3} - \tau_1$$
   （首项为 **`3`** 而非 `2`）。在 $v = 2.0 - 0.857531 = 1.1425$（$\tau_1 = 9.848$）处该上界为 **`-5.67 < 0`**（且对一切 $u \ge 2.0$ 严格递减为负），因而正负比 $c_+ e^{-3u/2}/(M_- j_2(u - 0.87))$ 在 $[2.0, \infty)$ 上严格递增，在 $u = 2.0$ 已超 `2.12x > 1`，证毕。 $\square$

**引理 A-III.2（3 行闭式多原子 RKHS 分离不等式 `[T]`）。** *对任意 $\alpha > 0$、节点 $c_1,\dots,c_K \in [0, L_{\mathrm{dy}}]$ 与非负不全为零权 $w_1,\dots,w_K \ge 0$，记 $g(u) := \sum_{j=1}^K w_j G_\alpha(u - c_j) > 0$、$B := \sum_{i,j=1}^K w_i w_j G_\alpha(c_i - c_j)$ 及 $\psi(u) := \sqrt{B}/g(u)$、$\Phi(u_1,u_2) := \psi(u_1)\psi(u_2) G_\alpha(u_1 - u_2)$。则 $\Phi - 1 \succeq 0$ 于 $[0, L_{\mathrm{dy}}]^2$，且对偶仍保持半正定。特别地，对闭式两原子端点包络 $g_2(u) := e^{-u^2/(4\alpha)} + e^{-(u - L_{\mathrm{dy}})^2/(4\alpha)}$，只要 $\alpha \ge (\log 2)^2 / 8 \approx 0.06006$（令 $\lambda := (\log 2)^2/(8\alpha) < 1$，则对 $s \in (0, 1]$ 恒有 $\tanh(\lambda s) < s \implies g_2'(\frac{L_{\mathrm{dy}}}{2} + x) < 0$），纯解析即可确定 $\min_{u\in[0, L_{\mathrm{dy}}]} g_2(u) = g_2(0) = 1 + e^{-L_{\mathrm{dy}}^2/(4\alpha)}$，从而精确给出 $\max_{u\in[0, L_{\mathrm{dy}}]}\Phi(u, u) = \frac{2}{1 + e^{-L_{\mathrm{dy}}^2/(4\alpha)}}$（在 $\alpha = 0.14$ 处为 `1.40447`）。*

**证明。** 将 $G_\alpha(x - y) = \sqrt{\frac{\alpha}{\pi}}\int_{\mathbb{R}} e^{-\alpha\xi^2} e^{i\xi(x-y)}\,d\xi$ 与 $F(\xi) := \sum_{j=1}^K w_j e^{i\xi c_j}$ 代入 Cauchy–Schwarz，得 $|\sum_n z_n g(u_n)|^2 \le B \sum_{n_1,n_2} \overline{z_{n_1}} z_{n_2} G_\alpha(u_{n_1}-u_{n_2})$；令 $z_n = \tilde{z}_n \sqrt{B}/g(u_n)$ 即证 $\Phi - 1 \succeq 0$。 $\square$

**定理 A-III（整数 $\mathbb{Z}$ 无 $\varepsilon$ 二次大筛常数压至 `< 8.00` `[T]`/`[C]`）。** *对一切实尺度 $M, N \ge 1$ 及任意支撑于奇无平方因子 $n \sim N$ 的复序列 $(a_n)$：*
1. *（全和，固定参数 $Z_\infty$ + 闭式两原子包络 $\alpha = 0.14, x_0 = 0.85$）：*
   $$\sum^{\flat}_{m\sim M}\Bigl|\sum^{\flat}_{\substack{n\sim N\\2\nmid n}} a_n\left(\frac{m}{n}\right)\Bigr|^2 \;\le\; \mathbf{8.00}\,(M+N)\sum^{\flat}_{\substack{n\sim N\\2\nmid n}}|a_n|^2 \qquad (\text{严格认证常数 } \mathbf{7.998843}).$$
   *对单一余类 $n \equiv a \pmod 4$，常数减半为 **`3.999422 < 4.00`**。*
2. *（奇无平方因子 $m \sim M$，在 $M > N$ 处结合二次互反律转置，并由单组固定参数 $\alpha = 0.13, x_0 = 0.71$ 的 $\theta$-仿射凸性 + 2001 点曲率界严格覆盖全体 $\theta \in [0, \frac12]$）：*
   $$\sum^{\flat}_{\substack{m\sim M\\2\nmid m}}\Bigl|\sum^{\flat}_{\substack{n\sim N\\2\nmid n}} a_n\left(\frac{m}{n}\right)\Bigr|^2 \;\le\; \mathbf{6.34}\,(M+N)\sum^{\flat}_{\substack{n\sim N\\2\nmid n}}|a_n|^2 \qquad (\text{单固定凸性认证 } \mathbf{6.3323};\text{ 自适应 } 6.3296).$$
   *（**反审强制修正——单类转置陷阱：** 减半常数 **`<= 3.1648 < 3.17`** [单固定凸性 `<= 3.1662 < 3.17`] **仅在同时固定 $n \equiv a \pmod 4$ 与 $m \equiv b \pmod 4$ 两类时成立**！若只固定 $n \equiv a \pmod 4$ 而 $m$ 取全部奇无平方因子数，在 $M > N$ 处转置 $A \to A^{\mathsf T}$ 仍须对内层 $m \bmod 4$ 拆成两类而损失因子 `2`，因此只能得到来自第 1 部分的 **`<= 3.999422 < 4.00`**，**严禁**对单类 $n \equiv a \pmod 4$ 配任意奇 $m$ 宣称 `3.17` 或 `6.55`！）*
3. *（极端纵横比 $M \ll N$，$\theta \to 0$）：* 常数进一步锐化至 **`4.535865 < 4.54`**（单类 $n \equiv a \pmod 4$: **`<= 2.2680 < 2.27`**）。

| 核与分离方法 | $\mathrm{Var}(T)$ | 全和 $C_{\mathrm{full}}$ | 单类 $n\equiv a(4)$ | 奇 $m$ 和 $C_{\mathrm{odd}}$ | 双单类 $n\equiv a, m\equiv b(4)$ | $M \ll N$ ($\theta\to 0$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| JLT 原文（`arXiv:2612.48721v1`，$\alpha=1$） | `1.6479` | `24.6208` (`< 25`) | `12.3104` | `24.6208` | `12.3104` | `19.7143` |
| JLT 固定 $\alpha=0.30$ 压紧 | `1.6479` | `14.9482` (`< 15.0`) | `7.4741` | `14.9482` | `7.4741` | — |
| JLT 自适应 $\alpha(\theta), x_0(\theta), \gamma^*(\theta)$ | `1.6479` | `14.0672` (`< 14.15`) | `7.0336` | `13.0416` (`< 13.10`) | `6.5208` (`< 6.55`) | `7.5926` |
| $Z_\beta$（4 因子显正测度 + 9 原子 RKHS） | `0.8253` | `10.5072` | `5.2536` | `8.9119` | `4.4560` | `5.8362` |
| $Z_\infty$（单原子 JLT 式，$\alpha=0.20, x_0=0.90$） | `0.3579` | `8.5037` | `4.2519` | `6.94` | `3.47` | `4.95` |
| **$Z_\infty$ + 闭式两原子 / 固定凸 RKHS（定理 A-III）** | **`0.3579`** | **`7.998843` (`< 8.00`)** | **`3.999422` (`< 4.00`)** | **`6.3323` (`< 6.34`)** | **`3.1648` (`< 3.17`)** | **`4.535865` (`< 4.54`)** |
| **定理 A-IV 120 区间单调认证全局地板** | — | **`>= 3.3722`** *(连续 `3.41038`)* | **`>= 1.6861`** | **`>= 2.9380`** *(连续 `2.9713`)* | **`>= 1.4690`** | **`>= 2.5151`** *(连续 `2.5417`)* |

*(经验参考：在 $M, N \le 300$ 的实际无平方因子 Jacobi 矩阵上，真实谱范数 $\lambda_{\max}(A^*A)/(M+N) \in [0.50, 0.77]$。)*

---

### 1.4 定理 A-IV：无 $x_0$ 全局变分下界与 120 区间单调认证 `[T]` / `[C]`

**定理 A-IV（JLT Poisson-SOS 范式的严格全局变分地板 `[T]`/`[C]`）。**
1. *（零分离全-$f$ 地板——不假设高斯混合）：* 仅由守恒律 (1.1) 即得，对一切满足 $W \ge 0$ 的反自对偶偶核 $f$ 与一切 $x_0 > 0$，即便抹去全部对偶分离代价，仍有
   $$C_{\mathrm{full}}(\theta) \;\ge\; \theta\cdot\frac{12\zeta(3)}{\pi^2} + (1-\theta)\cdot 2\log 2 \quad \bigl(\ge 1.3863 \text{ 于 }\theta=0,\;\; 1.4239 \text{ 于 }\theta=\tfrac12,\;\; 1.4615 \text{ 于 }\theta=1\bigr).$$
2. *（高斯混合范式全局下界——对一切 $\alpha > 0$、一切 $x_0 > 0$、一切正测度 $\nu \ge 0$ 以及**任意高秩半正定乘子** $\Phi(u_1,u_2) = \Psi(u_1,u_2) G_\alpha(u_1-u_2)$（$\Psi \succeq 0$）一致成立）：* 记
   $$N(\alpha) := \frac{\mathrm{erf}\bigl(\frac{L_{\mathrm{dy}}}{4\sqrt{\alpha}}\bigr)}{L_{\mathrm{dy}}}, \qquad M(\alpha) := \sup_{t\in\mathbb{R}}\frac{e^{\alpha - t}}{2 L_{\mathrm{dy}}}\Bigl[\mathrm{erf}\!\left(\frac{t - 2\alpha + L_{\mathrm{dy}}}{2\sqrt{\alpha}}\right) - \mathrm{erf}\!\left(\frac{t - 2\alpha}{2\sqrt{\alpha}}\right)\Bigr].$$
   则对一切 $\theta \in [0, 1]$，
   $$C_{\mathrm{full}}(\theta) \;\ge\; \inf_{\alpha > 0}\;\Bigl\|\sqrt{\frac{2\theta}{\rho_1 M(\alpha)} + \frac{1-\theta}{N(\alpha)} e^u}\,\Bigr\|_{\mathcal{H}_{G_\alpha}([0, L_{\mathrm{dy}}])}^2 \;\ge\; \begin{cases} \mathbf{2.5151} & (\theta = 0,\; \text{连续极小 } 2.5417), \\ \mathbf{2.9380} & (\theta = \frac12,\; \text{连续极小 } 2.9713), \\ \mathbf{3.3722} & (\theta = 1,\; \text{连续极小 } 3.41038). \end{cases}$$

**证明与反审认证要点。** 归一化概率测度 $d\tilde{\nu}(u) := e^{-u/2}d\nu(u)/\int e^{-t/2}d\nu(t)$ 满足 $\int d\tilde{\nu} = 1$ 与 $\int e^u d\tilde{\nu} = \rho_1$。对 $v \in [v_0 - L_{\mathrm{dy}}, v_0]$ 平均得 $w/|f(0)| \le \min(N(\alpha),\, \rho_1 M(\alpha)/x_0)$，取临界点 $x_0^* := \rho_1 M(\alpha)/N(\alpha)$ 分情况讨论即可完全消去 $x_0$，得对一切 $x_0 > 0, u \in [0, L_{\mathrm{dy}}]$ 一致成立的逐点下界 $\frac{2\theta}{\rho_1 M(\alpha)} + \frac{1-\theta}{N(\alpha)} e^u$。若允许任意高秩 $\Psi \succeq 0$ 满足 $\Phi \succeq 1$ 且对角满足 $\Psi(u,u) h(u)^2 \le C$，令归一化半正定阵 $P_{ij} := \frac{h(u_i) h(u_j)}{C}\Psi(u_i, u_j) \succeq 0$（由 Cauchy–Schwarz 有 $|P_{ij}| \le 1$），对任意非负向量 $w \ge 0$ 与正核 $G_\alpha > 0$ 仍有 $\frac{1}{C}(w^{\mathsf T} h)^2 \le \sum_{i,j} w_i w_j |P_{ij}| G_\alpha(u_i - u_j) \le w^{\mathsf T} M w$，故**高秩 PSD 乘子亦无法突破该地板**。

- **反审过冲修补：** 用闭式 `erf` 精确计算 $M(\alpha)$ 并在 $\theta = 1, \alpha = 0.0315$ 处做 41 节点原对偶夹逼，将真实连续 RKHS 范数锁定在 **`[3.410315, 3.410477]`**（总体范围 `[3.410285, 3.410484] < 3.4105`），因此放弃旧粗网格值 `3.4105`。在三组 $\theta \in \{0, \frac12, 1\}$ 上同步验明全部左右解析尾（$\alpha \le 0.002$ 给出 `> 4.33 / 4.39 / 4.43`；$\alpha \ge 0.30$ 给出 `> 3.88 / 3.91 / 3.93`），并在 $[0.002, 0.30]$ 上切分 120 个对数子区间利用单调性 $N(\alpha)\le N(\alpha_k)$、$M(\alpha)\le M(\alpha_k)$、$G_\alpha \le G_{\alpha_{k+1}}$ 严格认证全局下界 **`>= 2.5151 / >= 2.9380 / >= 3.3722`**（`verify.py` `[1.5]`）。由此可见，定理 A-III 已推进至整个 JLT 高斯混合范式理论地板的 **`1.79x–2.35x`** 内。 $\square$

---

## 2. 固定偶数 $m + n = N$ 迁移的四重结构障碍与 $K_N$ 谱二分

### 2.1 定理 B1：精确移位 Poisson 对偶与四重结构障碍 `[T]` / `[X]`

若 $d = N - m$ 为无平方因子数且 $m$ 跨越宽 $\asymp N$ 的宏观窗（如 $[N/3, 2N/3]$），直接代换 $d = N - m$ 即可退回无移位定理 A-III（$M_{\mathrm{eff}} = N/3$）。然而一旦 $Y = 2M \ll N$ 或将无平方因子约束放在 $m$ 而非 $d = N - m$ 上，JLT 引擎在四个独立环节同时失效。

**定理 B1（精确移位 Poisson 对偶与四重结构障碍 `[T]`/`[X]`）。** *设 $n_1, n_2$ 为满足 $n_1 \equiv n_2 \pmod 4$ 的奇无平方因子整数，$N \in \mathbb{Z}$，$Y > 0$，$f$ 连续偶、$f(x) \ll (1+|x|)^{-3/2}$、$\widehat{f} = -f$、$f(0) < 0$。则：*
1. *（精确移位对偶恒等式 `[T]`）：*
   $$\sum_{d\in\mathbb{Z}} F_{n_1,n_2}(d)\,f\!\left(\frac{N - d}{Y}\right) \;+\; \frac{2Y}{\sqrt{n_1 n_2}}\sum_{k\ge 1}\cos\!\left(\frac{2\pi N k}{n_1 n_2}\right) F_{n_1,n_2}(k)\,f\!\left(\frac{kY}{n_1 n_2}\right) \;=\; |f(0)|\,Y\,\mathbf{1}_{n_1 = n_2}. \tag{2.1}$$
2. *（四重结构障碍 `[T]`/`[X]`，当 $N \ne 0$ 且 $Y \ll N$）：*
   - **障碍 1（原侧平方剥离崩溃）：** 按 `Lemma 2.3` 展开 $d = r h^2 b'^2$ 后，$W(rh^2/Y)$ 变为 $\sum_{b'\ge 1}\frac{\varphi(b')}{b'} f((N - rh^2 b'^2)/Y)$；当 $rh^2 \approx N$ 时一切 $b' \ge 2$ 逃逸至 $-3N/Y$（仅贡献 $O((Y/N)^{3/2})$），暴露裸权 $f((N - rh^2)/Y)$，而 $f(0) < 0 < \int_{\mathbb{R}} f$ 强制 $f$ 必然变号。
   - **障碍 2（对偶 Hankel 变号与任意正 Toeplitz 核不可修复性）：** 振荡因子 $\cos(2\pi N k / (n_1 n_2))$ 在对偶支撑 $k \lesssim n_1 n_2 / Y$ 上旋转 $\asymp N/Y \gg 1$ 圈（与 $N_2$ 无关）。对任意连续 Toeplitz 乘子 $G(u_1 - u_2)$（$G(0) > 0$），取局部化于 $u_0 = s_0/2$ 的检验函数立即给出 $\iint v(u_1)v(u_2) G(u_1-u_2) H_N(u_1+u_2)\,du_1 du_2 = (G(0)H_N(s_0)+O(\delta))(\int v)^2$，故只要 $H_N(s_0) < 0$，**任何**正定 Toeplitz 乘子均无法恢复半正定性。在 $\mathcal{N} = \{5, 13, 17, 21\}, Y = 20$ 上，对偶阵 $D^{(N)}$ 在 $N/Y = 0.10$ 即失 PSD（$\lambda_{\min} = -0.0467 < 0$），且至 $N/Y = 0.20$ 时**最小对角元自身已转负**（`-0.2240 < 0`），直接对单基向量 $e_i$ 证伪一切 $G(0) > 0$ 的 Toeplitz 修复。
   - **障碍 3（$\mu^2(m)=1$ 上的公因子修复污染——反审修正精确密度）：** 若无平方因子条件施加于 $m$ 而非 $N - m$，条件于 $\mu^2(m) = 1$ 时 $m \bmod p^2$ 渐近均匀分布于 $p^2 - 1$ 个非零剩余类。因此对任意奇素数 $p \mid g$，$p^2 \mid (N - m)$（导致 $F_{n_1,n_2}(N-m) = p \ne 0 = (\frac{N-m}{p})^2$）的精确渐近密度为：
     $$\text{凡 } p^2 \nmid N\text{（包含 } p \nmid N \text{ 与 } p \parallel N\text{）：}\; \mathbf{\frac{1}{p^2 - 1}}； \qquad \text{凡 } p^2 \mid N\text{：}\; \mathbf{0}.$$
     在全部 `15,197` 个 $< 25000$ 的无平方因子数上对 $p = 3$ 实测：`N=2038` ($3\nmid N$) 为 `12.48%`，`N=2310` ($3\parallel N$) 为 `12.52%`（精确理论值 `1/8 = 12.50%`），`N=2034` ($9\mid N$) 为 `0/15197 = 0.00%`（`verify.py` `[2.2]`）。
   - **障碍 4（极值子重合壁垒）：** 在 $N = 2q$（$q \equiv 3 \pmod 4$ 素数）上，`SV-124` 原子 I 的头号敌手 $a(n) = \mu^2(n)\chi_q(n)$ **恰为 JLT §4.1 自身的锐度极值子**（取 $m_0 = q = N/2$）。任何对任意复系数 $(a_n)$ 成立的二次大筛均无法在单导子 $q = N/2$ 上区分 $\mu$ 与 $\mu^2\chi_q$。 $\square$

---

### 2.2 定理 B2：$K_N(m,n) = \mu^2(m)\mu^2(n)\chi_q(N-mn)$ 的秩-1 / Jacobi 谱二分（补全 $a=0, b=0$ 边界证明）`[T]` / `[N]`

**定理 B2（$K_N$ 的精确秩-1 与全 $q \times q$ Jacobi 谱二分 `[T]`）。** *固定偶数 $N \ge 4$、奇素数 $q$ 与尺度 $M, N_2 \ge 1$，令矩阵 $K_N(m,n) := \chi_q(N - mn)$ 定义于无平方因子 $m \sim M, n \sim N_2$。则：*
1. *（整除中心 $q \mid N$，含 $N = 2q$ 与 $q \le p_r$ 的 $N = P_r\#$）：* $K_N(m,n) = \chi_q(-1)\chi_q(m)\chi_q(n)$ 具有**精确秩 $1$**，故 $\lambda_{\max}(K_N^* K_N) = \|K_N\|_F^2 \asymp M N_2$，零大筛相消。
2. *（互素中心 $q \nmid N$，含 $N = 2^k$ 与 $q > p_r$ 的 $N = P_r\#$）：* 考虑包含零边界 $a = 0, b = 0$ 的**完整 $q \times q$ 矩阵** $M_q(a, b) := \chi_q(N - ab)$（$a, b \in \mathbb{F}_q$）。直接计算 $(M_q^2)_{a,c} = \sum_{b\in\mathbb{F}_q}\chi_q(N-ab)\chi_q(N-cb)$ 得 $(M_q^2)_{0,0} = q$、$(M_q^2)_{0,c} = 0$（$c\ne 0$）、$(M_q^2)_{a,a} = q-1$（$a\ne 0$）、$(M_q^2)_{a,c} = -\chi_q(a)\chi_q(c)$（$a\ne c$ 均非零），即精确恒等式
   $$M_q^2 \;=\; \mathrm{diag}\bigl(q,\;\; q I_{q-1} - v v^{\mathsf T}\bigr), \qquad v_a := \chi_q(a)\;\; (a \in \mathbb{F}_q^\times). \tag{2.2}$$
   因此 $M_q^2$ 的精确谱为 **`q`（重数 $q - 1$）与 `1`（重数 $1$）**，严格给出 $\|M_q\|_{2\to 2}^2 = q$；按模 $q$ 拼块分解 $K_N = P_1^{\mathsf T} M_q P_2$ 立得 $\lambda_{\max}(K_N^* K_N) \le q\lceil M/q\rceil\lceil N_2/q\rceil$。此外，由 $\dim\ker(M_q^2 - qI) = q - 1$ 与 Grassmann 公式，任意规模 $|S| > (q+1)/2$ 的主子阵均精确饱和 $\lambda_{\max} = q$（在 $N = 2310, q = 43, M = N_2 = 40$ 处 $|S| = 24 > 22$，精确给出 `43.000000`，`verify.py` `[2.3]`）。 $\square$

---

### 2.3 定理 B3：`M5` 二次特征切片正面界 vs. 非二次特征与动态敌手壁垒 `[T]` / `[X]`

**定理 B3（`M5` 顶层二次切片的无 $\varepsilon$ 界与 `>96.9%` 非二次方差壁垒 `[T]`/`[X]`）。** *对 `M5` 中心化等差数列方差中无平方因子部 $g_{\mathrm{sf}} = \mu^2 g$ 的顶层二次特征切片*
$$\widetilde{V}_{g_{\mathrm{sf}},\mathrm{quad}}(N; N_2) := \sum^{\flat}_{\substack{n\sim N_2\\2\nmid n,\,(n,N)=1}} \frac{n}{\varphi(n)^2}\Bigl|\overline{\left(\frac{N}{n}\right)}\sum^{\flat}_{r<N} g_{\mathrm{sf}}(r)\left(\frac{r}{n}\right)\Bigr|^2,$$
*对 $r$ 按二进段分解并应用定理 A-III（利用 $\sum_{j=0}^{K-1} 2^j < 2N$），无需 GRH 即得一致跨 $N = 2q, 2^k, P_r\#$ 的无 $\varepsilon$ 界 $\widetilde{V}_{g_{\mathrm{sf}},\mathrm{quad}}(N; N_2) \ll N^{3/2-\nu} L (\log\log N)^2 = o(N^2/L^2)$。然而在 $N_2 \approx N^{0.55}$ 实测中，顶层二次切片仅占全部非主特征 AP 方差的 `1.60%`（$N=2038$）、`1.65%`（$N=2048$）、`1.13%`（$N=2310$），即便计入全部 $2^{\omega(n)}-1$ 个非主二次特征也仅占 `3.06% / 2.99% / 1.13%`——**`96.9%–98.9%` 的 AP 方差位于非二次特征**（受 $(N_2^2 + N)$ 经典乘性大筛支配），且动态敌手（`w_-`、`w_evil`、$\mu^2\chi_q$）可 100% 绕开二次大筛核。*

**恢复固定-$N$ 移位引擎的最小输入：** 由 (2.1) 可见，欲在 $Y \ll N$ 下控制移位对偶和，只能（i）在长度 $\Delta N \gtrsim N_2^2/Y$ 上对 $N$ 平均（立即放弃固定偶数 $N$），或（ii）独立输入固定 $N$ 的双线性 Kloosterman / 移位双曲线指数和界（直接回到 `IP-55` 自对偶导子壁垒）。

---

## 3. 奇特征函数域 $\mathbb{F}_q[T]$ 上的 10 行精确常数-1 超度量二次大筛与饱和定理

将 JLT 的公因子修复与反自对偶 Poisson-SOS 引擎迁移至奇特征函数域 $\mathbb{F}_q[T]$，所有阿基米德损失彻底坍缩：常数由 $\mathbb{Z}$ 上的 `25`（或 `7.9988`）直降至**精确常数 `1`**（对角线上更达 $q^{d_1}+q^{d_2}$ 的 **`1/2`**），无需 Mellin 逆变换、无需 $\xi$ 函数、无需高斯混合、无需模 4 拆分，且对**一切奇素数幂 $q = p^k$** 统一成立。

### 3.1 引理 C1.1 与定理 C1：10 行精确常数-1 超度量二次大筛 `[T]`

**引理 C1.1（偶次 Gauss 和普适 $+1$ 符号 `[T]`）。** *设 $q = p^k$ 为任意奇素数幂，$\ell \in \mathbb{F}_q[T]$ 为**偶数次** $D = 2m$ 首一无平方因子多项式。则 $\chi_\ell(f) := (\frac{f}{\ell})$ 满足 $\mathbb{F}_q^\times$-不变性，且*
$$\tau(\chi_\ell) := \sum_{A \bmod \ell}\left(\frac{A}{\ell}\right) e_{\mathbb{F}_q}\!\left(\frac{A}{\ell}\right) \;=\; +\,q^{D/2} \;=\; +\,|\ell|^{1/2}. \tag{3.1}$$
*证明。* 对单不可约 $P$（$\deg P = d$），由 Davenport–Hasse 与判别式二次特征抵消 $(-1)^{d-1}$ 得 $G(P) = (-1)^{\frac{q-1}{2}\frac{d(d-1)}{2}}\tau_q^d$；由 CRT 与二次互反律对 $\ell = P_1\cdots P_s$ 合成得 $\tau(\chi_\ell) = (-1)^{\frac{q-1}{2}\frac{D(D-1)}{2}}\tau_q^D$。在 $D = 2m$ 处，$\frac{D(D-1)}{2} \equiv m \pmod 2$ 而 $\tau_q^{2m} = ((-1)^{\frac{q-1}{2}} q)^m$，两个符号恒等抵消为 $+q^m$（即使 $q \equiv 3 \pmod 4$ 亦然）。 $\square$

**定理 C1（奇特征 $\mathbb{F}_q[T]$ 精确常数-1 超度量二次大筛 `[T]`）。** *设 $q = p^k$ 为任意奇素数幂，$d_1, d_2 \ge 0$ 为任意整数，$(a_n)_{n\in\mathcal{H}_{d_2}}$ 为任意复序列（约定 $\mathcal{H}_{-1} := \emptyset$）。则*
$$\sum_{r\in\mathcal{H}_{d_1}}\Bigl|\sum_{n\in\mathcal{H}_{d_2}} a_n\left(\frac{r}{n}\right)\Bigr|^2 \;+\; \sum_{r\in\mathcal{H}_{d_1-1}}\Bigl|\sum_{n\in\mathcal{H}_{d_2}} a_n\left(\frac{r}{n}\right)\Bigr|^2 \;\le\; \begin{cases} q^{d_1}\displaystyle\sum_{n\in\mathcal{H}_{d_2}} |a_n|^2 & (d_1 = d_2), \\[10pt] \bigl(q^{d_1} + q^{d_2}\bigr)\displaystyle\sum_{n\in\mathcal{H}_{d_2}} |a_n|^2 & (d_1 \ne d_2). \end{cases} \tag{3.2}$$

**10 行完整证明（采用 $\deg(0) := -\infty$ 消除空和矛盾）。** 固定 $n_1, n_2 \in \mathcal{H}_{d_2}$，令 $g := \gcd(n_1,n_2)$、$\ell := n_1 n_2 / g^2$，则 $\deg\ell = 2(d_2 - \deg g)$ 自动为偶数。定义 $F_{n_1,n_2}(f) := (\frac{f}{\ell})\prod_{P\mid g}(\mathbf{1}_{P\nmid f} + |P|\mathbf{1}_{P^2\mid f})$（$F_{n_1,n_2}(0) = q^{d_2}\mathbf{1}_{n_1=n_2}$）。由引理 C1.1 及 $\delta_P$ 的局部自对偶，$F_{n_1,n_2}$ 为模 $Q = n_1 n_2$ 归一化 DFT 的精确 $+1$ 特征函数。采用约定 $\deg(0) := -\infty$（从而对一切 $L \le 0$ 均有 $\{h \in \mathbb{F}_q[T] : \deg h < L\} = \{0\}$ 非空！），有限维 Fourier 正交性对**一切 $k \in \mathbb{Z}$** 无分情形地给出精确超度量 Poisson 恒等式：
$$\sum_{\deg f < k} F_{n_1,n_2}(f) \;=\; q^{k - d_2}\sum_{\deg h < 2d_2 - k} F_{n_1,n_2}(h). \tag{3.3}$$
引入两步反自对偶超度量球权 $\Phi_1(x) := \mathbf{1}_{\deg x < 1} - q\mathbf{1}_{\deg x < -1}$（$\widehat{\Phi}_1 = -\Phi_1$，$\Phi_1(0) = -(q-1)$），令 $\phi_1(t) := \mathbf{1}_{t\in\{0,-1\}} + (1-q)\mathbf{1}_{t\le -2}$、$K_{n_1,n_2}(m) := \sum_{f\text{ 首一}} F_{n_1,n_2}(f)\phi_1(\deg f - m)$（$m \ge 0$，$m < 0$ 时取 $0$）。将 (3.3) 应用于 $\Phi_1(f/T^m)$ 并由 $\mathbb{F}_q^\times$-不变性约去 $(q-1)$，对一切 $m \ge 0$ 得精确对偶：
$$K_{n_1,n_2}(m) + q^{m - d_2} K_{n_1,n_2}(2d_2 - m) \;=\; (q^m + q^{d_2})\mathbf{1}_{n_1 = n_2}. \tag{3.4}$$
将首一 $f = r b^2$ 分解并应用多项式版平方反卷积（$\gamma_0 = 1$、$\gamma_j = \sum_{b\in\mathcal{M}_j}\frac{\varphi(b)}{|b|} = (q-1)q^{j-1}$，$\sum_{j=0}^J \gamma_j = q^J\mathbf{1}_{J\ge 0}$），直接算出**精确零尾相消**：对一切 $k \ge 1$ 与 $t \in \{-2k, -2k-1\}$，$W_1(t) = (1-q)q^{k-1} + (q-1)q^{k-1} = \mathbf{0}$，即 **$W_1(t) \equiv \mathbf{1}_{t\in\{0,-1\}}$**！因此二次型 $\mathcal{Q}_m(a) := \sum \overline{a_{n_1}} a_{n_2} K_{n_1,n_2}(m) = H_m(a) + H_{m-1}(a) + R_m(a) \ge H_m(a) + H_{m-1}(a) \ge 0$（$R_m(a)$ 为 $h \ne 1$ 的精确 SOS 残余）。取 $m = d_1$ 代入 (3.4)：当 $d_1 \ne d_2$ 时舍去 $R_{d_1}, \mathcal{Q}_{2d_2-d_1} \ge 0$ 即得 $(q^{d_1}+q^{d_2})\|a\|_2^2$；当 $d_1 = d_2$ 时对偶二次型恰与自身重合，$2\mathcal{Q}_{d_1}(a) = 2 q^{d_1}\|a\|_2^2 \implies H_{d_1}(a) + H_{d_1-1}(a) \le q^{d_1}\|a\|_2^2$。 $\square$

*（$\Phi_1$ 最优性注记 `[T]`：对任意有限径向反自对偶权 $\Phi = \sum_{k\ge 1}\alpha_k(\mathbf{1}_{<k} - q^k\mathbf{1}_{<-k})$ 且 $W \ge 0$，恒有奇偶质量守恒 $\sum_{t\text{ 偶}} W(t) = \sum_{t\text{ 奇}} W(t) = -\Phi(0)/(q-1)$，故 $W_1(0) = -\Phi_1(0)/(q-1) = 1$ 达到理论最优。）*

---

### 3.2 定理 C2：零松弛精确有理饱和（$d_2 \ge 2$）与 $d_2 = 1$ 精确边界律 `[T]` / `[N]`

**定理 C2（精确饱和与 $d_2 = 1$ 边界律，反审修补版 `[T]`/`[N]`）。** *设 $q$ 为奇素数幂，对 $d_2 \ge 1$ 记核子空间*
$$\mathcal{V}_{d_2} := \Bigl\{a \in \mathbb{C}^{\mathcal{I}_{d_2}} \;:\; \sum_{n\in\mathcal{I}_{d_2}} a_n\left(\frac{r}{n}\right) = 0 \;\;\forall\, r \in \bigcup_{j=0}^{d_2-1}\mathcal{H}_j\Bigr\}.$$
1. *（**$d_2 \ge 2$ 零松弛同时饱和**）：* 对一切 **$d_2 \ge 2$** 及任意非零 $a \in \mathcal{V}_{d_2}$，因 $\deg h \le \lfloor(d_2+1)/2\rfloor < d_2$ 迫使一切 $h \ne 1$ 与 $n \in \mathcal{I}_{d_2}$ 互素，从而 $R_{d_2}(a) = R_{d_2+1}(a) = \mathcal{Q}_{d_2-1}(a) = 0$，由 (3.4) 强制推出**同时精确等号**：
   $$H_{d_2}(a) = q^{d_2}\|a\|_2^2, \qquad H_{d_2+1}(a) = q^{d_2+1}\|a\|_2^2, \qquad H_{d_2+1}(a) + H_{d_2}(a) = (q^{d_2+1} + q^{d_2})\|a\|_2^2.$$
   在 $d_2 = 2$ 时有 $\dim \mathcal{V}_2 \ge \frac{q(q-3)}{2} > 0$（对一切奇 $q \ge 5$）。在 $\mathbb{Q}$（`Fraction`）上零浮点验真全部基向量：$\mathbb{F}_5, d_2=2$（$\dim = 5$）、$\mathbb{F}_7, d_2=2$（$\dim = 14$），以及额外发现的 **$\mathbb{F}_3, d_2=3$（$\dim = 1$，精确命中 `27, 81, 108`）**（`verify.py` `[3.3]`）。
2. *（**$d_2 = 1$ 精确边界律——反审修补**）：* 在 **$d_2 = 1$** 处，上述同时饱和对**每个**奇素数幂 $q$ 均不成立于 $H_2$！因为 $R_2(a)$ 中允许 $r = 1, \deg h = 1 = d_2$ 从而出现 $h = n \in \mathcal{I}_1$。对任意非零 $a \in \mathcal{V}_1 = \mathbf{1}^\perp$，精确恒有
   $$H_1(a) = q\|a\|_2^2\;\;(\text{饱和}), \qquad R_2(a) = (q + 1)\|a\|_2^2 \ne 0, \qquad H_2(a) = (q^2 - q - 1)\|a\|_2^2 < q^2\|a\|_2^2, \qquad H_2(a) + H_1(a) = (q^2 - 1)\|a\|_2^2.$$
   已在 $q \in \{3, 5, 7, 11\}$ 上逐项精确有理验真，并与命题 C3(1) 完全吻合。 $\square$

---

### 3.3 命题 C3：`(2,1)` 精确闭式谱、多阶双线性推论与超度量移位相位律 `[T]` / `[N]` / `[X]`

**命题 C3（`[T]`/`[N]`）。** *对任意奇素数幂 $q = p^k$：*
1. *（`(2,1)` 闭式谱）：* Gram 阵 $G_{u,v} = \sum_{r\in\mathcal{H}_2}(\frac{r}{T+u})(\frac{r}{T+v})$ 满足 $G = (q^2 - q - 1)I - (q - 2)J$，精确给出 $\lambda_{\max}(2,1) = q^2 - q - 1$（于 $\mathbf{1}^\perp$）与 $\lambda_{\min}(2,1) = q - 1$（于 $\mathbf{1}$）。
2. *（无 $\varepsilon$ 多阶与双线性推论）：* 逐对合并 $(D_1, D_1-1),\dots$ 得
   $$\sum_{d_1=0}^{D_1}\sum_{r\in\mathcal{H}_{d_1}}\Bigl|\sum_{d_2=0}^{D_2}\sum_{n\in\mathcal{H}_{d_2}} a_n\left(\frac{r}{n}\right)\Bigr|^2 \;\le\; \left(\frac{q^2}{q^2-1}(D_2+1)q^{D_1} + \frac{q}{q-1}\Bigl\lceil\frac{D_1+1}{2}\Bigr\rceil q^{D_2}\right)\sum_{d_2=0}^{D_2}\sum_{n\in\mathcal{H}_{d_2}}|a_n|^2.$$
3. *（超度量移位相位阈值）：* 对固定移位 $F \in \mathbb{F}_q[T]$，精确有 $\sum_{\deg M < m} F_{n_1,n_2}(F - M) = q^{m-d_2}\sum_{\deg k < 2d_2-m} e_{\mathbb{F}_q}(-Fk/(n_1 n_2)) F_{n_1,n_2}(k)$：当 $m > \deg F$ 时相位恒为 $+1$，而当 $m \le \deg F$（固定高位系数的短超度量区间）时对偶相位立即振荡（$\mathbb{F}_5[T]$ 验算误差 `2.2e-16`）。
4. *（奇特征范围边界 `[X]`）：* 定理 C1 彻底去除了二次大筛中的 $(q^{d_1+d_2})^\varepsilon$ 与隐含 $q$ 因子，但不改变 $q^n$ 的多项式指数，因此本身不足以突破奇特征小域 Chowla / 哥德巴赫的 Frobenius 纤维与双线性奇偶壁垒。

---

## 4. 高阶（$r \ge 3$）超度量大筛：可分幺正对偶、极点-对合壁垒、Patterson 下界与修补后的无 $\varepsilon$ 界

设 $q = p^k$ 为任意素数幂（含特征 $2$），$r \ge 2$ 整除 $q - 1$，固定 $\mathbb{F}_q^\times$ 的 $r$ 阶特征 $\omega_r : \mathbb{F}_q^\times \to \mu_r(\mathbb{C})$，以 Euler 准则定义 $r$ 次剩余符号 $(\frac{f}{n})_r$。

### 4.1 定理 B-I：全部 $r \mid (q-1)$ 的精确可分幺正 DFT 对偶与 1 行公因子 SOS `[T]` / `[N]`

直觉常猜测三次/四次 Kubert–Patterson Gauss 和的非平凡相位会破坏 Poisson 对偶；**定理 B-I 证伪该直觉**——即便 $\gcd(n_1, n_2) > 1$，所有 Gauss 和相位均精确分解为秩-1 幺正对角扭转 $\overline{\eta_r(n_1)}\eta_r(n_2)$！

**定理 B-I（全阶可分幺正 DFT 对偶与 1 行 SOS，含特征 2 修补 `[T]`）。** *设 $r \mid (q-1)$，$n_1, n_2 \in \mathcal{H}_{d_2}$，$g := \gcd(n_1, n_2)$，$m_i := n_i / g$，定义 $F_{n_1,n_2}(f) := \overline{(\frac{f}{m_1})_r}(\frac{f}{m_2})_r \prod_{P\mid g}\delta_P(f)$（$F_{n_1,n_2}(0) = q^{d_2}\mathbf{1}_{n_1=n_2}$）。则：*
1. *（精确可分幺正 DFT 对偶与平球 Poisson 恒等式）：* 对一切 $k \in \mathbb{F}_q[T]$，
   $$\frac{1}{\sqrt{|n_1 n_2|}}\sum_{f \bmod n_1 n_2} F_{n_1,n_2}(f)\,e_{\mathbb{F}_q}\!\left(\frac{kf}{n_1 n_2}\right) \;=\; \overline{\eta_r(n_1)}\,\eta_r(n_2)\,\overline{F_{n_1,n_2}(k)}. \tag{4.1}$$
   *（**反审修补：** 证明中 $r$ 次互反律符号须写作特征无关的 **$\omega_r(-1)^{D^2}$** 而非 $(-1)^{\frac{q-1}{r} D^2}$，因为在特征 $2$ 域如 $\mathbb{F}_4[T]$（$r = 3$）中 $-1 = +1$ 故 $\omega_3(-1) = +1 \ne (-1)^1$；同样 $\tau(\overline{\chi_{m_1}})/|m_1|^{1/2} = \omega_r(-1)^D \overline{\eta_r(m_1)}$ 使因子 $\omega_r(-1)^D$ 仍恒等抵消。）* 令 $b_n := \overline{a_n\eta_r(n)}$（$\|b\|_2 = \|a\|_2$），对一切 $m \in \mathbb{Z}$ 有精确**平球 Poisson 恒等式**：
   $$\mathcal{Q}_m^{\mathrm{ball}}(a) \;=\; \frac{q^{m+1} - q^{d_2}}{q - 1}\|a\|_2^2 \;+\; q^{m + 1 - d_2}\,\mathcal{Q}_{2d_2 - m - 2}^{\mathrm{ball}}(b). \tag{4.2}$$
2. *（1 行公因子 SOS 与局部 $r$ 次幂 SOS）：* 对一切 $f \in \mathbb{F}_q[T]$，
   $$F_{n_1,n_2}(f) \;=\; \sum_{\substack{c\text{ 首一无平方因子}\\ c\mid g,\; c^2\mid f}} |c|\,\overline{\left(\frac{f}{n_1/c}\right)_r}\left(\frac{f}{n_2/c}\right)_r, \tag{4.3}$$
   *且对任意无 $r$ 次幂因子 $r_0$ 与首一 $b$，有局部 $r$ 次幂正 SOS 展开 $F_{n_1,n_2}(r_0 b^r) = \sum_{h\mid b}\frac{\varphi(b/h)}{|b/h|}\frac{\Lambda_{r_0, h}}{|h|}$，其中 $\Lambda_{r_0, h} := \sum_{c\mid h, c\text{ sqf}} |c|\cdot|\gcd(r_0, c)|\,\overline{\psi_{r_0,h,c}^{(r)}(n_1)}\psi_{r_0,h,c}^{(r)}(n_2)$，$\psi_{r_0,h,c}^{(r)}(n) := \mathbf{1}_{c\mid n}\mu(\gcd(h, n/c))\varphi(\gcd(h, n/c))(\frac{r_0}{n/c})_r$。已在 $\mathbb{F}_4$（特征 2, $r=3$）、$\mathbb{F}_5$（$r=4$, 含奇次 $d_2=1,3$ 与 $P\parallel r_0, P^2\parallel r_0$）及 $\mathbb{F}_7$（$r=3$）上全数验真（`max_err <= 1.42e-14`，`verify.py` `[4.1]`）。* $\square$

---

### 4.2 定理 B-II：全部 $r \ge 3$ 的普适极点-对合不可能性 `[T]` / `[X]`

真正摧毁所有 $r \ge 3$ 反自对偶 Poisson-SOS 引擎的，不是 Gauss 和相位，而是 **$r$ 次幂 zeta 极点 $s = 1/r$ 与 Fourier 对合轴 $s = 1 - s$ 的失配**（仅在 $r = 2$ 时 $1/r = 1 - 1/r$）！

**定理 B-II（普适极点-对合障碍 `[T]`/`[X]`）。**
1. *（函数域 $\mathbb{F}_q[T]$）：* 对一切素数幂 $q \ge 2$ 与一切整数 $r \ge 3$，不存在非零 $L^1(K_\infty)$ 径向函数 $\Phi$ 满足 $\widehat{\Phi} = -\Phi$ 与 $W^{(r)}(t) := \sum_{j\ge 0}\gamma_j\phi(t + rj) \ge 0$（$\forall t \in \mathbb{Z}$）；经 $\mathcal{O}_\infty^\times$-平均甚至排除一切 $\Phi(0) \ne 0$ 的非径向 $L^1$ 权。直接地，二次最优权 $\Phi_1$ 在 $t = -2$ 立即失正：$W_1^{(r)}(-2) = 1 - q < 0$。
2. *（整数 $\mathbb{Z}$）：* 对一切 $r \ge 3$，不存在非零连续偶函数 $f \in L^1(\mathbb{R})$ 满足 $\widehat{f} = -f$ 与 $W^{(r)}(x) := \sum_{b\ge 1}\frac{\varphi(b)}{b} f(b^r x) \ge 0$。

**证明。** 在函数域上，$F(x) := \sum_{t\in\mathbb{Z}}\phi(t) x^t$ 在开圆环 $1 < |x| < q$ 上全纯，$\widehat{\Phi} = -\Phi$ 等价于 $A(x) := (x-1)F(x)$ 满足 $A(q/x) = -A(x)$，且 $G^{(r)}(x) := \sum W^{(r)}(t)x^t = \frac{x^r - 1}{(x^r - q)(x - 1)}A(x)$ 于 $q^{1/r} < |x| < q$。令 $x \downarrow q^{1/r}$ 得 $A(q^{1/r}) \ge 0$；因 **$r \ge 3$**，点 $x_1 := q^{1 - 1/r}$ 严格落入 $(q^{1/r}, q)$（$x_1^r - q = q^{r-1} - q > 0$），故
$$0 \;\le\; \frac{(x_1^r - q)(x_1 - 1)}{x_1^r - 1}\,G^{(r)}(x_1) \;=\; A(x_1) \;=\; A(q / q^{1/r}) \;=\; -A(q^{1/r}) \;\le\; 0,$$
迫使 $G^{(r)}(x_1) = 0 \implies W^{(r)} \equiv 0 \implies \Phi \equiv 0$。整数情形在 $(\frac1r, 1)$ 上对 $\widetilde{W}^{(r)}(s) = \frac{\zeta(rs)}{\zeta(1+rs)}\widetilde{f}(s)$ 取 $s \downarrow \frac1r$ 与 $s_1 = 1 - \frac1r$ 完全同证。 $\square$

---

### 4.3 定理 B-III：精确闭式 Patterson 下界 $q(q^2 - 2q + 2)$ 于 $(2, 2)$ `[T]` / `[N]`

**定理 B-III（精确闭式 Patterson 下界 `[T]`/`[N]`）。** *对一切 $r \ge 3$ 与 $r \mid (q - 1)$（含特征 2），在 $\mathcal{H}_2$ 上代入 Kubert–Patterson 向量 $a_n := \overline{\eta_r(n)}$ 精确给出*
$$\lambda_{\max}\bigl(A_r(2,2)^* A_r(2,2)\bigr) \;\ge\; \frac{H_2^{(r)}(\overline{\eta_r})}{\|\overline{\eta_r}\|_2^2} \;=\; q(q^2 - 2q + 2). \tag{4.4}$$
*因此对一切 $r \ge 3$，**不存在**与 $q$ 无关的 $O(q^{d_1} + q^{d_2})$ 大筛界。*

**证明概要。** 此时 $b_n \equiv 1$，由 (4.2) 于 $m = d_2 = 2$ 得 $\mathcal{Q}_2^{\mathrm{ball}}(\overline{\eta_r}) = q^3\|\overline{\eta_r}\|_2^2$；利用 $\omega_r^2 \ne \mathbf{1}$（$r \ge 3$）逐项精确算出非 $H_2$ 项：$H_0^{(r)} = 0$、$H_1^{(r)} = q(q-1)\|\overline{\eta_r}\|_2^2$、$S_{c_1} = 0$、$S_{c_P} = q(q-1)\|\overline{\eta_r}\|_2^2$，相减即得 $q^3 - 2q(q-1) = q(q^2 - 2q + 2)$。`verify.py`（`[4.2]`）精确验真 $\mathbb{F}_4(r=3) = 40$、$\mathbb{F}_5(r=4) = 85$（$\lambda_{\max} = 89.72$，重合度 `97.3%`）、$\mathbb{F}_7(r=3) = 259$（$\lambda_{\max} = 265.82$，重合度 `98.7%`）、$\mathbb{F}_9(r=4) = 585$（$\lambda_{\max} = 593.86$）。 $\square$

---

### 4.4 定理 B-IV：空对偶常数-1、四次 $C_4(q) \le 144$ 的双重证伪与修补后的尖锐无 $\varepsilon$ 界 `[T]` / `[X]`

将 (4.2) 在 $m = d_1$ 与 $m = d_1 - 1$ 作差即得**精确壳层 Poisson 恒等式**：
$$\mathcal{S}_{d_1}(a) + q^{d_1 - d_2}\mathcal{S}_{2d_2 - d_1 - 1}(b) \;=\; q^{d_1}\|a\|_2^2 \;+\; (q - 1) q^{d_1 - d_2}\,\mathcal{Q}_{2d_2 - d_1 - 2}^{\mathrm{ball}}(b). \tag{4.5}$$

**重要反审更正——四次（$r = 4$）“零对数因子且 $C_4(q) \le 144$”的双重证伪 `[X]`：**
1. **证明漏洞（遗漏饱和三元组重数 $\lfloor u/3 \rfloor + 1$）：** 将 $k_0 = s_1 s_2^2 s_3^3$（$v_1 + 2v_2 + 3v_3 = u \le m' := 2d_2 - d_1 - 2$）按 $\min(v_2+v_3, v_1+v_3) \le u/3$ 冻结时，在 $u = 3k$ 处共有 **$k + 1 = \frac{u}{3} + 1$ 个互异三元组** $(v_1,v_2,v_3) = (k-j, k-j, j)$（$0 \le j \le k$）同时达到极值 $u/3$！将三元组求和后，冻结和系数并非 $O(1)$，而是随 $d_2$ 线性增长且随 $q$ 按 $q^{1/3}$ 增长：在 $d_2 = 196, d_1 = 294$ 处精确达 **`181.30`**（$q=5$）、**`150.68`**（$q=9$）、**`169.38`**（$q=101$），全部击穿 `144`（即使增设第三种冻结选择仍呈 $\Theta(q^{1/3}(d_2+1))$ 增长，`verify.py` `[4.3]`）。
2. **定理陈述解析反例族（$\mathcal{H}_6 \times \mathcal{I}_4$，证明 $q^{1/3}$ 阶在 $q$ 上尖锐）：** 取 $d_2 = 4, d_1 = 6 = \frac32 d_2$（$m' = 0$）与 $a_n := \overline{\eta_4(n)}$（$n \in \mathcal{I}_4$），代入 (4.5) 得 $\mathcal{S}_6(\overline{\eta_4}) + q^2\mathcal{S}_1(\mathbf{1}) = q^6|\mathcal{I}_4| + (q-1)q^2|\mathcal{I}_4|^2$。因模 $T$ 特征 $\omega_4$ 的 $L$ 函数恒等于 $1$，故 $\sum_{P\in\mathcal{I}_4}\omega_4(P(0)) = 0$ 从而 **$\mathcal{S}_1(\mathbf{1}) \equiv 0$**（$\mathbb{F}_5$ 实测 `0.0`），给出精确 $\mathcal{S}_6(\overline{\eta_4})/\|\overline{\eta_4}\|_2^2 = q^6 + \frac{q^4(q-1)(q^2-1)}{4} = \frac14 q^7 + O(q^6)$（$\mathbb{F}_5$ 精确 `30625`）。扣除全部非无平方因子项 $f = s h^2$（$\deg h \in \{1,2,3\}$，由 QLS、空对偶 Part 1 与 Weil RH 合计不超过 $(\frac14 q^6 + O(q^5))|\mathcal{I}_4|$），立得对一切充分大 $q \equiv 1 \pmod 4$：
   $$\lambda_{\max}\bigl(A_4(6,4;\,\mathcal{H}_6\times\mathcal{I}_4)^* A_4(6,4;\,\mathcal{H}_6\times\mathcal{I}_4)\bigr) \;\ge\; \frac{H_6^{(4)}(\overline{\eta_4})}{\|\overline{\eta_4}\|_2^2} \;=\; \left(\frac{1}{4} q^{1/3} + O(q^{-2/3})\right) q^{\frac23(6 + 4)}. \tag{4.6}$$
   该下界不仅无条件证伪 $C_4(q) \le 144$，更证明修补后界中的 **$q^{1/3}$ 依赖在 $q$ 上完全尖锐**！

**定理 B-IV（高阶超度量大筛——空对偶常数-1 与修补后的尖锐无 $\varepsilon$ 界 `[T]`/`[X]`）。** *设 $q$ 为素数幂，$r \mid (q-1)$。*
1. *（空对偶精确常数-1——一切 $r\mid(q-1)$、全体无平方因子 $\mathcal{H}_{d_1} \times \mathcal{H}_{d_2}$）：* 只要 $\max(d_1, d_2) \ge 2\min(d_1, d_2) - 1$（使 $2d_2 - d_1 - 2 \le -1$ 致 (4.5) 右端正对偶和恒零），恒有
   $$\sum_{f\in\mathcal{H}_{d_1}}\Bigl|\sum_{n\in\mathcal{H}_{d_2}} a_n\left(\frac{f}{n}\right)_r\Bigr|^2 \;\le\; q^{\max(d_1, d_2)}\sum_{n\in\mathcal{H}_{d_2}}|a_n|^2.$$
2. *（修补后的显式无 $\varepsilon$ 四次与三次大筛——$\mathcal{H}_{d_1} \times \mathcal{I}_{d_2}$ 于 $\frac32 d_2 \le d_1 < 2 d_2$）：* 对不可约模 $n \in \mathcal{I}_{d_2}$ 与 $\frac32 d_2 \le d_1 < 2 d_2$（记 $m' := 2d_2 - d_1 - 2 \le \frac12 d_2 - 2$）：
   - **四次（$r = 4$，一切 $q \equiv 1 \pmod 4$，以定理 C1 与第 1 部分空对偶常数-1 驱动，保留饱和三元组重数）：**
     $$\sum_{f\in\mathcal{H}_{d_1}}\Bigl|\sum_{n\in\mathcal{I}_{d_2}} a_n\left(\frac{f}{n}\right)_4\Bigr|^2 \;\le\; \Biggl(q^{d_1} + \frac{q^{4/3}(1 + q^{-2/3})}{(q-1)(1 - q^{-1/12})}\left(\frac{2d_2 - d_1 - 2}{3} + 1\right) q^{\frac23(d_1 + d_2)}\Biggr)\sum_{n\in\mathcal{I}_{d_2}}|a_n|^2 \;=\; \Bigl(q^{d_1} + O\bigl(q^{1/3}(d_2+1) q^{\frac23(d_1+d_2)}\bigr)\Bigr)\|a\|_2^2.$$
   - **三次（$r = 3$，一切 $q \equiv 1 \pmod 3$）：**
     $$\sum_{f\in\mathcal{H}_{d_1}}\Bigl|\sum_{n\in\mathcal{I}_{d_2}} a_n\left(\frac{f}{n}\right)_3\Bigr|^2 \;\le\; \Bigl(q^{d_1} + O\bigl(q^{1/3}(d_2 + 1) q^{\frac23(d_1 + d_2)}\bigr)\Bigr)\sum_{n\in\mathcal{I}_{d_2}}|a_n|^2.$$
   两式均完全**无 $\varepsilon$**（零 $q^{\varepsilon d_2}$），且四次 $q^{1/3}$ 因子与反例 (4.6) 精确匹配。
3. *（深中段诚实边界 `[X]`）：* 当 $\frac23 d_2 < d_1 < \frac32 d_2$ 时，对偶次数 $m' > d_2/2$，一次转置会将无平方因子 $s_1 \in \mathcal{H}_{v_1}$ 置入内层求和，重新引入除数因子 $\tau(s_1) = 2^{\omega(s_1)}$ 与迭代型 $(q^{d_1+d_2})^\varepsilon$ 损失。 $\square$

---

## 5. 超椭圆 $L$ 函数显式无 $\varepsilon$ 二阶/四阶矩与 Fejér 临界圆零点界（一切奇素数幂 $q \ge 3$）

设 $q = p^k \ge 3$ 为任意奇素数幂，$g \ge 1$。对每条亏格 $g$ 的光滑超椭圆曲线 $C_D : y^2 = D(T)$（$D \in \mathcal{H}_{2g+1}$），其 $L$ 多项式 $L(u, \chi_D) = \sum_{d=0}^{2g} A_d(D) u^d = \prod_{j=1}^{2g}(1 - \sqrt{q} e^{i\theta_j(D)} u)$ 满足精确函数方程 $A_{2g-d}(D) = q^{g-d} A_d(D)$（根数 $+1$）与 Weil 黎曼猜想 $\theta_j(D) \in \mathbb{R}$。

### 5.1 定理 C-I：转置配对多阶常数-1 QLS 与非无平方因子推广 `[T]` / `[N]`

**定理 C-I（$\mathcal{H}_{d_1}$ 上完全显式无 $\varepsilon$ 的 Dirichlet 多项式均方界 `[T]`）。** *设 $q \ge 3$ 为任意奇素数幂，$d_1, M, N_0 \ge 0$ 为任意整数。*
1. *（无平方因子 Dirichlet 多项式——半损失转置配对）：*
   $$\sum_{D\in\mathcal{H}_{d_1}}\Bigl|\sum_{m=0}^{M}\sum_{r\in\mathcal{H}_m} a_r\left(\frac{D}{r}\right)\Bigr|^2 \;\le\; \left(\Bigl\lceil\frac{M+1}{2}\Bigr\rceil q^{d_1} + \frac{q^{M+2} - 1}{q^2 - 1}\right)\sum_{m=0}^{M}\sum_{r\in\mathcal{H}_m}|a_r|^2. \tag{5.1}$$
2. *（一般非无平方因子 Dirichlet 多项式）：* 写 $f = r b^2$ 并用 $\mathbf{1}_{(b,D)=1} = \sum_{e\mid (b,D)}\mu(e)$ 解耦，得
   $$\sum_{D\in\mathcal{H}_{d_1}}\Bigl|\sum_{n=0}^{N_0}\sum_{f\in\mathcal{M}_n} a_f\left(\frac{D}{f}\right)\Bigr|^2 \;\le\; \Biggl(\sum_{k=0}^{\min(d_1,\,\lfloor N_0/2\rfloor)} |\mathcal{H}_k|\sqrt{\Lambda_k\,\Sigma_k}\Biggr)^2 \sum_{n=0}^{N_0}\sum_{f\in\mathcal{M}_n}|a_f|^2, \tag{5.2}$$
   其中 $\Lambda_k := \lceil\frac{N_0 - 2k + 1}{2}\rceil q^{d_1 - k} + \frac{q^{N_0 - 2k + 2} - 1}{q^2 - 1}$，$\Sigma_k := \sum_{\ell=0}^{\lfloor N_0/2\rfloor - k} q^\ell \le \frac{q^{\lfloor N_0/2\rfloor - k + 1}}{q - 1}$。

*证明。* 对 (5.1) 取算子转置 $\|A\|_{2\to 2}^2 = \|A^*\|_{2\to 2}^2$，将相邻次数 $(M, M-1), (M-2, M-3), \dots$ 两两配对并逐对直接套用定理 C1（零 Minkowski / Cauchy–Schwarz 损失）；(5.2) 对固定 $e \in \mathcal{H}_k$（$D = e D'$）先对 $b'$ 做 Cauchy–Schwarz，再套 (5.1) 并对 $e$ 应用 Minkowski 即得。 $\square$

---

### 5.2 定理 C-II：完全显式无 $\varepsilon$ 中心二阶矩与四阶矩 `[T]` / `[N]`

由精确函数方程，$L(q^{-1/2}, \chi_D) = \sum_{n=0}^{g} w_n^{(g)} A_n(D) q^{-n/2}$ 与 $L(q^{-1/2}, \chi_D)^2 = \sum_{n=0}^{2g} w_n^{(2g)} B_n(D) q^{-n/2}$（$w_n^{(N)} := 2$ 于 $n < N$，$w_N^{(N)} := 1$；$B_n(D) := \sum_{f\in\mathcal{M}_n}\tau(f)\chi_D(f)$）。

**定理 C-II（全奇 $q \ge 3$、全亏格 $g \ge 1$ 显式无 $\varepsilon$ 中心二阶与四阶矩 `[T]`）。**
1. *（中心二阶矩）：* 记 $\Lambda_{N,k} := \lceil\frac{N - 2k + 1}{2}\rceil q^{2g+1-k} + \frac{q^{N-2k+2}-1}{q^2-1}$，则
   $$\mathcal{M}_2(g; q) := \sum_{D\in\mathcal{H}_{2g+1}}\bigl|L(q^{-1/2}, \chi_D)\bigr|^2 \;\le\; \Biggl[\sum_{k=0}^{\lfloor g/2\rfloor} |\mathcal{H}_k|\Biggl(\Lambda_{g,k}\sum_{m=0}^{g-2k}\frac{|\mathcal{H}_m|}{q^{m+2k}}\Bigl(\sum_{j=k}^{\lfloor(g-m)/2\rfloor} w_{m+2j}^{(g)}\Bigr)^2\Biggr)^{1/2}\Biggr]^2 \;\ll_q\; q^{2g+1}(g + 2)^4. \tag{5.3}$$
2. *（中心四阶矩）：* 利用逐点除数不等式 $\tau(r e^2 b'^2) \le \tau(r)\tau(e^2)\tau(b'^2)$、$\sum_{r\in\mathcal{H}_m}\tau(r)^2 \le \binom{m+3}{3} q^m$、$\sum_{b'\in\mathcal{M}_\ell}\tau(b'^2) \le \binom{\ell+2}{2} q^\ell$ 与 $\sum_{e\in\mathcal{H}_k}\tau(e^2) \le \binom{k+2}{2} q^k$，得
   $$\mathcal{M}_4(g; q) := \sum_{D\in\mathcal{H}_{2g+1}}\bigl|L(q^{-1/2}, \chi_D)\bigr|^4 \;\le\; \Biggl[\sum_{k=0}^{g}\binom{k+2}{2} q^k\Biggl(\Lambda_{2g,k}\sum_{m=0}^{2g-2k}\binom{m+3}{3} q^{-2k}\Bigl(\sum_{j=k}^{\lfloor(2g-m)/2\rfloor} w_{m+2j}^{(2g)}\binom{j-k+2}{2}\Bigr)^2\Biggr)^{1/2}\Biggr]^2 \;\ll_q\; q^{2g+1}(g + 3)^{11}, \tag{5.4}$$
   仅比 Florea 的 $q^{2g+1} g^{10}$ 渐近高 1 次 $g$ 且完全无 $q^{\varepsilon g}$；立推大值频率界 $\#\{D\in\mathcal{H}_{2g+1} : |L(q^{-1/2}, \chi_D)| \ge V\} \le \mathcal{M}_4^{\mathrm{bd}}(g;q)/V^4$。 $\square$

| 曲线族 | $|\mathcal{H}_{2g+1}|$ | 精确 $\mathcal{M}_2$ | 定理 C-II 上界 $\mathcal{M}_2^{\mathrm{bd}}$ | 比值 | 精确 $\mathcal{M}_4$ | 定理 C-II 上界 $\mathcal{M}_4^{\mathrm{bd}}$ | 比值 |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $\mathbb{F}_3[T], g=1$ | `18` | `88.0` | `141.2` | **`1.60x`** | `701.3` | `4,438.0` | **`6.3x`** |
| $\mathbb{F}_3[T], g=2$ | `162` | `1,853.3` | `7,098.1` | **`3.83x`** | `54,667.3` | `1,279,668.9` | `23.4x` |
| $\mathbb{F}_3[T], g=3$ | `1,458` | `31,227.6` | `139,127.9` | **`4.46x`** | `2,482,522.2` | `176,259,619.9` | `71.0x` |
| $\mathbb{F}_5[T], g=1$ | `100` | `496.0` | `624.8` | **`1.26x`** | `4,091.2` | `17,939.8` | **`4.4x`** |
| $\mathbb{F}_5[T], g=2$ | `2,500` | `30,539.2` | `93,423.2` | **`3.06x`** | `1,025,316.0` | `13,650,692.6` | **`13.3x`** |
| $\mathbb{F}_7[T], g=1$ | `294` | `1,464.0` | `1,700.6` | **`1.16x`** | `12,185.1` | `46,205.8` | **`3.8x`** |
| $\mathbb{F}_7[T], g=2$ | `14,406` | `182,105.1` | `505,203.2` | **`2.77x`** | `6,527,789.2` | `66,847,278.4` | **`10.2x`** |

---

### 5.3 定理 C-III：显式无 $\varepsilon$ Fejér 临界圆素数和方差与 $O(g R^{-3} q^{2g+1})$ 中心零点界 `[T]` / `[N]`

由于 Weil RH 已将 $L(u, \chi_D)$ 全部 $2g$ 个零点锁定在临界圆 $|u| = q^{-1/2}$ 上，函数域上真正的零点密度问题是控制临界圆线性统计量与高阶中心零点频率 $\mathrm{ord}_{u=q^{-1/2}} L(u, \chi_D) \ge R$。

**定理 C-III（显式无 $\varepsilon$ Fejér 素数和方差与中心零点界 `[T]`）。** *对一切奇素数幂 $q \ge 3$、亏格 $g \ge 1$ 及 Fejér 次数 $N_{\mathrm{F}} \ge 1$，令 $P_{N_{\mathrm{F}}}(D) := -2\sum_{n=1}^{N_{\mathrm{F}}}(1 - \frac{n}{N_{\mathrm{F}}+1})\frac{n}{q^{n/2}}\sum_{P\in\mathcal{I}_n}\chi_D(P)$。则：*
1. *（逐点中心零点上界）：* 由显式公式配非负 Fejér 核 $F_{N_{\mathrm{F}}}(\theta) = \sum_{|n|\le N_{\mathrm{F}}}(1-\frac{|n|}{N_{\mathrm{F}}+1})e^{in\theta}$，$F_{N_{\mathrm{F}}}(0) = N_{\mathrm{F}} + 1$，且**全部偶素数幂 $k = 2j \ge 2$ 满足 $\chi_D(P)^{2j} = \mathbf{1}_{P\nmid D} \ge 0$ 并带负号（辛排斥）而无偿舍弃**，奇素数幂 $k \ge 3$ 尾和至多 $\frac{2q}{(q-1)(\sqrt{q}-1)}$，故对一切 $D \in \mathcal{H}_{2g+1}$：
   $$(N_{\mathrm{F}} + 1)\,\mathrm{ord}_{u=q^{-1/2}} L(u, \chi_D) \;\le\; \sum_{j=1}^{2g} F_{N_{\mathrm{F}}}(\theta_j(D)) \;\le\; 2g + \frac{2q}{(q-1)(\sqrt{q}-1)} + |P_{N_{\mathrm{F}}}(D)|. \tag{5.5}$$
2. *（无 $\varepsilon$ 素数和方差）：* 因 $\mathcal{I}_n \subset \mathcal{H}_n$ 天然无平方因子（零 Möbius 损失），直接套用定理 C-I(1) 与精确恒等式 $4\sum_{n=1}^{N_{\mathrm{F}}}(1-\frac{n}{N_{\mathrm{F}}+1})^2 n = \frac{N_{\mathrm{F}}(N_{\mathrm{F}}+2)}{3}$ 即得
   $$\sum_{D\in\mathcal{H}_{2g+1}} |P_{N_{\mathrm{F}}}(D)|^2 \;\le\; \frac{N_{\mathrm{F}}(N_{\mathrm{F}} + 2)}{3}\left(\Bigl\lceil\frac{N_{\mathrm{F}}}{2}\Bigr\rceil q^{2g+1} + \frac{q^{N_{\mathrm{F}}+2} - 1}{q^2 - 1}\right). \tag{5.6}$$
3. *（显式 $R^{-3}$ 高阶中心零点频数界）：* 凡 $\Delta := (N_{\mathrm{F}}+1) R - 2g - \frac{2q}{(q-1)(\sqrt{q}-1)} > 0$，由 Chebyshev 不等式立得
   $$\#\bigl\{D \in \mathcal{H}_{2g+1} : \mathrm{ord}_{u=q^{-1/2}} L(u, \chi_D) \ge R\bigr\} \;\le\; \frac{N_{\mathrm{F}}(N_{\mathrm{F}} + 2)}{3\,\Delta^2}\left(\Bigl\lceil\frac{N_{\mathrm{F}}}{2}\Bigr\rceil q^{2g+1} + \frac{q^{N_{\mathrm{F}}+2} - 1}{q^2 - 1}\right).$$
   取 $N_{\mathrm{F}} = \lfloor 4g / R \rfloor$（对一切 $q \ge 3, g \ge 2, 4 \le R \le 2g$ 恒有 $\Delta > 0$），即得完全显式无 $\varepsilon$ 的 $O(g R^{-3} q^{2g+1})$ 立方衰减界。实测方差比值：$\mathbb{F}_3, g=2, N_{\mathrm{F}}=4$ 为 `947.98 <= 4616.00`（`0.2054`）；$\mathbb{F}_5, g=1, N_{\mathrm{F}}=2$ 为 `216.89 <= 402.67`（`0.5386`）；$\mathbb{F}_7, g=1, N_{\mathrm{F}}=2$ 为 `645.33 <= 1048.00`（`0.6158`）。 $\square$

---

## 6. 独立复算与验收说明

在专题目录下运行：

```bash
py -3 -E -S -B -X utf8 verify.py
```

[verify.py](verify.py) 仅使用 Python 3 标准库，确定性、离线、无墙钟计时断言，约 `12s` 内一次性完成 5 大部分（`[1.1]`–`[1.5]`、`[2.1]`–`[2.4]`、`[3.1]`–`[3.3]`、`[4.1]`–`[4.3]`、`[5.1]`–`[5.3]`）全部核验：
- **Part 1：** JLT `Lemma 2.2` 自对偶与 `Lemma 2.3` `780/780` 精确有理 SOS；Hermite $h_2$ 变号；守恒律与锁相；$Z_\infty$ 符号四阶导数与 $\nu_\infty > 0$ 全实轴正性（含右尾导数 `-5.67 < 0`）；`FULL = 7.998843 < 8.00`、单固定凸 `ODD_M = 6.3323 < 6.34`、`M << N = 4.535865 < 4.54`；120 区间单调认证全局地板 `>= 2.5151 / 2.9380 / 3.3722` 及 $\alpha=0.0315$ 处 41 节点连续夹逼 `[3.410315, 3.410477] < 3.4105`。
- **Part 2：** 移位 Poisson 恒等式（独立 $h_6$ 核）；对偶阵 $N/Y=0.10$ 失 PSD 与 $N/Y=0.20$ 对角元转负；$p^2\mid(N-m)$ 精确密度 `12.48% / 12.52% / 0.00%`；完整 $q\times q$ 边界阵 $M_q^2 = \mathrm{diag}(q, qI_{q-1}-vv^{\mathsf T})$ 与 $K_N$ 秩-1 / 精确饱和 `43.000`；`M5` 二次方差占比 `1.13%–3.06%`。
- **Part 3：** 零尾 $W_1$ 与 $\Phi_k$ 奇偶守恒；直接 Euler 准则验证偶次 $+1$ Gauss 和（$\mathbb{F}_3\dots\mathbb{F}_{11}$ 含 $\mathbb{F}_9 = \mathbb{F}_3[w]/(w^2+w+2)$）；`78/78` 谱范数对通过定理 C1；$d_2 \ge 2$ 精确有理饱和（$\mathbb{F}_5, \mathbb{F}_7, \mathbb{F}_3$）与 $d_2 = 1$ 边界律；$\mathbb{F}_5[T]$ 超度量移位阈值。
- **Part 4：** 含特征 2（$\mathbb{F}_4, r=3$）的定理 B-I DFT 对偶与局部 $r$ 次 SOS；极点-对合违例 $W_1^{(r)}(-2) = 1 - q < 0$；精确 Patterson `40 / 85 / 259 / 585`；空对偶常数-1；四次 $C_4 \le 144$ 双重证伪（冻结和 `181.30 / 150.68 / 169.38 > 144` 与 $\mathcal{H}_6 \times \mathcal{I}_4$ 上 $\mathcal{S}_1(\mathbf{1})=0, \mathcal{S}_6/|\mathcal{I}_4|=30625$）及修补后 $O(q^{1/3}(d_2+1))$ 界检验。
- **Part 5：** 定理 C-I 多阶/非无平方因子界（含 $k > d_1$）；定理 C-II 全部 6 组曲线族（多达 $14{,}406$ 条曲线，含完整函数方程核验）；定理 C-III 精确有理 Fejér 范数（$N=1..50$）、Newton 幂和显式公式、偶素数幂项非正性、经验方差与 $\Delta > 0$。
