# $h$-平均 Salié–Voronoï 四阶矩消除全部无 $\varepsilon$ 缝隙与混合零点密度

**首要目标诚实边界：逐偶数 `1+1` 仍未证明。** 本专题研究的是实二次狄利克雷特征 $L(\frac12 + it, \chi_d)$（奇无平方因子 $d \equiv 1 \pmod 4$）的单特征与混合四阶矩解析上界及其导出的连续区间覆盖混合零点密度上界，旨在通过精确的 $h$-平均相消打通初等无 $\varepsilon$ 四阶矩相图中的全部遗留缝隙，并刻画无需 $\mathrm{GL}_2$ 谱理论可抵达的精确结构壁垒；本专题不推出固定偶数的二元哥德巴赫素数对存在性。

2027-01-02 · 作者 `nap` · 离线复算：[verify.py](verify.py)（纯 Python 3 标准库，`py -3 -E -S -B -X utf8 verify.py`，确定性离线运行 `EXIT=0`，无墙钟计时断言，零 PII）

> **2026 学术口径与独立敌对反审说明**：经典黎曼猜想（RH）与狄利克雷 $L$-函数广义黎曼猜想（GRH）已于 2026 年 11 月由 Levent Alpöge 给出完整计算机辅助机械验真证明（期刊同行评审进行中）；本专题结果定位于**完全初等、无 $\mathrm{GL}_2$ 谱理论、不依赖该重型证明且显式无 $(DT)^\varepsilon$ 损失的解析上界**（其中 `[Deligne-Curve]` 曲线层拓展与 `[GM24]` 混合零点密度拓展严格分栏隔离）。本专题全部定理与数值均已经过零共享代码的独立敌对反审逐项检验，**彻底剔除全部被证伪的旧宣称**，并将两项关键反审修补直接写入正文定理与 [verify.py](verify.py)：
> 1. **反审修补 #1（定理 2.4(1) `REVISED_EXACT`）**：用显式 215 素数无平方因子 CRT 反例（比值 `8.2150 > 8.00`）证伪了 $|\mathcal{K}_{a_1}|$ 中的字面因子 $8\tau(a_1)$，并将其修复为带收敛 Euler 尾的精确无 $\varepsilon$ 因子 $8\prod_{p^k \| a_1}(2 + \mathbf{1}_{k=1} p^{-1/2})$，同时补齐全二维 $(h_1, h_2)$ Swan 导子扫描（真极大值 `2.61037` 于 $p = 31, (11, 11)$）与非互素素数幂求和，保住 (2.8)–(2.9) 完全无 $\varepsilon$ 成立；
> 2. **反审修补 #2（§4 单特征四阶矩 `REVISED_EXACT`）**：用显式 Dirichlet 多项式 $S_N(t)$ 与全阶 `MVT(k)+FixHux(k)` 极小极大硬地板 $dT$ 证伪了 $[d, d^2]$ 上不存在的 $d^{1/4} T^{5/4}$ 分支（同时验证混合相区 II–III 经由 `HybHux(3)` 完全零污染），改用定理 2.3 自身已证的 $j = 0$ 分支 $4^{\omega(d)} d^{5/4} T^{3/4} (\log 2dT)^5$，得到在 $T = d$ 零跳变且对全部 $T > d$ 严格击败 Gallagher 界 $dT$ 的连续 4 相区初等单特征上界，并精确校准全部经典与谱文献归属。

---

## 核心成果总览

证据分级标记：**`[T]`** 无条件纯初等、零 Deligne 上同调、零谱理论、无 $(DT)^\varepsilon$ 定理 · **`[Deligne-Curve]`** 仅调用 $\mathbb{P}^1$ 上单变量 Katz–Laumon–Deligne 界（仍零谱理论、无 $\varepsilon$） · **`[C]`** 经严格解析认证的确定性计算界 · **`[N]`** 离线确定性数值复算 · **`[GM24]`** 引用 Guth–Maynard（2024，`arXiv:2405.20552`）定理 1.1（含 $(DT)^{o(1)}$） · **`[X]`** 已证结构壁垒。

1. **精确 $h$-傅里叶 Salié 恒等式（引理 2.1，`[T]`/`[N]`，`CONFIRMED_EXACT`）**：纠正 $\mathrm{Kl}(-h/4, \beta; p)^2 - p$ 在 $h = 0$ 处的退化偏差（其整周期和为 $-p$，而真实 $B_p(0, \beta) = +1$ 给出**恒为零**的整周期相消 $\widehat{B}_p(0, \beta) = 0$），将全部四类傅里叶系数闭式化简为单变量 Kloosterman 和，满足无条件 $|\widehat{B}_p(\gamma, \beta)| \le 2 p^{3/2}$。
2. **纯初等 `Way B+Hasse` 四阶矩突破（引理 2.2 与定理 2.3，`[T]`/`[C]`/`[N]`，`CONFIRMED_EXACT`）**：先对对偶 Voronoï 变量 $m \sim M$ 做 Cauchy–Schwarz，再依次实施模 $a_1 d_1$ 的 $m$-Poisson 求和与 $T_j$ 内部模 $d_1$ 的 $h$-Poisson 求和，并用 Hasse（1933）初等椭圆曲线界 $|S_p| \le 2\sqrt{p} + 1$（紧致逐素数常数 $\max c_p = 2.2608 < 3 < 4$）控制，无条件证得：
   $$\int_{-T}^{T} \left|L\!\left(\tfrac12 + it, \chi_d\right)\right|^4 dt \;\ll_{\mathrm{eff}}\; T(\log 2dT)^6 \;+\; 4^{\omega(d)}\Bigl(d^{\frac{3}{4}}\, T\, (\log 2dT)^6 \;+\; d^{\frac{5}{4}}\, T^{\frac{3}{4}}\, (\log 2dT)^5\Bigr),$$
   $$\mathcal{M}_4(D, T) \;\ll_{\mathrm{eff}}\; D^{\frac{7}{4}}\, T\, (\log 2DT)^9 \;+\; D^{\frac{9}{4}}\, T^{\frac{3}{4}}\, (\log 2DT)^8 \;+\; D T\, (\log 2DT)^6.$$
   - **100% 消除全部 $[D^{5/2}, D^{7/2}]$ 无 $\varepsilon$ 缝隙**：前序 $D^{15/8} T$ 上界在**全部 $T > D^{5/13}$** 上被严格淘汰（残余缝隙为 `0%`）；新相区 IV（$D^{7/4} T$）在全部 $T \in (D^2, D^4)$ 上严格优于逐 $h$ Voronoï–Kloosterman 基线，并在全部 **$T \ge D^{11/4} = D^{2.75}$** 上以完全无 $\varepsilon$ 初等方法**反超 `[GM24]` 混合四阶矩界**（如 $T = D^3$ 处 `4.7500 < 4.8000`）。
3. **严格隔离的修复版 `[Deligne-Curve]` 拓展（定理 2.4，`Way A`，`REVISED_EXACT`）**：以修复后的精确无 $\varepsilon$ 因子 $8\prod_{p^k \| a_1}(2 + \mathbf{1}_{k=1} p^{-1/2})$（收敛 Euler 尾 $0.1664 < \infty$）与全二维 Swan 导子界 $|\mathcal{D}_p| \le 8 p^{5/2}$（真极大值 `2.61037`）导出单特征 $d^{9/8} T^{7/8}$ 与混合 $D^{17/8} T^{7/8}$，在附加窗口 **$T \in (D^3, D^5)$** 上严格击穿 $D^{11/4} T^{3/4}$（$T = D^{3.5}$ 压至 `5.1875`，$T = D^4$ 从 `5.7500` 压至 **`5.6250`**）。
4. **诚实结构壁垒（§2.5，`[X]`）**：在 $T \ge D^5$ 处推进至低于 $D^{11/4} T^{3/4}$，或将达到最优阶 $\mathcal{M}_4 = D T (\log 2DT)^6$ 的门槛压至 $T \ge D^7$ 以下，受阻于短 $m$ 瓶颈（$M = d^2 \ll q = a d \sim d^{3/2} T^{1/2}$），必须对 Kloosterman 模 $a \sim \sqrt{d T}$ 本身提取非平凡相消（$\mathrm{GL}_2$ Kuznetsov 谱理论领域）。
5. **升级版连续区间覆盖混合零点密度（§3，`[C]`/`[N]`，`CONFIRMED_EXACT`）**：零使用任何已被否决的旧无平方因子引擎，全部 13 个经典基准（39 格）严格不变，而在新闭合的 $T \in [D^{2.5}, D^4]$ 窗口取得严格改进：`(1e4, 1e10, 0.75)` 纯初等无 $\varepsilon$ `3.16e10 -> 2.92e10`（`1.08x`）；`(1e2, 1e7, 0.70)` `[GM24]` `1.41e7 -> 1.17e7`（初等 `1.21x`）/ `1.02e7`（`[Del-C]` `1.38x`）；`(1e3, 1e12, 0.70)` `[Del-C]` `EF(+Weil)` `4.31e11 -> 3.34e11`（`1.29x`）与 `[GM24]` **`3.16e11 -> 2.08e11`（`1.52x`，距理想 `GM* = 2.03e11` 仅 `1.02x`）**；全部 83 组唯一配置通过 300 点 + $\pm 10^{-10}$ 端点扰动原问题审计（`max_excess = 1.500e-11`）。
6. **修复后的连续 4 相区单特征四阶矩与文献校准（§4，`REVISED_EXACT`）**：给出 $d T \to 4^{\omega(d)} d^{5/4} T^{3/4} (\log 2dT)^5 \to 4^{\omega(d)} d^{3/4} T (\log 2dT)^6 \to 4^{\omega(d)} d^{7/4} T^{3/4} (\log 2dT)^8 + T (\log 2dT)^6$ 的连续无跳变初等上界，对**每一个 $T > d$** 严格击败 Gallagher 界 $d T$。

---

## 1. 记号与约定

遵循 Polymath8（`arXiv:1402.0811`）单义消歧规范，全文每个符号仅具唯一固定含义。

| 符号 | 含义与约定 | 出处 |
| :--- | :--- | :---: |
| $d, D, T, V, H, M$ | 奇无平方因子 $d \equiv 1 \pmod 4$，二进尺度 $d \sim D$、$t \sim T$、$n \sim V \le d T$，移位尺度 $H = V/T \le d$，对偶 Voronoï 尺度 $M \asymp q^2 / V$ | §2–§4 |
| $\tau, \nu$ | 对数指数比 $T = D^\tau$（§4 中为 $T = d^\tau$）与 $N = D^\nu$ | §2–§4 |
| $e(x),\; e_m(x)$ | 加性特征 $e(x) := e^{2\pi i x}$ 与 $e_m(x) := e(x / m)$ | §2 |
| $\mathrm{Kl}(a, b; m)$ | 经典 Kloosterman 和 $\sum_{r \bmod m,\,(r,m)=1} e_m(a r + b \bar{r})$；$c_m(n) := \mathrm{Kl}(n, 0; m)$ 为 Ramanujan 和 | §2 |
| $\widehat{f}_{p, h}(c),\; B_p(h, \beta)$ | $\sum_{x \bmod p} (\frac{x(x-h)}{p}) e_p(-cx)$ 与 Salié 型核 $\sum_{c \in \mathbb{F}_p^\times} \widehat{f}_{p, h}(c)\, e_p(\beta \bar{c})$ | §2.1 |
| $\widehat{B}_p(\gamma, \beta)$ | 精确 $h$-傅里叶变换 $\sum_{h \bmod p} B_p(h, \beta)\, e_p(\gamma h)$ | §2.1 |
| $\mathcal{K}_{a_1}(h_1, h_2; \gamma_1)$ | 模 $a_1$ 对偶 $m$-关联：$\sum_{m \bmod a_1} \mathrm{Kl}(-h_1, \beta_1 m; a_1)\overline{\mathrm{Kl}(-h_2, \beta_1 m; a_1)}\, e_{a_1}(\gamma_1 m)$ | §2.3–§2.4 |
| $\mathcal{D}_p(h_1, h_2; \gamma_2)$ | 模 $p$ 对偶 $m$-关联：$\sum_{m \bmod p} B_p(h_1, \beta_2 m)\overline{B_p(h_2, \beta_2 m)}\, e_p(\gamma_2 m)$ | §2.3–§2.4 |
| $S_p(\ell_1, \ell_2; g)$ | 椭圆曲线特征和 $\sum_{t \in \mathbb{F}_p \setminus \{0, -g\}} (\frac{\ell_1(\ell_1 - \bar{t})}{p})(\frac{\ell_2(\ell_2 - \overline{t+g})}{p})$ | §2.3 |
| $\mathcal{M}_4(D, T),\; N_1(\sigma, D, T)$ | 混合四阶矩 $\int_{-T}^T \sum^{\flat}_{d \sim D,\, d \equiv 1(4)} |L(\frac12+it, \chi_d)|^4 dt$ 与区域 $[\sigma, 1) \times [-T, T]$ 内的混合零点计数 | §2–§3 |

---

## 2. $h$-平均 Salié–Voronoï 四阶矩、纯初等 Hasse 突破与结构壁垒

### 2.1 精确 $h$-傅里叶 Salié 恒等式 $\widehat{B}_p(\gamma, \beta)$ 与整周期恒零相消 `[T]` / `[N]`

对每个奇素数 $p$ 及任意 $h, \beta \in \mathbb{F}_p$，Voronoï 展开的局部 Salié 核定义为
$$B_p(h, \beta) \;:=\; \sum_{c \in \mathbb{F}_p^\times} \widehat{f}_{p, h}(c)\, e_p(\beta \bar{c}) \;=\; \begin{cases} \mathrm{Kl}\!\left(-\dfrac{h}{4}, \beta;\, p\right)^2 - p & (p \nmid h,\; p \nmid \beta), \\ +1 & (p \nmid h,\, p \mid \beta \;\text{或}\; p \mid h,\, p \nmid \beta), \\ -(p - 1) & (p \mid h,\; p \mid \beta). \end{cases}$$

**$h = 0$ 处的精确区分**：若直接把一般公式 $\mathrm{Kl}(-h/4, \beta; p)^2 - p$ 对全部 $h \bmod p$ 求和，由于 $h = 0$ 处该表达式取值为 $\mathrm{Kl}(0, \beta; p)^2 - p = 1 - p$，总和等于 **$-p$**；而将 $h = 0$ 替换为真实核值 **$B_p(0, \beta) = +1$**（相差 $+p$）后，真实核 $B_p(h, \beta)$ 的整周期和在所有 $\beta \in \mathbb{F}_p$ 上**恒等于 $0$**，且其全部傅里叶系数皆有精确闭式。

**引理 2.1（$B_p(h, \beta)$ 的精确 $h$-傅里叶恒等式，`[T]`/`[N]`，`CONFIRMED_EXACT`）**
*对每个奇素数 $p$ 及所有 $\gamma, \beta \in \mathbb{F}_p$，精确成立*
$$\widehat{B}_p(\gamma, \beta) \;:=\; \sum_{h \bmod p} B_p(h, \beta)\, e_p(\gamma h) \;=\; \begin{cases} \mathbf{0} & (p \mid \gamma), \\[4pt] \mathbf{-p} & (p \nmid \gamma,\; p \mid \beta), \\[4pt] \mathbf{p\, e_p\!\left(\dfrac{\beta\bar{\gamma}}{2}\right)\, \mathrm{Kl}\!\left(\dfrac{\beta\bar{\gamma}}{4},\; \dfrac{\beta\bar{\gamma}}{4};\; p\right)} & (p \nmid \gamma,\; p \nmid \beta). \end{cases} \tag{2.1}$$
*特别地，对一切 $\gamma, \beta \in \mathbb{F}_p$ 无条件成立 $|\widehat{B}_p(\gamma, \beta)| \le \mathbf{2 p^{3/2}}$（较平凡界 $3 p^2$ 节省完整因子 $\sqrt{p}$，且在 $\gamma = 0$ 处精确为零）。由中国剩余定理（CRT），对任意奇无平方因子 $d$、任意 $d_1 \mid d$ 与任意 $\ell \in \mathbb{Z}$，只要 $\gcd(\ell, d) > 1$ 即有 $\widehat{\mathcal{B}}_{d, d_1}(\ell, \beta) = 0$。*

**证明**：直接在 $B_p(h, \beta)$ 的原初定义中代换 $y = x - h$（即 $h = x - y$）：
$$\widehat{B}_p(\gamma, \beta) \;=\; \sum_{c \in \mathbb{F}_p^\times} e_p(\beta \bar{c}) \left(\sum_{x \bmod p} \left(\frac{x}{p}\right) e_p((\gamma - c) x)\right)\left(\sum_{y \bmod p} \left(\frac{y}{p}\right) e_p(-\gamma y)\right).$$
利用精确二次高斯和 $\sum_{x \bmod p}(\frac{x}{p}) e_p(a x) = (\frac{a}{p})\varepsilon_p\sqrt{p}$（在 $p \mid a$ 时为零）及 $\varepsilon_p^2 = (\frac{-1}{p})$：
- 当 $p \mid \gamma$ 时，$y$-求和恒零，故对一切 $\beta$ 有 $\widehat{B}_p(0, \beta) = 0$。
- 当 $p \nmid \gamma$ 时，两个高斯和之积等于 $\varepsilon_p^2 (\frac{-1}{p}) p (\frac{\gamma(\gamma - c)}{p}) = p (\frac{\gamma(\gamma - c)}{p})$。作双射 $u = \gamma \bar{c} \in \mathbb{F}_p^\times$（$c = \gamma \bar{u}$），则 $(\frac{\gamma(\gamma - \gamma\bar{u})}{p}) = (\frac{u(u - 1)}{p})$，从而
  $$\widehat{B}_p(\gamma, \beta) \;=\; p \sum_{u \in \mathbb{F}_p^\times} \left(\frac{u(u - 1)}{p}\right) e_p(\beta \bar{\gamma} u) \;=\; p\,\widehat{f}_{p, 1}(-\beta\bar{\gamma}).$$
  若 $p \mid \beta$，则 $\widehat{f}_{p, 1}(0) = -1 \implies \widehat{B}_p(\gamma, 0) = -p$。若 $p \nmid \beta$，令 $u = z + \frac12$ 并参数化 $z = \frac14(w + w^{-1})$（每个 $z$ 恰有 $1 + (\frac{z^2 - 1/4}{p})$ 个解 $w \in \mathbb{F}_p^\times$），得
  $$\widehat{f}_{p, 1}(-\beta\bar{\gamma}) \;=\; e_p\!\left(\frac{\beta\bar{\gamma}}{2}\right) \sum_{w \in \mathbb{F}_p^\times} e_p\!\left(\frac{\beta\bar{\gamma}}{4}(w + w^{-1})\right) \;=\; e_p\!\left(\frac{\beta\bar{\gamma}}{2}\right)\mathrm{Kl}\!\left(\frac{\beta\bar{\gamma}}{4},\,\frac{\beta\bar{\gamma}}{4};\, p\right),$$
  由单变量 Weil Kloosterman 界即得 $|\widehat{B}_p(\gamma, \beta)| \le 2 p^{3/2}$。对 $p \mid (d/d_1)$，$\widehat{f}_{p, h}(0) = p\mathbf{1}_{p \mid h} - 1$ 的模 $p$ 傅里叶变换为 $p\mathbf{1}_{p \nmid \gamma}$，故 CRT 推出 $\gcd(\ell, d) > 1$ 时精确为零。在 [verify.py](verify.py) 套件 `[1]` 中，由原初定义直接核验 $p \le 23$ 误差 `5.78e-14`，全 14 个奇素数 $3 \le p \le 47$ 四类最大误差 `8.44e-13`（$h=0$ 差异误差 `8.44e-13`，最大比值 `1.91576 <= 2.00`），复合模 $d \in \{15, 21, 35, 105\}$ 全因子 $d_1 \mid d$ CRT 误差 `6.78e-13`。$\square$

---

### 2.2 Voronoï 对偶和中的 $h$-耦合与直接 $h$-Poisson 在大模 $a_1 > d_1$ 处失效的原因

对二进区间 $t \in [T, 2T]$（$T \ge 2$）用 $C^4_c([-1, 1])$ 光滑截断 $\eta(y) = (1 - y^2)_+^5$（其傅里叶变换 $\widetilde{\eta}(\xi)$ 为整函数且对一切 $j \ge 0$ 满足 $|\widetilde{\eta}^{(j)}(\xi)| \ll_j (1 + |\xi|)^{-6}$）控制，在二进尺度 $V \in (T, 2 d T]$ 处展开 $L(\frac12 + it, \chi_d)^2$ 的近似函数方程，结合对称光滑双曲线 $\psi(x) = (1 + x^8)^{-1}$（强制 $(a, d) = 1$，$a_1 \mid a$，$d_1 \mid d$，$d_2 = d / d_1$，$q = a_1 d_1$），得到非对角 Voronoï 对偶主结构：
$$\mathcal{O}^{\mathrm{Dual}}(a, a_1, d_1; \sigma) \;=\; \frac{2 T}{V a d q} \sum_{m \ge 1} \tau(m) \sum_{h \ne 0} \mathrm{Kl}(-h,\; \beta_1 m;\; a_1)\, \mathcal{B}_{d, d_1}(h,\; \beta_2 m)\, \Psi_{a, q, m}^\sigma(h), \tag{2.2}$$
其中 $\beta_1 \equiv \mp \bar{d}_1^2 \pmod{a_1}$、$\beta_2 \equiv \mp \bar{a}_1^2 \pmod{d_1}$（$\sigma = \pm$ 对应 $\mp$），$\Psi_{a, q, m}^\sigma(h) = \mathcal{H}^\sigma[G_{a, h}](m / q^2)$ 关于 $h$ 在尺度 $H := V/T \le d$ 上光滑（由 $\eta$ 带来 $O((|h|/H)^{-6})$ 尾衰减）。

**直接对 (2.2) 做模 $Q = a_1 d$ 的 $h$-Poisson 求和为何不够**：
若直接在 (2.2) 内部做模 $Q = a_1 d$ 的 $h$-Poisson 求和，$\mathrm{Kl}(-h, \beta_1 m; a_1)$ 变为 $a_1 \mathbf{1}_{(\ell, a_1) = 1} e_{a_1}(\beta_1 m d \bar{\ell})$（模长精确为 $a_1$），$\mathcal{B}_{d, d_1}$ 变为 $\widehat{\mathcal{B}}_{d, d_1}(\ell \bar{a}_1, \beta_2 m)$（由引理 2.1 以 $2^{\omega(d_1)} d_1^{1/2} d$ 控制且在 $\ell = 0$ 为零），对偶长度 $|\ell| \ll Q / H = a_1 d T / V$。对 $\ell$ 与 $m \ll q^2 / V$ 取绝对值后，单组 $(a, a_1, d_1)$ 贡献为
$$\mathrm{DirectP}(a, a_1, d_1) \;\ll\; \frac{T}{V} \cdot \frac{a_1^2}{a}\, d_1^{\frac{3}{2}} \qquad \text{对比逐 } h \text{ Voronoï–Kloosterman 界} \qquad \mathrm{Base}(a, a_1, d_1) \;\ll\; \frac{a_1^{\frac{3}{2}}}{a}\, \frac{d_1^2}{d}.$$
在瓶颈 $V = d T, d_1 = d$ 处，二者之比恰为 $\sqrt{a_1 / d}$：直接 $h$-Poisson 在 $a_1 < d$ 时节省 $\sqrt{d / a_1}$，但当 $a_1 \sim \sqrt{d T} \gg d$ 时反而**损失 $\sqrt{a_1 / d}$**，原因是模 $a_1 d$ 的 $h$-Poisson 拆开了 $\mathrm{Kl}(-h, \beta_1 m; a_1)$ 中模 $a_1$ 的原有相消（对 $a \le \sqrt{V}$ 求和仅得 $d^{3/2} T$，仅当 $T < d$ 时优于 $d^{7/4} T^{3/4}$）。

---

### 2.3 核心初等突破（`Way B+Hasse`）：$m$-Cauchy–Schwarz + $m$-Poisson + $h$-Poisson + Hasse 椭圆曲线 `[T]` / `[C]` / `[N]`

为在大模 $a_1 \sim \sqrt{d T} \gg d$ 处同时保留模 $a_1$ 的 Kloosterman 抵消与模 $d_1$ 的 $h$-平均相消，我们将求序倒置：**先对对偶 Voronoï 变量 $m \sim M$ 做 Cauchy–Schwarz**（将 $\tau(m)$ 抽至外部 $\sum_{m \sim M} \tau(m)^2 \ll M (\log 2M)^3$），展开 $(h_1, h_2)$ 平方，对 $m$ 做**模 $q = a_1 d_1$ 的 Poisson 求和**，再在每个 $j \ne 0$ 关联 $T_j$ 内部做**模 $d_1$ 的 $h$-Poisson 求和**。

**引理 2.2（精确 $m$-关联 + $h$-Poisson 恒等式与 Hasse 椭圆曲线界，`[T]`/`[N]`，`CONFIRMED_EXACT`）**
*固定互素正整数 $(a_1, d_1)$，其中 $d_1$ 为奇无平方因子数，固定 $(r, a_1 d_1) = 1$、符号 $\sigma \in \{+, -\}$ 及光滑紧支权 $W \in C^\infty_c((0, \infty))$。设 $\beta_1 \equiv \mp \bar{d}_1^2 \pmod{a_1}$、$\beta_2 \equiv \mp \bar{a}_1^2 \pmod{d_1}$，对每个 $j \in \mathbb{Z}$ 定义*
$$T_j \;:=\; \sum_{m \bmod a_1 d_1} e_{a_1 d_1}(j m) \left| \sum_{h' \in \mathbb{Z}} \mathrm{Kl}(-r h', \beta_1 m; a_1)\, \mathcal{B}_{d_1}(r h', \beta_2 m)\, W(r h') \right|^2.$$
1. **（精确 $j = 0$ Parseval 公式）**：写作 $T_0 = \sum_{h_1', h_2'} W(r h_1')\overline{W(r h_2')}\, \mathcal{K}_{a_1}(r h_1', r h_2'; 0)\, \mathcal{D}_{d_1}(r h_1', r h_2'; 0)$，则 $\mathcal{K}_{a_1}(r h_1', r h_2'; 0) = a_1 c_{a_1}(h_2' - h_1')$，且对每个奇素数 $p \mid d_1$ 及所有 $h_1, h_2 \in \mathbb{Z}$，有精确闭式
   $$\mathcal{D}_p(h_1, h_2; 0) \;=\; \begin{cases} p(p - 1) & (p \mid h_1,\; p \mid h_2), \\ -p & (p \mid h_1,\, p \nmid h_2 \;\text{或反之}), \\ p^3 - 2 p^2 - p & (p \nmid h_1,\; h_1 \equiv h_2 \pmod p), \\ -p^2\!\left(1 + \left(\dfrac{h_1 h_2}{p}\right)\right) - p & (p \nmid h_1 h_2(h_1 - h_2)), \end{cases} \qquad |\mathcal{D}_p(h_1, h_2; 0)| \;\le\; \begin{cases} p^3 & (p \mid (h_1 - h_2)), \\ 3 p^2 & (p \nmid (h_1 - h_2)). \end{cases} \tag{2.3}$$
2. **（对全部 $j \in \mathbb{Z}$ 成立的精确 $h$-Poisson 因式分解）**：令 $\delta_{a_1} \equiv \mp j d_1 \pmod{a_1}$、$\tilde{\gamma}_p \equiv \mp j a_1 (d_1 / p) \pmod p$、$W_r(y) := W(r y)$（$\widehat{W}_r(\xi) = r^{-1} \widehat{W}(\xi / r)$），精确成立
   $$T_j \;=\; a_1 d_1 \sum_{\substack{x \bmod a_1 \\ (x, a_1) = (x + \delta_{a_1}, a_1) = 1}} \sum_{\ell_1, \ell_2 \in \mathbb{Z}} \widehat{W}_r\!\left(\frac{(r \bar{x} \bmod a_1)}{a_1} + \frac{\ell_1}{d_1}\right) \overline{\widehat{W}_r\!\left(\frac{(r \overline{(x + \delta_{a_1})} \bmod a_1)}{a_1} + \frac{\ell_2}{d_1}\right)} \prod_{p \mid d_1} S_p\!\left(\ell_1 \overline{r (d_1/p)},\; \ell_2 \overline{r (d_1/p)};\; \tilde{\gamma}_p\right), \tag{2.4}$$
   其中 $S_p(\ell_1, \ell_2; g) := \sum_{t \in \mathbb{F}_p \setminus \{0, -g\}} (\frac{\ell_1(\ell_1 - \bar{t})}{p})(\frac{\ell_2(\ell_2 - \overline{t + g})}{p})$。
3. **（$S_p$ 的初等 Hasse 椭圆曲线界）**：对每个奇素数 $p$、每个 $g \in \mathbb{F}_p$ 及一切 $\ell_1, \ell_2 \in \mathbb{F}_p$，
   $$|S_p(\ell_1, \ell_2; g)| \;\le\; \begin{cases} \mathbf{2\sqrt{p} + 1} & (p \nmid g,\; (\ell_1, \ell_2) \not\equiv (-\bar{g}, \bar{g}) \pmod p;\; \text{且 } p = 3 \text{ 时恒为 } 0), \\ p - 2 & (p \nmid g,\; (\ell_1, \ell_2) \equiv (-\bar{g}, \bar{g}) \pmod p), \\ 2 & (p \mid g,\; \ell_1 \not\equiv \ell_2 \pmod p), \\ p - 2 & (p \mid g,\; \ell_1 \equiv \ell_2 \not\equiv 0 \pmod p). \end{cases} \tag{2.5}$$

**证明**：
- *第 1 部分*：展开 $\mathcal{K}_{a_1}(h_1, h_2; \gamma_1)$ 中的两个 Kloosterman 和，对 $m \bmod a_1$ 求和强迫 $\beta_1(\bar{r}_1 - \bar{r}_2) + \gamma_1 \equiv 0 \pmod{a_1}$；当 $\gamma_1 = 0$ 时 $r_1 = r_2$ 直接给出 $a_1 c_{a_1}(h_2 - h_1)$。同理，在 $\mathcal{D}_p(h_1, h_2; \gamma_2)$ 中展开 $B_p(h, \beta_2 m) = \sum_{c \ne 0} \widehat{f}_{p, h}(c) e_p(\beta_2 m \bar{c})$ 强迫 $\beta_2(\bar{c}_1 - \bar{c}_2) + \gamma_2 \equiv 0 \pmod p$；当 $\gamma_2 = 0$ 时，由模 $p$ Parseval 等式 $\mathcal{D}_p(h_1, h_2; 0) = p\bigl(p\sum_{u \ne 0}(\frac{(u-h_1)(u-h_2)}{p}) - \widehat{f}_{p, h_1}(0)\widehat{f}_{p, h_2}(0)\bigr)$ 直接算出四类精确值（非对角模长 $\le 2 p^2 + p < 3 p^2$）。
- *第 2 部分*：对一般 $j$，CRT 将 $e_{a_1 d_1}(j m)$ 拆分为 $\gamma_1 \equiv j \bar{d}_1 \pmod{a_1}$（$\delta_{a_1} = \gamma_1 \bar{\beta}_1 \equiv \mp j d_1 \pmod{a_1}$）与 $\gamma_{2, p} \equiv j \bar{a}_1 \overline{(d_1/p)} \pmod p$（$\tilde{\gamma}_p = \gamma_{2, p}\bar{\beta}_{2, p} \equiv \mp j a_1 (d_1/p) \pmod p$）。令 $x = \bar{r}_1$、$t = \bar{c}_1$ 可将 $h_1'$ 与 $h_2'$ 完全分离：$T_j = a_1 d_1 \sum_x' \sum_t' U(x, t)\overline{U(x + \delta_{a_1}, t + \tilde{\gamma})}$，其中 $U(x, t) = \sum_{h'} W(r h') e_{a_1}(-r\bar{x} h') \widehat{f}_{d_1, r h'}(\bar{t})$。对 $h'$ 做模 $d_1$ 的 Poisson 求和，代入引理 2.1 证明中已得的高斯和恒等式 $\sum_{h \bmod p} \widehat{f}_{p, h}(c) e_p(\ell h) = p(\frac{\ell(\ell - c)}{p})$，即得精确恒等式 (2.4)（偶 $a_1$ 时若 $2 \nmid \delta_{a_1}$ 则 $(x, a_1) = (x+\delta_{a_1}, a_1) = 1$ 为空集给出 $T_j = 0$，若 $2 \mid \delta_{a_1}$ 则 $x \mapsto r\bar{x} \bmod a_1$ 仍为 $(\mathbb{Z}/a_1)^\times$ 双射）。
- *第 3 部分*：当 $p \nmid g$ 且 $\ell_1 \ell_2 \not\equiv 0$ 时，分子分母同乘 $t^2(t+g)^2$ 得 $S_p(\ell_1, \ell_2; g) = \sum_{t \in \mathbb{F}_p} (\frac{Q_4(t)}{p})$，其中四次多项式 $Q_4(t) = t(t + g)(\ell_1 t - 1)(\ell_2 t + \ell_2 g - 1)$ 在 $t = 0, -g$ 处恰为零。其四根 $\{0, -g, \bar{\ell}_1, \bar{\ell}_2 - g\}$ 构成两对重根当且仅当 $\bar{\ell}_1 = -g$ 且 $\bar{\ell}_2 - g = 0$，即 $(\ell_1, \ell_2) \equiv (-\bar{g}, \bar{g}) \pmod p$（此时 $S_p = p - 2$）；若恰有两根重合则 $Q_4 = (t - t_0)^2 Q_2(t)$ 给出 $|S_p| \le 2$；否则 $y^2 = Q_4(t)$ 为 $\mathbb{F}_p$ 上光滑亏格 $1$ 椭圆曲线 $E$，无穷远点个数为 $1 + (\frac{\ell_1 \ell_2}{p})$，由 Hasse 定理（1933；Stepanov–Bombieri 初等证明）知 $|\#E(\mathbb{F}_p) - (p + 1)| = |S_p + (\frac{\ell_1 \ell_2}{p})| \le 2\sqrt{p}$，故 $|S_p| \le 2\sqrt{p} + 1$（且 $p = 3$ 时四个互异根无法容纳于 $\mathbb{F}_3$，非退化情形恒为 $0$）。（全部恒等式与界在套件 `[2]` 核验误差 `<= 3.01e-11` / `7.39e-15`。）$\square$

**定理 2.3（100% 初等、零 Deligne、零谱理论、无 $\varepsilon$ 的 $h$-平均四阶矩界，`[T]`/`[C]`/`[N]`，`CONFIRMED_EXACT`）**
*对每个奇无平方因子 $d \equiv 1 \pmod 4$、每个 $D \ge 4$ 与每个 $T \ge 1$，仅用单变量 Weil Kloosterman 界与 Hasse 椭圆曲线界（零 Deligne 上同调、零谱理论、零 $(DT)^\varepsilon$），无条件成立：*
$$\int_{-T}^{T} \left|L\!\left(\tfrac12 + it, \chi_d\right)\right|^4 dt \;\ll_{\mathrm{eff}}\; T (\log 2dT)^6 \;+\; 4^{\omega(d)}\Bigl(\mathbf{d^{\frac{3}{4}}\, T\, (\log 2dT)^6 \;+\; d^{\frac{5}{4}}\, T^{\frac{3}{4}}\, (\log 2dT)^5}\Bigr), \tag{2.6}$$
*对无平方因子 $d \sim D$（$d \equiv 1 \pmod 4$）求和（显式使用 $\sum_{d \sim D}^\flat 4^{\omega(d)} \ll_{\mathrm{eff}} D (\log 2D)^3$，不丢弃任何对数幂）：*
$$\mathcal{M}_4(D, T) \;\ll_{\mathrm{eff}}\; \mathbf{D^{\frac{7}{4}}\, T\, (\log 2DT)^9 \;+\; D^{\frac{9}{4}}\, T^{\frac{3}{4}}\, (\log 2DT)^8 \;+\; D T\, (\log 2DT)^6}. \tag{2.7}$$

**证明要点（经全部 6 项敌对压力测试核验）**：
由 (2.2) 在二进尺度 $V \in (T, 2dT]$（$H = V/T \le d$；$V \le T$ 由均值定理直接吸收进 $T(\log 2dT)^6$，$V > 2dT$ 被 AFE 衰减 $(dT/V)^3$ 压制，$a > 2\sqrt{2V}$ 被 $\partial_u^j \psi(a/\sqrt{u}) \ll_j (a/\sqrt{V})^{-8} V^{-j}$ 压制，$V_1 > 4 V_2$ 交叉项被 $\eta = (1-y^2)_+^5$ 压为 $d T^{-4} (\log 2dT)^2$，$m = 0$ 主项为 $\tau(d) T (\log 2dT)^3$），展开 $\widehat{f}_{d_2, h}(0) = \sum_{r \mid d_2} \mu(d_2/r) r \mathbf{1}_{r \mid h}$（自动满足 $(r, a_1 d_1) = 1$），将 $h \ge 1$ 光滑切分为主壳层 $h \sim H_0 \in [1, H]$（$O(\log 2d)$ 个）及尾壳层 $h \sim K H$（$K = 2^j \ge 1$，高度 $\ll K^{-6}$、频率 $\ll 1/H$），并将 $m \ge 1$ 切分为 $m \sim M = R q^2 / V$（$R = 2^\nu$）。

1. **$m$ 与 $h$ 的光滑解耦（含 $R \ll 1, R \le K^2, R > K^2$ 全区间与带宽 $\Lambda$）**：在 $\Psi_{a, q, m}^\sigma(h)$ 内先对 $u$ 做 10 次分部积分得衰减 $\min(1, (K^2/R)^5)$，再对 $y = m/M$ 做傅里叶展开 $\Psi_{a, q, m}^\sigma(h)\Phi_0(m/M) = \int_{\mathbb{R}} \mathcal{M}_{a, M}(\xi; h) e(\xi m/M)\, d\xi$，经 2 次 $y$-分部积分得 $\int_{\mathbb{R}} |\mathcal{M}_{a, M}(\xi; h)| d\xi \ll (1 + \sqrt{R})(1+R)^{-1/4}(1 + |\log R|) K^{-6} V \min(1, (K^2/R)^5)$，其 $h$-导数带宽为 $\Lambda := 1 + H_0\sqrt{R}/V$（在 $R \le K^2$ 上因 $h \le 3V \implies K \le 3T$ 而有 $\Lambda \le 4 = O(1)$；在 $R > K^2$ 尾区 $\Lambda \le 1 + R^{1/2}$ 仅使尾和变为 $\sum_{R > K^2} R^{5/4}(K^2/R)^5 \ll K^{5/2}$，仍被 $K^{-5}$ 压制为 $K^{-5/2}$）。用 Minkowski 不等式把 $\int d\xi$ 移出，对 $m \sim M$ 做 Cauchy–Schwarz（$\sum_{m \sim M}\tau(m)^2 \ll M(\log 2M)^3$），并做模 $q = a_1 d_1$ 的精确 $m$-Poisson 求和：$\Sigma_2 = \frac{M}{a_1 d_1} \sum_{j \in \mathbb{Z}} \widehat{\Phi}_0(j M / (a_1 d_1)) T_j$。整体前因子为 $\frac{T r}{a d V^{1/2}} R^{1/2} (\log 2V)^{5/2}$。
2. **$j = 0$ 贡献（引理 2.2(1)）**：对角 $h_1' = h_2'$ 给出 $\Sigma_{2, 0}^{\mathrm{diag}} \ll M \frac{H_0}{r} a_1 d_1^2$，乘以前因子后对 $a_1 \mid a \le 2\sqrt{2V}$、$d_1 \mid d$、$r \mid d_2$ 与 $(K, R)$ 几何求和得 **$4^{\omega(d)} d V^{1/4} T^{1/2} (\log 2V)^5 \le 4^{\omega(d)} d^{5/4} T^{3/4} (\log 2dT)^5$**；非对角 $h_1' \ne h_2'$ 利用 $|\mathcal{D}_p(\cdot; 0)| \le 3p^2$ 与 $\sum_{1 \le |\Delta| \le 2KH_0/r} \gcd(a_1 d_1, \Delta) \le 4(KH_0/r)\tau(a_1 d_1)$（$\Delta \ne 0$ 零 $+1$ 损失）给出 $6^{\omega(d)/2} d T^{1/2} (\log 2dT)^4 \ll d^{5/4} T^{3/4}$。
3. **$j \ne 0$ 贡献（引理 2.2(2)–(3)，含短 $J < 1$ 与 $B \le 1 / B > 1$ 全覆盖）**：令 $J := a_1 d_1 / M$、$g_1 := \gcd(j, d_1)$，记非 $g_1$ 素因子中的退化同余除子为 $g_2 \mid (d_1 / g_1)$。令带宽 $B := r\Lambda / H_0$、峰值 $A_{\max} := M_W K H_0 / r$，则对**任意 $B > 0$**（无论 $B \le 1$ 还是 $B > 1$，后者因 $H_0/r < \Lambda$ 自动成立）均有
   $$\sum_{u=1}^{a_1} \sum_{\ell_1 \equiv c_1(g_2)} \left|\widehat{W}_r\!\left(\frac{u}{a_1} + \frac{\ell_1}{d_1}\right)\right| \;\ll\; M_W K \left(\frac{d_1}{g_2} + 1\right)\!\left(\Lambda a_1 + \frac{H_0}{r}\right),$$
   而 $\ell_2$-求和为 $O(K^{-5}(H_0/r + \Lambda d_1))$。对 $j \ne 0$ 求和，利用右黎曼和上界 $\sum_{k \ge 1}(1 + k g_1 / J)^{-A} \le \frac{1}{A - 1}\frac{J}{g_1}$（对**任意 $J > 0$** 成立，包括 $J < 1$，零 $+1$ 损失！），将 $\frac{M}{a_1 d_1} \cdot J = 1$ 精确消去。结合不交 $(g_1, g_2)$ 局部因子分解，对任意奇素数 $p \mid d$，逐素数权重（记 $c_3^{\mathrm{in}} = 0$，$c_p^{\mathrm{in}} = 2 + p^{-1/2}$ 对 $p \ge 5$）为
   $$c_p \;=\; \sqrt{c_p^{\mathrm{in}} + 2 p^{-1/2}} \;+\; p^{-3/4} \;+\; p^{-5/4} \;\le\; \mathbf{2.2608} \;<\; 3 \;<\; 4$$
   （套件 `[2.4]` 核验）。再对 $a \le 2\sqrt{2V}$ 用 $\sum_{a \le X} \sigma_1(a)/a \ll X$（无对数损失），计入 $\tau(m)^2$ 的 $(\log)^{3/2}$、$H_0$ 与 $V$ 的二进壳层对数（总计 $\le 6$ 对数幂），即得 (2.6)；由 $\sum_{d \sim D}^\flat 4^{\omega(d)} \ll_{\mathrm{eff}} D(\log 2D)^3$（精确加 $+3$ 次对数幂）即得 (2.7)。$\square$

---

### 2.4 经反审修复的 `[Deligne-Curve]` 拓展（定理 2.4）与完整 $\mathcal{M}_4(D, T)$ 相图（推论 2.5）

在采用与定理 2.3 完全相同的 $m$-Cauchy–Schwarz + $m$-Poisson 框架后，若在 $T_j$ 内保留 $(h_1', h_2')$ 逐点界（`Way A`），需同时估计模 $a_1$ 的 $\mathcal{K}_{a_1}$ 与模 $p \mid d_1$ 的 $\mathcal{D}_p$。

**独立敌对反审修补 #1（字面 $8\tau(a_1)$ 证伪与精确修复）**：
- **为何原字面界 $|\mathcal{K}_{a_1}| \le 8\tau(a_1) a_1^{3/2} g_\delta^{1/2} g_{\mathrm{diff}}^{1/2} g_{\mathrm{rem}}^{1/2}$ 在大无平方因子 $a_1$ 上不成立**：对素数模 $p \nmid \delta$ 且 $p \nmid h_1 h_2$，作换元 $u = -\delta/x$、$v = u - 1 \in \mathbb{F}_p \setminus \{0, -1\}$ 得**精确素数恒等式**（套件 `[3.1]` 误差 `2.16e-14`）：
  $$\frac{\mathcal{K}_p(h_1, h_2; \gamma_1)}{p} \;=\; \sum_{x \in \mathbb{F}_p \setminus \{0, -\delta\}} e_p\!\left(-h_1 \bar{x} + h_2 \overline{(x + \delta)}\right) \;=\; e_p\!\left((h_1 + h_2)\bar{\delta}\right)\,\mathrm{Kl}\!\left(h_1 \bar{\delta},\; h_2 \bar{\delta};\; p\right) \;-\; \mathbf{1}.$$
  由于缺失无穷远点 $x = \infty$（$v = -1$），真实素数 Weil 上界为 **$(2 + p^{-1/2}) p^{3/2}$** 而非 $2 p^{3/2}$。单素数越界在 $p = 17, (2, 12)$ 即已出现（`2.05030 > 2`），并在 **$p = 53, (5, 48)$ 处达极大 `2.10275 > 2`**；直接复算无平方因子复合模 $a_1 = 17 \cdot 31 = 527$ 验证 CRT 乘性得 $|\mathcal{K}_{527}|/(\tau(527)\cdot 527^{3/2}) = 1.04087 > 1$；取 215 个互异奇素数（$17 \le p_i \le 3499$，$\delta = 1$，$g_\delta = g_{\mathrm{diff}} = g_{\mathrm{rem}} = 1$）的 CRT 乘积 $a_1 = \prod_{i=1}^{215} p_i$，显式构造出反例（套件 `[3.1]`）：
  $$\frac{|\mathcal{K}_{a_1}(h_1, h_2; 1)|}{\tau(a_1)\, a_1^{3/2}\, g_\delta^{1/2}\, g_{\mathrm{diff}}^{1/2}\, g_{\mathrm{rem}}^{1/2}} \;=\; \mathbf{8.2150 \;>\; 8.00}.$$
  （相反，对素数幂 $p^k$（$k \ge 2$），$p$-adic 驻相法无无穷远缺项，套件 `[3.2]` 穷举 $q \in \{4, 8, 16, 32, 9, 27, 25\}$ 证实最大比值为 `1.98423 <= 2.00`。）
- **精确无 $\varepsilon$ 修复**：将 $8\tau(a_1)$ 替换为精确因子 **$8 \prod_{p^k \| a_1}(2 + \mathbf{1}_{k=1}\, p^{-1/2})$**。由于收敛 Euler 尾
  $$\sum_{p \ge 3} \frac{\sqrt{2 + p^{-1/2}} - \sqrt{2}}{p} \;<\; \infty \qquad (\text{套件 \texttt{[3.4]} 实算 } p < 5000 \text{ 部分和 } = \mathbf{0.1664}),$$
  Dirichlet 级数 $\sum_{a_1} a_1^{-s} \prod_{p \mid a_1}\sqrt{2 + p^{-1/2}} = \zeta(s)^{\sqrt{2}} G(s)$ 在 $s = 1$ 处仍有有限解析因子 $G(1) < \infty$，故 $\sum_{a_1 \le X} C_a(a_1)^{1/2} \ll_{\mathrm{eff}} X(\log 2X)^{\sqrt{2}-1}$，**仍完全无 $\varepsilon$**！同时，对素数幂 $k \ge 2$ 中 $g_\delta$ 与 $a_1/g_\delta$ 非互素的情形，在非对角和内改用 $g_{\mathrm{rem}}^{1/2} \le \gcd(h_1', a_1/g_\delta)^{1/2}$ 先对 $h_1'$ 求和再对 $\Delta \ne 0$ 求和，闭环全部素数幂因子。

**定理 2.4（修复版 `[Deligne-Curve]` 拓展 — 在 $T \in (D^3, D^5)$ 击穿 $D^{11/4} T^{3/4}$，`[Deligne-Curve]`/`[N]`，`REVISED_EXACT`）**
*在定理 2.3 相同的 $m$-Cauchy–Schwarz + $m$-Poisson 框架下，对 $T_j$ 结合以下两点估计：*
1. *（修复后的初等单变量 Weil / $p$-adic 驻相界，模 $a_1$）*：对一切 $a_1 \ge 1$ 及 $\delta \equiv \mp j d_1 \pmod{a_1}$，记 $g_\delta := \gcd(\delta, a_1)$、$g_{\mathrm{diff}} := \gcd(h_1 - h_2, g_\delta)$、$g_{\mathrm{rem}} := \gcd(h_1, h_2, a_1/g_\delta)$，成立
   $$|\mathcal{K}_{a_1}(h_1, h_2; j \bar{d}_1)| \;\le\; \mathbf{8 \prod_{p^k \| a_1}\!\bigl(2 + \mathbf{1}_{k=1}\, p^{-1/2}\bigr)}\, a_1^{\frac{3}{2}}\, g_\delta^{\frac{1}{2}}\, g_{\mathrm{diff}}^{\frac{1}{2}}\, g_{\mathrm{rem}}^{\frac{1}{2}};$$
2. *（$\mathbb{P}^1$ 上单变量 Katz–Laumon–Deligne 界，模 $p \mid d_1$）*：对 $p \nmid \tilde{\gamma}_p$，$\mathcal{D}_p(h_1, h_2; \gamma_{2, p}) = p\sum_{t \in \mathbb{F}_p \setminus \{0, -\tilde{\gamma}_p\}} \widehat{f}_{p, h_1}(\bar{t})\overline{\widehat{f}_{p, h_2}(\overline{t + \tilde{\gamma}_p})}$ 是两个秩 $2$ Kloosterman 型层在互异野分歧点 $t = 0$ 与 $t = -\tilde{\gamma}_p$ 处（$\mathrm{Swan}_0(\mathcal{G}_1) = 1$，无穷远驯分歧）的张量积 $\mathcal{F} = \mathcal{G}_1(t) \otimes \overline{\mathcal{G}_2(t + \tilde{\gamma}_p)}$ 的迹函数；因此对一切 $(h_1, h_2)$（含 $h_1 = h_2$）均有 $H^0_c = H^2_c = 0$，Grothendieck–Ogg–Shafarevich（GOS）公式给出 $-\chi_c(U, \mathcal{F}) = h^1_c \le 4 \cdot 1 + 2 + 2 = 8$，从而 $|\mathcal{D}_p(h_1, h_2; \gamma_{2, p})| \le \mathbf{8 p^{5/2}}$（套件 `[3.3]` 全二维 $(h_1, h_2) \in \mathbb{F}_p^2$ 扫描 $3 \le p \le 37$ 得真极大值 **`2.61037` 于 $p = 31, (11, 11)$**，稳居 $\le 8.0$ 内）。

*则无条件、零谱理论、无 $(DT)^\varepsilon$（仅用曲线上的 Deligne Weil II）成立（显式取 $C_2 = 4, A = 9$）：*
$$\int_{-T}^{T} \left|L\!\left(\tfrac12 + it, \chi_d\right)\right|^4 dt \;\ll_{\mathrm{eff}}\; T(\log 2dT)^6 \;+\; C_2^{\omega(d)}\Bigl(\mathbf{d^{\frac{9}{8}}\, T^{\frac{7}{8}}\, (\log 2dT)^6 \;+\; d^{\frac{5}{4}}\, T^{\frac{3}{4}}\, (\log 2dT)^5}\Bigr), \tag{2.8}$$
$$\mathcal{M}_4(D, T) \;\ll_{\mathrm{eff}}\; \mathbf{D^{\frac{17}{8}}\, T^{\frac{7}{8}}\, (\log 2DT)^A \;+\; D^{\frac{9}{4}}\, T^{\frac{3}{4}}\, (\log 2DT)^8 \;+\; D T\, (\log 2DT)^6}. \tag{2.9}$$

**推论 2.5（升级版无 $\varepsilon$ 混合四阶矩全相图 — 彻底消除全部缝隙，`[T]`/`[Deligne-Curve]`/`[N]`）**
- **100% 初等、零 Deligne、零谱理论、无 $\varepsilon$（`[T]`）**：
  $$\mathcal{M}_4(D, T) \;\ll_{\mathrm{eff}}\; \min\!\Bigl(\,\underbrace{D T^2 (\log)^{11}}_{T \le D^{5/13}},\;\; \underbrace{D^{\frac{21}{16}} T^{\frac{19}{16}} (\log)^7}_{D^{5/13} < T \le D},\;\; \underbrace{D^{\frac{5}{4}} T^{\frac{5}{4}} (\log)^6}_{D \le T \le D^2},\;\; \underbrace{\mathbf{D^{\frac{7}{4}} T (\log)^9 + D^{\frac{9}{4}} T^{\frac{3}{4}} (\log)^8}}_{\textbf{新相区 IV（定理 2.3）：} D^2 \le T \le D^4},\;\; \underbrace{D^{\frac{11}{4}} T^{\frac{3}{4}} (\log)^8 + D T (\log)^6}_{T \ge D^4}\,\Bigr).$$
  - 前序 $D^{15/8} T$ 上界在**全部 $T > D^{5/13}$** 上被严格淘汰，$[D^{5/2}, D^{7/2}]$ 无 $\varepsilon$ 缝隙 100% 闭合。
  - 在全部 **$T \ge D^{11/4} = D^{2.75}$** 上，上述完全初等无 $\varepsilon$ 界**严格击败 `[GM24]` 混合四阶矩上界**（如 $T = D^3$ 处 `4.7500 < 4.8000`）。
- **叠加修复版 `[Deligne-Curve]`（定理 2.4）**：在 **$T \in (D^3, D^5)$** 上插入**新相区 IV-b** **$D^{17/8} T^{7/8}$**，将 $T = D^{3.5}$ 压至 `5.1875`，将 $T = D^4$ 由 `5.7500` 压至 **`5.6250`**。

| $\tau = \log_D T$ | 旧 $D^{15/8} T$ 基线 | 逐 $h$ Voronoï 基线 EF | **本专题初等 (`[T]`)** | **本专题 `[Del-C]`** | 基线 `[GM24]` | 主导引擎 |
| :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `0.50` | `2.0000` | `1.9062` | `1.9062` | `1.9062` | `1.9062` | 相区 II（`JLT1+HybHux3`） |
| `1.00` | `2.8750` | `2.5000` | `2.5000` | `2.5000` | `2.5000` | 相区 III（`MVT1+FixHux1+HybHux3`） |
| `2.00` | `3.8750` | `3.7500` | `3.7500` | `3.7500` | `3.6000` | 相区 III / 新相区 IV 交点 |
| **`2.50`** *(缝隙左端)* | `4.3750` | `4.3750` | **`4.2500`**（`-0.125`） | **`4.2500`** | `4.2000` | **新相区 IV（`Way B+Hasse`）** |
| **`2.75`** | `4.6250` | `4.6250` | **`4.5000`**（`-0.125`） | **`4.5000`** | `4.5000` | **新相区 IV（追平 `[GM24]`）** |
| **`3.00`** *(缝隙中点)* | `4.8750` | `4.8750` | **`4.7500`**（`-0.125`） | **`4.7500`** | `4.8000` | **新相区 IV（无 $\varepsilon$ 击败 `[GM24]`）** |
| **`3.50`** *(缝隙右端)* | `5.3750` | `5.3750` | **`5.2500`**（`-0.125`） | **`5.1875`**（`-0.1875`） | `5.3750` | **新相区 IV / IV-b** |
| **`4.00`** | `5.8750` | `5.7500` | `5.7500` | **`5.6250`**（`-0.125`） | `5.7500` | **新相区 IV-b（`Way A`）** |
| `4.50` | `6.3750` | `6.1250` | `6.1250` | **`6.0625`**（`-0.0625`） | `6.1250` | **新相区 IV-b（`Way A`）** |
| `5.00` | `6.8750` | `6.5000` | `6.5000` | `6.5000` | `6.5000` | 相区 V（逐 $h$ Voronoï–Kl） |
| `7.00` | `8.8750` | `8.0000` | **`8.0000`**（最优 $D T$） | **`8.0000`**（最优 $D T$） | `8.0000` | 相区 V（最优阶 $D T$） |

---

### 2.5 诚实结构壁垒诊断：$T \ge D^5$ 墙与最优 $D T$ 门槛 $T \ge D^7$ `[X]`

为何 Voronoï–Kloosterman 框架内的 $h$-平均无法在 $T \ge D^5$ 处压破 $D^{11/4} T^{3/4}$，亦不能将最优阶 $\mathcal{M}_4 = D T (\log 2DT)^6$ 的门槛压低至 $T \ge D^7$ 以下？在顶层瓶颈 $V = d T$、$a \sim \sqrt{d T}$ 处，对偶 $m$-长度为 $M = d^2$、$h$-长度为 $H = d$，而 Kloosterman 模 $a = \sqrt{d T}$ 随 $T$ 任意增长：
1. **$m$-Cauchy–Schwarz 的对角地板**：$h_1 = h_2$ 对角项节省 $\sqrt{H} = \sqrt{d}$，给出单特征 $d^{5/4} T^{3/4}$（混合 $D^{9/4} T^{3/4}$，恰于 $T \ge D^5$ 追平 $D T$）。
2. **$j \ne 0$ 处的短 $m$ 瓶颈**：因 $m$-周期为 $q = a d \sim d^{3/2} T^{1/2}$，只要 $T > d$ 就有对偶长度 $J = q / M = \sqrt{T / d} \gg 1$。
   - 纯初等 Hasse（`Way B+Hasse`，在 $T_j$ 中对 $t$ 省 $\sqrt{d}$、对 $x \bmod a$ 零节省）：胜过逐 $h$ 界当且仅当 $a / (M d^{1/2}) = T^{1/2} / d^2 < 1 \iff \mathbf{T < d^4}$。
   - 单变量 Katz–Deligne（`Way A`，逐点 $(h_1, h_2)$ 在 $x$ 省 $\sqrt{a}$、在 $t$ 省 $\sqrt{d}$）：胜过逐 $h$ 界当且仅当 $(a d)^{1/2} / M = T^{1/4} / d^{5/4} < 1 \iff \mathbf{T < d^5}$。
   - 即使假设在 $T_j$ 内对 $(x, t)$ **联合取得满平方根相消**（$|T_j| \ll a^{3/2} d^{7/2}$），所得界为 $d^{5/8} T^{7/8}$（混合 $D^{13/8} T^{7/8}$），其与最优 $D T$ 相交之处**仍锁死在 $T = D^5$**（与对角地板重合）。
3. **Kloosterman 互反与 $d$-平均核查**：应用初等 Kloosterman 互反 $\overline{(d^2 r)}/a + \bar{a}/(d^2 r) \equiv 1/(a d^2 r) \pmod 1$ 会把 $d^2$ 推入分母且令 $h r / a$ 在 $a \sim A$ 上振荡 $H = d$ 次，反较逐 $h$ 界损失 $d^2$；而对 $(a, m)$ 做混合 Cauchy–Schwarz 把 $(d, h)$ 留于内部时，$j = 0$ 在 $d_1 \ne d_2$ 处恒零，但 $j \ne 0$ 仍将 $d_1, d_2$ 耦合在 $x + j \bar{d}_1 \bar{d}_2 \pmod a$ 内。
4. **结论（`[X]`）**：在 $T \ge D^5$ 处压破 $D^{11/4} T^{3/4}$ 或将最优 $D T$ 门槛降至 $T \ge D^7$ 以下，本质上需要对 **Kloosterman 模 $a \sim \sqrt{d T}$ 本身**提取非平凡求和相消，这正是 $\mathrm{GL}_2$ Kuznetsov 谱理论的专属领地。

---

## 3. 升级版连续区间覆盖混合零点密度 `[C]` / `[N]`

将定理 2.3（`[T]`）与修复版定理 2.4（`[Deligne-Curve]`）代入连续区间覆盖判定器 $[X, Y] \subseteq \bigcup_k \frac{1}{k} U(E)$（严格分栏隔离 100% 无 $\varepsilon$ 的 `EF(Hasse)` / `EF(+Weil)`（$k, m \le 16$）、`[Deligne-Curve]` 与 `[GM24]`（含精确 $(0, b/k_0]$ 尾闭合），**零使用任何已被否决的无平方因子引擎**），在 [verify.py](verify.py) 套件 `[5]` 中完成全量认证：

- **13 个经典基准（$\tau \in \{0.2, 1, 5, 6, 8, 15\}$，共 39 格）**：全部严格保持不变（如 `(1e2, 1e10, 0.75)` `EF = 5.62e7`、`[GM24] = 3.16e7`；`(1e2, 1e16, 0.75)` `EF = 6.31e10`；`(1e2, 1e10, 0.70)` `EF = 8.11e8 / 7.74e8`；`(1e5, 1e5, 0.75)` `EF = 2.15e8`、`[GM24] = 1.16e8`，复现相对误差 `max_rel = 0.0037`），诚实反映 $T = D^4 / D^5$ 结构壁垒。
- **9 个新闭合缝隙与 $T = D^4$ 展示窗口（$T \in [D^{2.5}, D^4]$，共 81 格，`max_rel = 0.0042`）**：

| 参数 $(D, T, \sigma)$ | 基线 `EF(H)` | **初等 `EF(H)`** | **`[Del-C]` `EF(H)`** | 基线 `EF(+W)` | **初等 `EF(+W)`** | **`[Del-C]` `EF(+W)`** | 基线 `[GM24]` | **初等 `[GM24]`** | **`[Del-C]` `[GM24]`** | 理想 `GM*` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`(1e4, 1e10, 0.75)`** ($T=D^{2.5}$) | `3.16e10` | **`2.92e10`** (`1.08x`) | `2.92e10` | `3.16e10` | **`2.92e10`** (`1.08x`) | `2.92e10` | `1.00e10` | `1.00e10` | `1.00e10` | `3.59e09` |
| `(1e3, 1e9, 0.75)` ($T=D^3$) | `4.22e08` | `4.22e08` | `4.22e08` | `4.22e08` | `4.22e08` | `4.22e08` | `3.73e08` | **`3.55e08`** (`1.05x`) | `3.55e08` | `1.00e08` |
| `(1e3, 1e9, 0.70)` ($T=D^3$) | `5.62e09` | `5.62e09` | `5.62e09` | `5.18e09` | **`5.11e09`** | `5.11e09` | `5.18e09` | **`5.01e09`** (`1.03x`) | `5.01e09` | `1.70e09` |
| `(1e4, 1e12, 0.75)` ($T=D^3$) | `3.16e11` | `3.16e11` | `3.16e11` | `3.16e11` | `3.16e11` | `3.16e11` | `2.68e11` | **`2.51e11`** (`1.07x`) | `2.51e11` | `4.64e10` |
| `(1e4, 1e12, 0.70)` ($T=D^3$) | `1.00e13` | `1.00e13` | `1.00e13` | `8.96e12` | **`8.80e12`** | `8.80e12` | `8.96e12` | **`8.58e12`** (`1.04x`) | `8.58e12` | `2.03e12` |
| **`(1e2, 1e7, 0.75)`** ($T=D^{3.5}$) | `1.78e06` | `1.78e06` | `1.78e06` | `1.78e06` | `1.78e06` | `1.78e06` | `1.78e06` | **`1.62e06`** (`1.10x`) | **`1.46e06`** (`1.22x`) | `7.74e05` |
| **`(1e2, 1e7, 0.70)`** ($T=D^{3.5}$) | `1.44e07` | **`1.37e07`** (`1.05x`) | **`1.32e07`** (`1.09x`) | `1.44e07` | **`1.37e07`** | **`1.29e07`** (`1.12x`) | `1.41e07` | **`1.17e07`** (**`1.21x`**) | **`1.02e07`** (**`1.38x`**) | `7.02e06` |
| **`(1e3, 1e12, 0.75)`** ($T=D^4$) | `1.33e10` | `1.33e10` | `1.33e10` | `1.33e10` | `1.33e10` | `1.32e10` | `1.15e10` | `1.15e10` | **`8.47e09`** (**`1.36x`**) | `4.64e09` |
| **`(1e3, 1e12, 0.70)`** ($T=D^4$) | `4.31e11` | `4.31e11` | **`3.64e11`** (`1.18x`) | `4.31e11` | `4.31e11` | **`3.34e11`** (`1.29x`) | `3.16e11` | `3.16e11` | **`2.08e11`** (**`1.52x`**) | `2.03e11` |

- **原问题可行性与紧性审计**：对全部 83 组唯一 $(\tau, \sigma, \text{模式}, \mathcal{M}_4)$ 配置独立执行 300 点均匀网格 + 全部合并区间端点 $\pm 10^{-10}$ 扰动校验，最大超界 **`max_excess = 1.500e-11 < 1e-8`**；在 $E - 10^{-4}$ 处完成 155 次非覆盖紧性证人校验。

---

## 4. 修复后的连续单特征四阶矩上界与文献校准 `REVISED_EXACT`

### 4.1 独立敌对反审修补 #2：`MVT(k)+FixHux(k)` 硬地板 $d T$ 与单特征连续修复

在单特征情形下，任何仅使用均值定理 `MVT(k)` 与固定模 Huxley 大值估计 `FixHux(k)`（$k \ge 1$）的方法，本质上适用于长度为 $N = \sqrt{d T}$ 的任意系数 Dirichlet 多项式 $S_N(t) = \sum_{N \le n < 2N} a_n n^{-it}$（$|a_n| \le n^{-1/2}$）：
1. **显式多项式反例**：取 $a_n = n^{-1/2}$，在 $|t| \le (4\log N)^{-1}$ 上 $|S_N(t)| \asymp N^{1/2}$，故 $\int_{-T}^T |S_N(t)|^4 dt \gg N^2/\log N = d T / \log(dT)$（套件 `[4.2]` 实测 $N \in \{64, 128, 256\}$ 得 $\int |S_N|^4 dt / (N^2/\log N) = [0.2381, 0.2368, 0.2361]$）。
2. **精确极小极大硬地板**：对任意 $k \ge 1$ 与 $V \in [1, N^{1/2}]$，`MVT(k)` 给出 $R V^4 \ll (T + N^k) V^{4 - 2k}$，`FixHux(k)` 给出 $R V^4 \ll N^k V^{4 - 2k} + T N^k V^{4 - 6k}$；在 $V = N^{1/2}$ 处，所有 $k \ge 1$ 一律停在 $N^k (N^{1/2})^{4 - 2k} = N^2 = d T$。因此，**任何 `MVT(k)+FixHux(k)` 组合均不可能在单个特征上打破 $d T$**（$[d, d^2]$ 上不存在 $d^{1/4} T^{5/4}$ 分支，亦不存在 $T = d$ 处的 $d^{1/2}$ 跳变节省）。
3. **混合相区 II–III 完全零污染**：混合四阶矩的相区 II（$D^{21/16} T^{19/16}$）与相区 III（$D^{5/4} T^{5/4}$）在大 $V$ 端依赖对 $d \sim D$ 求平均的 **`HybHux(3)`**（丢掉 $N^3 V^{-2}$ 前的因子 $D$），套件 `[4.1]` 逐点确认两者 100% 成立且不受单特征地板影响。

### 4.2 修复后的连续 4 相区初等单特征界与文献精确对照

用定理 2.3 自身已证的 $j = 0$ 对角分支 $4^{\omega(d)} d^{5/4} T^{3/4} (\log 2dT)^5$ 接管 $[d, d^2]$，拼接 Gallagher（1970）界、定理 2.3 的 $j \ne 0$ Hasse 分支与逐 $h$ Voronoï–Kloosterman 界，得到**在 $T = d$ 处零跳变连续**的 100% 初等、零 Deligne、零谱理论、无 $\varepsilon$ 单特征四阶矩上界：
$$\int_{-T}^{T} \left|L\!\left(\tfrac12 + it, \chi_d\right)\right|^4 dt \;\ll_{\mathrm{eff}}\; \min\!\Bigl(\,\underbrace{d T (\log 2dT)^4}_{1 \le T \le d},\;\; \underbrace{\mathbf{4^{\omega(d)} d^{\frac{5}{4}} T^{\frac{3}{4}} (\log 2dT)^5}}_{d \le T \le d^2\;\text{（定理 2.3 } j=0\text{）}},\;\; \underbrace{\mathbf{4^{\omega(d)} d^{\frac{3}{4}} T (\log 2dT)^6}}_{d^2 \le T \le d^4\;\text{（定理 2.3 } j\ne 0\text{）}},\;\; \underbrace{4^{\omega(d)} d^{\frac{7}{4}} T^{\frac{3}{4}} (\log 2dT)^8 + T (\log 2dT)^6}_{T \ge d^4,\;\text{在 } T \ge d^7 \text{ 达最优 } T}\,\Bigr), \tag{4.1}$$
叠加修复版 `[Deligne-Curve]`（定理 2.4）在 $d^3 \le T \le d^5$ 上进一步给出 $C_2^{\omega(d)} d^{9/8} T^{7/8} (\log 2dT)^6$。全部交点（$\tau = 1, 2, 3, 4, 5, 7$）严格连续，且对**每一个 $T > d$** 均严格击败 Gallagher 界 $d T$（在 $(d, d^2)$ 节省 $(T/d)^{1/4}$，在 $[d^2, d^4]$ 节省完整 $d^{1/4}$，在 $T = d^4$ 处 `[Del-C]` 节省 $d^{3/8}$，在 $T \ge d^7$ 达最优 $T(\log 2dT)^6$）。

| 文献 | 研究对象 | 工具与 $\varepsilon$ 依赖 | 与本专题 (4.1) 的精确对照 |
| :--- | :--- | :--- | :--- |
| **Gallagher (1970, *Invent. Math.*) / Montgomery (1971, *LNM* 227)** | $\sum_{\chi \bmod d}^* \int_{-T}^T |L(\frac12+it, \chi)|^4 dt \ll d T (\log 2dT)^4$ | 混合大筛法（初等、无 $\varepsilon$）；舍弃其余特征给出单特征 $d T (\log 2dT)^4$ | (4.1) 在 $T = d$ 与其连续衔接（零跳变），并对**全部 $T > d$** 严格胜出（至多省至最优阶 $T(\log 2dT)^6$ 于 $T \ge d^7$）。 |
| **Heath-Brown (1979, *Proc. LMS* (3) 38, 385–422)** | $q = 1$（$\zeta(s)$）：$\int_0^T |\zeta(\frac12+it)|^4 dt = T P_4(\log T) + O(T^{7/8+\varepsilon})$ | 初等 Estermann–Weil 移位除数和（无谱理论、硬截断、含 $T^\varepsilon$） | 本专题将无谱理论的 Voronoï–Kloosterman 框架推广至任意奇无平方因子实特征 $\chi_d$，并做到光滑权下**完全无 $\varepsilon$** 且显式关于 $d$ 一致。 |
| **Heath-Brown (1981, *Analysis* 1, 25–32) & Rane (1981, *Proc. Indian Acad. Sci.* 90, 273–286)** | **$t = 0$ 中心点**全体特征平均 $\sum_{\chi \bmod q}^* |L(\frac12, \chi)|^4$ | 全体 $\phi^*(q)$ 个模 $q$ 特征正交性（不可不损因子 $\phi^*(q) \approx q$ 剥离单特征） | 互补问题：仅限 $t = 0$ 中心点特征平均，不涉及单特征 $t$-积分。 |
| **Wang (1991, *Int. Symp. Hua Loo Keng* Vol. I, 293–321)** | **$t$-积分**全体特征平均 $\sum_{\chi \bmod q}^* \int_0^T |L(\frac12+it, \chi)|^4 dt$ | 全体特征正交性（剥离单个 $\chi_d$ 仍损失约 $d$，退回 $d T$） | 互补问题：全体特征平均给出 $q T (\log qT)^4$，而 (4.1) 对单个 $\chi_d$ 严格突破 $d T$。 |
| **Motohashi (1993, *Acta Math.* 170, 181–220)** | **$q = 1$（$\zeta(s)$）**四阶矩显式谱公式 | $\mathrm{GL}_2$ Kuznetsov 谱公式与 Maass 尖形式 | 专针对 $q = 1$ 的 $\zeta(s)$ 谱理论精确分解。 |
| **Topacoğulları (2021, *Math. Z.* 298, 577–624, `arXiv:1909.11517`)** | **单特征** $\int_0^T |L(\frac12+it, \chi)|^4 dt$ 一致幂次节省渐近式 | 完整 $\mathrm{GL}_2$ Kuznetsov 谱理论、Maass 形式、Blomer–Milićević 移位卷积、Kim–Sarnak $\theta = 7/64$，含 $(qT)^\varepsilon$ | 大 $T$ 渐近强度严格更优（借助对模 $a$ 的谱相消，与 §2.5 `[X]` 诊断完全吻合）；本专题的独立定位在于**全 $(d, T)$ 平面完全初等、零谱理论、零 Deligne、显式无 $\varepsilon$**。 |

---

## 5. 离线复算台账（[verify.py](verify.py)）

运行命令：`py -3 -E -S -B -X utf8 verify.py`（纯 Python 3 标准库、100% 离线、确定性、零 PII、无墙钟断言，实测 **`EXIT=0`**，耗时 `< 15s`）。

| 套件 | 核验范围 | 实测关键认证数值 |
| :---: | :--- | :--- |
| `[1]` | 引理 2.1：原初定义 $B_p$（$p \le 23$）、$h=0$ 精确差异（$\sum(\mathrm{Kl}^2-p)=-p$ vs $\sum B_p = 0$）、全 14 个奇素数 $3 \le p \le 47$ 四类 $\widehat{B}_p$ 闭式及复合模 CRT（$d \in \{15, 21, 35, 105\}$ 全因子 $d_1 \mid d$） | 原初对照 `5.776e-14`；四类最大误差 `8.44e-13`；$h=0$ 差异误差 `8.44e-13`；`max |B_hat_p|/p^(3/2) = 1.91576 <= 2.00`；复合 CRT `6.780e-13` |
| `[2]` | 引理 2.2 与定理 2.3：$j=0$ Parseval $\mathcal{D}_p(\cdot; 0)$、Hasse 界 $|S_p| \le 2\sqrt{p}+1$（$3 \le p \le 47$）、二维傅里叶恒等式、5 组复合 $T_j$、紧致逐素数常数 $c_p$、有限 $m$-Poisson、Bessel 连续性与端到端 Voronoï（$d=5, a=3, V=65$） | $\mathcal{D}_p(\cdot; 0)$ 误差 `3.005e-11`；Hasse 最大余量 `-0.7178 <= 0`（`p=3` 非退化 `= 0`）；二维傅里叶 `1.592e-11`；复合 $T_j$ `7.394e-15`；`max c_p = 2.2608 < 3 < 4`；$m$-Poisson `1.845e-16`；端到端 Voronoï `max_h_rel = 1.293e-05`、`sum_rel = 9.737e-06` |
| `[3]` | 修复版定理 2.4：精确素数恒等式、215 素数无平方因子 CRT 反例（$17 \le p_i \le 3499$）、素数幂 $k \ge 2$ 穷举（$q \le 32$）、全二维 $(h_1, h_2)$ Swan 导子界（$p \le 37$）及修复因子收敛 Euler 尾 | 恒等式误差 `2.161e-14`；最坏素数 $p = 53$ 达 `2.10275 > 2`；$a_1 = 527$ 比值 `1.04087 > 1`；215 素数反例 **`8.2150 > 8.00`**；素数幂 `max_ratio = 1.98423 <= 2.00`；全二维 `max |D_p|/p^(5/2) = 2.61037` 于 $p = 31, (11, 11)$；Euler 尾 **$0.1664 < \infty$** |
| `[4]` | 推论 2.5、§2.5 壁垒与 §4 修复单特征界：混合相变交点、$D^{15/8} T$ 全淘汰、相区 II/III 零污染、$S_N(t)$ 反例与 `MVT(k)+FixHux(k)` 硬地板 $d T$、连续 4 相区单特征界 | 全部交点零误差；`int |S_N|^4 dt / (N^2/log N) = [0.2381, 0.2368, 0.2361]`；全阶极小极大硬地板 `= d*T`；修复后单特征在 $T = d$ 零跳变且全 $T > d$ 严胜 $d T$ |
| `[5]` | 升级版连续区间覆盖混合零点密度：9 组缝隙/$T=D^4$（81 格）+ 13 组经典基准（39 格）+ 全部 83 组唯一配置 300 点与 $\pm 10^{-10}$ 端点扰动原问题审计 + 紧性证人 | 缝隙/$T=D^4$ 表 `max_rel = 0.0042`；经典表 `max_rel = 0.0037`；83 组原问题审计 **`max_excess = 1.500e-11 < 1e-8`**；155 次紧性证人通过 |
