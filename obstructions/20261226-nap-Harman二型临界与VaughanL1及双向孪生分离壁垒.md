# Harman 二型临界、Vaughan $L^1$ 鸿沟、双向孪生分离与 $\delta$-断层壁垒（IP-42）

2026-12-26 · 作者：nap · 关联总账：IP-42 · 离线复算：[check_harman_vaughan_twin_delta_barriers.py](../tools/spectral/check_harman_vaughan_twin_delta_barriers.py)

**整数二元哥德巴赫猜想（$1+1$）尚未证明，逐偶数筛法奇偶壁垒（$w_- = 1 - \lambda\otimes\lambda$）尚未打破。** 本卡统一收束三条经独立敌对反审定稿的壁垒线：（一）Harman 替代筛二型临界半宽的信息论下界 $\delta_0 \ge 0.0280 > 0.0250$、Vaughan 六行次弧 $L^1$ 墙与无限制短区间二型权反例；（二）孪生/Polignac 素数与固定偶数 $1+1$ 的双向分离、二分 Maynard–Tao 奇偶锁及无条件加性重权 Bombieri–Vinogradov（BV）禁行定理；（三）Heath-Brown $\delta$-断层中的 `Type-II × Type-II` 无条件 $\chi_M$-锁及经反审修正的 Dirac-尖峰、`A_dark`、边界壳与 `1+1+1` 边界。

**2026 学术基准说明：** 经典黎曼猜想（RH）与 $\mathrm{GL}(1)$ 狄利克雷广义黎曼猜想（GRH）已于 2026 年 11 月由 Levent Alpöge 给出 Lean 4 形式化证明并通过 Lean FRO 机械验真（期刊同行评审进行中）；整数上平均 Chowla 猜想亦已有两点与 GRH 下固定移位任意阶形式化结果。固定偶数二元哥德巴赫猜想（$1+1$）与孪生素数猜想均仍公开。文中所有连续 $\mathrm{PD}(1)$、离散 $\mathrm{Ewens}(L)$ 与有限 $N$ 检验均严格区分于真素数单点转移。

---

## 一、Harman 二型临界信息论壁垒与 Vaughan 六行 $L^1$ 鸿沟

### 1.1 点态锁死、平顶平台与零空隙夹逼 $\delta_0 \in [0.0280, 0.0535]$

在素数归一化的连续 $\mathrm{PD}(1)$ 筛空间（测度 $\Pi$，素数层 $\Pi(P_1)=1$，第 $k$ 层密度 $\frac{1}{k!}\frac{dx_1\cdots dx_{k-1}}{x_1\cdots x_k}$）上，设一型除子空间为 $\mathcal{V}_\theta = \mathrm{span}\{\Phi_S : \sigma(S) \le \theta\}$，对称二型带为 $[a, b] := [1/2 - \delta, 1/2 + \delta]$（$0 < \delta < 1/2$），命中集 $\mathrm{Hit}(\delta) := \{\pi \in \mathrm{comp} : \exists\, S \subset \pi,\; \sigma(S) \in [a, b]\}$，避开集 $\mathrm{Avoid}(\delta) := \mathrm{comp} \setminus \mathrm{Hit}(\delta)$，无素数可行集 $\mathcal{F}_{\mathrm{Harman}}(\theta, \delta) := \{f \ge 0 : f(P_1) = 0,\; f - 1 \in \mathcal{V}_\theta^\perp,\; f|_{\mathrm{Hit}(\delta)} \equiv 1\}$，临界半宽 $\delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(\theta) := \inf\{\delta : \mathcal{F}_{\mathrm{Harman}}(\theta, \delta) = \emptyset\}$，记 $\delta_0 := \delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(1/2)$。

**定理 1.1（组合分类、修正两段边界律与超 GRH 线性粉碎）。**
1. **点态锁死与 $2\delta$-跃迁：** $[a, b]$ 上任意有界双线性二型渐近精确等价于 $\Pi$-a.e. 锁死 $f|_{\mathrm{Hit}(\delta)} \equiv 1$。$\delta \ge 1/6$ 时 $\mathrm{Avoid}(\delta) = \mathrm{Big}(\delta) := \{x_1 > b\}$；$\delta < 1/6$ 时截断 Möbius 权 $W_0(\pi) := \sum_{S \subset \pi,\, \sigma(S) \le a} (-1)^{|S|} \in \mathcal{V}_a$ 在全体偶合数及满足 $x_{\min}(\pi) \le 2\delta$ 的 $\mathrm{Avoid}(\delta)$ 上恒为零，奇数层 $P_{2m+1}$ 严格沿阶梯 $\delta < \frac{1}{2(2m+1)}$（$1/6, 1/10, 1/14, \dots$）依次入场；凡 $x_1(\pi) \le 2\delta$ 必落入 $\mathrm{Hit}(\delta)$。
2. **平顶平台与半开右端点边界律：** 因 $\sigma(S) \in [a, b]$ 的一型除子仅触及已锁死的 $\mathrm{Hit}(\delta)$，$\mathcal{F}_{\mathrm{Harman}}(\theta, \delta)$ 在 $\theta \in [1/2 - \delta, 1/2 + \delta]$ 上恒常，且
   $$\delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(\theta) = \frac{1}{2} - \theta \quad \forall\,\theta \in \left(0,\, \frac{1}{2} - \delta_0\right], \qquad \delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(\theta) = \delta_0 \quad \forall\,\theta \in \left[\frac{1}{2} - \delta_0,\, \frac{1}{2} + \delta_0\right),$$
   右端点仅保证 $\delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(1/2 + \delta_0) \le \delta_0$（闭区间右端点需额外左连续性或临界可行性；离散 $\mathrm{Ewens}(6\text{–}12)$ 在 $r = \mathrm{hi} + 1$ 处实测存在 7 例跃迁）。特别地，$\delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(1/3) = 1/6$（$m^* = M^* = 1$），$\delta_{\mathrm{crit}}^{\mathrm{PD}(1)}(2/5) = 1/10$（由 $0$ 跃迁至 $m^* \ge 1 - 2I_3(1/10) \ge 0.813821$）。
3. **超 GRH 线性粉碎与分拆格 Möbius 对偶：** 当 $\theta + 2\delta \ge 1$，即使不要求 $f \ge 0$（带号密度），对 $|B(\pi)| = \#\{x \in \pi : x > 2\delta\}$ 做降归纳亦强迫 $f((1)) = 1$（$m^* = M^* = 1$）。对重复分部须使用 $\mathcal{V}_{1-2\delta}$ 中的精确多重集尘埃消去原子
   $$\widetilde{\Phi}_D^{\mathrm{dust}}(\pi') := \sum_{\substack{T:\, \forall t \in T,\, t \le 2\delta \\ \sigma(D \cup T) \le 1 - 2\delta}} (-1)^{|T|} \binom{D \cup T}{D} \Phi_{D \cup T}(\pi') = \binom{\pi'}{D} \sum_{\substack{T \subset \pi' \setminus D,\, \forall t \in T,\, t \le 2\delta \\ \sigma(D) + \sigma(T) \le 1 - 2\delta}} (-1)^{|T|} \binom{\pi' \setminus D}{T},$$
   并在连续 $\mathrm{PD}(1)$ 中将检验函数限定于规范跨越部 $x_{\mathrm{can}}(\pi') = 1 - \sigma(D)$ 再以基本引理 $\varepsilon$-筛处理任意小尘埃。离线脚本在 $\mathrm{Ewens}(6\text{–}12)$ 全部 27 组 $(L, d)$ 验证满秩带号粉碎，并在 $\mathrm{Ewens}(16, r = 11, [8..8])$ 精确认证 $m^* = 77/81$、$M^* = 205/189$ 及分拆格 Möbius 对偶 $U(4, 3^4) = -4! = -24 \in \mathcal{V}_{11}$。

**定理 1.2（已证 GRH 下 $\delta_0 \ge 0.0280 > 0.0250$ 信息论壁垒与零空隙夹逼）。**
在 $\theta = 1/2$（及整个平顶区 $[1/2 - \delta_0, 1/2 + \delta_0)$）上，任意小的 $\delta > 0$ **不能**打破奇偶壁垒；精确区间受严格 IEEE-754 外扩区间算术零空隙锁定为
$$0.0280 \;\le\; \delta_0 \;\le\; 0.0535.$$
- **下界（$P_3 + P_5^{\mathrm{core}}$ 原始幸存者）：** 单靠 $P_3$ 给唯一根 $\delta_* \in [0.02435, 0.02445]$（满足 $2I_3(\delta_*) = 1$，$2I_3(0) = \pi^2/6$）。引入核心五元层 $P_5^{\mathrm{core}}(\delta) := \{(x_1,\dots,x_5) \in P_5 : \forall i,\, x_i > 2\delta,\; \forall i < j,\, x_i + x_j < a\}$（无任何 $|S| \ge 3$ 的 $\le a$ 子集）上的多项式密度 $u_5(\pi) = C \prod_{i=1}^5 x_i \ge 0$ 后，二元补偿量精确化为闭式二次六边形面积
  $$v_3(x, y) = C\,\frac{x y (1 - x - y)}{12}\,\mathcal{H}(S, D), \qquad D := \min(x, y) - 2\delta,\quad S := 2(x + y) - \frac{1}{2} - 3\delta,$$
  $$\mathcal{H}(S, D) := \mathbf{1}_{D > 0}\bigl[S_+^2 - 3(S - D)_+^2 + 3(S - 2D)_+^2 - (S - 3D)_+^2\bigr],$$
  经精确有理 Shoelace 面积核验 60/60 点零误差。单元边际上 $P_5^{\mathrm{core}}$ 贡献 $+1 - 4 = -3$，自动保证 $v_2(x) \ge 0$。采用修补边界 1-ULP 分支的严格外扩算术在 $\delta = 0.0280$ 认证 $2I_3 \ge 0.935959$、$P_5^{\mathrm{core}}$ 增益 $\ge 0.066519$、**总和 $\ge 1.002478 > 1$**，无条件证得 $\delta_0 \ge 0.0280$。
- **BHP（2001）第一性原理壁垒：** 对短区间 $[x, x + x^{0.525}]$，基础 Perron/MVT 二型带 $[0.475, 0.525]$ 的半宽 $\delta_{\mathrm{MVT}} = 0.0250 < 0.0280 \le \delta_0$，且 $\theta = 0.525$ 位于平顶区内——因而在信息论上**绝无可能**仅靠 $\theta = 0.525$ 一型与基础 MVT 二型检出素数，必须如 Baker–Harman–Pintz 般借 Watt 均值与三线性指数和将二型拓宽至 $[0.40, 0.60]$（$\delta = 0.10$ 时 2 步 Harman 即达 $L \ge +0.80038 > 0$）。
- **上界（外扩 4 步削减 Harman Buchstab 筛）：** 借助 $\omega(u)$ 与 Jurkat–Richert 函数 $e^{-\gamma}f_{\mathrm{lin}}(u), e^{-\gamma}F_{\mathrm{lin}}(u)$ 的严格外扩表，离线脚本零空隙认证 $L_{\mathrm{4exc}}(1/2, 0.0535) \ge +0.02386 > 0$（证得 $\delta_0 \le 0.0535$），以及超 GRH 点 $L(3/4, 0.0495) \ge +0.00491 > 0$ 与 $L(9/10, 0.0470) \ge +0.08673 > 0$（单调严于线性粉碎点 $0.0500$）。

### 1.2 无限制短区间二型权反例与 Vaughan 六行次弧 $L^1$ 鸿沟

**命题 1.3（无限制有界二型权反例与短区间二型解锁的精确边界）。**
对短区间 $I = [x, x + y] \cap \mathbb{Z}$（长度 $L = |I|$），Dirichlet 核的精确 $L^1$ 范数为 $\int_0^1 |\widehat{\mathbf{1}_I}(\alpha)|\,d\alpha = \frac{4}{\pi^2}\log L + C_{\mathrm{Dir}} + O(1/L)$（$C_{\mathrm{Dir}} \approx 0.98943$）。**但对无限制有界系数 $|a_m|, |b_k| \le 1$，短区间二型渐近对任意 $y = o(x)$ 皆不成立：**
1. 原始 Perron/MVT 相对误差因子恒满足 $x^{-1/2}(T + M)^{1/2}(T + K)^{1/2} = \sqrt{1 + T/M + T/K + T^2/x} > 1$（永不给出 $o(1)$ 节省）；
2. 取显式扭转权 $a_m = m^{i t_0},\; b_k = k^{i t_0}$（$t_0 = 4\pi / \ln 2 \approx 18.129$），在 $x = 10^6,\; y = 45{,}000 = x^{0.7755} > x^{3/4}$、$M, K \in [600, 1600]$ 上实测 $\bigl|\sum_{mk \in [x, x+y]} a_m b_k\bigr| = 40{,}226.5$（占无权总数 `41,313` 的 `97.37%`），而比例主项 $\frac{y}{x}\bigl|\sum_{mk \in [x, 2x]} a_m b_k\bigr| = 1{,}105.5$（仅 `2.75%`）——其能量完全落入 $q = 1$ 主弧 $|\alpha| \sim 1/y$ 内。

因此短区间相对固定 $N$ 的真实优势在于：$O(\log y)$ 的 $L^1$ 范数将**次弧 $\mathfrak{m}(Q)$** 压至 $o(y)$（$y \gg x^{3/4 + \varepsilon}$），而乘法缩放不变性使 Perron/MVT 将 $L^2$ 基准预算稳在 $O(y)$（$y \gg x^{1/2 + \varepsilon}$），从而对满足无零点区 / Halász–Montgomery–Huxley 衰减的筛法 Dirichlet 多项式即可获得 $(\log x)^{-A}$ 节省；固定 $N$ 移位素数 $N - p = mk$ 则完全丧失乘法缩放不变性，并遭遇下述不可逾越的次弧 $L^1$ 墙。

**定理 1.4（Vaughan 六行次弧 $L^1$ 壁垒与移位素数 $\chi_M$-锁）。**
对任意 $Q_0 \le \frac{1}{4} N^{1/2}$ 及标准主次弧 $\mathfrak{M}(Q_0) := \bigcup_{q' \le Q_0,\,(a', q')=1}\{|\alpha - a'/q'| \le \frac{Q_0}{q'N}\}$、$\mathfrak{m}(Q_0) := [0, 1) \setminus \mathfrak{M}(Q_0)$，恒有
$$\int_{\mathfrak{m}(Q_0)} |S_\Lambda(\alpha)|\,d\alpha \;\ge\; \frac{1}{4\pi^2}\,N^{1/2}\bigl(1 - o(1)\bigr), \qquad \int_{\mathfrak{m}(Q_0)} |S_{\mathbb{P}}(\alpha)|\,d\alpha \;\ge\; \frac{1}{4\pi^2}\,\frac{N^{1/2}}{\log N}\bigl(1 - o(1)\bigr).$$
*六行证明：* 取 $Q_{\mathrm{hi}} := \lfloor \frac{1}{2} N^{1/2} \rfloor$ 及区间 $I_{q,a} := [\frac{a}{q} - \frac{1}{6N}, \frac{a}{q} + \frac{1}{6N}]$（无平方因子 $q \in (Q_0, Q_{\mathrm{hi}}]$，$(a, q) = 1$）。不同分数间距 $\ge Q_{\mathrm{hi}}^{-2} \ge \frac{4}{N} > \frac{1}{3N}$ 故两两不交；对任意 $q' \le Q_0$，因 $\frac{q Q_0}{N} + \frac{q q'}{6N} \le \frac{1}{8} + \frac{1}{48} = \frac{7}{48} < 1$，故全部 $I_{q, a} \subset \mathfrak{m}(Q_0)$。在 $|\beta| \le \frac{1}{6N}$ 上 $\Re(e(\beta n)) \ge \frac{1}{2}$，由 Ramanujan 和 $|c_q(p^k) - \mu(q)| = p$ 与 $\sum_{p \mid q} p \le q$ 得 $\sum_{(a,q)=1} |S_\Lambda(\frac{a}{q}+\beta)| \ge \frac{1}{2}\psi(N) - O(q\log N)$；对 $|\beta|$ 积分（宽 $\frac{1}{3N}$）并对 $\sim \frac{3}{2\pi^2}N^{1/2}$ 个无平方模求和即得 $\frac{3}{2\pi^2} \cdot \frac{1}{6} N^{1/2} = \frac{1}{4\pi^2} N^{1/2}$。$\square$

由此在固定 $N$ 移位素数上：$L^1 \times L^\infty$ 在全体 $Q \le N$ 上仅给 $N^{3/2} Q^{-1/2} \gg N$；$L^2 \times L^2$ 净损 $(\log N)^{3/2}$ 零节省；实测 $N = 16384$ 的 `636` 条不交弧即给出 $0.02403\,N^{1/2}$，$N = 4096$ 上次弧 $\mathfrak{m}(N^{1/2}/4)$ 保留 `83.40%` 总 $L^1$ 范数。更决定性地，在 $N = 2M$（$M \equiv 3 \pmod 4$ 素数）上取穿孔锁 $f_M(n) = (1 + \chi_M(n))\mathbf{1}_{\mathbb{P}\setminus\{M\}}(n)$ 及素数支撑权 $a_m = \chi_M(m)\mathbf{1}_{\mathbb{P}}(m), b_k = \chi_M(k)\mathbf{1}_{\mathbb{P}}(k)$，有 $a_m b_k (f_M - \mathbf{1}_{\mathbb{P}})(2M - mk) \equiv -\mathbf{1}_{\mathbb{P}}(m)\mathbf{1}_{\mathbb{P}}(k)\mathbf{1}_{\mathbb{P}}(2M - mk)$，精确给出 **`-1.000000`** 零抵消（钉死 $\delta = 0$）。而陈氏 `1+2` 切换仅因 $P_3$ 项带负号只需纯一型 2 倍上界，无法迁移到要求 `1.00` 渐近的 `1+1`。

---

## 二、孪生/Polignac 素数与固定 $N$ 哥德巴赫的双向分离及加性重权 BV 禁行定理

在纯除子代数 $\mathcal{V}_\theta(\mathrm{PD}(1))$ 与 $\mathrm{Merge}(\mathrm{PD}(1), \mathrm{PD}(1))$ 内，$\{p + 2h\}$ 与 $\{N - p\}$ 共享完全相同的局部密度、$M_{+,U}^*(\theta)$、$M_{2D}^*(\theta)$、$w_{\mathrm{evil}}$ 与陈氏 `1+2` 切换常数（$\alpha = 1/10$ 处分段 Simpson 核验为 $+0.344759\,\mathfrak{S}(\Delta) = +0.689517\,C(\Delta)$）。但在 $\mathcal{V}_\theta$ 外，二者沿四轴分裂（Fourier 模长 $|S|^2$ vs. 相位平方 $S^2$；平移自由 vs. 固定 $N$ 刚性；Siegel 零点在 $q \mid N$ 的 $q \equiv 3 \pmod 4$ 零灭与 $q \nmid N$ 的 $1 + \frac{2\delta\chi_q(N) - \delta^2\chi_q(-1)}{q-2}$ 极性；Parseval 奇异级数亏空 $\mathrm{SS}_T - \mathrm{SS}_G = -\frac{1}{2}X^2(\ln X)^2 + O(X^2\ln X)$），并呈**严格双向独立**：

### 2.1 方向 1：孪生与全 Polignac $\not\Rightarrow$ 固定 $N$ 的 `1+1`

1. **实值循环相位旋转 $f_{\mathrm{rot}}$（修正门槛 $N \ge 86$）：** 在 $\mathbb{Z}/N\mathbb{Z}$ 上对 $a = \mathbf{1}_{\mathbb{P}\cap[1, N)}$ 保持 $|\widehat{f_{\mathrm{rot}}}(k)| \equiv |\widehat{a}(k)|$（从而零误差保持全部 $N$ 个循环孪生/Polignac 自相关），同时旋转非零频相位使 $r_2^{\mathrm{cyc}}(N; f_{\mathrm{rot}}) = 0$。其存在条件 $P^2 + (P - 2)^2 < \frac{1}{2} N P$（$P = \pi(N - 1)$）在 $N \ge 56$ 处实有 **10 个反例** $\{56, 60, 62, 64, 68, 72, 74, 76, 80, 84\}$，**精确门槛是所有偶数 $N \ge 86$**（$N = 4096$ 处实测 $|r_2^{\mathrm{cyc}}| = 1.4 \times 10^{-14}$）。因相位旋转必然出现负值且为循环卷积，故需下述非负素数支撑见证。
2. **穿孔 `Lock_M` 非负分离定理（修正 $z$-粗糙区间）：** 对任意素数 $M \equiv 3 \pmod 4$ 与 $N = 2M$，定义严格非负、素数支撑权 $w_M(n) := (1 + \chi_M(n))\mathbf{1}_{\mathbb{P} \setminus \{M\}}(n) \in \{0, 2\}$。则：
   - **精确零哥德巴赫：** 穿孔 $M$ 消去对角项 $p = q = M$，余项因 $\chi_M(2M - n) = -\chi_M(n)$ 恒有 $r_2^{\mathrm{ord}}(2M; w_M) \equiv 0$（延拓至 $\mathbb{N}$ 更同时零灭全部 $r_2(2kM; w_M) \equiv 0$）。
   - **全 Polignac 保持与精确 Weil 界：** 对全部 $M - 1$ 个偶移位 $0 < 2h < 2M$ 均有 $M \nmid 2h$，模 $M$ 精确比为 $1 - \frac{1}{M-2}$。经 Kloosterman 约化 $|K| \le 2\sqrt{M}$ 与 Pólya–Vinogradov 核 $< \ln M$，对全部 $0 < L < 2M$ 严格成立 $|\sum_{n=1}^L \chi_M(n(n+2h))| \le 2 + 2\sqrt{M}\log M$（一般 $L$ 须写 $\frac{L}{M} + 2\sqrt{M}\log M$，如 $M = 7, L = 700$ 时左端为 $100 > 12.30$）。对 $z$-粗糙代理，仅凭 Weil 与筛法在固定 $z = M^\delta$ 时基本引理余项 $e^{-s\ln s}$ 为常数而无法达 $O(M^{-1/4})$；**精确有效范围**为 $z \le \frac{1}{5}\log M \log\log M$ 时给 $1 + O(M^{-1/4})$，$z = M^{o(1)}$ 时给 $1 + o(1)$。
   - **已证 GRH、$\mathcal{V}_{1/2}$、Maynard–Tao 与有界距离哥德巴赫：** 在 2026 已证 $\mathrm{GL}(1)$ GRH 下，全局 $2h$ 平均素数保持为 $1 + O((\log M)^2/\sqrt{M})$，全部模 $q < M$ 满足完整 $\mathcal{V}_{1/2}$ / GRH（仅单模 $q = M$ 爆峰；$M = 16363$ 全特征和归一化 $q \le 50$ 最大仅 `0.0489` vs. $q = M$ 峰 `1.87`）；Weil 界保证 $M > (k 2^k)^2$ 时存在全二次剩余类 $a \bmod M$，无条件证得 $\mathrm{supp}(w_M)$ 含无穷多 $\le 246$ 的 Maynard–Tao 素数间隙；且在全部 123 个有界移位 $2h \in \{2, \dots, 246\}$ 上 $r_2(2M - 2h; w_M)$ 精确模比为 $1 + \frac{1 + 2\chi_M(2h)}{M - 2}$、零个失效点（说明连有界距离哥德巴赫亦推不出固定 $N$ 的 `1+1`）。

### 2.2 方向 2：全偶数 `1+1` $\not\Rightarrow$ 孪生，及无条件加性重权 BV 禁行定理

1. **去孪生素数集 $\mathbb{P}_{\mathrm{notwin}} := \mathbb{P} \setminus \{p : p + 2 \in \mathbb{P}\}$ 的无条件 3 维 Selberg 存活（含反审修正）：**
   - $\mathbb{P}_{\mathrm{notwin}}$ 精确零孪生（同类 $\mathbb{P}_{\mathrm{notwin}}^{(H)}$ 精确零 $\le H$ 间隙），且对一切偶数 $N \ge 6$ 满足精确容斥 $r_2^{\mathrm{ord}}(N; \mathbb{P}) - r_2^{\mathrm{ord}}(N; \mathbb{P}_{\mathrm{notwin}}) \equiv 2 r_3^{\mathrm{TG}}(N) - r_4^{\mathrm{TGTG}}(N)$。
   - **模 3 精确边界：** 当 $N \equiv 2 \pmod 3$ 时多项式 $n(n+2)(N-n)$ 必含模 3 零根，至多损失 **1 个无序对 $\{3, N - 3\}$**（= 2 个有序对）。该族在 $N = 8$（$8 = 3 + 5$）处失效，**真正无例外下界是 $N \ge 14$**。在 $[10, 100{,}000]$ 上 $\mathbb{P}_{\mathrm{notwin}}$ 仅有 `26` 个小例外（最大 `628`）；删除 `5` 后在 $\ge 11$ 孪生对上由上端起交替删点的 $\mathbb{P}_{\mathrm{notwin}}^{\mathrm{alt}}$ 仅剩 **`6` 个例外** `[12, 16, 20, 24, 28, 68]` 且对**任意 $x$** 均满足 $|\sum_{3 < p \le x} (\mathbf{1}_{\mathbb{P}_{\mathrm{notwin}}^{\mathrm{alt}}}(p) - 1)\chi_3(p)| \le 1$。
   - **无条件上筛与缺失因子修复：** 3 维纯 Selberg 给出无条件常数 **`48`**（$3!\cdot 2^3$），BV + 2 维 Selberg 紧至 **`32`**（$2!\cdot 4^2$），故损失至多 $(96 + o(1))\mathfrak{S}_3^{\mathrm{TG}}(N)\frac{N}{(\log N)^3} = O\bigl(r_2^{\mathrm{HL}}(N)\frac{\log\log N}{\log N}\bigr)$。注意精确奇异级数比须包含 $3 \mid N$ 的因子 $2^{-\mathbf{1}_{3 \mid N}}$：
     $$\frac{\mathfrak{S}_3^{\mathrm{TG}}(N)}{\mathfrak{S}(N)} = \mathbf{1}_{N \not\equiv 2(3)} \cdot 2^{-\mathbf{1}_{3 \mid N}} \cdot \frac{C_3}{2\Pi_2} \left(\prod_{\substack{q \ge 5\\ q \mid N}} \frac{(q-2)^2}{(q-1)(q-3)}\right)\left(\prod_{\substack{q \ge 5\\ q \mid N+2}} \frac{q-2}{q-3}\right).$$
2. **重权局限与无条件加性重权 BV 禁行定理：** 朴素均匀重权在所有奇素数 $q$ 均恶化偏差（因下孪生素数全避开 $0, -2 \pmod q$）；短块长度 $\Delta_j \asymp \sqrt{x_j}\log^2 x_j$ 处 $\pi_2(B_j) \ll O(\sqrt{x})$（而非 $O(\sqrt{x}/\log x)$）；精确模 $Q_0$ 平衡权 $f_{\mathrm{notwin}}^{(210)}$ 在 $p > 7$ 上对全部 16 个除子 $q \mid 210$ 达到 `0/1` 精确零误差（而乘性 $r_2(N; f_{\mathrm{notwin}}^{(Q_0)}) = (1 + O(\frac{\log\log N}{\log N})) r_2(N; \mathbb{P})$ 需以 $r_2(N; \mathbb{P}) \gg r_2^{\mathrm{HL}}(N)$ 为前提），但它在 $q \nmid 210$ 上反比原集漏偏约 `1.7x`，粗糙补偿权 `f_rough(19)` 亦在 $q \ge 23$ 上反漏 `2.4x–5.6x`。其根源是下述无条件壁垒：

**定理 2.1（无条件加性重权 BV 禁行定理）。**
设 $f = \mathbf{1}_{\mathbb{P}_{\mathrm{notwin}}} + g$ 为支撑于 $\mathbb{P}_{\mathrm{notwin}}$ 的**任意**有界加性重权（$0 \le g \le C$），且总质量满足 $\sum_{p \le x} f(p) = \pi(x) + o(\pi_2(x))$。对全部奇素数 $3 \le q \le \sqrt{x + 2}$ 在可容许类 $a \equiv -2 \pmod q$ 上交换求和顺序，因每个奇合数 $p + 2 \le x + 2$ 均有 $\omega_{\le \sqrt{x+2}}(p + 2) \ge 1$ 而素数 $p + 2 > \sqrt{x + 2}$ 计零，得精确恒等式与无条件下界：
$$\sum_{3 \le q \le \sqrt{x + 2}} \max_{(a, q) = 1} |E_f(x; q, a)| \;\ge\; \sum_{3 \le q \le \sqrt{x + 2}} E_f(x; q, -2) \;=\; \sum_{p \in \mathbb{P}_{\mathrm{notwin}}} g(p)\,\omega_{\le \sqrt{x+2}}(p + 2) - \sum_{\substack{p \in \mathcal{T}\\ p + 2 \le \sqrt{x+2}}} 1 \;\ge\; \pi_2(x) - O(\sqrt{x}).$$
即使截断至 $q \le Q = x^{1/2}/(\log x)^B$ 亦仅损失 $O_C\bigl(\frac{x\log\log x}{(\log x)^3}\bigr) = o(\pi_2(x))$。因此**任何有界加性重权（包括任意 $\eta < 1/2$ 的 $f_{\mathrm{notwin}}^{(x^\eta)}$）均不可能满足完整 $\mathcal{V}_{1/2}$（$A > 2$）**；要恢复 $\mathcal{V}_{1/2}$ 必须在高奇数 $\Omega(p + 2)$ 非孪生素数上取 $f(p) < 1$（如 $1 + \lambda(p + 2)$）。在 $x = 10^5$（$p > 7$，$\pi_2 = 1222$，$q \le 316$）实测下界 `1204`：`f_unif` 为 `2500.0`，`f_ap210` 为 `1832.5`，`f_rough(19)` 为 `1632.5`（仅 $q \in [23, 316]$ 即达 `1634.5 >= 1222`）。

### 2.3 $(m, k)$-二分 Maynard–Tao 奇偶锁与加权坍塌

**定理 2.2（二分 Maynard–Tao 奇偶壁垒 $f_{\mathrm{bip}}$）。**
对任意 $m, k \ge 1$，在 $\mathrm{PD}(1)^m \times \mathrm{PD}(1)^k$ 上定义非负密度
$$f_{\mathrm{bip}}(\mathbf{x}_1,\dots,\mathbf{x}_m;\, \mathbf{y}_1,\dots,\mathbf{y}_k) := \frac{1}{2}\!\left[\prod_{i=1}^m (1 + \lambda(\mathbf{x}_i)) \prod_{j=1}^k (1 - \lambda(\mathbf{y}_j)) + \prod_{i=1}^m (1 - \lambda(\mathbf{x}_i)) \prod_{j=1}^k (1 + \lambda(\mathbf{y}_j))\right] \in \{0,\, 2^{m+k-1}\}.$$
则在所有跨边素数对（$A_i = B_j = P_1$）上 $f_{\mathrm{bip}} \equiv 0$；对一切 $\theta < 1$ 精确满足全部联合除子约束与全部 $m + k$ 个单素数 Maynard–Tao 积分（$= 1$），且将同侧 $r$-元组素数放大 $2^{r-1}$ 倍。更强地，在 $\mathrm{supp}(f_{\mathrm{bip}})$ 上逐点满足“全 $A_i$ 非素或全 $B_j$ 非素”，故对**任意**非负权重 $\alpha_i, \beta_j \ge 0$ 与 $\theta < 1$ 恒有
$$\sum_{i=1}^m \alpha_i J_i^{(A)} + \sum_{j=1}^k \beta_j J_j^{(B)} \;\le\; \max\!\left(\sum_{i=1}^m \alpha_i,\; \sum_{j=1}^k \beta_j\right) I,$$
彻底排除加权非对称二分 Maynard–Tao 推导出有界距离或固定 $N$ 哥德巴赫的可能。离线脚本在 $\mathrm{Ewens}(4)$ 的 `(2,2)`、`(1,3)` 及 $\mathrm{Ewens}(5)$ 的 `(2,1)` 上以 `0/1` 精确有理算术全部认证。

---

## 三、Heath-Brown $\delta$-断层 $\chi_M$-锁及经反审修正的边界

对支撑在 $(\alpha, 1)$ 的非负权 $w$ 与 $C_Q := \sum_{d=1}^Q w(d/Q)$，离散 Heath-Brown $\delta$-恒等式 $\mathbf{1}_{m=0} = \frac{1}{C_Q}\sum_{q=1}^Q c_q(m) H_Q(q, m)$ 对全部 $|m| < \alpha Q^2$ 精确成立（经典 $\alpha = 1/2$ 实际精确至 $|m| \le Q(Q + 1)/2$，在 $(Q+1)(\lfloor Q/2\rfloor + 1)$ 首破），从而给出零误差模数切片 $r_f(N) = \sum_{q=1}^Q \Delta_f(N; q)$。记 Dirac 脉冲响应权 $p_Q(q) := \frac{\phi(q)}{C_Q}\sum_{k \le Q/q}\frac{w(kq/Q)}{kq}$（$\sum_{q=1}^Q p_Q(q) \equiv 1$）。敌对反审锁定了四条必须严格遵守的边界：

1. **`6/\pi^2` 严格限于 $\mathrm{supp}(w) \subset [1/2, 1]$ 且仅适用于 Dirac-尖峰敌手：**
   - $k = 1$ 壳总质量恒为 $\frac{6}{\pi^2} \approx 0.6079$，但落入顶八度 $(Q/2, Q]$ 的比例为 $\frac{6}{\pi^2}\frac{\int_{\max(\alpha, 1/2)}^1 w}{\int_\alpha^1 w}$——仅当 $\mathrm{supp}(w) \subset [1/2, 1]$ 才等于 $\frac{6}{\pi^2}$（$\alpha = 0.05$ 时降至 `0.3334`，$\alpha = 0.25$ 时为 `0.4798`）。
   - **证伪“全体保 AP 敌手均服从 $6/\pi^2$”：** 仅当 $m \neq 0$ 卷积差可忽略（Dirac-尖峰敌手，如 `f_flip` 或超-$Q$ 锁 $M > Q$）时 $\frac{\Delta_{\mathrm{adv}} - \Delta_{\mathrm{TRUE}}}{-r_{\mathrm{TRUE}}}$ 才逼近 $p_Q(q)$（$N = 16384$ 处 `f_flip` 给 `+0.6323`，超-$Q$ `Lock_M` [$M = 8191$] 给 `+0.6114`）。反例：次-$Q$ 保 AP 导子锁 $f_M = (1 + \chi_M)\mathbf{1}_{\mathbb{P}\setminus\{M\}}$ 在 $N = 2kM$（$M \le Q$）满足全部 $q < M$ 的 GRH / AP，但 $m = 2tM$ 脉冲梳将反质量坍缩到 $M\mathbb{Z}$，彻底击碎 $\frac{6}{\pi^2}$：$M = 43$（$N = 16340$）顶八度为 **`-0.1895`**，$M = 31$（$N = 16368$）为 **`+0.0040`**，$M = 131$（$N = 16244$）高达 **`+1.8373`**。
2. **`A_dark` 相干泄漏从 `3/\pi^2` 精确修正为 `51/(16\pi^2)`：**
   - 对随机删对素数的 `A_dark_del` 与半素数补位 `A_dark_bal`，展开 $\Delta_{\mathrm{adv}} - \Delta_{\mathrm{TRUE}} = -2\Delta_{\mathbb{P}, D} + \Delta_{D, D} + \cdots$ 不可省略二次自卷积 $+\Delta_{D, D}$。其 Dirichlet 级数 $G_N(s) \sim c_N \zeta(s+1)^2$ 的精确 Euler 积留数满足 **$c_N \equiv 1/\mathfrak{S}(N)$**，在 $Q_0 = Q/2$ 处产生 $+\frac{1}{32} r_{\mathrm{TRUE}}(N)$ 光滑泄漏（因 $r_{D, D}(N) = 0$ 而附带 $-\frac{1}{32} p_Q(q)$ 补偿脉冲），从而将顶八度渐近极限从 $\frac{3}{\pi^2} \approx 0.3040$ 修正为
     $$\left(\frac{1}{2} + \frac{1}{32}\right)\frac{6}{\pi^2} \;=\; \frac{51}{16\pi^2} \;\approx\; 0.3230$$
     （$N = 16384$ 实测 $+\Delta_{D, D}(q \le Q/2) = +0.0480$，`A_dark_bal = 0.3401`、`A_dark_del = 0.2941`）；唯有将删点限于半区间 $[N/2, N)$ 的 `A_del` 因 $(\mathbf{1}_D * \mathbf{1}_D)(N) = 0$ 才保持 $\frac{3}{\pi^2}$ 渐近极限。
3. **已证 $\mathrm{GL}(1)$-GRH 边界壳定位的 $O(Q^{-2})$ 证明救援：**
   - 在已证 $\mathrm{GL}(1)$-GRH 下，任意 GRH 相容零哥德巴赫敌手的 100% 反质量必集中于对偶长度 1 的边界壳 $q \in [\sqrt{2N}/(\log N)^{2+\varepsilon}, \sqrt{2N}]$。但不能仅用粗尾界 $|K_Q(q, \beta)| \ll_A (1 + qQ|\beta|)^{-A} + (q/Q)^A$（在 $q = Q/(\log N)^3$ 处 $(q/Q)^A N\log N$ 超过 $N(\log N)^2/(qQ)$ 达 $N/(\log N)^{3A+4}$）。必须在 $|m| = Q^2/2$ 边界作一次分部求和，升级为
     $$|K_Q(q, \beta)| \;\ll_A\; \frac{1}{(1 + qQ\|\beta\|)^A} + \left(\frac{q}{Q}\right)^A \frac{1}{1 + Q^2\|\beta\|}$$
     （脚本验证 $|H(q, Q^2/2)| / C_Q = O(Q^{-2})$ 在 $Q = 80, 160, 320$ 缩放漂移 $< 2\%$），再用二进 Gallagher 引理将尾积分压至 $O_A((q/Q)^A (\log N)^3) \ll \frac{N(\log N)^2}{qQ}$。累积主弧误差亦须补全主导交叉项 $O\bigl(N(\log N)(Q_0/Q)^{1/2}\bigr)$ 及奇异级数尾部的 $\tau(N)\log\log N$ 因子（素数阶乘 $N = 30030, Q_0 = 250$ 处尾和为 `32.85 / Q_0`）。
4. **`Type-II × Type-II` 无条件 $\chi_M$-锁与 `1+1+1` 基准修正：**
   - 对平衡二型×二型 $\mathcal{B}_{\mathrm{II}\times\mathrm{II}}(N) = \sum_{m_1 n_1 + m_2 n_2 = N} \alpha(m_1)\beta(n_1)\gamma(m_2)\delta(n_2)$（$m_i, n_i \asymp N^{1/2}$），8 条标准后 $\delta$ 路径全部无幂节省（包括单变元 CS + Poisson + 满 Linnik–Selberg：未展开 $S_2$ 恰卡 $N^1$，展开 $S_2$ 退化至 $N^{11/8}$）。对照组中，已证 GRH 下三元 `1+1+1` 的 $L^\infty(\mathfrak{m})\cdot L^2$ 界为 $N^{3/4}\cdot N = N^{7/4}$（相对主项 $N^2$ 归一化指数为 **`3/4`**、节省 **`+1/4`**，非 `1/2`）。
   - **无条件 $\chi_M$-锁定理：** 在 $N = 2M$（$M \equiv 3 \pmod 4$ 素数）的平衡二进盒 $[0.5\sqrt{N}, \sqrt{N}]$ 上取 $\alpha = \beta = \gamma = \delta = \chi_M$（或 $\chi_M\mathbf{1}_{\mathbb{P}}$），素数 $M = N/2 > Q = \lceil\sqrt{2N}\rceil + 2$ 永不整除 $q$ 或 $q_1 q_2$，却对所有解恒有 $\chi_M(m_1 n_1)\chi_M(m_2 n_2) = \chi_M(-1) = -1$，给出**精确 `-1.000000`** 零抵消（已在 $N = 16382, 32726$ 精确验证），永久封死一切序列盲 Kloosterman / Linnik–Selberg / $\mathrm{GL}(2)$ GRH 路线。（边界说明：该见证依赖 $N$ 含大素因子 $M \equiv 3 \pmod 4$，不适用于 $N = 2^k$；子盒 $[1, \sqrt{N}]$ 上的 $U^s$ [$s \ge 3$] 位于 Deligne 对数临界线上，而全区间 $[1, N]$ 的 $U^s$ 及子盒 $U^2$ 均无条件成立。）

---

## 四、适用边界汇总与离线复算清单

| 壁垒对象 | 严格适用边界与反审修订要点 | 对应离线核验模块 |
| :--- | :--- | :--- |
| Harman 临界 $\delta_0 \in [0.0280, 0.0535]$ | 半开平台 $[1/2-\delta_0, 1/2+\delta_0)$；$P_3 + P_5^{\mathrm{core}}$ 零空隙破 BHP `0.0250`；线性粉碎需多重集 $\binom{\pi'}{D}$ 与规范部正则化 | `[1A]`–`[1C]` |
| 短区间 vs. 固定 $N$ 的 $L^1$ 鸿沟 | $a_m = m^{i t_0}, b_k = k^{i t_0}$ 证伪无限制短区间二型；Vaughan 6 行次弧 $\frac{1}{4\pi^2} N^{1/2}$ + 移位素数 $\chi_M$-锁（`-1.000000`） | `[1D]` |
| 双向孪生/Polignac vs. 固定 $N$ 分离 | 循环旋转精确门槛 $N \ge 86$；穿孔 `Lock_M` 精确 $z \le \frac{1}{5}\log M\log\log M$（$M^{o(1)}$）；$\mathbb{P}_{\mathrm{notwin}}$ 模 3 下界 $N = 14$ 与 $2^{-\mathbf{1}_{3\mid N}}$；加性重权 BV 禁行 $\ge \pi_2(x) - O(\sqrt{x})$；加权二分 $f_{\mathrm{bip}}$ 坍塌 | `[2A]`–`[2D]` |
| Heath-Brown $\delta$-断层与 `Type-II × Type-II` | `6/\pi^2` 限于 $\mathrm{supp}(w) \subset [1/2, 1]$ 及 Dirac-尖峰敌手（次-$Q$ 锁击碎之）；`A_dark` 修正为 `51/(16\pi^2)`；边界壳 $O(Q^{-2})$ 救援；`1+1+1` 修正为 `3/4`；平衡盒 $\chi_M$-锁精确 `-1.000000` | `[3A]`–`[3D]` |
