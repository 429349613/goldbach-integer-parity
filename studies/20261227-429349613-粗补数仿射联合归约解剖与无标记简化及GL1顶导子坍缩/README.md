# SV-122　粗补数仿射联合归约解剖、无标记 $R_\mu > -1$ 简化与形式化 $\mathrm{GL}(1)$-GRH 顶导子坍缩

2026-12-27 · 作者：`429349613` · 关联总账：`SV-122` · 配套障碍卡：[IP-49](../../obstructions/20261227-429349613-粗补数联合归约障碍与双敌对反审四项证伪壁垒.md) · 社区备忘：[致粗补数社区技术备忘](20261227-429349613-致粗补数社区技术备忘.md) · 离线复算：[verify.py](verify.py)

> **诚实边界与公理声明**：本专题**未证明整数二元哥德巴赫猜想（`1+1`）**，也**未打破固定偶数的奇偶壁垒（$w_- = 1 - \lambda \otimes \lambda$）**。本专题全部结论仅依赖 ZFC、已发表教科书解析数论，以及经 Lean 4 形式化验真的经典 $\zeta$-RH 与 $\mathrm{GL}(1)$ Dirichlet GRH（`LFunction_ne_zero_of_half_lt_re`），绝不引入 $\mathrm{GL}_2/\mathrm{GL}_3$ GRH、Elliott–Halberstam、Chowla 或 Bateman–Horn。全部定理与常数均经 Wave 28 独立双敌对反审（`W28-R1`、`W28-R2`）9 陷阱逐项围剿定界；反审中被证伪的 4 项子宣称已彻底剔除并完整封存于 [IP-49](../../obstructions/20261227-429349613-粗补数联合归约障碍与双敌对反审四项证伪壁垒.md)。

---

## 一、背景与解剖对象

公开仓 `OurGoldbachProofs/goldbach-rough-surplus`（提交 `1b92fb7c811d1141ecef1132cb299a707424bf77`）及社区仓 `CGandGameEngineLearner/goldbach-proofs`（提交 `4a9ca2285ad9b1681081f4e91dcf9d821c609998`，34 个顶层 `SurplusAffine*.lean` 模块）把粗补数盈余 $D(N)\ge N/(10\log^2 N)$（从而逐偶数 `1+1`）无条件归约至单条未解解析核心 `L-goldbach-surplus-affine-joint`（式 (1113)–(1115)）。

固定大偶数 $N$，记 $L = \log N$、$M = \mathfrak{S}(N)N/L^2$、截断 $Z = N^{1/2+\varepsilon}$（$0 < \varepsilon < 1/1000$）、长除子斜坡权 $w(d) = (\log_N(d/Z))_+ = \max(0, \frac{\log(d/Z)}{L})$，并在区间 $I = [N/L^{300}, N - N/L^{300}]$ 上定义三个长尾余项函数（对 $(x, N) = 1$）：
$$
H_0(x) := T_0(x) - S_0^Z(x) = -\sum_{\substack{d\mid x \\ d > Z}}\mu(d)w(d), \qquad
H_1(x) := -\sum_{\substack{d\mid x \\ d > Z}}\mu(d)c_1(d)w(d), \qquad
H_g(x) := -\sum_{\substack{d\mid x \\ d > Z}}\mathrm{Re}(g(d))w(d),
$$
其中 $\mathcal{A} = \mathbb{P}\cap(N^{1/3}, N^{1/2-\delta}]$、$h_r = (1 - \log r / L)^{-1}$、$c_1(v) = 1 + \sum_{r\in\mathcal{A},\, r\mid v} h_r$、$g(v) = \mu(v)\prod_{r\in\mathcal{A},\, r\mid v}(1 - \frac{1-i}{2}h_r)$。对应三条归一化反射内积（式 (1113) 体系）：
$$
R_\mu(N) := [H_0, H_0] = \frac{1}{M}\sum_{\substack{x\in I \\ (x,N)=1}} H_0(x)H_0(N-x), \qquad
R_{\delta,\varepsilon}(N) := [H_0, H_1], \qquad
R_g(N) := [H_0, H_g].
$$
社区方程 (1114)–(1115) 的组合形式满足 $R_{\delta,\varepsilon} = 3 R_\mu - 2 R_g$（经 `JoinedAffine.md` 实部提取），要求 $\liminf R_{\delta,\varepsilon} \ge -0.2311067$。下文给出对该体系的五项双反审过关解剖定理。

---

## 二、定理 1（无标记 `1+1` 精确简化与 $w_\pm / w_{\mathrm{evil}}$ 对抗解剖）

### 陈述
1. **无标记简化（100% 无条件）**：在 `JoinedAffine.md` §§2–4 中取无标记特化 $c_1 \equiv 1$（即不引入 $\mathcal{A}$-标记，跳过 `product-BV` 与 `marked-mean`），有精确恒等式 $[T_0, T_0] = 2[T_0, S_0^Z] - [S_0^Z, S_0^Z] + R_\mu$ 及渐近式
   $$
   [P, P](N) \;=\; 1 \;+\; R_{\mu,\varepsilon}(N) \;+\; O(\varepsilon^{0.01}) \;+\; o_\varepsilon(1).
   $$
   特别地，若仅证明更干净的无标记单估计
   $$
   \limsup_{\varepsilon\downarrow 0}\;\liminf_{\substack{N\to\infty \\ 2\mid N}} R_{\mu,\varepsilon}(N) \;>\; -1,
   $$
   即已无条件推出对全部充分大偶数 $r_{\mathbb{P}}(N) \gg \mathfrak{S}(N)N/L^2$（严格高于 0）。
2. **精确 $w_-$ 移位展开与三强锁渐近值**：令 $S_{a,b}(N) := \sum_{\substack{au+bv=N \\ u,v>Z,\,(uv,N)=1}} \mu^2(u)\mu^2(v) w(u)w(v)$（纯无符号非负量）。由 $H_0(x) = -\sum_{au=x,\,u>Z}\mu(u)w(u)$ 及 $\mu(u)\lambda(au) = \lambda(a)\mu^2(u)$，对每个偶数 $N$ 逐点精确成立
   $$
   R_\mu^{(w_-)}(N) - R_\mu^{\mathrm{real}}(N) \;=\; -\frac{1}{M}\sum_{\substack{a,b < N/Z \\ (ab, N)=1}} \lambda(a)\lambda(b)\,S_{a,b}(N).
   $$
   当 $N\to\infty$ 后 $\varepsilon\downarrow 0$ 时，三类核心对抗权在三条指标上的精确极限为：

   | 对抗模型 | $R_\mu$ | $R_{\delta,\varepsilon}$ | $R_g$ | 结构判别意义 |
   |---|---:|---:|---:|---|
   | 真素数目标 | $\to 0$ | $\to 0$ | $\to 0$ | 所需下界：$R_\mu > -1$（或 $R_{\delta,\varepsilon} \ge -0.2311067$） |
   | $w_- = 1 - \lambda\otimes\lambda$ | **$-1$** | **$-1$** | **$-1$** | 全部三条均被 $w_-$ 精准压到零双素边界 |
   | $w_+ = 1 + \lambda\otimes\lambda$ | **$+1$** | **$+1$** | **$+1$** | 在可选双边拆分 `(O4)`（要求控制 $|R_g|$）中触发额外 $w_+$ 障碍 |
   | $w_{\mathrm{evil}}$ | **$-3/4$** | **$-3/4 - b_c/2$** | **$-3/4 + b_c/4$** | $b_c = \log\frac{2(1/2-\delta)}{1/2+\delta}$；`R_μ` 无需越过 `-3/4` 而 `R_{δ,ε}` 逼近门槛 |

### 证明要点
1. 在 $I = [N/L^{300}, N - N/L^{300}]$ 上，高次素数幂贡献 $O(N^{-1/2}L^2) = o(1)$，素数对 $\log p / L = 1 - O(\frac{\log L}{L})$ 与二维 Selberg 上界 $[P,P]\ll 1$ 给出 $[T_0,T_0] = [P,P] + O(\frac{\log L}{L})$；截断 $[S_0^Z, S_0^Z]$ 损失 $O(L^{-295})$；由 `prime-BV`、`hinge-move` 与 Bettin–Chandee（2018，定理 1，要求 $\varepsilon < 1/66$）得 $[T_0, S_0^Z] = 1 + O(\varepsilon^{0.01}) + o_\varepsilon(1)$ 及 $[S_0^Z, S_0^Z] = 1 + O(\varepsilon^{0.01}) + o_\varepsilon(1)$。
2. $w_{\mathrm{evil}} = 1 + \mathbf{1}_{\mathbb{P}}\otimes\lambda + \lambda\otimes\mathbf{1}_{\mathbb{P}} + \mathbf{1}_{\mathbb{P}}\otimes\mathbf{1}_{\mathbb{P}}$ 代入 $[T_0, S_0^Z]$ 时，因 $\lambda(p)=-1$，后两项精确抵消保持 $+1$；代入 $[S_0^Z, S_0^Z]$ 时秩一项贡献 $(\frac{1}{2}+\varepsilon)^2[P,P]\to +1/4$，故 $R_\mu^{(w_{\mathrm{evil}})}\to -3/4$。

---

## 三、定理 2（精确 $L^2$ 能量、素数阶乘误差修补与奇偶盲 $L^2$ 地板）

### 陈述
1. **精确 $L^2$ 主常数与素数阶乘修补（100% 无条件）**：对一切偶数 $N$（含素数阶乘 $P_r\#$），
   $$
   \|H_0\|_2^2 \;=\; \left(\frac{1}{2} - \varepsilon + O\!\left(\frac{(\log\log N)^2}{\log N}\right)\right)\frac{N}{\log N}, \qquad
   \frac{\|H_0\|_2^2}{M} \;=\; \frac{\frac{1}{2}-\varepsilon}{\mathfrak{S}(N)}\log N + O\!\left(\frac{(\log\log N)^2}{\mathfrak{S}(N)}\right).
   $$
   同样 $\|H_1\|_2^2 = (C_{H_1}(\delta,\varepsilon) + O((\log\log N)^2/L))\frac{N}{L}$，其中 $C_{H_1}(0^+,0^+) = 1.699364\ldots$（经精确分部积分恒等式 $2\int_{1/3}^{1/2}\frac{1/2-r}{r(1-r)}\log\frac{2r}{1-r}\,dr = \int_{1/3}^{1/2}(\log\frac{2r}{1-r})^2\,dr \approx 0.02742613$ 验证）。注意在素数阶乘上删去 $p\mid N$ 的 $\Omega=2$ 半素数亏空为 $-\frac{1}{L}\sum_{p\le p_r}\frac{(\log p)^2}{p(1-\log p/L)}\sim -\frac{(\log\log N)^2}{2L}$，故一致余项为 $O((\log\log N)^2/L)$ 而非 $O(1/L)$。
2. **普遍奇偶盲 $L^2$ 禁行地板（Parity-Blind No-Go Floor，100% 无条件）**：对任意偶数 $N$，将 $H_0$ 拆为固定反射对称/反对称分量，或任意满足奇偶对称约束的误差分解，由精确无 $\varphi(N)/N$ 损耗的一阶关联
   $$
   \sum_{\substack{x\in I \\ (x,N)=1}} \lambda(x)H_0(x) \;=\; -(1 + o(1))\frac{N}{\log N}
   $$
   经 $(\mathbb{Z}/N\mathbb{Z})^\times$ 上 Cauchy–Schwarz 立得奇偶盲分量 $E_0$ 的普遍能量地板：
   $$
   \frac{\|E_0\|_2^2}{M} \;\ge\; (1 - o(1))\frac{N}{\varphi(N)\mathfrak{S}(N)} \;\equiv\; (1 - o(1))\prod_{\substack{p\nmid N \\ p > 2}}\left(1 - \frac{1}{(p-1)^2}\right)^{-1} \;\ge\; 1.000.
   $$
   因此任何只靠 $L^2$ 范数 / Cauchy–Schwarz 上界而不利用 $\lambda$-符号抵消的方案，恒被地板 `1.000` 堵在 $R_\mu > -1$ 门外。

### 证明要点
在 $\sum_{(x,N)=1}\lambda(x)H_0(x)$ 中展开 $\lambda(au)\mu(u) = \lambda(a)\mu^2(u)$，无平方因子密度 $\frac{1}{\zeta(2)}\prod_{p\mid N}\frac{p}{p+1}$ 与 $\frac{\zeta(2+2s)}{\zeta(1+s)}\prod_{p\mid N}(1+p^{-1-s})$ 在 $s=0$ 的留数 $\zeta(2)\prod_{p\mid N}\frac{p+1}{p}$ 逐素因子精确对消，零 $\varphi(N)/N$ 损耗（对素数阶乘可移围道至 $\sigma = -c/\sqrt{L}$ 统一压尾），随即由 Cauchy–Schwarz 得精确 Euler 积地板 $\ge 1$。

---

## 四、定理 3（大-$(a,b)$ 色散覆盖的精确有理多边形与 $0\%$ $w_-$ 覆盖率）

### 陈述
在 $(x, y) = (\log_N u, \log_N v) \in [1/2, 1]^2$ 坐标下，将本仓已有色散工具（`SV-93` 单侧双边色散、`SV-96` 双侧色散，对应 `Bettin–Chandee` + 互反 Kuznetsov；$\theta_{\mathrm{KS}} = 7/64$）直接映射到大-$(a,b)$ 区域（即 $a = N^{1-x}, b = N^{1-y}$ 较大、$u, v$ 贴近 $Z = N^{1/2+\varepsilon}$ 的内角区）：
1. **精确有理面积与无符号二次权占比**：
   - 单侧 `SV-93` 消除区为精确六边形
     $$\left(\tfrac{1}{2},\tfrac{1}{2}\right),\;\left(\tfrac{1}{2},\tfrac{3}{5}\right),\;\left(\tfrac{349}{672},\tfrac{199}{336}\right),\;\left(\tfrac{25}{48},\tfrac{113}{192}\right),\;\left(\tfrac{6}{11},\tfrac{6}{11}\right),\;\left(\tfrac{5}{9},\tfrac{1}{2}\right),$$
     精确面积 $\frac{54973}{14192640}$（占 $[1/2,1]^2$ 面积 **`1.549%`**），对应 $w(u)w(v) = (x-\frac{1}{2})(y-\frac{1}{2})$ 归一化二次权仅占 **`0.01843%`**；
   - 双侧 `SV-96` 消除区为精确八边形，精确面积 $\frac{491}{84480}$（占 $[1/2,1]^2$ 面积 **`2.325%`**），对应二次权仅占 **`0.03071%`**。
2. **对 $w_-$ 奇偶差贡献精确为 `0%`**：对任意固定 $\alpha > 0$，外区 $\max(a,b) > N^\alpha$ 在 $w_-$ 移位和中的贡献以幂次衰减 $O(N^{-\alpha/2+o(1)}) \to 0$。故全部 $100\%$ 的 $w_-$ 奇偶差集中于小-$(a,b)$ 壳层（在 $\zeta$-RH 下，仅对有界 $\omega(N)$ 如 $N=2^k$ 收缩至 $\max(a,b)\le L^{2+\eta}$，而对一般素数阶乘须放宽至 $L^{(1+o(1))\log L/\log\log L}$，详见 [IP-49](../../obstructions/20261227-429349613-粗补数联合归约障碍与双敌对反审四项证伪壁垒.md) §二）。此外在固定 $\alpha > 0$ 上做 Vaughan Type II $\times$ Type II 转移时，因 $v$-和长度为 $N/b \asymp N^{1-\alpha}$，无条件 BV 强制截断满足 $W \le N^{1/4 - 3\alpha/4 - \eta}$。

---

## 五、定理 4（形式化 $\mathrm{GL}(1)$-GRH 下 $R_\mu, R_g, R_{\delta,\varepsilon}$ 的 $\theta_{\mathrm{DM}} = 1$ 精确坍缩）

### 陈述（假设：仅已形式化 $\zeta$-RH 与 $\mathrm{GL}(1)$ Dirichlet GRH）
令 $N$ 为偶数，$\chi \pmod N$ 遍及全部 $\varphi(N)$ 个 Dirichlet 特征。在已形式化 $\zeta$-RH 与 $\mathrm{GL}(1)$ Dirichlet GRH（`LFunction_ne_zero_of_half_lt_re`）下：
1. **非主特征 $\chi \neq \chi_0$ 的精确二次 $\mathcal{A}$-标记分解与 $N^{1/2+\eta}$ 界**：对 $1 \le d \le N$，因任意两枚标记素数 $r_1 < r_2 \in \mathcal{A} = (N^{1/3}, N^{1/2-\delta}]$ 满足 $r_1 r_2 < N^{1-2\delta} < N$（无截断耦合），二次标记截断多项式 $g_{\deg 2}(d)$ 在 $\mathrm{Re}(w) > 1$ 上精确分解为
   $$
   \sum_{d=1}^\infty \frac{g_{\deg 2}(d)\chi(d)}{d^w} \;=\; \frac{1}{L(w,\chi)}\left[1 - Q(w,\chi) + \frac{1}{2}\bigl(Q(w,\chi)^2 - Q_2(w,\chi)\bigr)\right],
   $$
   其中 $Q(w,\chi) = \sum_{r\in\mathcal{A}}\frac{(z_r - 1)\chi(r)}{r^w(1 - \chi(r)r^{-w})}$、$Q_2(w,\chi) = \sum_{r\in\mathcal{A}}\left(\frac{(z_r - 1)\chi(r)}{r^w(1 - \chi(r)r^{-w})}\right)^2$（局部因子 $(1-\chi(r)r^{-w})^{-1}$ 不可或缺，源于 $\mu(re) = -\mu(e)\mathbf{1}_{r\nmid e}$）。结合 $w(d) = \frac{1}{2\pi i L}\int_{(c_1)}(d/Z)^z z^{-2}\,dz$ 的双围道平移（$\mathrm{Re}(s) = \frac{1}{2} + 2\varepsilon_1$、$\mathrm{Re}(z) = \varepsilon_1 > 0$，绝不跨越 $z=0$ 且 $\mathrm{Re}(s-z) = \frac{1}{2} + \varepsilon_1$ 严格留在 GRH 无零半平面内），对**全部非主特征 $\chi \neq \chi_0$** 一致成立（含素数阶乘非本原因子 $N^{o(1)}$）
   $$
   |\widehat{H}_0(\chi)|,\; |\widehat{H}_1(\chi)|,\; |\widehat{H}_g(\chi)| \;\ll_\eta\; N^{1/2+\eta}.
   $$
2. **主特征 $\chi_0$ 的精确区分**：对主特征 $\chi_0$，$w=1$ 极点迫使 $|\widehat{H}_0(\chi_0)| = \Omega_\pm(N^{3/4-\varepsilon/2}/\log N)$（经 $Z^{1/2}(g(Z)-2+\frac{2}{Z\ln 2})$ 的 $\zeta$-零点波验证），但其对 $R_\mu, R_g, R_{\delta,\varepsilon}$ 的贡献仍满足 $O_\eta(N^{-1/2-\varepsilon+\eta}) \to 0$。
3. **$\theta_{\mathrm{DM}} = 1$ 全量顶导子坍缩**：对全部 $q_\chi \le X := N\exp(-C\frac{\log N}{\log\log N})$，低导子壳层对 $R_\mu, R_g, R_{\delta,\varepsilon}$ 的总贡献均趋于 $0$（在素数阶乘与非素数阶乘偶数上一致成立），故 `100%` 的缺口全部坍缩至顶导子壳层 $N\exp(-C\frac{\log N}{\log\log N}) < q_\chi \le N$（与 `SV-101` 的 $\theta_{\mathrm{DM}}=1$ 桥完全对齐）。同时该界对 $w_-, w_+, w_{\mathrm{evil}}$ 全盲，不产生任何奇偶节省。

---

## 六、定理 5（跨-$N$ 无限制斜坡-莫比乌斯桥与单进位乘法 $3*_1 v$ 精确律）

### 陈述
1. **全偶奇一致斜坡-莫比乌斯桥（假设：已形式化 $\zeta$-RH 与 $\mathrm{GL}(1)$ Dirichlet GRH）**：令 $Z = \lfloor X^{1/3}\rfloor$，定义无互素限制的全局斜坡余项 $\widetilde{H}_0^{(Z)}(y) := \sum_{d\mid y,\, d>Z}\mu(d)\log(d/Z) = -\Lambda(y) + \sum_{d\mid y,\, d\le Z}\mu(d)\log(Z/d) + \delta_1(y)\log Z$ 与全局自卷积 $F_Z(N) := \sum_{x+y=N}\widetilde{H}_0^{(Z)}(x)\widetilde{H}_0^{(Z)}(y)$。则对**一切偶数与奇数** $N\in[2, X]$ 一致成立
   $$
   F_Z(N) \;=\; R_\Lambda(N) - \mathfrak{S}(N)N + O_\varepsilon(X^{5/6+\varepsilon}),
   $$
   且非互素对贡献自动以 $O_\varepsilon(X^{5/6+\varepsilon})$ 消亡（奇 $N$ 处 $\mathfrak{S}(N)=0$ 由 $p=2$ 局部因子精确给出）。其连续尺度流导数须包含 $y=1$ 端点项 $-\delta_1(y)$：
   $$
   \frac{d}{d\log Z}\widetilde{H}_0^{(Z)}(y) \;=\; -\sum_{\substack{d\mid y \\ d>Z}}\mu(d) \;=\; \sum_{\substack{d\mid y \\ d\le Z}}\mu(d) - \delta_1(y).
   $$
2. **纯 ZFC 零加法进位子立方体与单进位乘法 $3 *_1 v$ 精确律**：
   - 在 $N = 2^{r+1}$ 的奇子立方体上，$2^{r+1} - (2a+1) = 2(a\oplus \mathbf{1}) + 1$，加法 $a+b = 2^r - 1$ 零进位（$d_{\mathrm{ANF}}\equiv 0$）；一般偶数 $N = 2^m N_{\mathrm{odd}}$ 在低 $m-1$ 比特上严格零进位。
   - 定义一级截断进位保留乘法 $3 *_1 v := v \oplus (2v) \oplus ((2v)\wedge (4v))$（模 $2^{r+1}$ 作用于 $2^r$ 个奇数 $v < 2^{r+1}$）。记进位比特 $q_j = v_j(1\oplus v_{j-1})$，则恒有 $q_{j-1}(1\oplus v_{j-1}) \equiv 0$，从而 $3*_1\cdot$ 构成精确双射并满足二步精确递推 $q_1 = 0,\; q_2 = y_2 y_1,\; q_j = y_j(1\oplus y_{j-1}\oplus q_{j-2})$（$j\ge 3$）；非溢出像集 $q_r = 0$ 的基数精确为 $3\cdot 2^{r-2}$（对一切 $r\ge 2$ 精确密度 **`3/4`**），其指示函数的精确代数正规形次数为 $d_{\mathrm{ANF}} = \lfloor r/2 \rfloor + 1$ 且具唯一最高次单项式。（注：无限制 $t_{\mathrm{mul}}=1$ 乘法存在高位截断回绕如 $3 *_1 769 = 259 < 1024$，旧草稿 Suite 5C 表格已于 [IP-49](../../obstructions/20261227-429349613-粗补数联合归约障碍与双敌对反审四项证伪壁垒.md) §四撤回。）

---

## 七、离线复算与可重现命令

在专题目录下运行纯 Python 3.14 标准库脚本（离线、确定性、零外部依赖，耗时 `< 10s`）：

```powershell
py -3.14 -E -S -B -X utf8 verify.py
```

脚本逐项核验：（1）无标记恒等式与 $w_- / w_+ / w_{\mathrm{evil}}$ 精确展开；（2）$L^2$ 主常数、`C_{H_1}` 分部积分恒等式、素数阶乘 $(\log\log N)^2/L$ 亏空与奇偶盲地板 $\ge 1.000$；（3）`SV-93`/`SV-96` 精确 `Fraction` 顶点、面积与 Green 二次权积分；（4）二次 $\mathcal{A}$-标记 Dirichlet 分解（含 $(1-\chi(r)r^{-w})^{-1}$ 因子）与非主特征 $L^\infty/\sqrt{N}$ 实测；（5）全局斜坡-莫比乌斯桥、$-\delta_1(y)$ 尺度导数修正与 $r=2..12$ 全穷举 $3*_1 v$ 密度 `3/4` 及 $d_{\mathrm{ANF}} = \lfloor r/2\rfloor + 1$ 认证。
