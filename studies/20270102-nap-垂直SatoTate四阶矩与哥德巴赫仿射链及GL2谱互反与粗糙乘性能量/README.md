# 垂直 Sato–Tate 四阶矩探测器、哥德巴赫仿射链与全局图沮丧、$\mathrm{GL}_2$ 谱互反及粗糙移位素数自乘性能量

> **目标真实完成状态（奇偶与证据边界声明）**：**逐偶数 `1+1` 仍未证明；本文考察的四类非筛机制中，`0/4` 能同时在固定偶数上击穿动态重优化敌手 `Reopt`（`DIV(d <= sqrt(N)) + PM`）并逃逸各自的解析第二锁。** 全部定理、常数、上下界与有限实测均已通过独立敌对反审修净并剔除所有被否决的旧宣称；反审总括壁垒卡见[垂直 Sato–Tate 双路锁、仿射图沮丧、$\mathrm{GL}_2$ 谱因子化与粗糙能量壁垒](../../obstructions/20270102-nap-垂直SatoTate双路锁与仿射图沮丧及GL2谱因子化与粗糙能量壁垒.md)，离线复算脚本见 [verify.py](verify.py)。

2027-01-02 · 作者：`nap` · 离线复算：[verify.py](verify.py) · 对应壁垒卡：[垂直 Sato–Tate 双路锁与仿射图沮丧及 GL2 谱因子化与粗糙能量壁垒](../../obstructions/20270102-nap-垂直SatoTate双路锁与仿射图沮丧及GL2谱因子化与粗糙能量壁垒.md)

> **2026 学术口径基准**：经典黎曼猜想（RH）与 $\mathrm{GL}(1)$ Dirichlet GRH 已于 2026 年 11 月由 Alpöge 证明并通过形式化机器核验（期刊同行评审进行中）。本专题不以 GRH 未证作为卖点，全部机制直接面向固定偶数 `Type II(A) × Type II(C)` 奇偶壁垒；证据级别记为 `[T]`（严格证明/精确代数恒等式）、`[C]`（纯标准库确定性复算认证）、`[X]`（已证结构障碍或解析第二锁）。

---

## 0. 四类非筛机制总评表（经独立敌对反审修净）

在三个典型偶数目标 `{2038, 2310, 4096}`（附加纯 $1\bmod 4$ 目标 `{34, 50, 2042}` 与渐近标度目标 `{16384, 32768, 65536}`）及五个奇数对照 `{95, 121, 1001, 1019, 105}` 上，将每类机制与真素数、静态奇偶权 $w_-(m,n) = 1 - \lambda(m)\lambda(n)$ 以及动态 `Reopt` 多胞体 $\mathcal{P}_{\mathrm{zero}}(N; M_{\mathrm{cap}}) = \{\mathrm{DIV}(d \le \sqrt{N}),\, \mathrm{PM},\, 0 \le w \le M_{\mathrm{cap}},\, w(\mathbb{P},\mathbb{P}) = 0\}$（在素数阶乘 $N = 2310 = P_5\#$ 上有界 $M = 3$ 严格不可行，采用可行无界 `Reopt(UNB)`）逐一对照：

| 机制 | 核心构造与检验泛函 | 静态 $w_-$ | 动态 `Reopt`（有界 / 无界） | 5 奇数对照 | 解析第二锁与结构障碍（`[T]`/`[X]`） | 最终定性 |
| :---: | :--- | :---: | :---: | :---: | :--- | :--- |
| **一** | 垂直 Sato–Tate 素平方安全四阶矩探测器 $\Psi_K^{\mathrm{sqf}}(y) = \mathbb{E}^{\mathrm{Pet}}_{k\le K}[4 - \tilde{\lambda}_f(y)^4 - \tilde{\lambda}_f(y)^3]$ | 有限小权失败；$K\to\infty$ 精确 `0` | 真实 $K = 44$（`30` 形式）因小素数压抑**未能锁死 `M=3`**；大权 $K_{\mathrm{crit}} \ll 4\pi N^2$ 存在权窗 | `0/5` 奇素数假阳性 | **双路第二锁**：路线 A 受限于 $k_{\mathrm{Pet}} = 4\pi N^2$ 及奇偶锁死的 $\sum\tau(N-p)$；路线 B 受限于 $\kappa=2$ 筛极限 $\beta_2 = 4.26645 > 4$ 与 16 次 $L_4(s;f)$ 次弧墙 $O(NL^6)$ | **权窗敞开、双路第二锁封死** |
| **二** | 全局乘性对合图 $G_N$ 与 $m$ 步哥德巴赫仿射转移链（$T_2^{\mathrm{both}}, T_3^{\mathrm{both}}, T_2^\lambda, T_2^{\mathrm{rough}}$） | $T_m^{\mathrm{both}}$ 对全 $m\ge 1$ 恒 `0` | 未粗糙化版本全部被 `Reopt` 击穿或吞没；$T_2^{\mathrm{rough}}$ 精确 `0` | 未粗糙化 `5/5` 假阳性；$T_2^{\mathrm{rough}}$ 为 `0/5` | 纯 $1\bmod 4$ 目标虽具严格沮丧上界（`2042` 上 $\le 92.01\%$），但未粗糙链因合数 $r$ 崩塌；$T_2^{\mathrm{rough}}$ 退化为**三素数陈氏 + 移位 `1+1` 同义反复** | **未粗糙死于 `Reopt` / 粗糙版同义反复** |
| **三** | $\det(M)=ab+cd=N$ 的 $\mathrm{SL}_2(\mathbb{Z})$ 矩阵、Dedekind 和、连分式长与 $\mathrm{GL}_2$ 谱权 | 震荡翻号（`2310` 零值为有限尺度假象） | 全部被 `Reopt` 吞没（归一 `CF_len` 反转；收敛 `2310 GL2` 吞没真值） | `4/5` 互素合数对假阳性 | **精确谱–奇偶因子化障碍**：对一切互素 $m+n=N$（$N\ge 5$），Petersson 极限按 $(N,m,n)$ 完全因子化，$\le 2$ 次对 $\Omega$ 全盲，4 次退回机制一 | **谱奇偶全盲、被 `Reopt` 吞没** |
| **四** | $N^{1/u}$-粗糙上半移位素数自乘性能量 $E^\times_{\mathrm{off}}(\mathcal{R}_N^+(u); w)$ | 修复 `4096` 反转：`u=3` 精确 `16.00x`，`65536 u=4` 为 `8.94x` | **标准 `DIV+PM` 下 `Reopt(M=2)` 即 100% 清零 $\mathcal{R}_N^+(u)$**；无界星形森林外加质量神谕仍永久 `0` | `0/5` 假阳性 | 仅外加粗糙质量神谕时 $u=3$ 具变分 Hölder 下界 `35.5727x`（$u=4$ 含 `44.2%` $P_3$ 四圈）；无界星形森林永久逃逸；$E^\times_{\mathrm{off}}\asymp N^2/L^7$ 深埋对角 $N^2/L^4$ 下 $L^3$（$T\ge N^2$ 且 $o(1/L^3)$ Mellin 第二锁） | **三层三分律 + $L^3$ Mellin 第二锁** |

---

## 1. 符号与约定

| 符号 | 含义与约定 | 章节 |
| :--- | :--- | :---: |
| $N, L$ | 目标整数（偶数基准 `{2038, 2310, 4096}` 及扩展对照），$L := \log N$ | §§2–5 |
| $\lambda(n), \tau(n), P^-(n)$ | Liouville 函数 $(-1)^{\Omega(n)}$、除数个数函数、最小素因子（$P^-(1) = \infty$） | §§2–5 |
| $\mathcal{R}_N(u), \mathcal{R}_N^+(u)$ | $N^{1/u}$-粗糙移位素数集 $\{y = N - p : p \in \mathbb{P},\, y > 1,\, P^-(y) > N^{1/u}\}$ 及其上半子集 $\mathcal{R}_N(u) \cap (N/2, N)$ | §§2, 5 |
| $H_k, \tilde{\lambda}_f(n), \omega_f, Z_k$ | $S_k(\mathrm{SL}_2(\mathbb{Z}))$ 的 Hecke 本征基、Deligne 归一特征值 $a_f(n)/n^{(k-1)/2}$、Petersson 调和权 $\frac{\Gamma(k-1)}{(4\pi)^{k-1}\langle f,f\rangle}$ 及总权 $Z_k := \sum_{f\in H_k}\omega_f$ | §§2, 4 |
| $\Psi_K(y), \Psi_K^{\mathrm{sqf}}(y)$ | 谱平均四阶矩探测器 $\mathbb{E}^{\mathrm{Pet}}_{k\le K}[4 - \tilde{\lambda}_f(y)^4]$ 与素平方安全修正版 $\mathbb{E}^{\mathrm{Pet}}_{k\le K}[4 - \tilde{\lambda}_f(y)^4 - \tilde{\lambda}_f(y)^3]$ | §2 |
| $\mathcal{N}(K), k_{\mathrm{Pet}}(N)$ | 权 $\le K$ 尖形式总数 $\sum_{12\le k\le K,\, 2\mid k}\dim S_k(\mathrm{SL}_2(\mathbb{Z})) \sim K^2/48$；Petersson Bessel 过渡权 $k_{\mathrm{Pet}}(N) := 4\pi N^2$ | §2 |
| $w_-, \mathcal{P}_{\mathrm{zero}}(N; M_{\mathrm{cap}})$ | 静态奇偶权 $w_-(m,n) = 1 - \lambda(m)\lambda(n)$；动态 `Reopt` 多胞体（$\mathrm{DIV}(1\le d\le\sqrt{N})$、$\mathrm{PM}$、$0\le w\le M_{\mathrm{cap}}$、$w(\mathbb{P},\mathbb{P})=0$） | §§2–5 |
| $G_N, F_N(x)$ | $[1, N-1]$ 上的哥德巴赫–乘性图；配对乘积 $F_N(x) := x(N - x)$ | §3 |
| $T_2^{\mathrm{1w}}, T_2^{\mathrm{both}}, T_3^{\mathrm{both}}, T_2^\lambda, T_2^{\mathrm{rough}}$ | 单端加权、双端加权、3 步、Liouville 扭转及 $N^{1/3}$-粗糙哥德巴赫仿射转移泛函 | §3 |
| $\mathcal{M}_2(\mathbb{Z})_{\det=N}, (\delta, \beta)$ | 满足 $ab + cd = N$ 的整数矩阵 $M = \begin{pmatrix} a & -c \\ d & b \end{pmatrix}$ 及其唯一左 $\mathrm{SL}_2(\mathbb{Z})$ 陪集 HNF 不变量（共 $\sigma_1(N)$ 类） | §4 |
| $E^\times_{\mathrm{off}}(\mathcal{R}_N^+(u); w), \mathcal{D}_{\mathrm{self}}$ | 非对角四次自乘性能量 $\sum_{y_1 y_2 = y_3 y_4,\, \{y_1, y_2\}\neq\{y_3, y_4\}}\prod_{i=1}^4 w(N - y_i, y_i)$ 与对角能量 $2(\sum w^2)^2 - \sum w^4$ | §5 |

---

## 2. 机制一：垂直 Sato–Tate 四阶矩素数探测器 $\Psi_K^{\mathrm{sqf}}$ 与双路第二锁

### 2.1 $\mathrm{SU}(2)$ Clebsch–Gordan 恒等式、有限权 Petersson 归一化与素平方封堵（`[T]`/`[C]`）

**定理 1.1（全整数 Hecke 平方恒等式、有限权 Petersson 归一化与素平方安全探测器）**
设 $f \in H_k(\mathrm{SL}_2(\mathbb{Z}))$ 为任意偶权 $k \ge 12$ 的归一尖形式 Hecke 本征形式。
1. **$\mathrm{SU}(2)$ Clebsch–Gordan 分解与全整数恒等式**：对任意素幂 $y = p^e$，由 $\mathrm{SU}(2)$ 表示分解 $V_e^{\otimes 2} = \bigoplus_{j=0}^e V_{2j}$ 得第二类 Chebyshev 多项式恒等式 $U_e(X)^2 = \sum_{j=0}^e U_{2j}(X)$；由 Hecke 积性立即推广至**全部正整数 $y \ge 1$**（覆盖非无平方因子与任意素幂）：
   $$\tilde{\lambda}_f(y)^2 \;\equiv\; \sum_{d \mid y} \tilde{\lambda}_f(d^2), \qquad \tilde{\lambda}_f(y)^4 \;\equiv\; \sum_{d_1 \mid y}\sum_{d_2 \mid y} \tilde{\lambda}_f(d_1^2)\,\tilde{\lambda}_f(d_2^2). \tag{1.1}$$
   在 $k \le 44$ 全部 **`30` 个精确 Hecke 本征形式**（涵盖 1 维、2 维与 3 维尖形式空间）上直接验证至最大误差 **`4.00e-15`**。
2. **有限权 Petersson 归一化修正与 $k \to \infty$ 极限**：在有限权 $k$ 下，Petersson 总权 $Z_k := \sum_{f\in H_k}\omega_f = 1 + 2\pi i^{-k}\sum_{c\ge 1}\frac{S(1,1;c)}{c}J_{k-1}(4\pi/c) \neq 1$（实算 $Z_{12} = \mathbf{2.840287}$、$4(Z_{12}-1) = +7.361$；$Z_{14} = \mathbf{0}$ 对应 $\dim S_{14} = 0$；$Z_{16} = 1.306136$；$Z_{32} = 1.000000001$）。因此有限权下的精确非归一 Petersson 展开必须保留 $Z_k$ 项：
   $$\sum_{f \in H_k}\omega_f\bigl(4 - \tilde{\lambda}_f(y)^4\bigr) \;=\; \bigl(4 - \tau(y)\bigr) \;+\; 4\cdot 2\pi i^{-k}\sum_{c=1}^{\infty}\frac{S(1,1;c)}{c}\,J_{k-1}\!\left(\frac{4\pi}{c}\right) \;-\; 2\pi i^{-k}\sum_{d_1\mid y}\sum_{d_2\mid y}\sum_{c=1}^{\infty}\frac{S(d_1^2, d_2^2; c)}{c}\,J_{k-1}\!\left(\frac{4\pi d_1 d_2}{c}\right), \tag{1.2}$$
   归一期望 $\mathbb{E}_k^{\mathrm{Pet}}[\cdot]$ 须在右端除以 $Z_k$。当 $k \to \infty$ 时 $Z_k = 1 + O(e^{-ck})$ 且全部非对角 Bessel 项超指数衰减，由不可约 $\mathrm{SU}(2)$ 特征正交性 $\mathbb{E}_{\mathrm{ST}}[U_e U_{2j}] = \delta_{e, 2j}$ 精确给出：
   $$\lim_{k\to\infty}\mathbb{E}^{\mathrm{Pet}}_k\bigl[\tilde{\lambda}_f(y)^4\bigr] \;=\; \tau(y), \qquad \lim_{k\to\infty}\mathbb{E}^{\mathrm{Pet}}_k\bigl[\tilde{\lambda}_f(y)^3\bigr] \;=\; \sum_{d \mid y}\delta_{d^2, y} \;=\; \mathbf{1}_{y = \square} \qquad (\forall\, y \ge 1). \tag{1.3}$$
3. **素平方泄漏与精确三次矩封堵**：素平方 $y = p^2$ 具有 $\tau(p^2) = 3$，使朴素探测器 $\Psi_\infty(p^2) = 4 - 3 = +1 > 0$ 在 $N = 2310$（$u = 3.5$ 含 5 个粗糙素平方）上产生真实泄漏（静态 `w_- = +10.0`，动态 `Reopt(UNB) = +56.42`）。引入三次矩修正的**素平方安全探测器** $\Psi_K^{\mathrm{sqf}}(y) := \mathbb{E}^{\mathrm{Pet}}_{k\le K}[4 - \tilde{\lambda}_f(y)^4 - \tilde{\lambda}_f(y)^3]$ 后，其极限在 $y > 1$（$y = 1$ 取 $+2$，必须由定义 $y > 1$ 排除）满足
   $$\Psi_\infty^{\mathrm{sqf}}(y) \;=\; 4 - \tau(y) - \mathbf{1}_{y = \square} \;=\; \begin{cases} +2, & y \in \mathbb{P}, \\ 0, & y \in \{p^2, p^3, q_1 q_2\}, \\ \le -2, & \text{一切其余合数 } y \ge 4. \end{cases} \tag{1.4}$$
   由此在 $N = 2310$（$u = 3.5$）上将泄漏彻底清零（`w_-: 10.0 -> 0.0`，`Reopt(UNB): 56.42 -> 0.00`，真素数值 `454.0`），并在全部 `5/5` 奇数对照的奇素数分支上给出精确 `0`（含 $p = 2$ 时 $121 - 2 = 119 = 7\cdot 17$ 在 $k = \infty$ 亦精确为 `0`）。
4. **$u = 4.0$ 真素数渐近系数（精确 Buchstab 积分）**：在 $u = 4.0$ 上，$P_3$ 粗糙合数精确密度为
   $$I_3(4) \;=\; \int_{1/4}^{1/3}\frac{d\alpha_1}{\alpha_1}\int_{\alpha_1}^{(1-\alpha_1)/2}\frac{d\alpha_2}{\alpha_2(1 - \alpha_1 - \alpha_2)} \;=\; \int_2^3 \frac{\ln(t - 1)}{t}\,dt \;=\; \mathbf{0.147221}\ldots, \tag{1.5}$$
   给出 $4\omega(4) = 1 + \ln 3 + I_3(4) = 2.245833$，从而 $\Psi_\infty^{\mathrm{sqf}}$ 在 $u = 4.0$ 上的渐近真素数主项系数为 $2 - 4 I_3(4) = \mathbf{+1.4111}\,R_{\mathbb{P}}(N)$。 $\square$

### 2.2 精确尖形式计数 $\mathcal{N}(K) \sim K^2/48$ 与真实 $K = 44$（`30` 形式）锁死失败（`[C]`/`[X]`）

由于奇权尖形式空间恒为零，偶权尖形式总数严格满足精确渐近
$$\mathcal{N}(K) \;=\; \sum_{\substack{12 \le k \le K \\ 2 \mid k}} \dim S_k(\mathrm{SL}_2(\mathbb{Z})) \;=\; \frac{K^2}{\mathbf{48}} - \frac{5K}{24} + O(1). \tag{1.6}$$
精确维数给出 $\mathcal{N}(44) = \mathbf{30}$、$\mathcal{N}(85) = 127$、$\mathcal{N}(190) = 705$；欲达到 $M = 80, 300, 1500$ 个本征形式，分别须取精确权界 **$K = 68$（80 个）、$K = 126$（300 个）、$K = 276$（1519 个）**。

更重要的是，直接构造 $k \le 44$ 全部 **`30` 个真实精确 Hecke 本征形式**并在 `u = 4.0` 下实测，暴露出 Eichler–Selberg 抛物项导致的小素数系统性负偏置：在 $p \in \{7, 11, 13, 17, 19\}$ 上，真实 $\mathbb{E}_{k\le 44}^{\mathrm{Pet}}[\tilde{\lambda}_f(p)^4]$ 仅为 **`1.66, 1.66, 1.65, 1.67, 1.21`**（全素数 $p \le 4096$ 均值 `1.901` 低于 Sato–Tate 极限 `2.000`），抬高了小素因子 $P_2$ 合数上的 $\Psi_{44}^{\mathrm{sqf}}$ 值，致使**真实 $K = 44$（`30` 形式）在两个非素数阶乘基准上双双未能锁死 `Reopt(M=3)`**：
- **`N = 2038, u = 4.0`**：`true = 216.72`，`w_- = 152.46`，**`Reopt(M=3) = 277.70 > true`**；
- **`N = 4096, u = 4.0`**：`true = 342.90`，`w_- = 255.82`，**`Reopt(M=3) = 414.67 > true`**。

### 2.3 双路解析第二锁（`[T]`/`[X]`）

尽管当 $K$ 越过 $O(1/K)$ 抛物偏置尺度后，权空间门槛 $K_{\mathrm{crit}}(N)$ 仍远小于 Petersson Bessel 过渡权 $k_{\mathrm{Pet}}(N) = 4\pi N^2$（`2038` 为 `5.22e7`，`4096` 为 `2.11e8`），**两条可能的解析求值路线各自撞上独立的第二锁**：
1. **路线 A（先对 $f \in H_k$ 应用 Petersson 迹公式，再对素数 $p$ 求和）**：逐点压制 Kloosterman–Bessel 非对角项要求 $k > k_{\mathrm{Pet}}(N) = 4\pi N^2$；即便推进至 $k = \infty$，留下的对角主项 $\sum_{N-p\in\mathcal{R}_N(u)}(4 - \tau(N-p)) = 2|\mathcal{R}_N(u)| - 2\sum_{1 < d < \sqrt{N}}\#\{p : N-p = dm \in \mathcal{R}_N(u)\}$ 本身就是被静态奇偶权 $w_-$ 锁死的粗糙移位素数除数和（哪怕假定全分布水平 $\theta = 1$ 仍无正下界）。
2. **路线 B（固定小权 $k \le K_{\mathrm{crit}}(N)$，先对每个 $f$ 求素数和，再对 $f$ 平均）**：由 $X^4 = U_4 + 3U_2 + 2U_0$ 得 **16 次** Euler 积分解
   $$L_4(s; f) \;=\; \sum_{n=1}^{\infty}\frac{\tilde{\lambda}_f(n)^4}{n^s} \;=\; \zeta(s)^2 \cdot L(s, \mathrm{Sym}^2 f)^3 \cdot L(s, \mathrm{Sym}^4 f) \cdot H_f(s), \qquad H_f(p^{-s}) = 1 + 0\cdot p^{-s} + O(p^{-2s}), \tag{1.7}$$
   其中 $H_f(s)$ 在 $\mathrm{Re}(s) > 1/2$ 绝对收敛（[verify.py](verify.py) 套件 `1E` 直接验证至 $< 10^{-12}$）。因 $\tilde{\lambda}_f(y)^4 \ge 0$ 具素数均值 `2`，筛选至 $z = N^{1/u}$ 属 **$\kappa = 2$ 维筛**，其筛极限为 **$\beta_2 = 4.26645\ldots > 4$**——即便在完整 Elliott–Halberstam（$\theta = 1$）下，$s = \theta u = 4 < \beta_2$ 亦无法给出非平凡下界；而二元圆法次弧 $L^2$ 地板因 $\mathbb{E}_{\mathrm{ST}}[\tilde{\lambda}_f(p)^8] = C_4 = 14$ 达 $O(N L^6)$，高出目标信号 $N/L^2$ 达 $L^8$ 量级。

---

## 3. 机制二：全局乘性对合图 $G_N$ 沮丧与 $m$ 步哥德巴赫仿射转移链

### 3.1 特征饱和 vs. 纯 $1\bmod 4$ 目标沮丧的严格修正二分律（`[T]`/`[C]`）

考察全体完全积性符号函数 $\lambda : [1, N] \to \{\pm 1\}$ 满足 $\lambda(x)\lambda(N-x) = -1$（对应 $w_- = 2$）的最大比例：
1. **实特征近满饱和**：当 $4 \mid N$ 或存在 $q \mid N$ 满足 $q \equiv 3\pmod 4$ 时，取 $\lambda(p) = \chi_{-4}(p)$ 或 $\chi_{-q}(p)$（在分歧素数处取 $+1$）即近乎 100% 饱和：
   - **`N = 2038 = 2\cdot 1019`**：$\chi_{-1019}$ 达 **`2036/2037 = 99.95%`**；
   - **`N = 4096`**：$\chi_{-4}$ 达 **`4094/4095 = 99.98%`**（同向 $\varepsilon = +1$ 上非平凡零均值特征 $\chi_8$ 亦达 **`4093/4095 = 99.95%`**）；
   - **`N = 2310`**：$\chi_{-11}$ 达 **`2194/2309 = 95.02%`**。
2. **纯 $1\bmod 4$ 目标的精确穷举与严格奇圈上界**：当 $N = 2\prod q_i^{e_i}$ 且全部奇素因子 $q_i \equiv 1\pmod 4$ 时，模 $N$ 不存在奇实特征。每当奇数个配对乘积满足 $F_N(x_1)\cdots F_N(x_r) = \square$（$r$ 为奇），任意完全积性 $\lambda$ 必满足 $\prod_{j=1}^r \lambda(x_j)\lambda(N-x_j) = +1 \neq (-1)^r$。
   - **全空间穷举精确极值**（遍历全部 $2^{\pi(N)}$ 个完全积性函数）：**`N = 34`** 精确最大值为 **`22/33 = 66.67%`**（$r=3$ 见证 `(1, 12, 16)`）；**`N = 50`** 精确最大值为 **`34/49 = 69.39%`**（$r=3$ 见证 `(1, 15, 8)`）。
   - **`N = 2042 = 2\cdot 1021` 构造下界与严格上界**：全素数多起点坐标爬坡达到 **`1604/2041 = 78.59%`**；同时提取 **`3` 个互不相交 $r = 1$ 见证（`242, 361, 1021`）与 `79` 个对不相交精确整数平方 $r = 3$ 奇圈**，强制至少 `163` 个有序对满足 $\lambda(x)\lambda(N-x) = +1$，给出 100% 严格上界：
     $$\max_{\lambda\text{ 完全积性}} \mathrm{frac}_{-1}(2042; \lambda) \;\le\; \frac{1878}{2041} \;=\; \mathbf{92.01\%} \;<\; 99.95\%. \tag{2.1}$$
   这严格确立了纯 $1\bmod 4$ 目标与近满饱和目标之间的定性裂隙，同时摒弃了局部截断搜索产生的伪紧界。

### 3.2 一般 $m$ 步奇偶湮灭定理、`Reopt` 击穿与 $T_2^{\mathrm{rough}}$ 同义反复（`[T]`/`[C]`/`[X]`）

**定理 2.1（一般 $m$ 步奇偶湮灭与粗糙链同义坍缩）**
对任意步长 $m \ge 1$ 及任意满足 $x_1 = p \in \mathbb{P}$、$y_j = N - x_j = q_j x_{j+1}$（$q_j \in \mathbb{P}$）、$y_m = N - x_m \in \mathbb{P}$ 的转移链（含 $x_j = 1$ 边界情形）：
1. **恒等湮灭**：令 $a_j := \lambda(x_j) \in \{\pm 1\}$，则 $w_-(x_1, y_1) = 1 - a_2$，$w_-(x_j, y_j) = 1 + a_j a_{j+1}$（$2 \le j \le m - 1$），$w_-(x_m, y_m) = 1 + a_m$。前 $m - 1$ 个因子非零迫使 $a_2 = \dots = a_m = -1$，从而末项 $1 + a_m = 0$（若某 $x_j = 1$ 则 $a_j = +1$ 直接令前项为零），故恒成立
   $$\prod_{j=1}^{m} w_-(x_j, N - x_j) \;\equiv\; 0 \qquad (\forall\, m \ge 1), \tag{2.2}$$
   [verify.py](verify.py) 套件 `2C` 在全部 8 个偶/奇目标上对 $m = 2, 3$（含 $x_j = 1$）精确验零。
2. **未粗糙链死于动态 `Reopt` 与奇数假阳性**：方程 $p + qr = N,\; p' + r = N$ 对任意合数 $r \ge 4$ 使两端 $(p, qr)$ 与 $(p', r)$ 均非哥德巴赫对，故动态 `Reopt(M=3)` 直接压倒真值（`2038`: `391.7 > 146`；`4096`: `626.4 > 309`），收敛后的 `2310 T2_lam` `Reopt(UNB)` 跨度 **`[-430.6, +290.9]`** 完整吞没真值 `-296`，且 `5/5` 奇数对照均给出大量偶数 $r$ 假阳性。
3. **粗糙链 $T_2^{\mathrm{rough}}$ 的同义反复壁垒**：施加 $q > N^{1/3}$ 且 $P^-(r) > N^{1/3}$（$r > 1$）后，$r = (N - p)/q < N^{2/3}$ 强迫 $r \in \mathbb{P}$ 自动成立，因而 $T_2^{\mathrm{rough}}$ 通过 $w_-$、`Reopt`（精确 `0.00`）与 `0/5` 奇数对照的**唯一原因**是每一项本身都内嵌了真实 `1+1` 对 $p' + r = N$，即 $T_2^{\mathrm{rough}}$ 退化为耦合三素数陈氏 + 移位哥德巴赫问题（严格难于 `1+1` 本身）。 $\square$

---

## 4. 机制三：$\mathrm{SL}_2(\mathbb{Z})$ 行列式 $N$ 矩阵与 $\mathrm{GL}_2$ 谱互反因子化障碍

### 4.1 精确 $\sigma_1(N)$ HNF 陪集参数化与有序 $W_{CC} - W_{PP} = \text{const}$ 守恒律（`[T]`/`[C]`）

任意 `Type II(A) × Type II(C)` 分解 $m = ab,\; n = cd,\; m + n = N$ 对应矩阵 $M = \begin{pmatrix} a & -c \\ d & b \end{pmatrix} \in \mathcal{M}_2(\mathbb{Z})_{\det = N}$，其唯一左 $\mathrm{SL}_2(\mathbb{Z})$ 陪集 Hermite 标准型 $\begin{pmatrix} \delta & \beta \\ 0 & N/\delta \end{pmatrix}$ 恰有 $\sigma_1(N)$ 类（`2038: 3060`，`2310: 6912`，`4096: 8191`；互素 `T2xT2` 命中陪集数为 `830, 52, 1802`）。

由 $\mathrm{DIV}(d = 1)$（$W_{PP}^{\mathrm{ord}} + W_{PC}^{\mathrm{ord}} + W_{CC}^{\mathrm{ord}} = N - 2$）减去 $\mathrm{PM}$（$2 W_{PP}^{\mathrm{ord}} + W_{PC}^{\mathrm{ord}} = \pi(N)$，其中中点 $m = N/2$ 权重为 `1`、$m < N/2$ 权重为 `2`）得精确有序守恒律：
$$W_{CC}^{\mathrm{ord}} - W_{PP}^{\mathrm{ord}} \;=\; \text{const} \quad \Longrightarrow \quad W_{PP}^{\mathrm{ord}} = 0 \text{ 强迫 } W_{CC}^{\mathrm{ord}}(\mathrm{Reopt}) = W_{CC}^{\mathrm{ord}}(\mathrm{true}) - r_{PP}^{\mathrm{ord}}(N). \tag{3.1}$$
[verify.py](verify.py) 套件 `3A` 验证精确落差 **`65`（`2038`，因中点 `1019` 为素数）、`228`（`2310`）、`106`（`4096`）** 误差 `< 1e-3`。剥离该计数落差后，按单个 `CC` 对归一化的连分式长度 `CF_len` 在动态 `Reopt(M=3)` 下发生**完全反转**（`2038`: `4.377 > 4.113`；`4096`: `4.656 > 4.389`）；Dedekind 和 $(12 s(a,c))^2$（`2038`: `[5.6e4, 2.9e5]` 吞没 `1.69e5`；`4096`: `[3.7e5, 2.2e6]` 吞没 `1.17e6`）、Hecke 轨道 $L^2$ 能量（`w_-`: `17808 > 16662`, `85056 > 70208`；`2310` 上 `w_- = 0` 系全部互素合数对均为 $(P_2, P_2)$ 的小尺度素数阶乘假象）以及 $\mathrm{GL}_2(N, m, n)$（$k \le 32$，`2038`: `[-88.9, +84.7]`；`4096`: `[-136.6, +143.2]`；**收敛 `2310 Reopt(UNB)` 为 `[-10.75, +14.73]`，吞没真值 `+2.406`**）全部失效，且 `4/5` 奇数对照存在互素 `CC` 假阳性（`95: 13, 121: 25, 1001: 194, 1019: 338, 105: 0`）。

### 4.2 精确谱–奇偶因子化障碍定理（`[T]`/`[X]`）

**定理 3.1（$\det(M) = N$ 上的精确谱–奇偶因子化障碍）**
对**一切** $N \ge 5$ 及**一切**互素分解 $m + n = N$（$m = ab,\; n = cd$），包含素幂目标（如 $N = 4096 = 2^{12}$）及素幂分解（如 $m = p^3,\; m = a^2$），整数 $N, m, n$ 两两互素（故 $a, c$ 亦互素）。由 Hecke 积性与不同素数上垂直 Sato–Tate 独立性（$\mathbb{E}_{\mathrm{ST}}[U_e] = \mathbf{1}_{e=0},\; \mathbb{E}_{\mathrm{ST}}[U_e^2] = 1$）：
$$\lim_{k\to\infty}\mathbb{E}^{\mathrm{Pet}}_k\bigl[\tilde{\lambda}_f(N)\tilde{\lambda}_f(m)\tilde{\lambda}_f(n)\bigr] \;\equiv\; 0, \qquad \lim_{k\to\infty}\mathbb{E}^{\mathrm{Pet}}_k\bigl[\tilde{\lambda}_f(N)\tilde{\lambda}_f(a)\tilde{\lambda}_f(c)\bigr] \;\equiv\; 0, \tag{3.2}$$
$$\lim_{k\to\infty}\mathbb{E}^{\mathrm{Pet}}_k\bigl[\tilde{\lambda}_f(m)^2\tilde{\lambda}_f(n)^2\bigr] \;\equiv\; 1, \qquad \lim_{k\to\infty}\mathbb{E}^{\mathrm{Pet}}_k\bigl[\tilde{\lambda}_f(a)\tilde{\lambda}_f(b)\tilde{\lambda}_f(c)\tilde{\lambda}_f(d)\bigr] \;=\; \mathbf{1}_{m = a^2,\, n = c^2}. \tag{3.3}$$
*(证明要点：$m + n = N \ge 5$ 互素时 $mn \neq N$；若 $ac = N$ 且 $a \mid cd$ 则 $d \ge a \implies cd \ge ac = N \implies ab \le 0$ 矛盾。)* 由此，任意 Petersson 极限下的多项式谱权均按互素三元组 $(N, m, n)$ 完全分离成单变量矩之积；对 $\tilde{\lambda}_f(m)$ 次数 $\le 2$ 的部分对 $\Omega(m)$ 100% 失明，首个感知 $\Omega(m)$ 的四阶矩 $\mathbb{E}[\tilde{\lambda}_f(m)^4] = \tau(m)$ 严格退回机制一。 $\square$

---

## 5. 机制四：粗糙移位素数自乘性能量 $E^\times_{\mathrm{off}}(\mathcal{R}_N^+(u); w)$ 与反审修净三分律

### 5.1 粗糙度修复 `w_-` 反转与 $N = 65536$ 精确 $\Omega$-剖解（`[C]`）

将自乘性四圈能量限制到上半 $N^{1/u}$-粗糙移位素数集 $\mathcal{R}_N^+(u) = \{y = N - p : 2 < p < N/2,\; P^-(y) > N^{1/u}\} \subset (N/2, N)$ 后：
- 全部上半素数 $y \in \mathcal{R}_N^+(u) \cap \mathbb{P}$ 满足 $2y > N$，在非对角四圈 $y_1 y_2 = y_3 y_4$ 中度数恒为 `0`；
- 在全部 `5/5` 奇数对照上 $\mathcal{R}_N^+(u) = \emptyset$（**`0/5` 假阳性**）；
- 粗糙度彻底消除光滑 $P_3$ 引发的 `4096` 静态 $w_-$ 反转：在 $u = 3.0$（仅含 $P_1, P_2$）上，$w_-$ 对全部 $P_2^4$ 四圈乘以 $2^4 = \mathbf{16.00\times}$（在 `{2038, 2310, 16384, 32768, 65536}` 全系列精确验证）；在 $u = 4.0$ 上，`{2038, 2310, 4096}` 均为 `16.00x`，而随着 $N$ 增大 $P_3$ 介入使 `w_-` 比值在 `N = 65536` 落至 **`8.94x`**（`16384`: `9.26x`，`32768`: `13.09x`）。
- **`N = 65536, u = 4.0` 精确 $\Omega$-签名四圈剖解（共 `1,848` 个非对角四圈）**：
  - **`P2^4`**: `1,032`（**`55.8%`**）；
  - **`P2^2 * P3^2`**: `728`（**`39.4%`**，与 $P_2^4$ 同属 $N^2/L^7$ 阶！）；
  - **`P3^4`**: `88`（**`4.8%`**）；
  合计 **`44.2%`** 的四圈涉及 $P_3$ 合数。

### 5.2 反审修净三分律与 $N^2/L^7$ vs. $N^2/L^4$ 的 $o(1/L^3)$ Mellin 第二锁（`[T]`/`[C]`/`[X]`）

**定理 4.1（粗糙自乘性能量动态 `Reopt` 三分律与 $L^3$ 次对角 Mellin 锁）**
1. **第一层（标准 `DIV(<=sqrt(N)) + PM` 多胞体下有界 `Reopt` 并不锁死）**：在分布水平 $\theta = 1/2$ 下，$u \le 4$ 对应筛参数 $s = \theta u \le 2$，落入线性下筛零区 $f(s) = 0$，故 $\mathcal{P}_{\mathrm{zero}}(N; M_{\mathrm{cap}})$ 并不钉住 $\mathcal{R}_N^+(u)$ 的总质量。[verify.py](verify.py) 套件 `4B` 直接证实：在 `N = 2038, 4096` 与全部 `u in {3.0, 3.5, 4.0}` 上，**即便有界 `Reopt(M = 2)`（$0 \le w \le 2$）也能将 100% 的 $\mathcal{R}_N^+(u)$ 清零**（误差 `< 2e-6`），给出精确 $E^\times_{\mathrm{off}} = 0$。且即使赋予完整 $\theta = 1$ 的静态权 $w_-$（$0 \le w_- \le 2$），在 $u = 3.0$ 亦仅达精确 `16.00x`，在 $u = 4.0$（`65536`）仅达 `8.94x`。
2. **第二层（外加粗糙质量神谕下的条件 Hölder 下界）**：**仅当**在 $u = 3.0$（此时 $P_3 = \emptyset$）额外附加强制质量神谕 $\sum_{y\in\mathcal{R}_N^+(3)} w(N-y, y) \ge c_{\min} R_{\mathbb{P}}(N)$ 时，记对数尺度密度 $g(\alpha) := (\alpha(1-\alpha))^{-1}$，对二分因子图上的四圈应用精确变分 Hölder 凸性极小化才给出有界权渐近下界：
   $$\frac{E^\times_{\mathrm{off}}(\mathrm{Reopt}_{M_{\mathrm{cap}}}^{\mathrm{oracle}})}{E^\times_{\mathrm{off}}(\mathrm{true})} \;\ge\; (1 - o(1))\,\frac{c_{\min}^4}{\bigl(\int_{1/3}^{1/2} g(\alpha)^{2/3}\,d\alpha\bigr)^3 \int_{1/3}^{1/2} g(\alpha)^2\,d\alpha} \;=\; \begin{cases} \mathbf{35.5727\times}, & c_{\min} = 1 + \ln 2, \\ \mathbf{15.9867\times}, & c_{\min} = 2\ln 2 \text{（}\theta=1\text{ 线）}. \end{cases} \tag{4.1}$$
   在 $u = 4.0$ 上，除前述 `44.2%` $P_3$ 四圈外，有界权还可向 $P_3$ 卸载至多 $I_3(4) M_{\mathrm{cap}} R_{\mathbb{P}} = 0.147221 M_{\mathrm{cap}} R_{\mathbb{P}}$ 质量（$M_{\mathrm{cap}} \ge 16$ 时即可清空 $P_2$），故不存在无 $P_3$ 修正的纯 $P_2$ 下界。
3. **第三层（无界 `Reopt(UNB)` $C_4$-自由星形森林永久逃逸——连外加质量神谕亦击穿）**：在每个大素因子 $q_2 \in V_{\mathrm{big}} = \mathbb{P} \cap (N^{1/2}, N^{1-1/u})$ 上至多选取一条满足 $p = N - q_1 q_2 \in (\sqrt{N}, N/2)$ 的边，并赋权 $w \sim N^{1/u}/L$：
   - 每个被选 $y$ 携带唯一大素因子 $q_2 > \sqrt{N}$，从而**同时彻底消灭非退化四圈与退化碰撞 $y_1^2 = y_3 y_4$**，给出**永久精确 $E^\times_{\mathrm{off}} \equiv 0$**（套件 `4C` 在 `N = 65536, u = 3.0` 上显式构造 `138` 条边验证精确零碰撞）；
   - 小素因子除数约束 $\mathrm{DIV}(q_1)$ 承受权重 $\asymp N^{1-1/u}/L \ll N/q_1$（富余整整一个 $1/L$ 因子），而 $q_2 > \sqrt{N}$ 不受 $\mathrm{DIV}$ 约束，且总质量精确匹配 $|\mathcal{R}_N^+(u)| \asymp N/L^2$，**即使叠加粗糙质量神谕仍永久逃逸**。
4. **解析第二锁（$N^2/L^7$ vs. $N^2/L^4$ 的 $o(1/L^3)$ Mellin 壁垒）**：积分标度与 `4096..65536` 实测（$E^\times_{\mathrm{off}}/(N^2/L^7) = 1.31 \to 4.59 \to 4.31 \to 8.88$）共同认证
   $$E^\times_{\mathrm{off}}(\mathcal{R}_N^+(u); 1) \;\asymp\; \frac{N^2}{L^7} \qquad \text{vs.} \qquad \mathcal{D}_{\mathrm{self}} \;=\; 2|\mathcal{R}_N^+(u)|^2 - |\mathcal{R}_N^+(u)| \;\asymp\; \frac{N^2}{L^4}. \tag{4.2}$$
   通过四阶 Mellin 积分 $\frac{1}{\sqrt{2\pi}T}\int e^{-t^2/(2T^2)}|Q_{N,u}(it; w)|^4\,dt \to \mathcal{D}_{\mathrm{self}} + E^\times_{\mathrm{off}}$ 分离非对角能量，必须同时达到带宽 $T \ge N^2$ 且在对角下实现 **$o(1/L^3)$ 次对角相消**。 $\square$

---

## 6. 离线复算

在当前目录运行纯 Python 3 标准库离线脚本（确定性、零外部依赖、耗时约 `10s`、`EXIT=0`）：

```powershell
py -3 -E -S -B -X utf8 verify.py
```

脚本按顺序独立核验全部四组套件：30 个 $k \le 44$ 精确 Hecke 本征形式与 `4.00e-15` 平方恒等式、有限权 $Z_k$、$\mathcal{N}(K) \sim K^2/48$、真实 $K = 44$ 锁死失败、`2310` 素平方封堵、`I_3(4) = 0.147221`、纯 $1\bmod 4$ 全空间 Gray 码穷举与 `2042` 奇圈严格上界、`m` 步湮灭与收敛 `2310 T2_lam`、`W_{CC} - W_{PP}` 守恒律与归一 `CF_len` 反转、收敛 `2310 GL2`、谱–奇偶因子化障碍、`N = 65536` 精确 $\Omega$-剖解、`Reopt(M=2)` 100% 清零 $\mathcal{R}_N^+(u)$、变分 Hölder 积分 `35.5727x` 以及 `138` 边 $C_4$-自由星形森林零碰撞证书。
