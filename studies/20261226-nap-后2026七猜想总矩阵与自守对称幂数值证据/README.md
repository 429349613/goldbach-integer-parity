# 后 2026 七猜想总矩阵、自守对称幂数值证据与四大奇偶天花板（SV-118）

2026-12-26 · 作者 `nap` · [独立复算脚本](verify.py) · [RH 与 Dirichlet GRH 引用范围](../../references/20261212-429349613-RH与狄利克雷GRH的Lean定理及引用范围.md)

> **适用范围勘误 · [IP-54](../../obstructions/20261230-429349613-固定偶数局部观测边界与双线性估计.md)**　这里的限制针对各节列出的统计量、投影与估计方法。把若干猜想仅用于这些观测仍不足以排除给定模型，不能据此推出这些猜想合取在逻辑上不蕴涵逐偶数正性。

**整数二元哥德巴赫猜想（$1+1$）尚未证明，逐偶数筛法奇偶壁垒（$w_- = 1 - \lambda\otimes\lambda$）尚未打破。**

> **2026 学术基线说明：** 经典黎曼猜想（RH）与 $\mathrm{GL}(1)$ Dirichlet $L$-函数广义黎曼猜想（Dirichlet GRH）已由 Levent Alpöge 于 **2026-11-20** 在 Lean 4 中完成形式化证明，并经 Lean FRO 与 Mathlib Initiative 机械验真（传统期刊同行评审进行中）；整数 $\mathbb{Z}$ 上按 $N$ 平均的普通 Chowla 猜想已在 $k=2$（`openai/math` Family 007）及任意固定移位（`Vlado-V/ordinary-chowla`，结合 Dirichlet GRH）上获证并导出定性 Sarnak 不交性；全纯模形式的全部对称幂函子性 $\mathrm{Sym}^m f$（Newton–Thorne 2021）与 Sato–Tate 等分布（Barnet-Lamb–Geraghty–Harris–Taylor 2011）为无条件定理。本文全程以已证 RH 与 $\mathrm{GL}(1)$ Dirichlet GRH（$\theta = 1/2^-$）为基线，绝不将二者表述为“未证猜想”。本专题**不包含任何 Lean 形式化代码**，所有代数恒等式、高精度区间围堵、大整数 $q$-展开、直接围道近似函数方程（AFE）估值、精确有理域 Bernstein 连续认证及无混叠 FFT 诊断均由独立纯 Python 3.12+ 标准库脚本 [`verify.py`](verify.py) 离线复核。

| 板块 | 本次经敌对复核认证的核心结论 | 仍缺的步骤与适用边界 |
| :--- | :--- | :--- |
| **§1 后 2026 七猜想总矩阵** | 证明并整合全部 7 档猜想能力矩阵（纳入全部 4 项敌对复核格位修订）：**即使同时假设前六大古典/自守猜想（含全阶 $\mathrm{GL}(n)$ GRH + 函子性 + Ramanujan $\theta=0$ + 满 EH $\theta=1^-$ + 配对相关/GUE/Ratios + Linnik–Selberg + 定性 Sarnak），二元 $1+1$ 仍被 $w_-$、零点同谱替身与导体墙完全锁死**；一致定量 $o(1/\log N)$ Sarnak 在 $\mathcal{X}_{\mathrm{adm}}$ 上无条件为假（显式反例 $A_N^*$）；唯有固定偶数上的**移位素数 Liouville/Hooley 相消 + Type-II** 是唯一破 $w_-$ 通道 | 固定 $N$ 粗糙移位素数 $\{N-p : P^-(N-p)>N^\nu\}$ 上的真 Liouville 相消在 $\mathbb{Z}$ 上完全公开 |
| **§2 $\mathrm{GL}(1)$–$\mathrm{GL}(6)$ 自守对称幂数值证据** | 用原始点计数/Niebur/mod-691 验证 $E_{11a1}$ 与 $\Delta$ 至 $N=30{,}000$；修复 $m=5$ 根数公式（$\varepsilon_\infty(\mathrm{Sym}^5 E_{11a1})=+1 \implies \varepsilon=-1$，全 10/10 偏置符号吻合）；用直接围道 AFE 从原始 $q$-级数认证 $L(\frac12, \mathrm{Sym}^3\Delta) \equiv 0$（$s=1.8$ 误差 $5.42\times 10^{-8}$）与 **$L'(\frac12, \mathrm{Sym}^3\Delta) = 1.933257679666 > 0$**（精确解析秩 $r=1$）；强化 $\mathrm{GL}(n)$ Liouville 扭转至精确无分歧恒等式 $H_{\pi,p}(s)\equiv 1$；双线性 $5\times 5$ Rankin–Selberg 矩阵呈纯 $O(1)$ 正交噪声 | 更高阶移位卷积与固定偶数 $a+b=N$ 的 $\mathrm{GL}(n)$ 扭转受限于解析导体 $C\asymp N^n$ 与 Voronoi 对偶长度 $N^{n/2-1}$ 爆炸 |
| **§3 Sato–Tate 素数平方偏置（Rubinstein–Sarnak 对数均值）** | 精确 $\mathbb{Q}$ 验证 $\tilde{a}_n(f)^4 = \tau(n) + \Delta_f(n)$ 及 CM 曲线 $E_{32a}$ 的 $\tilde{a}_p^4 = 3+\mathbf{3}\chi_{-4}+4\lambda_{\psi_2}+\lambda_{\psi_4}$（系数为 $3$ 非 $4$），证出 CM 相对非 CM 的 $+19.00\%$ 单对信噪比优势；确立 `w_-` 上 $+72\,\mathfrak{S}(N)N^{5/6}/(\log N)^3$（非 CM）与 $+216$（CM）的**严格 Rubinstein–Sarnak 对数均值定律**（并由实测零点振荡反复变号证伪逐点渐近解读）；揭示锁 A（后 CG 的 $\mathrm{GL}(3)/\mathrm{GL}(5)/\text{度 }10$ 卷积壁垒）与锁 B（极部坍缩至 $s=3$ Buchstab 恒等式、筛维升至 $\kappa=2,3$） | 即使假定全阶 $\mathrm{GL}(16)$ 移位卷积神谕，极部 $4-\tau(N-p)$ 仍与奇偶锁定恒等式 $2r_{P,P}(N;N^{1/3})$ 逐项相等 |
| **§4 Siegel 零点奇偶悖论与后 2026 GRH 反讽** | 证明 $D\mid N$ 偶/奇特征乘法倍率 $1+\chi_D(-1)(1-2\varepsilon)^2$（奇 $D<0$ 呈线性 $4\varepsilon(1-\varepsilon)$ 压制）；建立着色 $\mathrm{PD}(1)$ 三区相图：$\theta=1/2$ 无上界帽时着色 $\mathcal{V}_{1/2}^{\mathrm{col}}+\chi\mathcal{V}_{1/2}^{\mathrm{col}}$ 仍在 **$\varepsilon \in (0, 1-\sqrt{6}/\pi] \approx (0, 0.220303]$** 存在无界无素数幸存者，直至 50 位十进制严区间认证的 **$\theta_* \in [0.5243975, 0.5243988]$** 才彻底关停；补全固定 $\nu$ 泄漏边界与小分裂素数反例；用 84 位 CRT 素判别式验证 2026 已证 GRH 必然将一切真实判别式拉回 $\varepsilon = 1/2$ 中线 | 2026 已证 $\mathrm{GL}(1)$ GRH 排除了 Landau–Siegel 零点，使所有二次特征扭转在真素数上失去破奇偶杠杆 |
| **§5 精确 $\mathbb{Q}$ Bernstein 认证 $M_2(\Delta_2)$ 与算子代数奇偶锁** | 将二分 Maynard–Tao 单纯形常数升级为零浮点、零采样缝隙的精确有理域连续认证：**$M_2(\Delta_2) \in [1.385933275998194,\, 1.385933280]$**（9 位近似 $[1.385933276, 1.385933280]$，带宽 $4.00\times 10^{-9}$）；证明 $(1,1)$ 严格全局极大、`GEH` 在 $m+k\ge 3$ 与 $K=2$ 间的尖锐不连续性，以及在 $C_{\mathrm{up}}=2$ 处无需任何 Chowla 假设的纯算子代数二次奇偶锁 $\mathcal{Q}_{m,k}^{(r)}\le 0$ 与 `GEH[1]` $k=3$ 100% 逃逸解剖 | 逆向孪生到哥德巴赫桥要求对耦合全部 $K$ 个线性型的 Maynard 加权同侧素数对打破 $C_{\mathrm{up}}=2-\varepsilon$ |
| **§6 Bourgain $p\to 2^+$ 壁垒与无条件 $\mathrm{PD}(1)$ 转移上限 `32.764%`** | 证出 $C_{\mathrm{int}}'(2)=\gamma-1$、两项临界窗渐近 $\mathcal{Z}_{\mathrm{Res}}(2+c/\log N; N^\theta)$、已证 GRH 下副弧相变（$c_{10\%}=6.9480, c_{1\%}=12.9255$）及 Hölder 最优地板 $\frac{e}{2}N\log N$（$p^*=2+2/\log N$）；证出 Orlicz/Lorentz 弱型地板与无条件层蛋糕紧界；证明 Green 转移在 $k=2$ 的双重坍塌（$2<p<2=\varnothing$ 与零哥德巴赫密度 $1/2$ 反例 $A_{\mathrm{coin}}$），并升级确立 $\mathrm{PD}(1)$ 内**无条件**相对素数密度上限 **`32.764%`**（无需 Chowla） | 真突破必须实现副弧带号相位相消 $\lvert\int_{\mathfrak{m}} S^2 e(-N\alpha)\,d\alpha\rvert < \mathfrak{S}(N)N$，所有无号范数均差 $\log N/(2\mathfrak{S}(N))$ 倍 |

---

## 0. 记号与约定

遵循 Polymath8（`arXiv:1402.0811`）单义符号规范，全文符号统一如下（不使用多义冲突记号）：

| 符号 | 含义与约定 | 章节 |
| :--- | :--- | :---: |
| $E_{11a1},\, E_{32a},\, \Delta$ | 非 CM 椭圆曲线 $y^2+y=x^3-x^2-10x-20$（$N_f=11, k=2$）；CM 曲线 $y^2=x^3-x$（$N_f=32, k=2$）；Ramanujan 尖形式 $\Delta = q\prod(1-q^n)^{24}$（$N_\Delta=1, k=12$） | §§1–3 |
| $a_n(f),\, \tilde{a}_n(f)$ | 精确整数第 $n$ 个 Fourier/Hecke 系数；Deligne 归一化系数 $a_n/n^{(k-1)/2}$（好素数处 $\tilde{a}_p = 2\cos\theta_p = \alpha_p+\alpha_p^{-1}$） | §§2–3 |
| $\lambda_{\mathrm{Sym}^m}(n),\, c_{\mathrm{Sym}^m}(p^e)$ | $L(s,\mathrm{Sym}^m f)$ 的乘性 Dirichlet 系数；显式公式 von Mangoldt 幂和迹 $\mathrm{tr}(\mathrm{Sym}^m(A_p)^e)$（$c_\pi(p^2)=2\lambda_\pi(p^2)-\lambda_\pi(p)^2$） | §2 |
| $\mathrm{FS}(\rho),\, \varepsilon(\pi)$ | Frobenius–Schur 示性数 $\int_G \chi_\rho(g^2)\,dg \in \{+1,-1,0\}$；全局根数 $\Lambda(s,\pi)=\varepsilon(\pi)\Lambda(1-s,\tilde{\pi})$ | §§2–3 |
| $C(\pi),\, M_{\mathrm{dual}}(n)$ | $\mathrm{GL}(n)$ 自守表示解析导体；Heath-Brown $\delta$-法边界 $q\asymp \sqrt{2N}$ 下的 $\mathrm{GL}(n)$ Voronoi 对偶求和长度 $q^n/N \asymp N^{n/2-1}$ | §§1–3 |
| $\mathcal{O}_{\mathrm{Langlands}}$ | 假想自守神谕：同时假定全阶 $\mathrm{GL}(n)$ GRH、Langlands 函子性、广义 Ramanujan（$\theta=0$）与 Selberg 正交性 | §§1–2 |
| $\lambda(n),\, \Lambda(n),\, \tau(n)$ | Liouville 函数 $(-1)^{\Omega(n)}$、von Mangoldt 函数与除数函数 $\sum_{d\mid n} 1$ | 全文 |
| $\mathfrak{S}(N),\, \mathfrak{S}_{\min}$ | 哥德巴赫奇异级数 $2C_2\prod_{p\mid N,\, p>2}\frac{p-1}{p-2}$；$\mathfrak{S}_{\min}=2C_2 \approx 1.320324$（$C_2=\prod_{p>2}(1-(p-1)^{-2})\approx 0.660162$） | §§1, 3, 6 |
| $R_z^{\mathrm{sqf}},\, P_1,\, S_2$ | 粗糙无平方因子数集 $\{z<n<N : \mu^2(n)=1,\, P^-(n)>z\}$（$z=\lfloor N^{1/3}\rfloor$），分解为 $P_1(z)\sqcup S_2(z)$ | §§1–3 |
| $w_-,\, \mathrm{Lock}\,\eta_1^{\mathrm{dbl}},\, S_{\mathrm{global}}^{(M)}$ | 典型零哥德巴赫敌手：Selberg 奇偶权 $1-\lambda\otimes\lambda$（或单侧 $1+\lambda$）、$N=2M$ 处 $(1+\chi_M)\mathbf{1}_{\mathbb{P}\setminus\{M\}}$ 与局部模 $M$ 同余替身 | §§1–6 |
| $D,\, \chi_D,\, \varepsilon,\, \Lambda_S$ | 基本判别式与本原二次特征 $\chi_D(n)=\left(\frac{D}{n}\right)$；分裂素数比例 $\varepsilon\in[0,1/2]$（$\delta=1-2\varepsilon$）；分裂倒数和 $\Lambda_S(X)=\sum_{p\le X,\chi_D(p)=+1}1/p$ | §4 |
| $T_3(\theta),\, \theta_*,\, \omega_z(u)$ | 三部核心区 $\{x_1,x_2,x_3<1-\theta\}\subset P_3$；临界解 $2\mu(T_3(\theta_*))=1$；广义 Buchstab 函数 $(u\omega_z(u))'=z\omega_z(u-1)$ | §4 |
| $\Delta_K,\, \mathcal{R}_K^{\mathrm{GEH}},\, M_{\mathrm{bip}}$ | 标准单纯形 $\{\sum t_i\le 1\}$、`GEH` 支撑 $\{\sum_{i\neq j} t_i\le 1\}$ 与二分 Maynard–Tao 变分常数 | §5 |
| $C_{\mathrm{int}}(p),\, \mathcal{Z}_{\mathrm{Res}}(p;Q),\, \eta_{\mathfrak{m}}$ | 主弧积分常数 $\int_{-\infty}^\infty |\mathrm{sinc}(t)|^p\,dt$、奇异限制和 $\sum_{q\le Q}\mu(q)^2/\phi(q)^{p-1}$ 与副弧 $L^p$ 能量占比 | §6 |
| $\delta_{\mathrm{rel}}^{\mathrm{global},*},\, \delta_{\mathrm{rel}}^{\mathrm{fixed},*},\, M_{+,U}^*(\theta)$ | 全局无尺度与固定尺度 $\mathrm{PD}(1)$ 优函数的最大相对素数密度，及单侧非负保矩变分常数的下确界 | §§1, 6 |

---

## 一、后 2026 七猜想总能力矩阵与全六大猜想联立奇偶不变性

### 1.1 定理 1.1 与推论 1.2：后 2026 七猜想总矩阵（已合入全部四项敌对复核格位修订）

**定理 1.1（后 2026 七猜想总能力矩阵）与推论 1.2（全六大猜想联立奇偶不变性）：**
表 1A 系统汇总在 2026 已证基线（经典 RH + $\mathrm{GL}(1)$ Dirichlet GRH + $N$-平均普通 Chowla）之上，分别叠加七大主流数论/自守/遍历猜想时，对代理前沿与逐偶数二元哥德巴赫 $1+1$ 的精确推进能力（全部数值均经敌对复核并由 [`verify.py`](verify.py) Part 1 离线核验）。**核心推论：** 即使**同时假设表 1A 第 1 至第 5 行的全部经典与自守猜想外加定性 Sarnak 不交性**，二元哥德巴赫 $1+1$ 依然完全处于奇偶锁定状态——Selberg 奇偶权 $w_- = 1-\lambda\otimes\lambda$ 与满 Elliott–Halberstam（$\theta=1^-$）、全阶 $\mathrm{GL}(n)$ GRH + 函子性 + Ramanujan（$\theta=0$）+ Selberg 正交性（§2 定理 2.2）、全阶 Chowla / 定性 Sarnak（同构 Furstenberg 系统 $\sigma_{w_-}\equiv\sigma_{w_+}$）及满 Linnik–Selberg（`Type-II × Type-II` $\chi_M$-锁 `-1.000000`）全部相容，而局部同余替身 $S_{\mathrm{global}}^{(M)}$ 与镜像翻转 $f_{\mathrm{flip}}$ 则保持全部 $\zeta$ 及 $q\mid M$ 的 $L$-函数零点、GUE 统计、$1\times$ Parseval 能量与 $\mathrm{GL}(n)$ GRH 包络同时强制 $r(N)=0$。**第 7 行**（固定偶数粗糙移位素数上的 Liouville / Hooley 相消配合 Type-II 控制）是唯一显式打破 $w_-$ 对称性并通往二元 $1+1$ 的猜想通道。

#### 表 1A：后 2026 七猜想总能力矩阵（含四项敌对复核修订）

| 档位 | 在 2026 基线上叠加的猜想 | 对代理前沿的精确认证推进（经敌对复核修订） | 二元 `1+1` 判定 | 核心结构锁与边界机制 |
| :-: | :--- | :--- | :---: | :--- |
| **1** | **2026 已证基线**：经典 RH + $\mathrm{GL}(1)$ Dirichlet GRH（Alpöge 2026-11-20，Lean FRO 验真）+ $N$-平均普通 Chowla（Family 007 / `Vlado-V/ordinary-chowla`） | • Linnik 素数和 $2$-幂：**$K=6$ 普遍闭合**（已发表 Lichtman $3.4390$：启发式 **`+12.43%`** / 严格 $P=2^{17}$ $C_{\mathrm{pow2}}=2.5821$ **`+11.64%`**；注：旧 Chen/Wu 对 $N\equiv 0\pmod 3$ 需额外核验尾项证书）<br>• 例外集 $E(X)$：严格区分 Lean 已验真记录 **`29/225 = 0.1289`**（Droll）、**`1169/10000 = 0.1169`**（Wroński v1）与未经同行评审的 **`573/5000 = 0.1146`**（Wroński v2），并受圆法双奇偶地板 **`0.1134`** 阻截<br>• 稀疏第三加数 $M\gg(\log N)^3$；RH 素数间隔 $H\gg(\log X)^2$；平衡短区间陈氏 $\phi\in[0.9726, 0.9728]$<br>• $\mathrm{PD}(1)$：$M_{+,U}^*(1/2)\in[\mathbf{1.335048},\,\mathbf{1.487300}]$（无条件粗糙单层 $\le 1.6595$）<br>• 双侧色散：$C^2$-安全面积 **`75.2905% / 75.4035%`**（`+GRH = 77.7067% / 77.8197%`，三项阈值 `32/29`）；$C_c^\infty$ 面积 `75.2926% / 75.4076%`（`+GRH = 77.8238%`） | **`0`（公开）** | 分布水平止于 $\theta=1/2^-$；副弧 50%/50% Parseval 能量地板；$w_-$ 完好 |
| **2** | **+ 满 Elliott–Halberstam 猜想（$\theta = 1^-$）** | • 上筛常数 **`C_UB = 2.0000`**（由 $\min_{u\ge 1} u\omega(u)=1$ 精确坍缩）<br>• Linnik 素数和 $2$-幂：计入不可消除副弧对角 $\mathrm{diag}=\frac{1}{2}\ln 2 \approx 0.346574$ 后，**$K=4$ 严格闭合**（`+23.38%` 启发式 / **`+22.74%`** 严格 $2^{17}$），**$K=3$ 被证伪**（`-14.20%` / `-15.15%`；原 $\mathrm{diag}=0$ 错估已废止），**$K=2$ 撞死奇偶壁垒** $C_{\mathrm{UB}}^*(2)=\mathbf{1.5565 / 1.5513} \ll 2.0000$<br>• **修订后的锐 $\mathrm{PD}(1)$ 缝隙界：** **$3.49\,e^{-1.74995/(1-\theta)} \le 2 - M_{+,U}^*(\theta) \le \frac{2(1-\sqrt{2\theta-1})}{1+\sqrt{2\theta-1}}$**（在 $\theta\in[2/3,9/10]$ 上下界较旧式收紧 $3.0\times$–$15.4\times$，且对一切 $\theta > \frac{5-\sqrt{5}}{4}\approx 0.6910$ 严格优于古典 Selberg 上界，将 $\theta\to 1^-$ 斜率减半至 $1-\theta$）<br>• 光滑移位素数 $P^+(N-p)\le N^\alpha$：$\alpha_{\min}(1^-)=0^+$ | **`0`（奇偶锁定）** | 被 $w_-=1-\lambda\otimes\lambda$ 与 $w_+=1+\lambda\otimes\lambda$（$r_{w_+}/r_{\mathbb{P}}\equiv 2$）精确锁死 |
| **3** | **+ Montgomery 配对相关（PC）/ 全 GUE / Ratios 猜想** | • **修订（删除矛盾的 Ratios $O(1)$ 宣称）：** 广义 Montgomery 配对相关（`Gen.-Montg. PC`，注意与高斯乘性混沌区分）给 $E(X)\ll X^\varepsilon$，全特征 $\chi$-PC 给 $E(X)\ll(\log X)^C$；**但 Ratios 预言方差 $V_G\asymp X^2(\log X)^2$，仍被无条件 $L^4$ Cauchy–Schwarz 地板 $\ge \frac{(\log X)^2}{4\mathfrak{S}_{\min}^2}$ 死锁（$X=65536$ 为 `17.64`，$X=10^{100}$ 达 **`7,603.4`** $\to\infty$，绝非 $O(1)$！）**<br>• **单 $\zeta$-PC 仅推短区间：** Fejér 窗总宽 $2H > (2+\varepsilon)\log X$（裸 PC）或 **$2H > (1+\varepsilon)\log X$**（加已证 GRH 主弧剥离），且 $2k$ 阶高斯矩级联在最优 $k\approx\ln\log X$ 处停滞于 **$H\gg(\log X)(\log\log X)$**（而非 $\log X$），撞上 $H\sim\log X$ 渗流壁垒 | **`0`（Beta 核 / 渗流锁定）** | 同号 Beta 核 $|B_0(\rho_1,\rho_2)|\sim\sqrt{\frac{2\pi}{\gamma_1+\gamma_2}}$（首对零点处高出异号 **`8.53\times 10^{18}\times`**，前 $100\times 100$ 零点一致 $>3.54\times 10^{17}\times$）探测零点**和**而非 GUE 零点**差**；$S_{\mathrm{global}}^{(M)}$ 对 $q\mid M$ 保持 100% 零点同谱 |
| **4** | **+ 全阶 $\mathrm{GL}(n)$ GRH + 全 Langlands 函子性 + 满 Ramanujan（$\theta=0$）+ 全 Selberg 正交性** | • **修订（明确分布水平与圆法地板上限）：** 满 $\mathrm{GL}(2)$ Ramanujan（$\theta=0$）+ 自守 GRH 仅将三好可分解（TWF）色散水平从 **`153/256`（`0.5977`）微升至 `5/8`（`0.6250`**，三因子 [SV-82](../20261225-nap-任意移位8比13与19301比31111及SP33零KS431比31668/README.md) 至 `8/13`），**一般不可分解算术级数仍止于 $\theta=1/2$**，双奇偶圆法地板仅从 `0.1134` 微降至 **`0.1044 > 1/10`**<br>• 双侧第一方形 $[6/25,19/25]^2$ 色散上限精确为 **`37939/49686`（`76.3575%`）**，`+GRH` 为 **`26093/33124`（`78.7737%`）**，永久留白 **`7031/33124`（`21.2263%`）** 与 Core-I 的 **`2903/3528`（`82.285%`）**<br>• 即使赋予全知 Sato–Tate 移位卷积神谕，$4-\tilde{a}_E^4$ 仍坍缩为 $s=3$ Buchstab 恒等式 $2r_{P,P}(N;N^{1/3})$；$\mathrm{GL}(n)$ Voronoi 对偶长度 $N^{n/2-1}$ 对一切 $n\ge 3$ 爆炸 | **`0`（奇偶与导体双锁）** | 纯乘性工具；由定理 2.2，$w_-=1+\lambda$ 对**所有**尖自守 $\mathrm{GL}(n)$ 表示 $\pi$ 满足 $O_\varepsilon(X^{1/2+\varepsilon})$；加性编码触发解析导体 $C(\pi\otimes\chi)\asymp N^n$ |
| **5** | **+ 满 Linnik–Selberg Kloosterman 和平方根相消** | • 光滑移位卷积（$\tau*\tau$、$a_f*a_g$、光滑 `Type-I × Type-I`）达最优 $O_\varepsilon(N^{1/2+\varepsilon})$<br>• 平衡 `Type-II × Type-II` 经 CS + Poisson + 满 LS 精确撞死在 $N^{1.000}$（零幂次节省） | **`0`（序列盲 $\chi_M$-锁）** | 无条件 $\chi_M$-锁：对素数 $M\equiv 3\pmod 4\mid N$，平衡双 Type-II 精确给 **$B_\chi/B_{\mathrm{pos}}=-1.000000$**（$N=9998$ 实测 `-1.000000`，而 `Type-I × Type-II` 立即相消至 `+0.1012`）；**边界注记：** 该锁要求 $N$ 含 $M\equiv 3\pmod 4$ 素因子（$N=2^k$ 无此类素因子） |
| **6** | **+ $\mathcal{X}_{\mathrm{adm}}$ 上一致定量 $o(1/\log N)$ Sarnak 不交性** | • 定性 $o(1)$ Sarnak 已获证（2026），但在 $\mathcal{X}_{\mathrm{adm}}$ 上空洞（即便 $\lambda\equiv +1$ 也有 $\rho^*(N)/N\le 2/\log N = o(1)$）<br>• 定量 $o(1/\log N)$ 升级被显式容许集 $A_N^*(\alpha^*)\in\mathcal{X}_{\mathrm{adm}}$（$\alpha^*\approx 0.217812$，渐近下界 $0.278465$；$N=30{,}000$ 实测 $|A^*|=1{,}651 = \mathbf{0.5088\,\pi(30000)}$，Liouville 相关 **`+1.000000`**，对全部 $p\le 30{,}000$ **`0` 容许违例**）**无条件证伪** | **`假前提`（已证伪）** | 粗糙半素数鸽笼筛薄无条件推翻 $\mathcal{X}_{\mathrm{adm}}$ 上的一致 $o(1/\log N)$ 不交性 |
| **7** | **+ 固定 $N$ 移位素数 Liouville / Hooley 相消（$\alpha < \alpha_{\mathrm{crit}}(\nu)$）+ Type-II（$\nu>0$）** | • 直接击穿 Selberg 的 $w_-$（$N=30{,}000$ 真素数 $\sum_{p<N}\lambda(N-p)/\pi(N) = \mathbf{-0.02373}$ 对比 $w_- \equiv \mathbf{+1.00000}$）<br>• 经无采样缝隙区间认证的 $\mathrm{PD}(1)$ 强制门槛：模型 2（$\alpha=0$）**$\nu > 0.109861$** 强制出素数；模型 1（双线性 $\mathcal{F}_z$）**$\nu \ge 0.05320$**（$1/18.80$）强制出素数 | **唯一破奇偶通道**（在 $\mathbb{Z}$ 上公开） | 显式打破固定偶数移位切片 $\{N-p\}$ 上的 $\lambda(N-p)\mapsto -\lambda(N-p)$ 对称性；**转移注记：** 将上述 $\mathrm{PD}(1)$ 门槛迁移至 $\mathbb{Z}$ 需要**粗糙移位素数** $\{N-p : P^-(N-p)>N^\nu\}$ 上的固定 $N$ 相消（等价于 Buchstab 筛扭转 Liouville） |

### 1.2 定理 1.3：三部分 Langlands 奇偶不变性与 $\mathrm{GL}(n)$ 导体/Voronoi 墙

**定理 1.3（三部分 Langlands 奇偶不变性与自守导体墙）：**
设 $\mathcal{O}_{\mathrm{Langlands}}$ 为表 1A 第 4 行的全能自守神谕。则 $\mathcal{O}_{\mathrm{Langlands}}$ 在以下三个独立层面均无法触及固定偶数二元 $1+1$：
1. **乘性通道封闭（Part A）：**（i）$\mathrm{GL}(1)$ GRH 已证，仅给 $\theta=1/2^-$；（ii）满 Ramanujan（$\theta=0$）在固定层双侧 Kuznetsov 色散上仅将超临界三角 $\{x,y\ge 1/2, x+y\le 8/7\}$ 的面积定格于 $\frac{1}{2}(1/7)^2 = 1/98$，占 Core-I $[1/2, 37/50]^2$ 精确 **`625/3528`（`17.715%`）**、占第一方形 $[6/25,19/25]^2$ 精确 **`37939/49686`**（加 $\mathrm{GL}(1)$ GRH 楔形 `+49/2028` 后达 **`26093/33124` = `78.7737%`**，余 `7031/33124` 永久未覆盖），且 TWF 水平由 `153/256` 仅升至 `5/8`；（iii）任意自守类函数证人在 $R_{N^{1/3}}^{\mathrm{sqf}}$ 上坍缩至 $s=3$ Buchstab 恒等式；（iv）由 §2 定理 2.2，Selberg 权 $w_-=1+\lambda$ 对任意尖自守 $\mathrm{GL}(n)$ 表示均满足 $O_\varepsilon(X^{1/2+\varepsilon})$。
2. **加性编码导体墙与 Voronoi 对偶爆炸（Part B）：**
   - 用模 $q > N$ 的 Dirichlet 特征分离 $a+b=N$ 时，乘性分离通过 Gauss 和进行（$\frac{1}{\phi(q)}\sum_\chi |\tau(\bar\chi)| N^{1/2} \asymp q^{1/2} N^{1/2} = N^1$，零幂次节省），并将 $\mathrm{GL}(n)$ 解析导体放大至 $C(\pi\otimes\chi)\asymp C(\pi)q^n \asymp N^n$（近似函数方程长度 $N^{n/2}$）。
   - 在 Heath-Brown $\delta$-法边界壳 $q\asymp \sqrt{2N}$ 上施用 $\mathrm{GL}(n)$ Voronoi 求和（Miller–Schmid 2006），对偶长度精确为
     $$M_{\mathrm{dual}}\bigl(\mathrm{GL}(n);\; q\asymp N^{1/2}\bigr) \;=\; \frac{q^n}{N} \;\asymp\; N^{\frac{n}{2} - 1}.$$
     唯有 $n=2$（$\tau, f_{11}, \Delta$）满足 $M_{\mathrm{dual}}\asymp N^0 = 1$（Estermann/Motohashi 唯一可解秩），而一切 $n\ge 3$ 均严格发散（$\mathrm{GL}(3): N^{1/2}$、$\mathrm{GL}(4): N^1$、$\mathrm{GL}(5): N^{3/2}$、$\mathrm{GL}(16): N^7$）；且 $\Lambda(n)$ 本身并非 $\mathrm{GL}(n)$ 系数，其核心是无光滑变量的平衡 `Type-II × Type-II`。
   - 圆法主弧仅由 $\mathrm{GL}(1)$ 特征控制并锁住 50%/50% Parseval 能量分割，高阶 $\mathrm{GL}(n)$（$n\ge 2$）$L$-函数从不进入素数指数和 $S(\alpha)$。
3. **非自守零哥德巴赫证人相容性（Part C）：** $\mathcal{O}_{\mathrm{Langlands}}$ 的全部公理刻画的是固定全局 $L(s,\pi)$ 的解析性质，并不约束加性卷积缺陷 $N\notin A+A$；$w_-$、$\mathrm{Lock}\,\eta_1^{\mathrm{dbl}}$（因 $\mathrm{Sym}^m f\otimes\chi_M$ 仍尖自守）、$f_{\mathrm{flip}}$ 与 $S_{\mathrm{global}}^{(30)}$ 均不违背任何一条 $\mathcal{O}_{\mathrm{Langlands}}$ 公理。$\square$

---

## 二、$\mathrm{GL}(1)$–$\mathrm{GL}(6)$ 自守对称幂数值证据与中心 $L$-值直接 AFE 认证

### 2.1 原始真值核验、精确 Plethysm 与 Frobenius–Schur 分离及无分歧 Liouville 恒等式

采用稀疏五边形级数与 Jacobi 立方恒等式配合大整数 Kronecker 平方，[`verify.py`](verify.py) 在纯标准库下算得 $E_{11a1}$、$E_{32a}$ 与 $\Delta$ 至 $N=30{,}000$（`3,245` 个素数）的精确大整数展开，并通过四项零误差独立真值检查：
- 在 $\mathbb{F}_p$ 上逐点暴力数点核对 $E_{11a1}: y^2+y=x^3-x^2-10x-20$（$p\le 200, p\neq 11$，45 个素数）与 $E_{32a}: y^2=x^3-x$（奇素数 $p\le 200$，45 个素数），**0 误差**；
- Ramanujan Niebur 除数卷积公式独立核对 $\tau(1..60)$（**0 误差**）、Eisenstein 判别式 $\Delta = (E_4^3 - E_6^2)/1728$ 核对 $n\le 400$（**0 误差**）及 Ramanujan 模 $691$ 同余 $\tau(n)\equiv\sigma_{11}(n)\pmod{691}$ 核对全部 `30,000` 个整数（**0 误差**），Deligne 界最大值分别为 `1.9880`（$E_{11a1}$）与 `1.9737`（$\Delta$）$\le 2$。

**定理 2.1（$\mathrm{SU}(2)$ Plethysm 与 Frobenius–Schur 精确分离及 $m=1..5$ 修复根数公式）：**
对非 CM 偶权 $k\ge 2$ 新形式 $f\in S_k^{\mathrm{new}}(\Gamma_0(N_f))$ 及好素数 $p\nmid N_f$（Satake 矩阵 $A_p=\mathrm{diag}(\alpha_p,\alpha_p^{-1})$，$\tilde{a}_p=2\cos\theta_p$）：
1. **Dirichlet 素数平方系数（Plethysm）与显式公式迹（Frobenius–Schur）严格不同：**
   $$\lambda_{\mathrm{Sym}^m}(p^2) = \sum_{j=0}^{\lfloor m/2\rfloor} U_{2m-4j}(\cos\theta_p) \;\Longrightarrow\; \mathbb{E}_{\mathrm{SU}(2)}[\lambda_{\mathrm{Sym}^m}(p^2)] = \frac{1+(-1)^m}{2} \in \{1, 0\},$$
   $$c_{\mathrm{Sym}^m}(p^2) = 2\lambda_{\mathrm{Sym}^m}(p^2) - \lambda_{\mathrm{Sym}^m}(p)^2 = \sum_{r=0}^{m}(-1)^{m-r} U_{2r}(\cos\theta_p) \;\Longrightarrow\; \mathbb{E}_{\mathrm{SU}(2)}[c_{\mathrm{Sym}^m}(p^2)] = \mathrm{FS}(\mathrm{Sym}^m) = (-1)^m.$$
   由于 Sato–Tate 测度 $\frac{2}{\pi}\sin^2\theta\,d\theta = \frac{1}{\pi}(1-\frac{\alpha^2+\alpha^{-2}}{2})d\theta$ 对 $\alpha^2+\alpha^{-2}$ 积分得 $-1$ 而非 $0$，辛型奇数幂 $m=1,3,5$ 具有精确指标 $\mathrm{FS}=-1$，而非素朴 Laurent 常数项启发式给的 $0$。
2. **修复后的全阶根数公式（涵盖 $\mathrm{GL}(6)$ 的 $m=5$ 翻转）：** 对任意偶权 $k$ 新形式，阿基米德局部根数为
   $$\varepsilon_\infty(\mathrm{Sym}^{2r} f) = +1, \qquad \varepsilon_\infty(\mathrm{Sym}^{2r+1} f) = i^{(r+1)((r+1)(k-1)+1)}.$$
   对 $k=2$ 的 $E_{11a1}$，该式给出 $\varepsilon_\infty(\mathrm{Sym}^{2r+1} E_{11a1}) = (-1)^{(r+1)(r+2)/2}$，在 $m=1,3,5$ 依次为 **`-1, -1, +1`**——**纠正了粗略公式 $\varepsilon_\infty = (-1)^m$ 在 $m=5$ 处的失效！** 乘以 Steinberg 有限根数 $\varepsilon_{11}(\mathrm{sp}(m+1)) = (-1)^m$ 后，**$\varepsilon(\mathrm{Sym}^5 E_{11a1}) = (+1)(-1) = -1$** 强制 $L(\frac12, \mathrm{Sym}^5 E_{11a1})=0$；而 $\Delta$（$k=12, N_\Delta=1$）在 $m=3$（$\varepsilon_\infty=i^{46}=-1$）与 $m=5$（$\varepsilon_\infty=i^{102}=-1$）均强制中心零点。于是对数平均 Chebyshev 偏置 $B_{\mathrm{Cheb}}(\mathrm{Sym}^m f) = (-1)^{m+1} - 2\mathrm{ord}_{s=1/2}L(s,\mathrm{Sym}^m f)$ 在 $m=1..5$ 上分别预言 `+1, -1, +1, -1, -1`（$E_{11a1}$）与 `+1, -1, -1, -1, -1`（$\Delta$）。

**定理 2.2（强化后的精确无分歧 $\mathrm{GL}(n)$ Liouville 扭转恒等式）：**
对任意满足 Ramanujan 的尖自守 $\mathrm{GL}(n)$ 表示 $\pi$，Euler 局部分母在每个无分歧素数处满足精确多项式恒等式 $P_\pi(X)P_\pi(-X) \equiv \prod_{j=1}^n(1-\beta_{j,p}^2 X^2)$（对 $\mathrm{Sym}^1$–$\mathrm{Sym}^5$ 在精确 `Fraction` 域通过 0 误差验证），从而
$$L(s, \lambda\cdot\pi) \;=\; \frac{L(2s, \mathrm{Sym}^2\pi)}{L(s,\pi)\,L(2s, \Lambda^2\pi)} \cdot H_\pi^{\mathrm{bad}}(s),$$
其中无分歧素数因子 $H_{\pi,p}(s)\equiv 1$ 恒成立，余因子 $H_\pi^{\mathrm{bad}}(s)$ 仅为**有限坏素数乘积**。在 $\mathrm{GL}(n)$ GRH 下，$L(s,\lambda\cdot\pi)$ 在 $\mathrm{Re}(s)>1/2$ 全纯，故 $w_-=1+\lambda$ 对任意尖自守 $\pi$ 均满足 $\sum_{k\le X}\lambda(k)a_\pi(k) = O_\varepsilon(X^{1/2+\varepsilon})$。（精确注记：对像 $\mathrm{Sym}^3\Delta$ 这样具有中心单零点 $L(\frac12,\pi)=0$ 的辛型表示，分母 $L(s,\pi)$ 的单零点恰好与 $L(2s,\Lambda^2\pi)$ 在 $s=\frac12$ 的单极点相消，使 $L(s,\lambda\cdot\pi)$ 在 $s=\frac12$ 有限非零而非零点。）

### 2.2 表 2A：$\mathrm{GL}(2)$–$\mathrm{GL}(6)$ 根数、实测 Chebyshev 偏置与直接围道 AFE 中心 $L$-值认证

下表全部数值均由 [`verify.py`](verify.py) Part 1 直接从原始 $q$-级数计算并断言通过（全 `10/10` 偏置符号与修复根数公式一致）：

| 模形式 | $m$（$\mathrm{GL}(d)$） | $\varepsilon_\infty$ / $\varepsilon_{\mathrm{fin}}$ / $\varepsilon_{\mathrm{glob}}$ | 理论 $B_{\mathrm{Cheb}}$ | 实测对数均值 $\frac{\psi_{\mathbb{P}}(x)}{\sqrt{x}}$（$x\le 30\text{k}$） | 直接围道 AFE 中心值与解析秩 |
| :--- | :---: | :---: | :---: | :---: | :--- |
| $E_{11a1}$ | $1$（$\mathrm{GL}(2)$） | `-1 / -1 / +1` | `+1` | **`+0.853`** | $L(\frac12, E_{11a1}) = \mathbf{0.253841860856} > 0$（$r=0$） |
| $E_{11a1}$ | $2$（$\mathrm{GL}(3)$） | `+1 / +1 / +1` | `-1` | **`-1.110`** | $\varepsilon=+1$（$r=0$） |
| $E_{11a1}$ | $3$（$\mathrm{GL}(4)$） | `-1 / -1 / +1` | `+1` | **`+0.976`** | $\varepsilon=+1$（$r=0$） |
| $E_{11a1}$ | $4$（$\mathrm{GL}(5)$） | `+1 / +1 / +1` | `-1` | **`-1.529`** | $\varepsilon=+1$（$r=0$） |
| **$E_{11a1}$** | **$5$（$\mathrm{GL}(6)$）** | **`+1 / -1 / -1`** | **`-1`** | **`-1.025`** | **$\varepsilon=-1$ 强制中心零点（修复 $m=5$ 翻转！）** |
| $\Delta$ | $1$（$\mathrm{GL}(2)$） | `+1 / +1 / +1` | `+1` | **`+1.011`** | $L(\frac12, \Delta) = \mathbf{0.792122838646} > 0$（闭式与 AFE 差 $<10^{-11}$，$r=0$） |
| $\Delta$ | $2$（$\mathrm{GL}(3)$） | `+1 / +1 / +1` | `-1` | **`-1.436`** | $L(\frac12, \mathrm{Sym}^2\Delta) = \mathbf{0.505549375223} > 0$（双围道差 $3.11\times 10^{-14}$，$r=0$） |
| **$\Delta$** | **$3$（$\mathrm{GL}(4)$）** | **`-1 / +1 / -1`** | **`-1`** | **`-0.947`** | **$L(\frac12,\mathrm{Sym}^3\Delta)\equiv 0$；$L'(\frac12,\mathrm{Sym}^3\Delta) = \mathbf{1.933257679666} > 0$（$r=1$ 精确！）** |
| $\Delta$ | $4$（$\mathrm{GL}(5)$） | `+1 / +1 / +1` | `-1` | **`-1.201`** | $\varepsilon=+1$（$r=0$） |
| $\Delta$ | $5$（$\mathrm{GL}(6)$） | `-1 / +1 / -1` | `-1` | **`-1.567`** | $\varepsilon=-1$ 强制中心零点 |

- **$\mathrm{Sym}^3\Delta$ 根数与解析秩的独立交叉认证：** 在 $s_0 = 1.8$ 处，直接 Dirichlet 级数估值 `0.99637860` 与近似函数方程 $\mathrm{AFE}(\varepsilon=-1) = \mathbf{0.99637866}$ 吻合至 **`5.42\times 10^{-8}`**，同时以 $>0.23$ 的巨大鸿沟否决 $\mathrm{AFE}(\varepsilon=+1) = 1.23237583$；再经双极点 $w^{-2}$ 围道 Mellin 反演（两条围道移线 $c=2.0$ 与 $c=2.8$ 差 $<10^{-10}$），直接证出 **$L'(\frac12,\mathrm{Sym}^3\Delta) = 1.933257679666 > 0$**，精确确立解析秩 $r=1$。
- **双线性 $5\times 5$ Rankin–Selberg 哥德巴赫噪声地板：** 对 $0\le j\le k\le 4$，双线性扭转 $R_{j,k}(N)=\sum_{p+q=N}\lambda_{\mathrm{Sym}^j}(p)\lambda_{\mathrm{Sym}^k}(q)$ 在 $(j,k)\neq(0,0)$ 处的精确 Sato–Tate 标准差为 $\sigma_{j,k} = \sqrt{(1+\delta_{j,k}\mathbf{1}_{j\ge 1})r_2(N)}$（对角 $j=k\ge 1$ 因有序对 $(p,q),(q,p)$ 贡献同号而多出 $\sqrt{2}$）。在 $N=30{,}000$（$r_2=1{,}204$）上，全部 14 个非平凡扭转的归一化均方根为 **`RMS|z| = 0.945`**（$E_{11a1}$）与 **`0.970`**（$\Delta$），证实高阶尖形式扭转提供的是零均值正交噪声而非加性正性。

---

## 三、Sato–Tate 素数平方偏置与 Rubinstein–Sarnak 对数均值定律（`+72/+216`，严格非逐点）

### 3.1 精确 $\mathrm{SU}(2)$ / CM Clebsch–Gordan 恒等式与 CM $+19.00\%$ 信噪比优势

不依赖任何素性神谕，考虑粗糙无平方因子集 $R_z^{\mathrm{sqf}} = P_1(z)\sqcup S_2(z)$（$z=\lfloor N^{1/3}\rfloor$）上的自守 Catalan 证人 $W_f(n) := 4 - \tilde{a}_n(f)^4$（非 CM）与 $W_{32a}(n) := 9 - \tilde{a}_n(E_{32a})^4$（CM）：
1. **精确自守奇偶恒等式（非 CM）：** 对一切与导体 $N_f$ 互素的无平方因子整数 $n$（[`verify.py`](verify.py) Part 2 在精确 `Fraction` 域对全部 `1,114` 个 $2\le n\le 2{,}000, 11\nmid n$ 无平方因子整数实现 **0 误差** 核验）：
   $$\tilde{a}_n(f)^4 \;=\; \prod_{p\mid n}\bigl(2 + 3\lambda_{\mathrm{Sym}^2 f}(p) + \lambda_{\mathrm{Sym}^4 f}(p)\bigr) \;=\; \underbrace{\tau(n)}_{2^{\omega(n)}} \;+\; \Delta_f(n),$$
   其中 $P_k$ 上的精确方差为 $14^k - 4^k$（$P_1: 10$，$S_2: 180$，$S_3: 2{,}680$）。
2. **精确 CM 分解（修正系数 $3$ 非 $4$）：** 对 CM 曲线 $E_{32a}: y^2=x^3-x$ 及全部奇素数 $p$（在全部 `3,244` 个奇素数 $p\le 30{,}000$ 上精确 `Fraction` **0 误差** 核验）：
   $$\tilde{a}_p(E_{32a})^4 \;=\; 3 + \mathbf{3}\chi_{-4}(p) + 4\lambda_{\psi_2}(p) + \lambda_{\psi_4}(p)$$
   （若误写为 $4\chi_{-4}(p)$，则在 $p\equiv 3\pmod 4$ 处得 $-1\neq 0$）。其 $P_k$ 方差为 $35^k - 9^k$（$S_2$ 上 $1{,}144 = 243 + 901$），单对 $S_2$ 信噪比相对于非 CM 的精确比值为
   $$\frac{6/\sqrt{1144}}{2/\sqrt{180}} \;=\; 3\sqrt{\frac{45}{286}} \;=\; \mathbf{1.189993} \quad (\mathbf{+19.00\%};\;\; P_1\sqcup S_2\text{ 总体 } \mathbf{+21.70\%}).$$

### 3.2 定理 3.1：Rubinstein–Sarnak 对数均值偏置（`+72/+216`）与逐点渐近证伪

**定理 3.1（正交 Frobenius–Schur `+1` 素数平方偏置的严格 Rubinstein–Sarnak 对数均值表述）：**
在 $R_{N^{1/3}}^{\mathrm{sqf}}$ 上，$\mu^2(n)=1$ 已完全剔除 $p_2^2$ 与 $p_2^2 m$ 等非无平方因子项；`w_-`（以及一半强度的真素数 `TRUE`）上出现的 $N^{5/6}/(\log N)^3$ 正偏置，**全部源自无平方因子半素数 $b = q_1 q_2 \in S_2(N^{1/3})$ 的较小素因子 $q_1 \in (N^{1/3}, N^{1/2})$**：
1. $\tilde{a}_p^4 - C_2$ 中的每一个非平凡不可约直和项 $\pi$（非 CM 为 $3\mathrm{Sym}^2 \oplus \mathrm{Sym}^4$，重数和 $c_{\mathrm{FS}}=4$；CM 为 $3\chi_{-4}\oplus 4\theta(\psi_2)\oplus\theta(\psi_4)$，重数和 $c_{\mathrm{FS}}=8$）均为**正交自对偶表示**（$\mathrm{FS}(\pi)=+1$）。在 GRH 及中心非零（$r_\pi=0$）下，显式公式给出
   $$\sum_{p\le u}\lambda_\pi(p)\log p \;=\; -\sqrt{u} \;-\; \sum_{\rho_\pi = 1/2 + i\gamma}\frac{u^{1/2+i\gamma}}{\frac12 + i\gamma} \;+\; O(u^{1/3}).$$
2. 对 `w_-` 加权因子 $2$ 乘以局部负漂移后，$W_f(q_1 q_2)$ 上 `w_-` 加权后的局部正漂移为 $+\frac{8}{\sqrt{q_1}}$（非 CM）与 $+\frac{24}{\sqrt{q_1}}$（CM）（修正无权 $4/12$ 与 `w_-=2` 混写的旧笔误）。将其对 $q_1\in(N^{1/3}, N^{1/2})$ 积分（利用 $\frac{1}{\log q_1 \log(N/q_1)}\sim\frac{9}{2(\log N)^2}$ 与 $\int_{N^{1/3}}^{N^{1/2}}\frac12 q_1^{-3/2}\,dq_1\sim N^{-1/6}$），得到精确的 **Rubinstein–Sarnak 对数均值偏置**：
   $$\mathrm{LogMean}_{w_-}^{\mathrm{FS}}(W_f; N) \;\sim\; \mathbf{+72\,\mathfrak{S}(N)\frac{N^{5/6}}{(\log N)^3}} \quad (\text{非 CM}), \qquad \mathbf{+216\,\mathfrak{S}(N)\frac{N^{5/6}}{(\log N)^3}} \quad (\text{CM } E_{32a}),$$
   带精确次主项因子 $1 - \frac{3}{\log N} + O(\frac{1}{(\log N)^2})$（[`verify.py`](verify.py) Part 2 在 $N=10^{1000}$ 数值积分给出 **`71.906`** 对比 $72(1-3/\ln N) = \mathbf{71.906}$、CM **`215.719`** 对比极限 $216$）；`TRUE` 携带同型偏置的精确一半（`+36` / `+108`）。
3. **关键敌对复核修订（严格非逐点渐近！）：** 上述显式公式中的零点振荡项同样产生**完全同阶**的振荡贡献 $9 C_2\sum_\pi m_\pi \sum_\gamma \frac{N^{i\gamma/3}}{1/2 - i\gamma} \cdot \Theta\!\bigl(\frac{N^{5/6}}{(\log N)^3}\bigr)$，它具有有限对数方差与无界 $\Omega_\pm(1)$ 变号。在 $X\in[200, 30{,}000]$ 的 201 个对数等距检验点上，虽然全部 5 支表示的对数均值均严格为负（$<-0.4$），但其极大值全部反复穿越零点进入正区（`11_Sym2` 达 `+0.32`、`11_Sym4` 达 `+0.87`、`11_a4-2` 达 `+0.64`）。**因此 `+72/+216` 绝不能表述为逐点确定性渐近式，而是严格的 Rubinstein–Sarnak 对数均值；信偏比 $\mathrm{SBR}(N)=\Theta(N^{1/6}\log N)$ 在典型/正对数密度意义下成立**（GRH 最坏界 $O(N^{5/6}/\log N)$ 仍远小于主项 $N/(\log N)^2$）。

### 3.3 双重自守次级锁（后 Clebsch–Gordan 导体修正 + 极部坍缩与筛维倍增）

- **锁 A（后 Clebsch–Gordan 不可约导体壁垒）：** 未分解张量幂 $\pi_E^{\otimes 4}$ 在 $\mathrm{GL}(16)$ 上具有模 $q\sim N^{1/2}$ 解析导体 $q^{16}\sim N^8$（Voronoi 对偶 $N^7$）；经 Clebsch–Gordan 分解后，在 $R_{N^{1/3}}^{\mathrm{sqf}}=P_1\sqcup S_2$ 上的极小不可约障碍仍是 $\mathrm{GL}(3)$（$\mathrm{Sym}^2$，对偶 $N^{1/2}$）、$\mathrm{GL}(5)$（$\mathrm{Sym}^4$，对偶 $N^{3/2}$）以及 $S_2$ 上最高达 10 次的卷积 $\mathrm{Sym}^4*\mathrm{Sym}^4$（导体 $N^5$，对偶 $N^4$），依然远超现有 $\mathrm{GL}(2)\times\mathrm{GL}(2)$ 移位卷积技术。
- **锁 B（极部坍缩与筛维抬升 $\kappa=2,3$）：** 即使假定全知神谕给出 $\Delta_f(N-p)$ 的 $O_\varepsilon(N^{1/2+\varepsilon})$ 相消，剩余极部和 $\sum_{N-p\in R_{N^{1/3}}^{\mathrm{sqf}}}(4-\tau(N-p))$ 逐项等于 $2 r_{P,P}(N; N^{1/3})$（$N=30{,}000, z=31$ 精确验证 `2404 === 2*1202`，`w_-` 上恒 `0`），即为经典奇偶锁定的 $s=3$ Buchstab 恒等式（乘积模 $d\cdot m \le N^{7/6} > N$）。同时，用 $\tilde{a}_n^4$ 加权反而将筛维从 $\kappa=1$ 抬升至 $\kappa=2$（非 CM）或 $\kappa=3$（CM），而 Liouville 扭转 $L(s, \lambda\tilde{a}^4)$ 在 $s=1$ 处获得精确整数阶零点 $(s-1)^{+\kappa}$（局部分子无退化，如精确验证 $L_2(1, \lambda\tilde{a}_{11a1}^4) = -4/5 \neq 0$），完整保留 Liouville 正交性。

---

## 四、Siegel 零点奇偶悖论：`1 - \sqrt{6}/\pi`、精确 $\theta_*$ 区间与后 2026 GRH 反讽

### 4.1 偶/奇二次特征的精确乘法极性二分

对任意基本判别式 $D\neq 1$ 及与 $D$ 互素的整数 $n$，恒有 $\lambda(n)\chi_D(n) = (-1)^{\Omega_{\mathrm{split}}(n)}$。当 $D\mid N$ 且 $(p,D)=1$ 时，
$$\lambda(N-p) \;=\; \chi_D(-1)\,\chi_D(p)\,(-1)^{\Omega_{\mathrm{split}}(N-p)}.$$
在独立 $\varepsilon$-分裂素数模型（$\delta=1-2\varepsilon$）下，对全部基本判别式与 $D\mid N$，哥德巴赫配对倍率精确等于
$$\frac{P_{\mathrm{biased}}(N)}{P_{\mathrm{unif}}(N)} \;=\; 1 + \chi_D(-1)(1-2\varepsilon)^2 \;=\; \begin{cases} 2 - 4\varepsilon(1-\varepsilon) \to 2 & (D>0,\text{ 偶特征}), \\ \mathbf{4\varepsilon(1-\varepsilon)} \to 0 & (D<0,\text{ 奇特征}), \end{cases}$$
该精确有理公式已在全部 `49` 个 $|D|\le 80$ 基本判别式（含合数与 2-进判别式 $-4, \pm 8$）上经 `Fraction` **0 误差**认证。奇特征 $D<0$ 在 $D\mid N$ 上迫使每对互素哥德巴赫对必为 `惰性 + 分裂`，故压制按 $\varepsilon$ **线性**缩放（而非 $\varepsilon^2$）；而当素数 $|D|=q\nmid N$ 时，无论 $D$ 正负，将 $p$ 限制在 $\mathcal{A}_{--}(N)$（占一半惰性素数）均强制 $\chi_D(N-p)=-1$，产生 `2x` 对 `0x` 的极性分裂。

### 4.2 定理 4.1：着色 $\mathrm{PD}(1)$ 的三区 $(\theta,\varepsilon)$ 相图与 $\theta_* \in [0.5243975, 0.5243988]$ 认证

在分裂概率 $\varepsilon\in[0,1/2]$ 的着色 $\mathrm{PD}(1)$ 空间 $\Delta_{\mathrm{col}}^-$（$\chi=-1$，即奇数个惰性部）上，已知 $\mathcal{V}_\theta^{\mathrm{col}} + \chi\mathcal{V}_\theta^{\mathrm{col}}$ 呈现精确三区相变：
1. **$\theta < 1/2$ 全免疫：** 对一切 $\varepsilon\in[0,1/2]$（甚至理想 Siegel 零点 $\varepsilon=0$），纯奇隙密度 $f_m$ 均给出有界无素数幸存者，故 $\theta_{\mathrm{crit}}(\varepsilon=0)=1/2$。
2. **$\theta = 1/2$ 无上界帽悖论与精确关停阈值 $\theta_*$：**
   - 若仅知**未着色** $\mathcal{V}_\theta+\chi\mathcal{V}_\theta$，显式无素数密度 $f_-^{\mathrm{even}}(\mathbf{x}) = \frac{1+\lambda(\mathbf{x})}{1-\lambda(\mathbf{x})\delta^{|\mathbf{x}|}}$ 在任意 $\varepsilon>0$ 及一切 $\theta<1$ 下均存活；加上筛上界帽 $0\le f\le M$ 后，精确边界为 $\varepsilon_{\mathrm{primal}}^{\mathrm{uncol}}(M) = \frac{1-\sqrt{1-2/M}}{2}$（$M=2,3,4$ 依次为 `0.500000, 0.211325, 0.146447`）。
   - **令人意外的是，即使掌握全部着色信息 $\mathcal{V}_\theta^{\mathrm{col}}+\chi\mathcal{V}_\theta^{\mathrm{col}}$，若不施加筛上界帽 $f\le M$**，则在 $T_3^{\mathrm{III}}(\theta)$ 与隐分裂半素数 $P_2^{\mathrm{hid}}(\theta)=\{(x_0,I),(1-x_0,S): x_0\in(2\theta-1,1-\theta)\}$ 上构造的显式无素数密度 $f = 1+h \ge 0$ 只要满足 $2(1-\varepsilon)^2\mu(T_3(\theta))\ge 1$ 即全部存活！
   - 在已证 GRH 水平 $\theta=1/2$ 处，$2\mu(T_3(1/2))=\frac{\pi^2}{6}$，因此无界着色无素数幸存者覆盖整个区间
     $$\varepsilon \;\in\; \left(0,\; 1 - \frac{\sqrt{6}}{\pi}\right] \;=\; \bigl(0,\; \mathbf{0.220303198766\dots}\bigr]$$
     （注记：必须写严格 $0<\varepsilon$；在精确 $\theta=1/2$ 处 $h$ 在 $x_0\to\frac12^-$ 有 $L^p$ 可积对数发散，而在任意 $\theta\in(1/2,\theta_*)$ 上一致有界）。该机制从第一性原理说明为何 Friedlander–Iwaniec（2003）与 Heath-Brown（1983）在 $\theta=1/2$ 必须把 $W_{\mathrm{FI}}^{(1/2)}$ 与上界筛 $0\le f\le M$ 耦合。
   - **50 位十进制严区间认证关停点：** 满足 $2\mu(T_3(\theta_*)) = 1$ 的唯一临界阈值由凸性切线/割线严格外舍入区间法（[`verify.py`](verify.py) Part 3）锁定在
     $$\theta_* \;\in\; \bigl[\mathbf{0.5243975},\; \mathbf{0.5243988}\bigr]$$
     （认证 $2\mu(T_3(0.5243975)) \ge 1.00000832 > 1$ 且 $2\mu(T_3(0.5243988)) \le 0.99998514 < 1$）。
3. **带帽 $0\le f\le M$ 的全 $k$ 着色对偶与两项敌对复核修订：**
   - 纯 $\mathcal{V}_{1/2}^{\mathrm{col}}$ 泛函 $W_{\mathrm{FI}}^{(1/2)}(\mathbf{x}_{\mathrm{col}}) = 2\sum_{\sigma(S)<1/2}\chi(S)(\frac12-\sigma(S))$ 在 $\Delta_{\mathrm{col}}^-$ 上逐点满足精确恒等式 $W_{\mathrm{FI}}^{(1/2)} = \mathbf{1}_{P_1} + \mathbf{1}_{n_I=1,n_S\ge 1} 2^{n_S} x_0$（在 `Ewens(6)` 全部着色奇惰性状态上精确 `Fraction` 0 误差认证），在基本引理极限 $\nu\to 0^+$（固定 $\Lambda_S=\varepsilon\ln(1/\nu)$）下给出精确 Poisson 分裂强制门槛
     $$\Lambda_S \;<\; \frac{1}{2}\ln\!\left(\frac{M}{M-1}\right) \qquad \bigl(M=4:\; \mathbf{0.143841};\quad M=2:\; \mathbf{0.346574}\bigr).$$
   - **修订 1（固定 $\nu$ 粗糙集泄漏边界）：** 在固定 $\nu$ 的 $\Omega_\nu$ 上，不等式 $(M-1)\int_1^{1/\nu-1}\omega_1(u)\,du < 1$ 即使在**已证 GRH $\varepsilon=1/2$** 也会在 $\nu > \mathbf{0.28044}$（$M=2$）或 $\nu > \mathbf{0.41743}$（$M=4$）触发 $f(P_1)>0$，表明大固定 $\nu$ 的 $\Omega_\nu$ 条件化已暗含超出 $\mathcal{V}_{1/2}^{\mathrm{col}}$ 的信息；纯 $\theta=1/2$ 筛法杠杆严格对应基本引理极限 $\nu\to 0^+$。
   - **修订 2（反事实 $\mathrm{Ein}(c/\eta)$ 定理的小分裂素数边界）：** 50 位精度求解 $\mathrm{Ein}(c/\eta)=\ln\frac{M}{M-1}$ 得精确根 $c/\eta = \mathbf{0.31016706}$（$M=4$）、`0.45177134`（$M=3$）、`0.84174777`（$M=2$）。但反事实 Siegel 零点并不禁止小素数分裂（如 $D\equiv 1\pmod 8 \implies \chi_D(2)=+1$），将任意小素数 $q$ 由惰性改为分裂会给未截断 $\Lambda_S(D^c)$ 精确加上 $+1/q$（故 $\chi_D(2)=+1$ 强制 $\Lambda_S(D^c)\ge 1/2 > 0.34657$ 恒不破界！）。因此反事实渐近 $\Lambda_S \sim \frac12\mathrm{Ein}(c/\eta)$ 必须限定在**粗糙截断 $\Lambda_S(X^\nu, X)$** 或**小素数全惰性条件**（$P_{\mathrm{split}}(D)\to\infty$，使 $L(1,\chi_D)/(1-\beta_1)\sim\zeta(2)$ 精确抵消 $-\log\zeta(2)$）。

### 4.3 后 2026 已证 GRH 定量反讽与高惰性判别式实测

在 2026 已证 $\mathrm{GL}(1)$ Dirichlet GRH 下，不存在 Landau–Siegel 零点，任何真实基本判别式（包括冠军判别式 $+214{,}037$ [$P_s=61$]、$-1{,}333{,}963$ [$P_s=53$]、Heegner $-163$ [$P_s=41$]，乃至经 CRT 构造并由 64 基 Miller–Rabin + 强 Lucas Baillie–PSW 检验在前 46 个素数 $p\le 199$ 全惰性的 **84 位素判别式** $D_{\mathrm{CRT},199}^+$ [$P_s=211$] 与 $D_{\mathrm{CRT},199}^-$ [$P_s=233$]）最终均被 GRH 拖回 $\varepsilon_{\mathrm{eff}}\to 1/2$ 中线：即使 84 位 $D_{\mathrm{CRT},199}^+$ 也在 $p = \mathbf{1{,}427}$ 逃离 $M=4$ 破奇偶区、在 $p = \mathbf{53{,}323}$ 逃离 $M=2$ 破奇偶区（[`verify.py`](verify.py) Part 3 实测认证）。

---

## 五、精确有理域 Bernstein 连续证明 $M_2(\Delta_2)$ 与二分 Maynard–Tao 算子奇偶锁

### 5.1 定理 5.1：零浮点精确 $\mathbb{Q}$ 连续认证 $M_2(\Delta_2) \in [1.385933275998194,\, 1.385933280]$

在线性二分 Maynard–Tao 筛法（正向形式 $\mathcal{L}_+(n)=\{n+a_r\}_{r=1}^m$，反射形式 $\mathcal{L}_-(n)=\{N+b_s-n\}_{s=1}^k$）中，单素数期望满足 $S_2^{(j)}/S_1 \sim \frac{\theta}{2} J_j(F)/I_K(F)$，强制跨侧同时出素数（即有界移位哥德巴赫 $\exists h\in\mathcal{A}+\mathcal{B}: N+h=p+q$）要求 $\theta\cdot M_{\mathrm{bip}}(\alpha,\beta;\mathcal{R}) > 2$。在标准单纯形 $\Delta_2 = \{t_1+t_2\le 1\}$ 上，古典与二分 Maynard–Tao 重合于自伴正核算子 $(Kg)(t) = (1-t)g(t) + \int_0^{1-t} g(u)\,du$ 的主特征值 $M_2(\Delta_2) = \|K\|_{L^2[0,1]}$。

**精确 $\mathbb{Q}$ 连续认证（修复原浮点格点采样并收紧带宽 $500\times$）：**
由 16 次移位 Legendre Galerkin 近似特征向量取整得有理多项式 $g_0\in\mathbb{Q}[t]$，在纯 `Fraction` 域精确施加算子得 $g_1 = K(g_0)$ 与 $Kg_1 = K(g_1)$（自动满足 $g_1(1)=(Kg_1)(1)=0$），精确整除 $(1-t)$ 得到 $g_1(t)=(1-t)q(t)$ 与 $(Kg_1)(t)=(1-t)r(t)$（[`verify.py`](verify.py) Part 4 全程零浮点认证）：
- **精确有理 Rayleigh 下界：** 取 $F(t_1,t_2)=g_1(t_1)+g_1(t_2)$，
  $$M_2(\Delta_2) \;\ge\; \frac{\langle K g_1, K g_1\rangle}{\langle g_1, K g_1\rangle} \;=\; \mathbf{1.385933275998194\dots}$$
- **精确有理 Bernstein 连续上界：** 在整个连续区间 $t\in[0,1]$ 上，二进 Bernstein 系数在 `1` 个单元内认证 $q(t)>0$，并在 `7` 个二进单元内认证 $\frac{138593328}{10^8}q(t) - r(t) > 0$，由正核 Schur–Collatz–Wielandt 定理严格确立
  $$M_2(\Delta_2) \;\in\; \bigl[\mathbf{1.385933275998194},\;\; \mathbf{1.385933280}\bigr] \qquad \bigl(\text{带宽 } 4.00\times 10^{-9},\;\; 9\text{ 位四舍五入展示 } [1.385933276, 1.385933280]\bigr),$$
  严格小于 $2\ln 2\approx 1.386294 < 2$。（诚实精度注记：真实下界 $1.385933275998194\dots$ 略低于 $1.385933276$ 约 $1.8\times 10^{-12}$，故严格外舍入下端保留 15 位 $1.385933275998194$，上端精确有理数 $1.385933280$。）

### 5.2 全局极大性、`GEH` 尖锐不连续、算子代数二次锁与 Goldbach–Chen 相变

1. **成对纤维重标度严格全局极大性：** 对任意 $(m,k)\neq(1,1)$ 与非退化权重 $(\alpha,\beta)$，逐纤维缩放到 $\Delta_2$ 证明 $M_{\mathrm{bip}}(\alpha,\beta;\Delta_{m+k}) \le M_2(\Delta_2)(1-\eta\rho^*(\eta)) < M_2(\Delta_2) < 2$；对角 $(k,k)$ 以 $\frac{\log(2k)}{k}\to 0$ 坍缩，而非对称脊 $(1,k)$ 借 Birman–Schwinger 束缚态保持 $1 < \Lambda(1,1/k) \le M_{\mathrm{bip}}(1,k;\Delta_{1+k}) \to 1^+$。
2. **`GEH` 支撑尖锐不连续性：** 在 $\mathcal{R}_{m+k}^{\mathrm{GEH}} = \{\sum_{i\neq j} t_i\le 1\}$ 上，只要 $m+k\ge 3$，对任意跨侧对 $(r,s)$ 皆存在第三指标 $j\notin\{r,s\}$ 迫使 $t_r+u_s\le 1$，零延拓立得 $M_{\mathrm{bip}}(\alpha,\beta;\mathcal{R}_{m+k}^{\mathrm{GEH}}) \le M_2(\Delta_2) < 2$（精确有理例 $\mathrm{Vol}(\mathcal{R}_3^{\mathrm{GEH}})=1/4, J_1(1)=7/48$）；唯有 $(1,1)$ 因缺第三指标跃升至 $\mathcal{R}_2^{\mathrm{GEH}}=[0,1]^2$ 达到**精确 `2`**（仍永不 $>2$）。
3. **定理 5.2（$C_{\mathrm{up}}=2$ 处的无条件算子代数二次奇偶锁与逆向桥）：** 对最优二次证书族 $\Phi_r(X,Y)=\frac{2}{r+1}(X+Y)-1-\frac{2}{r(r+1)}(\binom{X}{2}+\binom{Y}{2})$，在 $L^2([0,1]^{m+k})$ 上引入交换坐标平均正交投影 $A=\sum P_r^+, B=\sum P_s^-$，在 Selberg 孪生上界奇偶地板 $C_{\mathrm{up}}=2$ 处有纯算子恒等式
   $$\mathcal{Q}_{m,k}^{(r)}(F;\theta,2) \;=\; \bigl\langle F,\; (q_\theta^{(r)}(A)+q_\theta^{(r)}(B))F\bigr\rangle \;\le\; 0, \qquad 2r(r+1)q_\theta^{(r)}(a) := -a(a-1)\theta^2 + 2ra\theta - r(r+1) \le 0,$$
   对一切 $m,k,r\ge 1, \theta\in(0,1]$ **零 Chowla 假设**无条件成立（已在 `Fraction` 域全格验证）。反之该锁锋利：只要能对**耦合全部 $K$ 个线性型的 Maynard 加权同侧素数对**把上界常数压至 $C_{\mathrm{up}}=2-\varepsilon$（注意不是未加权普通孪生素数），仅凭无条件 BV（$\theta=1/2$）即可强制有界移位二元哥德巴赫。
4. **`GEH[1]` $k=3$ 逃逸解剖与无条件 Goldbach–Chen 基准：** 在统一容许三元组 $\{n;\; N-n, N+6-n\}$ 的 8 状态超立方体精确有理 LP 上，满 `GEH[1]` 强制无色 $\min\mathbb{P}(N_-\ge 2)=1/4$（破奇偶得 $H_1\le 6$），却使二分哥德巴赫 $\min\mathbb{P}(X_1(Y_1+Y_2)\ge 1)=0$，由精确二分敌手 $W_{\mathrm{bip}}^{(1,2)}$ 将 100% 强制双素数事件导入纯同侧间隔-6 素数对（$X_1=0, Y_1=Y_2=1$，同侧对精确翻倍 $C_{\mathrm{up}}=2$）。相对地，利用精确闭式核 $K_{P_2}(u,v)=1+\ln\frac{1-\max(u,v)}{\max(u,v)}$，无切换 2D Maynard–Tao 给出单偶数 $1+2$ 的精确门槛 $\theta_{\mathrm{GEH}}^*=\mathbf{0.5506}$，并在**无条件 $\theta=1/2$**（对 $a=N$ 一致）直接给出单偶数 $N=P_2+P_2$（`1.3731 > 1`）、$N=p+P_3$（`1.1177 > 1`，含 $E_3=0.192344$）及最小容许 7 元组 $\{0,2,6,8,12,18,20\}$ 上的三联 $P_2$。

---

## 六、Bourgain $p\to 2^+$ 端点限制壁垒、Lorentz 弱型地板与无条件 $\mathrm{PD}(1)$ 转移上限 `32.764%`

### 6.1 定理 6.1：临界窗 $p = 2 + c/\log N$ 的精确主副弧相变与 Hölder 地板

在 2026 已证 $\mathrm{GL}(1)$ Dirichlet GRH 下的不交主弧 $\mathfrak{M}(N^\theta)$（$\theta\le 1/2^-$）上，素数指数和 $S(\alpha)=\sum_{n\le N}\Lambda(n)e(n\alpha)$ 满足
$$\int_{\mathfrak{M}(Q,W)} |S(\alpha)|^p\,d\alpha \;\sim\; C_{\mathrm{int}}(p)\,\mathcal{Z}_{\mathrm{Res}}(p;Q)\,N^{p-1}, \qquad C_{\mathrm{int}}(p)=\int_{-\infty}^\infty |\mathrm{sinc}(t)|^p\,dt, \quad \mathcal{Z}_{\mathrm{Res}}(p;Q)=\sum_{q\le Q}\frac{\mu(q)^2}{\phi(q)^{p-1}},$$
其精确端点分析如下（[`verify.py`](verify.py) Part 5 全面复核）：
1. **精确闭式常数与端点导数：** $C_{\mathrm{int}}(2)=1$、$C_{\mathrm{int}}(3)=0.769319$（严格大于带号积分 $3/4$）、$C_{\mathrm{int}}(4)=2/3$、$C_{\mathrm{int}}(6)=11/20$，以及**精确闭式导数恒等式 $C_{\mathrm{int}}'(2) = \gamma - 1 \approx -0.42278434$**（由 $\log|\sin u|$ 的 Fourier 展开与三角帐篷核正交性及 Mellin 微分得出）。
2. **两项临界窗渐近与极点衔接：** 对 $p = 2 + c/\log N$（$c>0$ 固定），精确 Euler 恒等式 $c_{\mathrm{MV}}-\gamma+c_{\mathrm{Euler}} \equiv G'(1)$（逐素数项误差 $<10^{-15}$）给出两项渐近
   $$\mathcal{Z}_{\mathrm{Res}}\!\left(2+\frac{c}{\log N};\; N^\theta\right) \;=\; \frac{1-e^{-c\theta}}{c}\log N + c_{\mathrm{MV}} + (1-e^{-c\theta})c_{\mathrm{Euler}} + O_c\!\left(\frac{1}{\log N}\right)$$
   （在 $Q=50{,}000$ 处对 $c\in[0,8]$ 最大相对误差 `< 0.992%`），在 $c\to 0^+$ 无缝回到 $\theta\log N + c_{\mathrm{MV}}$，在 $c\to\infty$ 给出精确一阶极点 $C_{\mathrm{Res}}(p) \ge (p-2)^{-1} + \gamma + G'(1) + O(p-2)$。
3. **副弧 $L^p$ 相变律与 Hölder 不可约地板：** 在已证 GRH 边界 $\theta=1/2^-$，副弧 $L^p$ 能量占比服从普适相变律
   $$\eta_{\mathfrak{m}}\!\left(2+\frac{c}{\log N};\; \frac12^-\right) \;\sim\; \frac{1}{1 + \frac{2}{c}(e^{c/2}-1)},$$
   从 $c=0$ 的 `50.00%` 分别在 **$c_{10\%}=6.9480$**（$p_{10\%}=2+6.9480/\log N$）跌破 `10%`、在 **$c_{1\%}=12.9255$**（$p_{1\%}=2+12.9255/\log N$）跌破 `1%`，且 $\eta_{\mathfrak{m}}=o(1) \iff (p-2)\log N\to +\infty$。将 Hölder 不等式 $\int_0^1|S|^2 \le (\int_0^1|S|^p)^{2/p}$ 在 Bourgain 锐极点 $(p-2)^{-1}$ 上对全部 $p>2$ 取下确界，在**唯一极小点 $p^* = 2 + \frac{2}{\log N}$** 处撞上不可约地板
   $$\inf_{p>2}\bigl(C_{\mathrm{Res}}(p) N^{p-1}\bigr)^{2/p} \;\ge\; \left(\mathbf{\frac{e}{2}} - o(1)\right) N\log N \;\approx\; \mathbf{1.359141}\,N\log N \;>\; \int_0^1 |S(\alpha)|^2\,d\alpha,$$
   连 Parseval 自身的主常数 `1` 都无法触及。

### 6.2 Orlicz/Lorentz 弱型地板、Green 转移双重坍塌与无条件 $\mathrm{PD}(1)$ 上限 `32.764%`

1. **Orlicz 与 Lorentz $L^{2,r}$ 端点不可能性：** 副弧主体满足 $|S|/\sqrt{N}\asymp\sqrt{\log N}$ 且服从 Rayleigh / $\mathrm{Exp}(1)$ 分布，任何对数 Orlicz 阻尼 $\Phi_\gamma(u)=u^2(\log(2+u))^{-\gamma}$ 至多节省 $(\log\log N)^{-\gamma}$；所有 Lorentz 范数满足闭式 $\|S\|_{L^{2,r}(\mathfrak{m})}^2 = \frac{2}{r}\Gamma(1+r/2)^{2/r} E_{\mathfrak{m}} \to \frac{1}{e}E_{\mathfrak{m}} \sim \frac{1}{2e}N\log N$，且无需任何随机假设即可由 Paley–Zygmund 常数 $\frac{4}{27}$ 与**精确锐利层蛋糕下界** $\|S\|_{L^{2,\infty}(\mathfrak{m})}^2 \ge \frac{E_{\mathfrak{m}}}{2\log(2M^2/\mu_{\mathfrak{m}})}$（在 $A=e/2$ 唯一相切）无条件托底。在 $N=16{,}384$（$\theta=0.45$）上的无混叠基-2 FFT 实测得 $\|S\|_{L^{2,\infty}}^2/E_{\mathfrak{m}}=\mathbf{0.3615}$（对比 $1/e=0.3679$，远高于 PZ 地板 `0.0442`），并同步验证 $\mathrm{Lock}\,\eta_1^{\mathrm{dbl}}$ 的副弧四次矩正交混合律 $1+(4\rho+2\rho^2)/\kappa_T$（$N=16{,}382$ 实测 `7.056x` 对比预测 `6.435x`）。
2. **Green 转移原理的双重坍塌：**（i）解析端，$k$ 元线性方程的 Hölder–Bourgain 限制窗 $2 < p < k$ 在 $k=2$ 处坍缩为空集 $\varnothing$；（ii）稠密模型端，显式对跖抛硬币集 $A_{\mathrm{coin}}$ 同时具备密度 $1/2$、精确零哥德巴赫 $r_{A_{\mathrm{coin}}}(N)\equiv 0$ 与最优 Gowers $U^2$-一致范数 $\|\mathbf{1}_{A_{\mathrm{coin}}}-\frac12\|_{U^2} \sim (3/16)^{1/4}N^{-1/4} \approx \mathbf{0.65804}\,N^{-1/4}$（$N=16{,}384$ FFT 实测 `0.65768`），证明密度 $\delta\le 1/2$ 的稠密模型转移永不能强制 $a+b=N$。
3. **定理 6.2（统一相对素数密度层级与 $\mathrm{PD}(1)$ 无条件 `32.764%` 天花板）：**
   借 Hahn–Banach 对偶将转移优函数与 $\mathrm{PD}(1)$ 变分常数 $M_{+,U}^*(\theta)$ 精确连通，得到统一层级链：
   $$\frac{\theta}{2} \;=\; \delta_{\mathrm{rel}}^{\mathrm{global},*}(\theta) \;\le\; \delta_{\mathrm{rel}}^{\mathrm{fixed},*}(\theta) \;=\; 1 - \frac{1}{M_{\mathrm{signed}}^*(\theta)} \;\le\; 1 - \frac{1}{M_{+,U}^*(\theta)} \;=\; 2\,\delta_{\mathrm{two}}^*(\theta) \;\le\; \frac{1}{2}.$$

| 分布水平 $\theta$ | 全局无尺度上限 $\theta/2$（Selberg 精确） | 固定尺度 $\mathrm{PD}(1)$ 上限 $1-1/M_{+,U}^*$（多多项式偶权） | 粗糙单层 $\mathrm{PD}(1)$ 上限 | 距 `50%` 鸽笼墙缺口 |
| :---: | :---: | :---: | :---: | :---: |
| **`1/2`（2026 已证 GRH）** | **`25.000%`** | **`32.764%`**（$1-1/1.48730$，**$\mathrm{PD}(1)$ 内 100% 无条件**） | `39.741%`（$1-1/1.65950$） | **`17.236%`** |
| `0.55` | `27.500%` | `41.250%` | `47.285%` | `8.750%` |
| `0.59` | `29.500%` | `44.250%` | `49.239%` | `5.750%` |
| `17/27`（`0.6296`） | `31.481%` | `47.222%`（`17/36`） | `50.000%` | `2.778%` |
| **`1`（满 EH）** | **`50.000%`** | **`50.000%`** | **`50.000%`** | **`0.000%`（零余量撞墙）** |

> **关键敌对复核升级：** 在 $\mathrm{PD}(1)$ 内部，界定固定尺度非负优函数期望 $\mathbb{E}_{\mathrm{PD}(1)}[W]$ 仅需在 $\mathrm{PD}(1)$ 上直接测试多项式偶权 $f_{\mathrm{Poly5}}\le 1.48730$，**完全不依赖整数上的任何 Chowla 假设**；因此 $\delta_{\mathrm{rel}}^{\mathrm{fixed},*}(1/2) \le \mathbf{32.764\%}$ 在 $\mathrm{PD}(1)$ 模型内是 **100% 无条件**定理。

---

## 七、离线复核与证据边界

在本目录执行：

```sh
py -3 -E -S -B -X utf8 verify.py
```

脚本仅依赖 Python 3.12+ 标准库，离线、确定性，无外部求解器与网络访问，全五部分断言在约 `11s` 内全部通过（`< 25s` 预算）：
- **Part 1：** $E_{11a1}, E_{32a}$ 点计数与 Niebur/mod-691 真值、$m=1..5$ 精确 `Fraction` Plethysm/FS/无分歧 $H_{\pi,p}\equiv 1$ 恒等式、10/10 实测 $\mathrm{GL}(2)$–$\mathrm{GL}(6)$ 偏置（含 $m=5$ $E_{11a1}$ 翻转）、直接围道 AFE 中心 $L$-值与 $L'(\frac12,\mathrm{Sym}^3\Delta)=1.933257679666>0$、全部 4 项总矩阵修订数值、$\chi_M$-锁 `-1.000000`、$A_{30000}^*$ 容许反例与 $5\times 5$ 双线性 Rankin–Selberg 噪声地板；
- **Part 2：** Eisenstein $\Delta$、精确 `Fraction` 自守奇偶恒等式与 CM $3\chi_{-4}$ 校验、$+19.00\%$ CM 信噪比、$s=3$ 极部坍缩、`+72/+216` 对数均值积分收束、201 点零点振荡正值穿越（证伪逐点渐近）与精确 $L_2(1,\lambda\tilde{a}_{11a1}^4)=-4/5$；
- **Part 3：** 50 位 `Decimal` 认证 $1-\sqrt{6}/\pi$ 与 $\theta_*\in[0.5243975, 0.5243988]$、全部 49 个 $|D|\le 80$ 基本判别式精确倍率、`Ewens(6)` 全部着色奇惰性状态上的 $W_{\mathrm{FI}}^{(1/2)}$ 精确恒等式、固定 $\nu$ 泄漏阈值、`Ein` 50 位根与 $+1/q$ 小素数修正，以及 84 位 CRT 判别式在已证 GRH 下的实测逃逸；
- **Part 4：** 零浮点精确 `Fraction` Rayleigh 下界与 1+7 单元 Bernstein 连续认证 $M_2(\Delta_2)\in[1.385933275998194, 1.385933280]$、精确 `Fraction` 算子锁 $q_\theta^{(r)}(a)\le 0$ 与 `GEH[1]` $k=3$ 100% 逃逸及 $K_{P_2}$ 基准；
- **Part 5：** Simpson 复核 $C_{\mathrm{int}}(2,3,4,6)$ 与 $C_{\mathrm{int}}'(2)=\gamma-1$、$Q=50{,}000$ 两项 $\mathcal{Z}_{\mathrm{Res}}$ 精度、$c_{10\%}/c_{1\%}$ 与 Hölder $\frac{e}{2}$ 地板、层蛋糕锐度、$N=16{,}384$ 无混叠 FFT 的 Lorentz 弱型、`Lock` 四次矩混合律与 $A_{\mathrm{coin}}$ $U^2$ 实测，以及 `25.00% <= 32.764% <= 39.741% <= 50%` 无条件层级校验。

**诚实证据边界：** 上述离线脚本认证所有有限代数恒等式、有理区间证书、大整数模系数、围道 AFE 估值与离散 FFT 诊断；渐近极限、连续相变及条件框架归约的逻辑依赖正文证明，且本专题未提供任何新的 Lean 形式化模块，亦未解决逐偶数整数二元哥德巴赫猜想（$1+1$）。
