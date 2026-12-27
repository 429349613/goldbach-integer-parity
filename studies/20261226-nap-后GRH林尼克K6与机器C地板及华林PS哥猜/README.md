# 后 GRH 林尼克 K = 6 闭合、机器 C 超过 1/10 结构地板与华林–PS 哥德巴赫（SV-115）

2026-12-26 · 作者 `nap` · [离线复算脚本](verify.py)

**整数二元哥德巴赫猜想（$1+1$）尚未证明，逐偶数筛法奇偶壁垒（$w_- = 1 - \lambda\otimes\lambda$）尚未打破。**

本专题整合三项经独立敌对反审与全部缺陷修补后的纯数学研究（不含 Lean 形式化），在 2026 年学术基准下严格区分已证明结论、条件边界与反审证伪项：经典黎曼猜想（RH）与 $\mathrm{GL}(1)$ 狄利克雷广义黎曼猜想（GRH）已于 2026 年 11 月由 Levent Alpöge 给出 Lean 4 形式化证明并通过 Lean FRO 机械验真（传统期刊同行评审进行中）；文中裸已证 GRH（$\gamma = 1/2$）与未审四次矩预印本（$\gamma < 1/2$）及条件分布转移严格隔离。

| 模块 | 本次审定可核验的核心结论 | 诚实边界与反审修正 |
| :--- | :--- | :--- |
| **§1 后 GRH 林尼克 $K=6$ 与 $K=3$ 证伪修正** | 裸 GRH（$\gamma=1/2$）下：100% 已发表 Lichtman 上筛闭合普适 $K=6$（保守 $C_{\mathrm{pow2}}=2.5821$ 余量 **`+11.64%`**，全合数 Tonelli–Romanov $2.55960$ 余量 **`+12.44%`**）；混合底 $4\times 2^k + 2\times 3^m$ 闭合 $K=6$（`+4.94%` / 严格 `+4.87%`）；模 3 核 $W_1$ 配合全合数 Tonelli–Romanov 严格界使前 2023 双筛 **Chen (1978) 与 Wu (2004)** 闭合全部 $N \equiv 0 \pmod 3$ 的 $K=6$；9 位 Fourier–Bessel 算子认证 $\lambda_{1/2}(2) \in [0.7163435235, 0.7163435445]$；4 行证明均匀权 $w \equiv 1$ 唯一最小化全部均值 1 周期权的 $\lambda_\gamma$ 与 $C_{\mathrm{pow2}}$。 | **已证伪并修正：** GRH+满 EH 下设定 $Q = N^{1-\varepsilon}$ 与 `diag = 0` 的 $K=3$ 闭合声称**不成立**（Farey 重叠留下不可消除的小弧对角 $\frac{1}{2}\ln 2$）；恢复该对角后全部 $K=3$ 设计失效，真实 GRH+满 EH 严格闭合 **`K = 4`**（余量 **`+22.74%`** / 严格 **`+23.36%`**），$K=2$ 遭遇绝对奇偶锁 $C_{\mathrm{UB}}^*(2)=1.7007 < 2$。 |
| **§2 机器 C 超过 $1/10$ 的结构地板** | 精确分数白盒重构机器 C 指数阶梯至 Wroński v2（`573/5000`），抓出满 Ramanujan 下全纯/连续谱 $P_0$ 反超；在精确零偏细网格（消除整点量化偏差与求解器 `NaN`）上证明：即便赋予**满 $5/8 + j=\infty +$ 满 Ramanujan $+$ 预言机双光滑侧**，机器 C 的 Buchstab–Dickman 对偶奇偶地板仍严格 **`> 1/10`**（约 `0.103–0.104`）；Wroński v2 细网格地板约 `0.1125 > 1/9`，条件 $8/13$ 约 `0.1095`；认证 $u\omega(u)=2$ 精确超越根 $u_{\mathrm{crit}} = 3.56584662$。 | 跨过 $1/10$ 必须将分布水平推过 $5/8$ 至 $\theta \ge 2/3$；全局单纯形有效除数 $u_{\mathrm{eff}}(\theta)=(1-\theta)/a_{\min}^{\mathrm{MC}}(\theta)$ **并非常数**，而在精确零偏网格上严格递增：$3.45 \to 3.56 \to >3.67$；单目标 $1+1$ 同时受 Schur 对角墙 $N \le m/4$ 硬阻断。 |
| **§3 华林–哥德巴赫 $1/(4s+1)$ 与单靠经典 RH 的 PS 哥德巴赫** | 方法 B 借助 GRH $L^\infty(S)$、Hua/BDG 偶次矩单调性与通用 Ramanujan 大弧引理，经非对称大弧 $(Q_1, Q_2)$ 严格锐化至 **`1/(4s+1)`**（`1/9, 1/17, 1/33, 1/61, ...`），在 $k \ge 5$（$x^k$）与全部 $k \ge 2$（$p_3^k$）上全面超越经典方法；增长阶推至 $k \le c_0 (\log N)^{1/3}/\log\log N$。非整数 Piatetski-Shapiro $N = p_1+p_2+\lfloor n^c \rfloor$ 仅凭**经典 RH 单独**（单 $q=1$ 大弧，零 Dirichlet GRH）即可在全部非整数 $c > 1$ 上给出显式幂次节省，代入真实 Heath-Brown (2017) 定理 1 获得 `1.03×–1.34×` 提升。 | 修复了旧表 3A 在 $c=2.5, 3.5, 4.5$ 处因遗漏低二进尺度 $M < X$ 导致违反稳定相下界 $\delta \le \alpha^*/c$ 的错误；无条件增长阶的 $\exp(c\sqrt{\log N})$ 大弧归属于 Page 定理及 Siegel 零点处理，而非 Siegel–Walfisz。 |

---

## 0. 记号与约定

| 符号 | 含义与约定 | 节次 |
| :--- | :--- | :---: |
| $S(\alpha),\, S_{\chi_3}(\alpha)$ | 素数指数和 $\sum_{n \le N} \Lambda(n) e(n\alpha)$ 与模 3 非主特征扭转和 $\sum_{n \le N} \Lambda(n)\chi_3(n) e(n\alpha)$，$e(x)=e^{2\pi i x}$ | §1, §3 |
| $G_+(\alpha),\, G_-(\alpha)$ | 2 的幂指数和 $\sum_{k=1}^L e(2^k\alpha)$ 与交错和 $\sum_{k=1}^L (-1)^k e(2^k\alpha)$，$L = \lfloor \log_2 N \rfloor$ | §1 |
| $\Pi_2,\, \mathfrak{S}_2(2m)$ | 孪生素数常数 $\Pi_2 = \prod_{p>2}(1-(p-1)^{-2}) \approx 0.660162$；二元奇异级数 $2\Pi_2\prod_{p\mid m,\, p>2}\frac{p-1}{p-2}$ | §1, §3 |
| $C_{\mathrm{pow2}},\, C_{\mathrm{UB}}$ | 移位 2 幂奇异级数均值 $\lim_{D\to\infty}\frac{1}{D}\sum_{d=1}^D \mathfrak{S}_2(2^d-1)$；二元哥德巴赫上筛常数 $r_{\mathbb{P}}(N) \le C_{\mathrm{UB}}\mathfrak{S}_2(N)\frac{N}{(\log N)^2}$ | §1 |
| $A_b(t,\theta),\, \lambda_\gamma(b)$ | 无穷维 Fourier–Bessel 转移算子 $(A_b)_{k,m} = I_{\|bk-m\|}(t)e^{-i(bk-m)\theta}$；临界水平 $\inf_{t>0}(\gamma\log b + \log\rho_b(t))/t$ | §1 |
| $\mathcal{T}_s,\, \mu,\, \omega(u),\, \rho(v)$ | Buchstab–Dickman 粗糙分解单纯形及其强度测度 $\mu$；Buchstab 函数 $\omega$ 与 Dickman 函数 $\rho$ | §2 |
| $v_2^*(s;\mathcal{V}_a),\, M_\delta$ | 机器 C 对偶奇偶间隙 $\inf\{1+\delta(\pi) : \delta \in \mathcal{V}_a^\perp,\, \|\delta\|_\infty \le 1\}$；障碍核 $M_\delta(x,y) = 1 - \delta(x)\delta(y)$ | §2 |
| $\vartheta,\, j,\, \tau_0,\, w_{\max}$ | 谱参数 $\vartheta = 2\theta_{\mathrm{spec}}$（Kim–Sarnak $7/32$，满 Ramanujan $0$）；短和阶数 $2j$；移位指数 $\tau_0 = \min(a, \frac{4v-(1-a)}{3})$ | §2 |
| $T_k(\alpha),\, P_k(\alpha),\, T_c(\alpha)$ | 整数 $k$ 次幂和 $\sum_{x \le N^{1/k}} e(\alpha x^k)$、素数幂和 $\sum_{p \le N^{1/k}}(\log p)e(\alpha p^k)$、PS 和 $\sum_{n \le N^{1/c}} e(\alpha\lfloor n^c\rfloor)$ | §3 |
| $\mathfrak{S}_{2,k}(N),\, \delta_{\mathrm{PS}}(c)$ | $p_1+p_2+x^k$ 的无平方因子奇异级数；经典 RH 下 $p_1+p_2+\lfloor n^c\rfloor$ 的误差幂次节省指数 | §3 |

---

## 一、后 GRH 林尼克 $K = 6$、Fourier–Bessel 算子、双变分地板与 $K = 3$ 证伪修正

### 1.1 精确算术常数与全合数 Tonelli–Romanov 严格上界

由单调收敛定理，移位 2 幂奇异级数均值有精确正项级数表示（$\phi_2(m) = \prod_{p\mid m}(p-2)$，$e_m = \mathrm{ord}_m(2)$）：
$$C_{\mathrm{pow2}} \;=\; 2\Pi_2 \sum_{\substack{m \ge 1 \\ 2 \nmid m}} \frac{\mu^2(m)}{\phi_2(m)\, e_m}.$$
原稿在截断 $P = 2^{17}, D = 60{,}000$ 上对 $d \ge 1$ 下界均值加启发式 `+0.0008` 得到 $2.557726$；对余量极窄的前 2023 模 3 闭合而言，必须代之以**零启发式的严格上界**。在偶数截断点 $P$ 处将任意奇数无平方因子数唯一分解为 $m = m_1 m_2$（$P^+(m_1) \le P < P^-(m_2)$）：
1. **$m_2 = 1$（有限素数部分）：** 对任意 $D \ge 1$，因 $\frac{1}{e_{m_1}} \le \frac{1}{D}\lceil D/e_{m_1}\rceil = \frac{1}{D}\sum_{d=0}^{D-1}\mathbf{1}_{e_{m_1}\mid d}$，计入 $d=0$ 即得精确上界 $C_{\mathrm{pow2}}(p \le P) \le \frac{2\Pi_2}{D}\sum_{d=0}^{D-1}\prod_{2<p\le P,\, e_p \mid d}\frac{p-1}{p-2}$。
2. **$m_2 > 1$（全合数素数尾项）：** 由 $e_{m_1 m_2} = \mathrm{lcm}(e_{m_1}, e_{m_2}) \ge \max(e_{m_1}, e_{m_2})$ 与恒等式 $\frac{1}{\max(a,b)} = \int_{\max(a,b)}^\infty t^{-2}\,dt$，Tonelli 定理给出无任何合数遗漏的精确积分界（$d_0 = \lceil \log_2(P+1) \rceil$）：
   $$2\Pi_2 \sum_{\substack{2\nmid m \\ P^+(m) > P}} \frac{\mu^2(m)}{\phi_2(m)\, e_m} \;\le\; 2\Pi_2 \int_{d_0}^\infty \frac{\Pi_{\le P}(t)\bigl(\Pi_{>P}(t) - 1\bigr)}{t^2}\,dt, \qquad \Pi_{\le P}(t) = \prod_{\substack{2 < p \le P \\ e_p \le t}} \frac{p-1}{p-2}.$$
   对 $K = \lfloor t \rfloor$，所有 $e_p \le K$ 的奇素数均整除 $N_K := \prod_{d = \lfloor K/2 \rfloor + 1}^K (2^d - 1)$，满足 $\log N_K < (\ln 2)(\frac{3}{8}K^2 + \frac{3}{4}K)$；结合 $x \mapsto \frac{\log((x-1)/(x-2))}{\log x}$ 严格递减的贪心重排、Rosser–Schoenfeld (1962, 定理 5, $x \ge 286$) 与精确奇整数望远镜和 $\sum_{p > P}\frac{2}{p(p-2)} \le \frac{1}{P-1}$，[verify.py](verify.py) 向外舍入认证：
   - $\Pi_2 \in [0.6601571748,\, 0.6601622115]$；真实估值 $C_{\mathrm{pow2}} \approx 2.55693$；
   - $P = 2^{17}$ 保守反审基准上界：$C_{\mathrm{pow2}}^{\mathrm{bench}} = \mathbf{2.582100}$；
   - **$P = 2^{20} = 1{,}048{,}576,\, D = 200{,}000$ 全合数 Tonelli–Romanov 严格上界：** $2.5571053 + 0.0024985 = \mathbf{2.5596038}$（完全无启发式缓冲！）。

### 1.2 无穷维 Fourier–Bessel 转移算子与首阶马尔可夫关联律

对任意整数底 $b \ge 2$、实数 $t > 0$ 与角度 $\theta \in [0, 2\pi)$，将 $e^{t\cos(2\pi y - \theta)} = \sum_{n \in \mathbb{Z}} I_{|n|}(t) e^{-in\theta} e^{2\pi i n y}$ 代入 Perron–Frobenius 算子，即得 $L^2(\mathbb{R}/\mathbb{Z})$ 傅里叶基上的精确无穷矩阵：
$$\bigl(A_b(t, \theta)\bigr)_{k, m} \;=\; I_{|bk - m|}(t)\, e^{-i(bk - m)\theta} \qquad (k, m \in \mathbb{Z}).$$

**定理 1.1（全局最坏角 $\theta^* = 0$、9 位谱半径认证与马尔可夫关联律）：**
1. **一行解析证明 $\theta^* = 0$：** 对所有 $k, m \in \mathbb{Z}$、$t > 0$ 与非负权 $w_r \ge 0$，恒有 $|(A_b(t,\theta))_{k,m}| = I_{|bk-m|}(t) = (A_b(t,0))_{k,m}$，故配分函数 $|Z_L(t,\theta; w)| \le Z_L(t, 0; w)$ 对一切角度严格成立，彻底消除非负权下的角度离散化误差。
2. **全局 9 位向外舍入认证：** 结合修正贝塞尔函数正项级数加几何尾界（与 50 位 `Decimal` 核对相对误差 $< 10^{-13}$）、有限主子阵 Collatz–Wielandt 下界、无穷尾正则化测试向量上界以及覆盖 $(0, \infty)$ 全部 $t$ 的 4 点凸性审计，并交叉嵌套验证落于物理空间 `W = 10` 区间内部，认证：
   - $\lambda_{1/2}(2) \in [\mathbf{0.7163435235},\, \mathbf{0.7163435445}]$（本脚本更紧下界 $0.7163435244$，宽 $2.0 \times 10^{-8}$），$\lambda_{2/5}(2) \in [\mathbf{0.6343520933},\, \mathbf{0.6343521204}]$；
   - $\lambda_{1/2}(3) \in [0.7429097811,\, 0.7429097868]$，$\lambda_{1/2}(4) \in [0.7744672712,\, 0.7744672738]$，$\lambda_{1/2}(5) \in [0.8041447643,\, 0.8041447654]$。
3. **精确首阶马尔可夫关联律：** 对折叠矩阵在 $\{1, \sqrt{2}\cos(2\pi x)\}$ 上取 $(0,0)$ Schur 补给出
   $$\log \rho_b(t) - \log I_0(t) \;=\; \frac{t^{b+1}}{2^b \cdot b!} + O(t^{b+2}) \qquad (t \to 0^+,\, b \ge 2),$$
   定量解释了 $b = 2$ 相对随机相位贝塞尔 $I_0$ 模型（$\lambda_{1/2}^{\mathrm{Bessel}}(2) = 0.562062$）多出 $+0.154282$（$+27.5\%$）的二进倍增关联罚项——这正是裸 GRH 下 $K = 4, 5$ 未闭合的唯一谱学根源。
4. **裸 GRH 层饼刚性：** 在裸 GRH（$\gamma = 1/2$，$\sup_{\mathfrak{m}}|S| \ll N^{3/4}(\log N)^3$）下，上尾 $\lambda > \lambda_{1/2}$ 贡献已为 $o(N L^K) = 0$；而在 $[0, \lambda_{1/2}]$ 上存在显式饱和证人（支撑于 $\lambda_{\mathrm{sat}} = 0.715991$ 处的子集，满足全部 $L^\infty$、$L^2$、Parseval 与测度约束）令多层级层饼切片增益恒为 $0.000\%$。

### 1.3 裸 GRH（$\gamma = 1/2$）下的三条 $K = 6$ 严格闭合

以下全部闭合均严格保留小弧不可消除对角项 $\frac{1}{2}\ln 2 \approx 0.346574$，并以零跨素数独立假设的正除子和给出奇异级数严格下界 $\mu_{\min}^{\mathrm{rig}}$：

| 闭合对象（裸已证 GRH $\gamma = 1/2$） | 上筛输入 $C_{\mathrm{UB}}$ | $\mu_{\min}^{\mathrm{rig}}$ | 启发式 $2.5577$ 余量 | 保守 $2.5821$ 余量 | 全合数 Tonelli $2.55960$ 余量 |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **普适 $K = 6$**（全部充分大偶数） | Lichtman `2309.08522` (`3.439028`) | `1.981665` | `+12.43%` (`W=12`) / `+12.50%` (FB) | **`+11.64%`** (`W=12`) / **`+11.71%`** (FB) | **`+12.44%`** (FB) |
| **混合底 $K = 6$**（$4\times 2^k + 2\times 3^m$） | Lichtman `2309.08522` (`3.439028`) | `1.961850` | **`+4.94%`** (FB) | **`+4.08%`** (FB) | **`+4.87%`** (FB) |
| **模 3 核 $W_1$，$K = 6$**（$N \equiv 0 \pmod 3$） | **Wu (2004, *Acta Arith.*)** (`3.910450`) | `3.266300` | `+0.288%` | — | **`+0.230%`** (自包含闭合!) |
| **模 3 核 $W_1$，$K = 6$**（$N \equiv 0 \pmod 3$） | **Chen (1978 双筛)** (`3.917100`) | `3.266300` | `+0.071%` | — | **`+0.012%`** (自包含闭合!) |

关于模 3 核 $W_1(p_1, p_2, \mathbf{k}) := 1 + \chi_3(p_1)\chi_3(p_2)(-1)^{\sum_{j=1}^6 k_j} \ge 0$ 的关键反审验证：
- **精确符号恒等式：** 对所有满足 $p_1 - p_2 = 2^{k_2} - 2^{k_1}$ 的素数 $p_1, p_2 > 3$，因 $3 \mid (p_1-p_2) \iff 2 \mid (k_2-k_1)$，故 $\chi_3(p_1)\chi_3(p_2)(-1)^{k_1+k_2} \equiv +1$ 恒成立（在 $N = 20{,}000$ 上实测 $71{,}950$ 对、$N = 100{,}000$ 上实测 $440{,}622$ 对，例外数为 `0`）。
- **大弧精确等式：** 在模 $3q'$（$3 \nmid q'$）大弧上 $|\tau(\chi_3)|^2 / \phi(3)^2 = 3/4$ 与 $(-1)^{k_1+k_2}c_3(h)$ 乘积在偶差给 $3/2$、奇差给 $+3/4$、对角给 $\log Q + O(1)$，逐素数精确匹配 $|S|^2|G_+|^2$，故 $\int_{\mathfrak{m}(Q)} |S_{\chi_3}|^2|G_-|^2 = \int_{\mathfrak{m}(Q)} |S|^2|G_+|^2 + o(NL^2)$（含完整 $\frac{1}{2}\ln 2$ 对角项）。
- **无缺口全角 $G_-$ 认证：** 由 $\theta \mapsto -\theta$ 与 $\theta \mapsto \pi - \theta$ 四重对称性，覆盖 $[0, 0.42\pi]$（`W = 8`，22 角）与 $[0.42\pi, 0.50\pi]$（`W = 12`，13 角，单点最优 $t = 1.07$）向外舍入认证全局 $\lambda_{1/2}^{\mathrm{global}}(G_-) \le \mathbf{0.627129}$（独立复 Fourier–Bessel 精确峰值 $0.626734$）。
- **诚实障碍边界：** 裸 Selberg `4.0000` 在 $N \equiv 0 \pmod 3$ 处仍未闭合（差 `-2.6%`）；全对称模 3 特征核单纯形 LP 证明在 $K=6$（$N \equiv 1, 2 \pmod 3$）及 $K=5$（全部 $N \bmod 3$，即便代条件 `SV-82` `8/13` 或 `5/8`）上均为 **`0.00%`** 增益；奇素数 $p \le 37$ 的 Gauss 和与谱半径审计证明 $p = 3$ 是唯一胜出模数；不相交频率团饱和证人 $(\mathcal{S}_+, \mathcal{S}_-)$ 证明在仅有四组二幂 Parseval 界与 $L^\infty$ 界时，联合 $(G_+, G_-)$ 转移矩阵无法突破三角不等式。

### 1.4 周期权双变分地板定理

**定理 1.2（均匀权 $w \equiv 1$ 的全局唯一最优性）：** 设 $P \ge 1$，对**任意**均值 $\bar{w} = \frac{1}{P}\sum_{r=0}^{P-1} w_r = 1$ 的实周期权 $w \in \mathbb{R}^P$（**无论非负或带号**），定义 $G_w(\alpha) = \sum_{k=0}^{L-1} w_{k \bmod P} e(2^k\alpha)$，则：
1. **精确谱地板：** 由 $\alpha \mapsto 2\alpha \pmod 1$ 保 Lebesgue 测度，循环移位 $\sigma^r(w)$ 保持对数配分极限 $\Lambda(t, \theta; \sigma^r(w)) = \Lambda(t, \theta; w)$；对 $\frac{1}{P}\sum_{r=0}^{P-1} \sigma^r(w) = \mathbf{1}$ 应用 Hölder 不等式立即得 $\Lambda(t, \theta; \mathbf{1}) \le \Lambda(t, \theta; w)$，从而
   $$\inf_{\substack{P \ge 1,\; w \in \mathbb{R}^P \\ \bar{w} = 1}} \lambda_{1/2}(G_w) \;=\; \lambda_{1/2}(G_+) \;\in\; [\mathbf{0.7163435235},\, \mathbf{0.7163435445}],$$
   且对任何非常数 $w$ 严格大于下界（由不相交 $\times 2^P$ 傅里叶轨道排除上边缘退化）。
2. **正定 Parseval 地板：** 对角能量 $W_2(w) = \frac{1}{P}\sum w_r^2 \ge 1$；非对角项按 $e_m \mid (k_2-k_1)$ 展开为非负傅里叶模平方和，配合 Zsigmondy 定理（$e_m$ 取遍全部正整数）严格满足 $C_{\mathrm{pow2}}(w) > C_{\mathrm{pow2}}(\mathbf{1})$。[verify.py](verify.py) 对多组非负及带号均值 1 权（含 `(2.5, -0.5)` 与 `(5.0, -3.0)`）逐一核验无一例外。

### 1.5 关键反审证伪与修正：GRH + 满 EH 下 $K = 3$ 不成立，真实门槛为 $K = 4$

早期稿件曾假设在 GRH + 满 Elliott–Halberstam（$C_{\mathrm{UB}} = 2.0$）下可取大弧高度 $Q = N^{1-\varepsilon}$ 令小弧对角项归零（`diag = 0`），并借单项式 $S_1^2 G_0^2 G_1$ 宣称在裸 $\gamma = 1/2$ 下闭合全部偶数的 $K = 3$。**经敌对反审，该 `diag = 0` 前提与由此导出的 $K = 3$ 闭合结论被彻底证伪：**
1. **Farey 重叠与大弧 $L^2$ 测度壁垒：** 围绕 $a/q$（$q \le Q$）宽 $\ge 1/N$ 的两两不相交大弧要求 $\frac{2}{N} \le \frac{1}{Q^2} \implies Q \le \sqrt{N/2}$。在 $N = 50{,}000$ 处，$\sum_{q \le Q}\phi(q)\frac{2}{N}$ 在 $Q = N^{0.50}$ 为 `0.612`，在 $Q = N^{0.60}$ 骤增至 **`5.301`**，在 $Q = N^{0.75}$ 爆冲至 **`136.007`**（严重重叠）。即使取任意不相交可测弧，所有 $q > N^{1/2}$ 的大弧 $L^2$ 贡献至多 $O(N(\log\log N)^2) = o(N\log N)$。
2. **不可消除的小弧对角 $\frac{1}{2}\ln 2$：** 从全圆积分 $\int_0^1 |S|^2 |G_+|^2$（对角 $N L \log N = (\ln 2) N L^2$）减去 $\mathfrak{M}(N^{1/2})$ 上的大弧贡献（对角 $\frac{1}{2}(\ln 2) N L^2$），即使在 Hardy–Littlewood（$C = 1$）下小弧仍必然残留 **$\frac{1}{2}\ln 2 \approx 0.346574$**（对 $|S_1|^2|G_0|^2$ 同理留 $\frac{1}{2}(\ln 2) N L_0^2$）。以全局 Selberg 逼近 $\Lambda_R$ 跨过 $R = N^{1/2}$ 展开 $S^2$ 需要计算 $R > N^{1/2}$ 的二元卷积 $\Lambda_R * \Lambda_R$，对奇偶盲的满 EH 严格不可及。
3. **定量崩塌与真实 $K = 4$ 闭合：** 恢复 $\frac{1}{2}\ln 2$ 后，全部 $K = 3$ 设计在裸 $\gamma = 1/2$ 全线失败（$N \equiv 1,2 \pmod 3$：`2.08048 > 2.02597`，差 `-2.69%`；$N \equiv 0 \pmod 3$ 单项式 $S_1^2 G_0^2 G_1$：`1.69325 > 1.44508`，差 `-17.17%`），且 $N \equiv 0 \pmod 3$ 即使在条件 $\gamma = 2/5$ 下依然失败（`-1.10%` 至 `-6.30%`）。在**真实** GRH + 满 EH（$C_{\mathrm{UB}} = 2.0$，保留 $\frac{1}{2}\ln 2$）下：
   - **`K = 4` 严格闭合（裸 $\gamma = 1/2$）：** $\mu_{\min}^{\mathrm{rig}}(4) = 1.945959$，在保守 $C_{\mathrm{pow2}} = 2.5821$ 下余量 **`+22.74%`**（`W = 12`） / **`+22.77%`**（FB），在全合数 Tonelli–Romanov $2.5596038$ 下余量 **`+23.36%`**；
   - **`K = 2` 遭遇绝对奇偶壁垒：** 因 $\lambda_\gamma^{2-2} \equiv 1$，即使取假想最优四次矩 $\gamma \to 0^+$ 仍严格要求 $C_{\mathrm{UB}} < C_{\mathrm{UB}}^*(2) = 1.7007 < 2.0000$（实偶数 $N = 10008, 20004$ 同步核验 $r_{w_+}(N) = 2 r_{\mathbb{P}}(N)$、$r_{w_-}(N) = 0$）。

---

## 二、机器 C 超过 $1/10$ 的结构地板定理

### 2.1 机器 C 指数阶梯白盒审计、$P_0$ 反超与极限 $5/8$ 天花板

后 GRH 例外集 $E(X) \ll X^{1-a}$ 的“机器 C”引擎（Droll `hexagon:2611.01394` `29/225` $\to$ Wang `hexagon:2612.00686` `3087/25000` $\to$ Wroński v1 `hexagon:2612.05348v1` `1169/10000` $\to$ Wroński v2 `hexagon:2612.05348v2` `573/5000`）由两层耦合而成：
1. **大谱解析容许域 $\mathcal{R}_{\mathrm{adm}}(a)$：** 借助已证 $\mathrm{GL}(1)$ GRH 清除低 Farey 弧后，秩一 Fejér–Schur Type II 的对角项墙 $N \le v_0 m / 4$ 将粗糙截断硬锁在 $s < a$；短一类给 $w < h(a) = \frac{1+a}{2}$；双光滑侧借 Young 四次矩给 $y < \frac{1+a}{4}$；长程标记对 $(u, v)$ 满足 $2u + v < 1$ 与 $2u + 5v + E_j(\vartheta, a, v) < 2$（其中 $b = 1 - a$，$\tau_0 = \min(a, \frac{4v-b}{3})$，$E_j = \frac{\vartheta(b+\tau_0)}{j} - (1-\frac{1}{j})\tau_0$ 仅在 $v \ge b/4$ 即 $\tau_0 \ge 0$ 时有效）。
2. **Buchstab–Dickman 粗糙单纯形 $(\mathcal{T}_s, \mu)$ 上的带号核正性 LP：** 寻找 $\Phi \in \mathcal{T}(\mathcal{V}_a) := \mathcal{V}_a \otimes L^\infty + L^\infty \otimes \mathcal{V}_a$ 满足 $\Phi \le P \otimes P$ 且 $(\mu \otimes \mu)(\Phi) > 0$。

精确分数白盒反审定位了三项关键结构界与两处修正：
- **Wroński v2 与满 Ramanujan $P_0$ 反超：** 在 $a = 573/5000$、Kim–Sarnak $\vartheta = 7/32$、$j = 3$ 处，$v = 0.236947 > b/4 = 0.221350$（$\tau_0 = +0.020796 > 0$，有效），精确最优顶为 $w_{\max} = \frac{189 + 13a}{308} = 0.618473$。但全纯/连续谱四次矩项 $P_0 = L_* - \tau_0/2$ 与尖形式六次矩 $P_3$ 之差为 $P_3 - P_0 = \frac{\vartheta r_*}{3} - \frac{\tau_0}{6}$：$\vartheta = 7/32$ 时为 $+0.062611 > 0$，而令 $\vartheta = 0$（满 Ramanujan）立刻翻转为 **`-0.008186 < 0`**（新顶点 $v_{\mathrm{Ram}} = \frac{7+2a}{28}$）——若不将 $P_0$ 同步升至六次矩，满 Ramanujan 在 $573/5000$ 处将被卡在 $(25+a)/40 = 0.627865$。
- **修复 $a \to 0^+$ 极限与精确 $5/8$ 天花板：** 在 Kim–Sarnak $\vartheta = 7/32$ 下直接代 $a = 0$ 会越界到 $v < 1/4$（出现非法 $\tau_0 < 0$）；在合法域 $v \le b/4$ 上，对应极限为 $233/384 = 0.606771$（$E_1$ 分支）或截断 $\tau_0 = 0$ 时的 $313/512$（$j=2$）/$473/768$（$j=3$）。而在**满 Ramanujan（$\vartheta = 0$）**下，$a \to 0^+$ 恰好落于合法边界 $v = 1/4$（$\tau_0 = 0$），将**全部 $j \in \{2, 3, 4, \infty\}$ 的二因子长程色散天花板严格锁死在 $w_{\max}(0) = \mathbf{5/8}$**。
- **四类非分布升级零指数增益与调制 50%-AP 敌手 $A_{\theta^*}$：**
  1. 双光滑侧改用更高 $2k$ 次分数矩（$k \ge 3$）给 $y_k(a) = \frac{1/k + a(1-1/k)}{2}$，随 $k$ **严格递减**（$k=2$ 最优，且 $L^2/L^4$ 插值对任意 $k \in (1, 2]$ 恒锁在 $(1+a)/4$）；
  2. 以 Beurling–Selberg 替换 Fejér Schur 核仅改写常数因子，指数增益 `0.0000`；
  3. 针对 $L^{2r}$/BSG/Freiman 能量二分法，构造调频于小弧峰值 $\theta^*$ 的 50% 等差数列子集 $A_{\theta^*} = \{n_0 + 2j < 4m : \cos(2\pi\theta^*(n_0+2j)) \ge 0\}$，其满足 $E_k(A_{\theta^*}) \ge \frac{m^{2k-1}}{2k}$（对所有阶 $k$ 零幂次节省），且借助非负权 $1 - \cos(2\pi\theta^* n) \ge 0$ 同步击穿未移位 `(WF4)` 与能量二分法。

### 2.2 精确零偏细网格上的 Buchstab–Dickman 对偶奇偶地板（严格 $> 1/10$）

对任意容许列空间 $\mathcal{V}_a \subseteq L^\infty(\mathcal{T}_s, \mu)$ 及任意满足 $\delta \in \mathcal{V}_a^\perp$、$|\delta| \le 1$ 的带号函数，对称核 $M_\delta(x, y) := 1 - \delta(x)\delta(y) \ge 0$ 湮灭一切秩 $r \in [1, \infty]$ 的 $\Phi \in \mathcal{T}(\mathcal{V}_a)$，故对任何 $\Phi \le P \otimes P$ 有 $(\mu\otimes\mu)(\Phi) \le \max(0, 2v_2 - v_2^2)$（$v_2 := 1 + \delta(\pi)$）。只要 $v_2^*(s; \mathcal{V}_a) \le 0$，即证明**不存在任何正值带号核**。

反审中发现，原粗网格脚本在 $\theta H$ 为整数处存在向下 `-0.5/H`（约 `-0.02`）的边界量化偏差，且未缩放 RREF 在 `(3,25), (4,34)` 等处触发 `NaN`。本专题改用**拓扑单遍 RREF + 稀疏正规方程零切片 Mehrotra 原对偶内点法**（零 `NaN`，原对偶间隙 `< 10^{-5}`，正交残差 $\le 4.2 \times 10^{-14}$），并在**精确零偏细网格**（选取 $H$ 使连续箱上界 $\theta_{\mathrm{edge}} = (K + 0.5)/H$ 严格等于 $\theta$）上完成认证：

| 机器 C 解析层级 | 网格 $(m, H)$ 与 $s_{\mathrm{mid}}$ | 实际 $\theta_{\mathrm{edge}}$ | $(n_a, \mathrm{rk})$ | $v_2^*$ | 正交误差 | 细网格地板结论 |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **Wroński v2**（已证 GRH + 已发表） | `(5, 40)` `0.11250` $\to$ `(5, 41)` `0.10976` | — | `(363, 157)` | `+0.00004` $\to$ `-0.01214` | `1.7e-15` | **`~0.1125 > 1/9`**（Wroński v1 约 `0.1150`） |
| **条件 `SV-82` $8/13$ + Wroński v2** | `(4, 33)` `0.10606` / `(5, 41)` `0.10976` | `0.6212 / 0.6220 > 8/13` | `(224, 114)` / `(363, 170)` | `-0.01005` / `+0.00056` | `4.2e-14` | **`~0.1095`**（低于 $1/9$，仍严格 $> 1/10$） |
| **满 $5/8 + j=\infty +$ 满 Ram $+$ 预言机 $y$** | **`(4, 36)` `0.09722`** | **`22.5/36 = 5/8` 精确** | `(370, 177)` | **`-0.01966 < 0`** | `4.5e-15` | **严格无法突破 `1/10`!** |
| **满 $5/8 + j=\infty +$ 满 Ram $+$ 预言机 $y$** | **`(5, 44)` `0.10227`** | **`27.5/44 = 5/8` 精确** | **`(559, 257)`** | **`-0.00219 < 0`** | **`7.6e-16`** | **地板约 `0.103–0.104 > 1/10`**（纯 $5/8$ 为 `-0.01765`） |

### 2.3 精确超越根 $u_{\mathrm{crit}} = 3.56584662$ 与非恒定有效除数 $u_{\mathrm{eff}}(\theta)$

在 $\mathcal{T}_s$ 上，带号 Liouville–Buchstab 密度 $W_-(u) := \sum_{k=1}^{\lfloor u \rfloor}(-1)^{k-1} g_k(u)$ 满足精确延迟微分恒等式 **$u W_-(u) \equiv \rho(u-1)$**（在 $[1, 6]$ 核验最大误差 `1.11e-16`）。在区间 $[3, 4]$ 上，$u\omega(u) = 1 + \ln(u-1) + \int_1^{u-2}\frac{\ln x}{x+1}\,dx$，高精度 Simpson 求积锁定 $u\omega(u) = 2$ 的精确超越根为
$$u_{\mathrm{crit}} \;=\; \mathbf{3.565846621968} \qquad \bigl(\neq 2 e^\gamma = 3.562144835980,\;\; \Delta = +0.0037018\bigr).$$
需要强调的是，$(1-\theta)/u_{\mathrm{crit}}$ 只是约 $5\%\text{–}10\%$ 精度的经验标尺而非恒定比例：在精确零偏网格上实测全局单纯形有效除数 $u_{\mathrm{eff}}(\theta) := (1-\theta)/a_{\min}^{\mathrm{MC}}(\theta)$ 严格随 $\theta$ 上升：
- $\theta = 1/2$（精确零偏 `H` 奇，`(5, 29..31)`）：$u_{\mathrm{eff}}(1/2) = \mathbf{3.4430}$（精细至 $m=8$ 稳定于 `3.45`，$< u_{\mathrm{crit}}$）；
- $\theta = 2/3$（`(4, 35..37)`）：$u_{\mathrm{eff}}(2/3) \approx \mathbf{3.562}$；
- $\theta = 3/4$（精确零偏 `(2, 22)`，$\theta_{\mathrm{edge}} = 16.5/22 = 3/4$）：在 $(1-3/4)/s = 3.6667$ 处仍有 $v_2 = +0.00109 > 0$，证明 **$u_{\mathrm{eff}}(3/4) > \mathbf{3.67} > u_{\mathrm{crit}}$**。

---

## 三、华林–哥德巴赫 $1/(4s+1)$ 锐化、单靠经典 RH 的 PS 哥德巴赫与稀疏相图

### 3.1 通用 Ramanujan 大弧引理与无平方因子奇异级数

对任意非负权 $w_B$（总质量 $W = \sum_{b \in B} w_B(b)$）与互不相交大弧 $\mathfrak{M}(Q_1, Q_2) = \bigcup_{q \le Q_1}\bigcup_{(a,q)=1}\{|\alpha - a/q| \le Q_2/(qN)\}$（严格不相交要求 $2 Q_1 Q_2 < N$，对称情形即 $Q \le \frac{1}{4} N^{1/2}$），在已证 $\mathrm{GL}(1)$ GRH 下由特征正交、Gallagher 引理与 GRH 短区间方差得 $\int_{\mathfrak{M}(Q_1, Q_2)} |S - M|^2\,d\alpha \ll Q_1 Q_2 (\log N)^2$，从而大弧交叉误差相对主项节省 $(N / (Q_1 Q_2))^{1/2}$ 且对 $|B|$ **零额外对数罚项**。

因 $S(\alpha)^2$ 携带因子 $\mu(q)^2/\phi(q)^2$，所有非无平方因子模 $q$ 恒消失。记 $N_k(p; N) = \#\{x \in \mathbb{F}_p : x^k = N\}$、$N_k^*(p; N) = \#\{x \in \mathbb{F}_p^\times : x^k = N\}$，两种华林–哥德巴赫奇异级数均具普遍严格正下界（[verify.py](verify.py) 对 $q \le 42$ 暴力 Ramanujan 双重和核对误差 $< 10^{-11}$）：
$$\mathfrak{S}_{2,k}(N) = \prod_{p>2}\left(1 + \frac{N_k(p;N)-1}{(p-1)^2}\right) \ge \Pi_2 > 0\;\;(\forall N \in \mathbb{Z}), \qquad \mathfrak{S}_{2,k}^{\mathrm{prime}}(N) = 2\mathbf{1}_{2\nmid N}\prod_{p>2}\left(1 + \frac{p N_k^*(p;N)-(p-1)}{(p-1)^3}\right) \ge 2\Pi_2\mathbf{1}_{2\nmid N}.$$

### 3.2 方法 B 二次华林–哥德巴赫与非对称大弧锐化至 $1/(4s+1)$

**定理 3.1（非对称大弧方法 B 的 $1/(4s+1)$ 幂次节省与增长阶 $k(N)$）：**
设 $2s = \min(2^k, k(k+1))$ 为使 $\int_0^1 |T_k(\alpha)|^{2s}\,d\alpha \ll_\varepsilon X^{2s-k+\varepsilon}$ 成立的最小偶次矩（$k \le 4$ 用 Hua 引理；$k \ge 5$ 由 BDG $J_{s,k}(X)$ 两行导出）。由偶次矩正性单调性，$\int_0^1 |P_k|^{2s} \le (\log X)^{2s}\int_0^1 |T_k|^{2s}$ **无须对 $P_k$ 使用 Vaughan 恒等式**。取非对称大弧 $Q_1 = N^{\alpha_1}, Q_2 = N^{\alpha_2}$（$S_0 = \alpha_1 + \alpha_2 < 1$）：
- 大弧 $(S-M)$ 误差节省 $\frac{1-S_0}{2}$；
- 小弧上 GRH 给出 $|S(\alpha)| \ll N^{1 - \sigma_S}(\log N)^2$，其中 $\sigma_S = \min(\alpha_1, \frac{\alpha_2}{2}, \frac{1}{2}-\alpha_2+\frac{\alpha_1}{2})$，在 $\alpha_1 = \frac{3S_0 - 1}{4}, \alpha_2 = \frac{1+S_0}{4}$ 处取极大 $\frac{1+S_0}{8}$；
- 对 $\int_{\mathfrak{m}} |S|^2 |T_k\text{ 或 }P_k|$ 施以最优 $L^\infty(S)^{1/s} \cdot L^2(S)^{2-1/s} \cdot L^{2s}$ Hölder 分配（在全部 Bourgain $L^{p_1}$ 中 $p_1 = 2$ 严格最优）得小弧节省 $\frac{1+S_0}{8s}$。平衡 $\frac{1-S_0}{2} = \frac{1+S_0}{8s}$ 定出 $S_0 = \frac{4s-1}{4s+1}$ 与**严格锐化节省（同时适用于 $x^k$ 与 $p_3^k$）**：
$$\delta_B^{\mathrm{asym}}(k) \;=\; \frac{1}{4s + 1} \;=\; \begin{cases} \frac{1}{9},\; \frac{1}{17},\; \frac{1}{33} & k = 2, 3, 4 \quad (2s = 4, 8, 16), \\ \dfrac{1}{2k^2 + 2k + 1} & k \ge 5 \quad (2s = k(k+1)). \end{cases}$$
从 $\sum_{x \le X}(N-x^k)\mathfrak{S}_2(N-x^k)$ 过渡至主项 $\frac{k}{k+1}\mathfrak{S}_{2,k}(N) N^{1+1/k}$ 的奇异级数平均误差在截断 $R = X^{1/2}$ 下为 $O_\varepsilon(N^{1+1/k-1/(2k)+\varepsilon})$，因 $\frac{1}{2k} > \frac{1}{4s+1}$ 对全部 $k \ge 2$ 严格次主导。

| $k$ | $2s$ | 对称方法 B $\frac{1}{2(2s+1)}$ | **非对称方法 B $\frac{1}{4s+1}$** | 经典方法 A ($x^k$) | 经典 Type II ($p_3^k$) | $x^k$ 胜者 / $p_3^k$ 胜者 |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `2` | `4` | `1/10` (`0.10000`) | **`1/9` (`0.11111`)** | `1/4`（$Q=\frac{1}{4}N^{1/2}$，$(\log N)^2$ FJK / $(\log N)^3$ PV） | `1/16` (`0.06250`) | A1 Weyl / **方法 B (`1.78×`)** |
| `3` | `8` | `1/18` (`0.05556`) | **`1/17` (`0.05882`)** | `1/12` (`0.08333`) | `1/48` (`0.02083`) | A1 Weyl / **方法 B (`2.82×`)** |
| `4` | `16` | `1/34` (`0.02941`) | **`1/33` (`0.03030`)** | `1/32` (`0.03125`) | `1/128` (`0.00781`) | A1 Weyl / **方法 B (`3.88×`)** |
| **`5`** | `30` | `1/62` (`0.01613`) | **`1/61` (`0.01639`)** | `1/80` (`0.01250`) | `1/320` (`0.00313`) | **方法 B (`1.31×`) / 方法 B (`5.25×`)** |
| **`6`** | `42` | `1/86` (`0.01163`) | **`1/85` (`0.01176`)** | `1/180` (`0.00556`) | `1/720` (`0.00139`) | **方法 B (`2.12×`) / 方法 B (`8.47×`)** |
| **`7`** | `56` | `1/114` (`0.00877`) | **`1/113` (`0.00885`)** | `1/294` (`0.00340`) | `0.000850` | **方法 B (`2.60×`) / 方法 B (`10.4×`)** |
| **`8`** | `72` | `1/146` (`0.00685`) | **`1/145` (`0.00690`)** | `1/448` (`0.00223`) | `0.000558` | **方法 B (`3.09×`) / 方法 B (`12.4×`)** |
| **`10`** | `110` | `1/222` (`0.00450`) | **`1/221` (`0.00452`)** | `1/900` (`0.00111`) | `0.000278` | **方法 B (`4.07×`) / 方法 B (`16.3×`)** |

结合 Stechkin (1975) / Ford (2002) 显式 $p$-进 Vinogradov 中值定理（仅需 $\Delta \le k/4$，并核验 $p > k$ 基例 $X^{(1-1/k)^l} \ge k^k$ 与 Rankin $\eta = 1/2$ 尾项），已证 GRH 使 $p_1+p_2+x^k$ 与 $p_1+p_2+p_3^k$ 一致成立至增长阶 **$k \le c_0 (\log N)^{1/3}/\log\log N$**（将 $|B| = N^{1/k}$ 压至亚指数 $\exp(C(\log N)^{2/3}\log\log N) = o(N^\varepsilon)$；作为对照，无条件达到 $Q = \exp(c\sqrt{\log N})$ 对应 $k \ll (\log N)^{1/6}/\log\log N$ 须借助 **Page 定理及 Siegel 零点处理**，而非 Siegel–Walfisz）。

### 3.3 单靠经典 RH 闭合 Piatetski-Shapiro 哥德巴赫（修复表 3A 与真实 Heath-Brown 2017 增益）

**定理 3.2（单靠经典 RH 的单大弧闭合与多尺度修补）：**
对任意非整数 $c \in (1, \infty) \setminus \mathbb{Z}$，以 Vaaler 锯齿傅里叶展开处理 $e(\alpha\lfloor n^c\rfloor) = e(\alpha n^c)e(-\alpha\{n^c\})$：因所有高阶导数 $c(c-1)\cdots(c-r+1) \neq 0$，所有有理点 $a/q$（$q \ge 2$）均落入 $T_c(\alpha)$ 的小弧衰减区，故奇异级数恒平坦 $\mathfrak{S}_{2,c}(N) \equiv 1$，**仅需单一 $q=1$ 大弧 $\mathfrak{M}_1(N^\alpha) = [-N^{\alpha-1}, N^{\alpha-1}]$ 与 Selberg (1943) 经典 RH 短区间方差（完全不需 Dirichlet GRH）**，即对全部大整数 $N$ 给出幂次节省渐近式 $R_{2,c}^\Lambda(N) = \frac{c}{c+1} N^{1+1/c} + O_{c,\varepsilon}(N^{1+1/c-\delta_{\mathrm{PS}}(c)+\varepsilon})$。

**关键反审修补：** 在小弧边界 $\alpha_0 = 2 N^{\alpha-1}$ 处，Euler–Maclaurin 稳定相给出精确渐近 $|T_c(\alpha_0)|/X \sim \frac{\Gamma(1+1/c)}{(4\pi)^{1/c}} N^{-\alpha/c}$，故必然要求 **$\delta_{\mathrm{PS}}(c) \le \alpha/c$**。旧表仅检查顶层二进尺度 $M = X$（$\theta = 0$），在 $c = 2.5, 3.5, 4.5$ 处报出了违反 $\delta \le \alpha^*/c$ 的无效 $\alpha^*$（已在 [verify.py](verify.py) 直接数值证伪）。在全部二进尺度 $\theta \in [0, \delta]$ 与 $\tau \in [\alpha, 1+\delta]$ 上强制优化，并将旧的 8 行初等 Taylor–Sobolev BDG 界替换为**真实 Heath-Brown (2017) 定理 1**（$|S| \ll M^{1+\varepsilon}(\lambda^{1/(r(r-1))} + M^{-1/(r(r-1))} + M^{-2/(r(r-1))}\lambda^{-2/(r^2(r-1))})$），得到修复后的完整表 3A（$c \ge 3.5$ 获 **`1.03×–1.34×`** 真实增益）：

| $c$ | 修复后初等 BDG8 ($\delta_{\mathrm{PS}}$) | 合法 $\alpha^*$ 区间（满足 $\alpha^* > c\delta$） | **真实 Heath-Brown (2017) 定理 1** | 真实 HB17 提升 |
| :---: | :---: | :---: | :---: | :---: |
| `1.10` | `0.250000` (`1/4`) | `[0.500, 0.500]` | **`0.250000`** | `1.00×` |
| `1.25` | `0.200000` (`1/5`) | `[0.400, 0.600]` | **`0.200000`** | `1.00×` |
| `1.50` | `0.142857` (`1/7`) | `[0.286, 0.714]` | **`0.142857`** | `1.00×` |
| `2.50` | `0.040000` (`1/25`) | **`[0.101, 0.920]`**（修复旧 `0.083`） | **`0.040000`** | `1.00×` |
| `3.50` | `0.013825` | **`[0.049, 0.972]`**（修复旧 `0.030`） | **`0.014286`** | **`1.03×`** |
| `4.50` | **`0.005511`**（修复旧 `0.005556`） | **`[0.025, 0.989]`**（修复旧 `0.013`） | **`0.007407`** | **`1.34×`** |
| `5.50` | `0.003378` | `[0.991, 0.993]` | **`0.004329`** | **`1.28×`** |
| `7.50` | `0.001538` | `[0.991, 0.997]` | **`0.001852`** | **`1.20×`** |
| `9.50` | `0.000825` | `[0.987, 0.998]` | **`0.000957`** | **`1.16×`** |
| `10.00` | `0.000820` | `[0.980, 0.998]` | **`0.000901`** | **`1.10×`** |

### 3.4 稀疏第三加项相图的审定结论

对于一般稀疏第三加项 $N = p_1 + p_2 + b$（$|B| = M$），经反审定型后的相图结构如下：
1. **区域 I（$M = o(\log N)$）：** 存在平衡素数手术敌手 $A_{\mathrm{dark}}(B)$ 使 $N \notin A_{\mathrm{dark}} + A_{\mathrm{dark}} + B$，由 Bombieri–Vinogradov 联合一维线性上筛（常数 `4`）无条件给出删点率 $\delta_{\mathrm{del}} \le (2+o(1))\overline{\mathfrak{S}}_B M/\log N \to 0$，同时保持素数定理、大弧及由 Green–Tao 线性形式条件推出的全阶 Gowers $U^s$ 范数（$\|\nu_D\|_{U^s} \ll_s \delta_{\mathrm{del}}^{1/2^{s+1}} \to 0$）。
2. **区域 II（$M \asymp \log N$ 冲突图渗流）：** 随机均匀 $B \subset [1, \beta N]$ 的非均匀 Fredholm 渗流核 $K_\beta(u, v) = \mathbf{1}_{1-\beta \le u+v \le 1}$ 精确给出 $\bar{d}_{\mathrm{crit}}(1) = \mathbf{\pi/4 \approx 0.78539816}$ 与经高阶外推修复的 $\bar{d}_{\mathrm{crit}}(1/2) = \mathbf{0.83606914}$；实区间上的上半素数避难所 $V_{\mathrm{hi}} = \mathbb{P} \cap (N/2, N)$ 恒为独立集；平方数冲突图在 **$N \equiv 0 \pmod 4$（偶平方）及奇数 $N \equiv 1 \pmod 4$（奇平方）** 上 100% 精确二分（$\mathbb{P}_{1\bmod 4} \sqcup \mathbb{P}_{3\bmod 4}$），而在 $N \equiv 2 \pmod 4$ 时非模冲突图分裂为模 12 三分支、模 $N$ 冲突图则因环绕翻模并入单巨分量。
3. **区域 III（$M \gg (\log N)^3$）：** 借助通用 Ramanujan 大弧引理与 GRH 50%/50% 小弧 $L^2$ 劈分，在 $\Lambda$ 权与 $\mathbf{1}_{\mathbb{P}}$ 权下共享同一闭合门槛 $M \gg \overline{\mathfrak{S}}_B^{-2}(\log N)^3$（在 $1/(8N)$-网上用去均值 Bernstein 放缩 $(1-\pi/16)^{-1} \approx 1.2443$ 严格认证失败率 $\le N^{-10}$ 需 $C_B^2 \ge 68.13$）。

---

## 四、离线复核

在本专题目录下仅用 Python 3.12+ 标准库离线复算上述全部三大模块（无网络、无外部求解器、无 Lean 形式化）：

```powershell
py -3 -E -S -B -X utf8 verify.py
```

脚本逐项断言：全合数 Tonelli–Romanov $C_{\mathrm{pow2}} \le 2.5596038$ 与保守基准 $2.5821$、9 位 Fourier–Bessel 算子与 50 位 `Decimal` 校验、普适与混合底及前 2023 模 3 Chen/Wu 的 $K=6$ 闭合、双变分周期权地板、Farey 重叠证伪 $K=3$ 与真实 GRH+满 EH 闭合 $K=4$、机器 C 精确分数 KKT 与 $u_{\mathrm{crit}} = 3.56584662$、零偏细网格 `(4,36)` 与 `(5,44)` 严格 $> 1/10$ 地板及非恒定 $u_{\mathrm{eff}}(\theta)$、华林–哥德巴赫 $1/(4s+1)$ 与奇异级数核对、单靠经典 RH 的 PS 多尺度修复表 3A 与真实 Heath-Brown (2017) 增益，以及 Fredholm 渗流与模 4 平方二分性。**整数二元哥德巴赫猜想（$1+1$）尚未证明。**
