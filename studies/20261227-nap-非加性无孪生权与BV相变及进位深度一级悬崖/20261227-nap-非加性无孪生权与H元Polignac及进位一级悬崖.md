# 非加性无孪生权、BV 精确相变、H 元 Polignac 标度与进位深度一级悬崖（SV-105）

2026-12-27 · 作者 `nap` · 专题主页：[README.md](README.md) · 独立敌对反审：[独立敌对反审记录](20261227-nap-独立敌对反审记录.md) · 离线复算：[verify.py](verify.py)  
**证据分级标记**：`[T]` 严格数学定理或精确代数恒等式 · `[C]` 离线确定性复算（精确有理数、精确整数卷积或有限尺度实素数普查） · `[X]` 已证障碍、反例或有限尺度失效机制 · `[N]` 2026 学术基线或开放算术转移缺口

> **第一行真实定界**：**固定偶数的整数二元哥德巴赫猜想（`1+1`）与孪生素数猜想均仍未解决**（逐偶数 Selberg 奇偶敌手 $w_- = 1 - \lambda \otimes \lambda$ 消除率 `0%`，在二进最小进位与四进无进位限制下仍 `100%` 完好）。本稿以纯数学与零共享代码敌对反审标准，系统建立两条互补主线的精确理论：（一）非加性无孪生权如何突破加性重权 BV 壁垒、在 $\sigma$-有限 Billingsley 强度 $d\mu_1$ 上封口 [SV-85](../20261225-nap-已证GRH变分常数双向夹逼与CFZ套叠及Volterra/README.md) 的 `Poly8` 保矩缺口（$C_{\mathrm{notwin}}^*(1/2^-) \equiv M_{+,U}^*(1/2^-) \le \frac{6209621}{4098500} = 1.51509601 < 2$）、多维 $H$ 元 Polignac 精确在 **`H = 17`** 越过 `2`，以及加性重权 BV 精确 Buchstab 相变曲线与奇无平方因子模 $+\infty$ 发散强化 No-Go；（二）进位深度过滤 $t = 0, 1, 2, \dots, \infty$ 在 **$t^* = 1$** 处爆发的瞬时一级悬崖、$W_2(\mathbb{F}_2)$ 单进位比特 $d_{\mathrm{ANF}} \equiv k - 1$ 爆炸、素数域与非素数域奇特征 Pellet 次数分化、整数立方体无条件 ANF / Walsh 下界，以及无进位 / 最小进位整数哥德巴赫的奇偶壁垒不变性。

**2026 学术基线 `[N]`**：经典黎曼猜想（RH）与有理数域 $\mathrm{GL}(1)$ 狄利克雷广义黎曼猜想（GRH）已由 Alpöge 于 2026 年 11 月给出完整形式化证明并通过机械验真（传统期刊同行评审进行中）；整数 $\mathbb{Z}$ 上普通平均 Chowla 猜想已有 2026 年预印本及形式化结果（两点 $k = 2$ 及 GRH 下的固定移位任意阶）。移位素数算术级数上的 Liouville 相消 $\sum_{p \le x,\, p \equiv a (q)}\lambda(p+2) = o(\pi(x)/\varphi(q))$、固定偶数整数 `1+1` 与孪生素数猜想均仍开放。

---

## 0. 记号与约定

遵循单义消歧体例（参照 `arXiv:1402.0811`），下表各符号在全文第一、二两编中均保持唯一固定含义。

| 符号 | 含义与约定 | 对应章节 |
| :--- | :--- | :---: |
| $\mathbb{P},\; \mathcal{T},\; \mathbb{P}_{\mathrm{notwin}}$ | 全体素数；下孪生素数 $\{p \in \mathbb{P} : p + 2 \in \mathbb{P}\}$；去孪生素数 $\mathbb{P} \setminus \mathcal{T}$ | §§1–4 |
| $\pi(x),\; \pi_2(x),\; \omega_{\le Q}(m)$ | $\le x$ 的素数个数；$\le x$ 的下孪生素数个数；$\#\{q \mid m : q \in \mathbb{P},\, q \le Q\}$ | §§1, 4 |
| $\lambda(n),\; \lambda_{>z}(n),\; \lambda_{\le z}(n)$ | Liouville 函数 $(-1)^{\Omega(n)}$；高通 $\prod_{q^a \parallel n,\, q > z}(-1)^a$；低通 $\prod_{q^a \parallel n,\, q \le z}(-1)^a$ | §§1, 7 |
| $E_f(x; q, a),\; E_f^{\mathrm{abs}}(x; q, a)$ | 相对 AP 误差 $\sum_{p \le x,\, p \equiv a (q)}(f(p) - 1)$ 与绝对 AP 误差 $\sum_{p \le x,\, p \equiv a (q)}f(p) - \pi(x)/\varphi(q)$ | §§1, 4 |
| $r_2^{\mathrm{ord}}(N; f),\; T_1(N),\; T_2(N),\; T_2^{\mathrm{off}}(N)$ | 有序哥猜计数 $\sum_{p+p'=N}f(p)f(p')$；线性项 $2\sum \lambda(p+2)$；交叉项 $\sum \lambda(p+2)\lambda(p'+2)$；去对角 $T_2(N) - \mathbf{1}_{N/2 \in \mathbb{P}}$ | §1 |
| $d\mu_1,\; \mathrm{Ewens}(L),\; \mathcal{V}_\theta$ | $\sigma$-有限 Billingsley 划分强度 $\sum_{k \ge 1}\frac{1}{k!}\delta(1 - \sum x_i)\prod \frac{dx_i}{x_i}$；有限划分测度；$\sigma(S) \le \theta$ 除子测试空间 | §§2–4 |
| $M_{+,U}^*(\theta),\; C_{\mathrm{notwin}}^*(\theta)$ | $d\mu_1$ 上非负单侧奇偶上界常数 $\inf\{\|f\|_\infty : f \ge 0,\, f(P_1) = 0,\, f - 1 \in \mathcal{V}_\theta^\perp\}$ 与无孪生对应常数 | §2 |
| $f_\lambda,\; f_{\mathrm{sub2}},\; f_{\mathrm{sub2},36}$ | 奇偶重权 $(1+\lambda(p+2))\mathbf{1}_{\mathbb{P}} \in \{0,2\}$；闭式次-$2$ 权 $f_{8/5} \in [0, 1.60]$ 与 $f_{C=36} \in [0, 1.582009]$ | §§1–2 |
| $C_{\mathrm{Pol},H}^{\mathrm{tot}}(\theta),\; C_{\mathrm{Pol},H}^{\otimes}(\theta)$ | 同步杀灭 $H$ 个 Polignac 移位在总度空间 $\mathcal{V}_\theta^{(H)}$（$\sum \sigma(S_h) \le \theta$）与张量空间 $\mathcal{V}_\theta^{\otimes H}$（$\max \sigma(S_h) \le \theta$）的最优 $L^\infty$ 上界 | §3 |
| $\mathcal{M}_\theta^{(H)},\; K_h,\; \Delta_H$ | 多维 Selberg 全合数算子 $\prod_{h=1}^H(I - \frac{\theta}{2}K_h)$；第 $h$ 轴投影算子；单纯形 $\{t_h \ge 0,\, \sum t_h \le 1\}$ | §3 |
| $\omega(u),\; \rho(u),\; \mathcal{R}_z^{\mathrm{comp}}(x),\; \rho_{\mathrm{rough}}(\theta)$ | Buchstab 函数；Dickman 函数；$z$-粗糙移位合数 $\{p \in \mathbb{P}_{\mathrm{notwin}} \cap [1,x] : P^-(p+2) > z\}$；渐近比 $\frac{\omega(1/\theta)}{\theta} - 1$ | §§2, 4 |
| $c_C(\theta),\; \theta_{\mathrm{crit}}(C),\; C_{\mathrm{add}}^*(\theta)$ | 加性重权 BV 锐前因子 $(1 - C\rho_{\mathrm{rough}}(\theta))_+$；临界相变点；零偏差最小加性超额 $1/\rho_{\mathrm{rough}}(\theta)$ | §4 |
| $T,\; \mathcal{M}_{q, m},\; t \in \{0,1,\dots,\infty\}$ | 多项式不定元；$\mathbb{F}_q$ 上 $m$ 次首一多项式；进位传播深度（$t=0$: $\mathbb{F}_2[T]$，$t=1$: $W_2(\mathbb{F}_2)$，$t=\infty$: $\mathbb{Z}$） | §§5–6 |
| $+_t,\; -_t,\; c_j^{(t)},\; \star_t^{\mathrm{hop}}$ | 深度-$t$ 进位传播加法、唯一逆减法、进位比特与良定进位跳乘法原群 | §5 |
| $d_{\mathrm{ANF}}(f),\; \#\mathrm{ANF}(f),\; \|\widehat{f}\|_1,\; U^2$ | 布尔代数正规型次数、非零单项式数、归一化 Walsh–Hadamard $L^1$ 范数与 $\mathbb{F}_2^k$ Gowers $U^2$ 范数 | §§5–6 |
| $s_{\mathrm{Swan}},\; \mu_{\mathbb{F}_2},\; \lambda_{\mathbb{Z}},\; \mathbf{1}_{\mathbb{P}}$ | 无平方因子多项式的 Swan 奇偶比特 $(m - \omega(F)) \bmod 2$；$\mathbb{F}_2[T]$ 莫比乌斯函数；整数 Liouville 与素数指示 | §§5–7 |
| $v_2(N),\; w_2(N),\; c_2(p,q),\; c_4(p,q)$ | $2$-进赋值；二进制 Hamming 权重 $s_2(N)$；二进总进位数 $s_2(p)+s_2(q)-w_2(N)$；四进总进位数 | §7 |
| $S_{\mathrm{mc}}(N),\; S_{\mathrm{cf4}}(N),\; R_{\mathrm{mc}}(N; L_{\mathrm{cut}})$ | 二进最小进位奇数对子立方 $\{c_2 = v_2(N)\}$；严格四进零进位奇数对 $\{c_4 = 0\}$；显式截断至 $L_{\mathrm{cut}}$ 的局部增幅 | §7 |
| $w_-(p,q)$ | Selberg 固定-$N$ 奇偶敌手 $1 - \lambda_{\mathbb{Z}}(p)\lambda_{\mathbb{Z}}(q)$（在全体素数对上恒零） | §7 |

---

# 第一编　非加性无孪生权、BV 精确相变与同步 $H$ 元 Polignac 标度

## 1. 非加性奇偶重权 $f_\lambda$、平滑次-$2$ 权与无条件哥德巴赫存活

### 1.1 算术级数 BV 壁垒坍塌与截断变体诊断（定理 1.1 `[T]+[C]+[X]+[N]`）

定义**非加性奇偶重权无孪生权**：
$$f_\lambda(p) \;:=\; \mathbf{1}_{\mathbb{P}}(p)\bigl(1 + \lambda(p + 2)\bigr) \;\in\; \{0, 2\}.$$
凡 $p \in \mathcal{T}$ 为下孪生素数，必有 $p+2 \in \mathbb{P} \implies \Omega(p+2) = 1 \implies \lambda(p+2) = -1 \implies f_\lambda(p) = 0$，故 $\mathrm{supp}(f_\lambda) \subseteq \mathbb{P}_{\mathrm{notwin}}$ 且孪生计数 $r_{\mathrm{twin}}(2; x, f_\lambda) \equiv 0$。与一切加性重权 $f = \mathbf{1}_{\mathbb{P}_{\mathrm{notwin}}} + g$（$g \ge 0$）本质不同，$f_\lambda$ 在全部高阶奇-$\Omega(p+2)$ 非孪生素数（$\Omega(p+2) \in \{3, 5, 7, \dots\}$）上亦取 $0 < 1$，从而差函数 $f_\lambda - \mathbf{1}_{\mathbb{P}_{\mathrm{notwin}}} \in \{-1, 0, +1\}$ 变号，直接绕开加性重权 BV 障碍（§4 定理 4.1）。

**定理 1.1（非加性 BV 壁垒坍塌、截断变体机制与平滑次-$2$ 权优势 `[T]+[C]+[X]+[N]`）**：
1. **精确 AP 误差化简（`[T]`）**：对一切模数 $q \ge 1$ 及互素类 $(a, q) = 1$，
   $$E_{f_\lambda}(x; q, a) \;=\; \sum_{\substack{p \le x \\ p \equiv a \pmod q}} \lambda(p + 2), \qquad \sum_{\substack{3 \le q \le Q \\ q \in \mathbb{P}}} E_{f_\lambda}(x; q, -2) \;=\; \sum_{p \le x} \lambda(p + 2)\,\omega_{\le Q}(p + 2).$$
   在 $\sigma$-有限 Billingsley 强度 $d\mu_1$ 上，$\lambda \in \mathcal{V}_{1^-}^\perp$；在真实素数上 `[N]`，若移位素数算术级数上的 Liouville 相消成立（对 $Q = x^{1/2}/(\log x)^{B(A)}$ 有 $\sum_{q \le Q}\max_{(a,q)=1}|\sum_{p\le x,\, p\equiv a(q)}\lambda(p+2)| \ll_A x/(\log x)^A$），则 $f_\lambda$ 满足完整 $\mathcal{V}_{1/2}$ 均匀分布。
2. **低通截断 $f_{\lambda,\le z}(p) := \mathbf{1}_{\mathbb{P}}(p)(1 - \lambda_{\le z}(p+2))$ 精确 Euler 均值（`[T]+[C]`）**：对奇素数 $q \le z$ 与移位素数 $p > q$，精确局部概率 $\Pr(q \nmid (p+2)) = \frac{q-2}{q-1}$、$\Pr(q^a \parallel (p+2)) = q^{-a}$（$a \ge 1$），故
   $$\mathbb{E}\bigl[\lambda_q(p+2)\bigr] \;=\; \frac{q-2}{q-1} + \sum_{a=1}^\infty \frac{(-1)^a}{q^a} \;=\; \frac{q^2 - 2q - 1}{q^2 - 1}.$$
   由此 $1 - \lambda_{\le z}(p+2)$ 虽杀死全部 $p > z$ 孪生素数，但其渐近均值严格小于 $1$（$z = 19$ 时精确有理均值 $1 - \frac{1209296921}{21499084800} = \mathbf{0.94375124}$，实测 `0.935470`），归一后仍残余严重周期泄漏（`L1_all(400) = 37,000.3`，带号和 `+2,988.0`）。
3. **高通截断 $f_{\lambda,>z}(p) := \mathbf{1}_{\mathbb{P}}(p)(1 + \lambda_{>z}(p+2))$ 有限尺度粗糙隙灾难（`[X]+[C]`）**：区间 $(z, z_{\mathrm{next}}^2)$ 内每个 $z$-粗糙整数必为素数（$\lambda_{>z} = -1$），导致有限 $x$ 处剧烈 Pólya 偏移（$x = 200{,}000,\ z = 19$ 时 `L1_all(400) = 99,033.0`，`L1_p / pi_2 = 7.9180x`）。
4. **平滑次-$2$ 权 $f_{\mathrm{sub2}}, f_{\mathrm{sub2},36}$ 的方差与全模 $L^1$ 优势（`[T]+[C]`）**：引入 §2.2 的闭式除子调制凸组合后，逐点方差 $\mathrm{Var}(f - 1)$ 骤降 **`3.4x`**（`1.000 -> 0.292 / 0.290`），在 $7 < p \le 200{,}000, q \le 400$ 上同时击败全部加性基线与 $f_\lambda$，使素数模 $L^1$ 范数严格压入加性下限 `1.00x pi_2` 之下（`0.8112x / 0.7994x`）。 $\square$

**实素数 $7 < p \le 200{,}000$（$\pi = 17{,}980,\ \pi_2 = 2{,}158$）、全体模 $q \le 400$ 的 BV 壁垒坍塌普查（`Suite 1 [C]`）**：

| 模型（对 $p > z$ 均有 $r_{\mathrm{twin}}(2) \equiv 0$） | $L^\infty$ 上界 | $\mathrm{Var}(f-1)$ | `L1_all(400)` | `L1_abs(400)` | `L1_p(400) / pi_2` | 带号壁垒 $\sum_{3 \le q \le 400} E_f(q, -2)$ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `TRUE 1_P` *(真素数基线)* | `1.0000` | `0.000` | `0.0` | `6,226.7` | `0.0000x` | `+0.0` |
| `raw P_notwin` | `1.0000` | `0.120` | `39,484.0` | `41,241.3` | `2.8007x` | `-19.0` |
| `f_unif` *(加性)* | `1.1986` | `0.137` | `25,145.2` | `27,505.4` | `2.0834x` | **`+4,483.5`** *(加性墙)* |
| `f_ap210` *(加性)* | `3.2500` | `0.215` | `20,370.1` | `21,950.7` | `1.5164x` | **`+3,257.6`** *(加性墙)* |
| `f_rough(19)` *(加性)* | `3.6026` | `0.265` | `15,992.7` | `17,290.7` | `1.4043x` | **`+2,832.8`** *(加性墙)* |
| **`f_lambda` *(非加性)*** | **`2.0000`** | `1.000` | `16,960.0` | `18,394.9` | `1.3573x` | **`-252.0`** *(壁垒坍塌)* |
| `f_lam_hi(19)` *(高通)* | `2.0000` | `1.000` | `99,033.0` | `98,954.1` | `7.9180x` | `-5,678.0` |
| `f_lam_lo(19)` *(低通)* | `2.1192` | `1.118` | `37,000.3` | `38,654.4` | `2.4095x` | `+2,988.0` |
| **`f_sub2` *(平滑次-$2$)*** | **`1.6000`** | **`0.292`** | **`12,471.5`** | **`14,269.5`** | **`0.8112x`** *(< 1)* | `+1,250.1` *(单调衰减)* |
| **`f_sub2_36` *(平滑次-$2$)*** | **`1.5820`** | **`0.290`** | **`12,244.8`** | **`14,085.8`** | **`0.7994x`** *(< 1)* | `+1,101.7` *(单调衰减)* |

*经敌对反审披露的有限尺度细节*：Legendre 特征 GRH 归一化最大偏差上，$f_\lambda$（$q \le 47$）为 `0.0368`，$f_{\mathrm{sub2}}$（$q \ge 23$）低至 `0.0115`。随着 $X$ 从 $25\mathrm{k}$ 增至 $200\mathrm{k}$，$\sum_{3 \le q \le \sqrt{X+2}} E_f(X; q, -2)/\pi_2(X)$ 对 $f_\lambda$ 绕 `0` 振荡，对 $f_{\mathrm{sub2}}$ 从 `+0.8191` 单调衰减至 `+0.6038`。但必须坦诚指出：在 $X = 200{,}000$ 处，因连续积分 $\frac{du}{u}$ 与离散小素数密度 $\frac{1}{q-1}$ 的 $O(1/\log X)$ 差异，$f_{\mathrm{sub2}}$ 与 $f_{\mathrm{sub2},36}$ 仍存在小模偏差（$q = 3$ 处 $E_{f_{\mathrm{sub2}}}(3, -2) = +146.3$，模 $3$ 均值分裂 `+4.54%`）及 `-0.64% / -0.69%` 的全局均值亏空（`0.9936 / 0.9931`）；此外代码实现中对素数平方 $n = q^2$ 须设精确整数分支 `k == 2 and facs[0] == facs[1]`，彻底杜绝浮点 `log(q)/log(q^2) > 0.5` 的 1-ULP 越界风险。

---

### 1.2 二元哥德巴赫存活与经修正标准误 $\mathrm{sd} = \sqrt{2}$ 的共振审计（定理 1.2 `[T]+[C]+[N]`）

在奇素数上展开 $r_2^{\mathrm{ord}}(N; f_\lambda)$ 得精确恒等式：
$$r_2^{\mathrm{ord}}(N; f_\lambda) \;=\; 4\sum_{\substack{p + p' = N \\ \lambda(p+2) = \lambda(p'+2) = +1}} 1 \;\equiv\; r_2^{\mathrm{ord}}(N; \mathbb{P}) \;+\; \underbrace{2\sum_{p + p' = N}\lambda(p+2)}_{T_1(N)} \;+\; \underbrace{\sum_{p + p' = N}\lambda(p+2)\lambda(p'+2)}_{T_2(N)}.$$

**定理 1.2（$f_\lambda$ 哥猜存活与零同余共振、及 $f_{\mathrm{sub2}}, f_{\mathrm{sub2},36}$ 无条件定量存活 `[T]+[C]+[N]`）**：
1. **$f_\lambda$ 精确普查与修正后的 $T_2^{\mathrm{off}}$ 零同余共振（`[T]+[C]+[N]`）**：经精确整数 Kronecker 卷积核验 $[6, 100{,}000]$ 全部 `49,998` 个偶数，$f_\lambda$ 仅有 **`31`** 个小偶数失败（`max = 2,638`），**`[10,000, 100,000]` 全部 `45,001` 个偶数零失败**，且模 $6$ 三类均值紧贴 `100%`（`0.9990 / 1.0021 / 0.9941`）。记 $m_1 = p + 2,\ m_2 = p' + 2$，则 $m_1 + m_2 = N + 4$；即便奇素数 $q \mid (N + 4)$ 强迫 $v = v_q(m_1) = v_q(m_2) < v_q(N + 4)$，完全积性仍给出 $\lambda(m_1)\lambda(m_2) = (-1)^{2v}\lambda(m_1/q^v)\lambda(m_2/q^v) = +\lambda(a)\lambda(b)$，**不产生任何同余符号偏置**。唯一确定性正尖峰来自对角项 $p = p' = N/2$（贡献 $+\mathbf{1}_{N/2 \in \mathbb{P}}$）。扣除后，因有序对将 $(p, p')$ 与 $(p', p)$ 计两次，$T_2^{\mathrm{off}}(N) = 2\sum_{p < p',\, p+p'=N}\lambda(p+2)\lambda(p'+2)$ 的理论方差为 $2(r_2^{\mathrm{ord}}(N) - \mathbf{1}_{N/2 \in \mathbb{P}})$，故归一化统计量 $Z(N) := T_2^{\mathrm{off}}(N)/\sqrt{r_2^{\mathrm{ord}}(N)}$ 的**精确标准差为 $\mathrm{sd} = \sqrt{2} \approx 1.4142$**（`[100k, 200k]` 样本外实测 **`1.4118`**）。采用精确标准误 $\sqrt{2(n_0^{-1} + n_1^{-1})}$ 检验 $q \mid (N + 4)$ 对 $q \nmid (N + 4)$ 均值差（`Suite 2B`）：
   - $q = 3$: `-0.00330`（`-0.25σ`）；$q = 5$: `+0.01600`（**`+1.01σ`**，最大 $|z|$）；$q = 7$: `+0.00275`（`+0.15σ`）；$q = 11$: `-0.00594`（`-0.27σ`）；$q = 13$: `+0.01182`（`+0.50σ`）。
   全部落在纯粹零均值噪声内，彻底证实 $T_2^{\mathrm{off}}$ 零同余共振（微小有限-$N$ 模 $6$ 漂移完全源自 $T_1(N)$）。
2. **$f_{\mathrm{sub2}}$ 与 $f_{\mathrm{sub2},36}$ 的无条件定量哥德巴赫存活（零 Chowla 假设！`[T]+[C]`）**：由 §2.2 的精确分片下界（且 $f_{\mathrm{sub2},36}$ 在三部外侧因 $H_2(u) \ge \frac{3}{2}u \implies H_2(u)+H_2(v) \ge \frac{3}{2}s \ge 18 u v s(1-s)$，其解析复合下界经反审收紧至 $t_{36} = \frac{2}{K_{36}+2} \approx \mathbf{0.417991}$），对**全体素数 $p \in \mathbb{P}$** 逐点无条件成立：
   $$f_{\mathrm{sub2}}(p) \;\ge\; \frac{2}{5}\,\mathbf{1}_{\mathbb{P}_{\mathrm{notwin}}}(p), \qquad f_{\mathrm{sub2},36}(p) \;\ge\; t_{36}\,\mathbf{1}_{\mathbb{P}_{\mathrm{notwin}}}(p) \;\approx\; 0.417991\,\mathbf{1}_{\mathbb{P}_{\mathrm{notwin}}}(p),$$
   在非孪生素数上的实测范围分别为 $[0.400000, 1.600000]$ 与 $[0.493913, 1.582009] \subset [0.4180, 1.5820]$。联立经典三维 Selberg 上界筛（对固定偶数 $N$，同时要求 $p, N-p$ 与其移位 $p+2$ 均为素数的三元配置计数 $\le (48 + o(1))\mathfrak{S}_3^{\mathrm{TG}}(N)\frac{N}{(\log N)^3}$，对称扣去两端得 $96$），无需任何 Chowla 或 Liouville 假设即**无条件**推出：
   $$r_2^{\mathrm{ord}}(N; f_{\mathrm{sub2}}) \;\ge\; \frac{4}{25}\,r_2^{\mathrm{ord}}(N; \mathbb{P}_{\mathrm{notwin}}) \;\ge\; \frac{4}{25}\!\left(r_2^{\mathrm{ord}}(N; \mathbb{P}) - \bigl(96 + o(1)\bigr)\mathfrak{S}_3^{\mathrm{TG}}(N)\frac{N}{(\log N)^3}\right),$$
   以及 $r_2^{\mathrm{ord}}(N; f_{\mathrm{sub2},36}) \ge t_{36}^2\,r_2^{\mathrm{ord}}(N; \mathbb{P}_{\mathrm{notwin}})$（$t_{36}^2 \approx 0.1747$）。缩放精确整数卷积核验 $[6, 100{,}000]$ 证实二者与 $\mathbb{P}_{\mathrm{notwin}}$ 共享**完全相同的 `28` 个小例外**（`max = 628`），**`[630, 100,000]` 全部 `49,686` 个偶数零失败**（比 $f_\lambda$ 的 `2,638` 低 `4.2x`），最小比值 $r_2(f)/r_2(\mathbb{P}_{\mathrm{notwin}})$ 分别达 `0.8566 >= 0.1600` 与 `0.8802 >= 0.1747`。 $\square$

---

## 2. $\sigma$-有限 Billingsley 强度 $d\mu_1$ 上的精确等价与封口 `SV-85` `Poly8` 保矩缺口

### 2.1 经敌对反审修净的次-$\theta$ Liouville 调制正交引理（引理 2.1 `[T]+[C]`）

在 Poisson–Dirichlet 概率测度 $\mathrm{PD}(1)$ 上，几乎处处划分有无穷多部（$k = \infty$ a.s.），$\lambda(\mathbf{x}) = (-1)^k$ 无定义且单部层 $P_1 = \{(1)\}$ 测度为零。因此本节全部连续变分定理严格建立在与 [SV-85](../20261225-nap-已证GRH变分常数双向夹逼与CFZ套叠及Volterra/README.md) §0 一致的**$\sigma$-有限 Billingsley 强度**上：
$$d\mu_1(\mathbf{x}) \;=\; \sum_{k \ge 1}\frac{1}{k!}\,\delta\!\left(1 - \sum_{i=1}^k x_i\right)\prod_{i=1}^k\frac{dx_i}{x_i}.$$

**引理 2.1（$d\mu_1$ 上经 Palm–Dickman 截断的次-$\theta$ Liouville 调制正交引理 `[T]+[C]`）**：
设 $\theta \in (0, 1)$，设 $V(\mathbf{x}) = \sum_{\sigma(T) \le 1 - \theta} \phi_V(x_T) \in \mathcal{V}_{1-\theta} \cap L^\infty(d\mu_1)$ 为有限次（或满足指数型核界 $|\phi_m| \le C_0 M_0^m$）的有界除子和，设 $W(\mathbf{x}) = \sum_{\sigma(S) \le \theta_0} \psi_W(x_S) \in \mathcal{V}_{\theta_0} \cap L^1(d\mu_1)$ 亦具指数型核界且 $\theta_0 < \theta$。则
$$\int \bigl(\lambda(\mathbf{x})\,V(\mathbf{x})\bigr)\,W(\mathbf{x})\,d\mu_1(\mathbf{x}) \;=\; 0, \qquad \text{即 } \lambda V \in \mathcal{V}_{\theta^-}^\perp.$$
若进一步 $\alpha := \sigma(S \cup T) \le 1$ 仅在边界测度为零处取等且 $W$ 在边界 $\sigma(S) = \theta$ 连续（例如 [SV-85](../20261225-nap-已证GRH变分常数双向夹逼与CFZ套叠及Volterra/README.md) 的 $W_1 - cW_2$ 与 $W_{\mathrm{Mob}}$），结论仍成立。

*严格证明（Palm + Dickman 截断）*：对任意 $\varepsilon > 0$，引入有限测度截断域 $\Omega_\varepsilon := \{\min_i x_i > \varepsilon\}$。对余量 $R > \varepsilon$，在 $d\mu_R(\mathbf{y}) := \sum_{k \ge 1}\frac{1}{k!}\delta(R - \sum y_i)\prod \frac{dy_i}{y_i}$ 上直接计算带号截断积分：
$$B_\varepsilon^\lambda(R) \;:=\; \int_{\min y_i > \varepsilon} \lambda(\mathbf{y})\,d\mu_R(\mathbf{y}) \;=\; \sum_{k \ge 1}\frac{(-1)^k}{k!}\int_{\substack{y_1+\dots+y_k = R \\ y_i > \varepsilon}} \prod_{i=1}^k\frac{dy_i}{y_i} \;=\; -\frac{\rho(R/\varepsilon - 1)}{R},$$
其中 $\rho(u)$ 为满足 $u\rho'(u) = -\rho(u-1)$（$u > 1$）与 $\rho(u) = 1$（$0 \le u \le 1$）的 Dickman 函数（两侧关于 $R$ 的 Laplace 变换均为 $-\int_0^\infty e^{-sR}\frac{\rho(R/\varepsilon-1)}{R}\,dR = \exp(-E_1(\varepsilon s)) - 1$；`Suite 3B` 在 $u = 2.5, 3.5$ 上直接积分核验 `< 1e-13`）。将乘积 $U = VW$ 按无序子多重集并集 $A = S \cup T$（$\sigma(A) \le \alpha := 1 - (\theta - \theta_0) < 1$）展开，由 Palm 公式与 Fubini 定理，在 $\Omega_\varepsilon$ 上有
$$\int_{\Omega_\varepsilon} \lambda(\mathbf{x})\,U(\mathbf{x})\,d\mu_1(\mathbf{x}) \;=\; \sum_{m \ge 0}\frac{(-1)^m}{m!}\int_{\substack{a_1,\dots,a_m > \varepsilon \\ \sum a_i \le \alpha}} \psi_U(a_1,\dots,a_m)\,B_\varepsilon^\lambda\!\left(1 - \sum_{i=1}^m a_i\right)\prod_{i=1}^m\frac{da_i}{a_i}.$$
因余量 $R = 1 - \sum a_i \ge 1 - \alpha > 0$ 且 $|\psi_U| \le C M^m$，由 Dickman 函数的超指数衰减 $\varepsilon^{-M}\rho((1-\alpha)/\varepsilon - 1) \ll \exp\!\bigl(-\frac{1-\alpha}{\varepsilon}(\log\frac{1-\alpha}{\varepsilon} - O(1))\bigr) \to 0$（$\varepsilon \to 0^+$）结合 $U \in L^1(d\mu_1)$ 的控制收敛定理，得 $\int \lambda VW\,d\mu_1 = \lim_{\varepsilon \to 0^+}\int_{\Omega_\varepsilon}\lambda U\,d\mu_1 = 0$。 $\square$

**两处经敌对反审界定的尖锐边界（`[X]+[C]`）**：
1. **有限离散 `Ewens(2m)` 边界失效**：在 `Ewens(L)` 上，$\mathbb{E}[\lambda \Phi_U] = (-1)^{\ell(U)}p(U)\sum_{\pi'\vdash L-\sigma(U)}(-1)^{\ell(\pi')}p(\pi')$，当且仅当 $L - \sigma(U) \ge 2$ 时为零（因 $\sum_{\sigma\in S_n}\mathrm{sgn}(\sigma) = 0 \iff n \ge 2$）。因此在 $L = 2m$ 处，对应连续边界 $r = m-1,\ s = m$（$r + s = L - 1$）严格给出非零误差：
   $$\mathbb{E}_{\mathrm{Ewens}(2m)}\!\bigl[\lambda\,\Phi_{(m)}\Phi_{(m-1)}\bigr] \;=\; -\frac{1}{m(m - 1)} \;\neq\; 0, \qquad \mathbb{E}_{\mathrm{Ewens}(2m)}\!\bigl[\lambda\,V_{\mathrm{lin}}(x_i \le m)\,\Phi_{(m-1)}\bigr] \;=\; +\frac{1}{m(m - 1)} \;\neq\; 0$$
   （`Suite 3A` 在 $m = 3, 4, 5$ 上精确有理核验为 $-1/6, -1/12, -1/20$；而在内域 $r + s \le L - 2$，全部 `38 + 139 + 434 = 611` 对含重复部子多重集均精确归零 `0/1`）。
2. **$\theta = 1/2$ 处不连续阶跃核跳变**：对光滑 $F$，$\int \lambda V_{\mathrm{lin}} \Delta F\,d\mu_1 = F'(1) + 2\int_0^{1/2}(F'(1-y) - F'(1))\,dy$。当 $F_\delta^-$ 在 $[1/2 - \delta, 1/2]$ 线性归零（支集 $\subseteq [0, 1/2]$）时积分恒为 **`0`**；若将跃变微移至 $[1/2, 1/2 + \delta]$（$F_\delta^+$），积分立即跳变为 **`-2`**（`Suite 3B` 验证 `< 1e-14`）。

---

### 2.2 $C_{\mathrm{notwin}}^*(\theta) \equiv M_{+,U}^*(\theta)$、闭式次-$2$ 证人与 `SV-85` `Poly8` 封口（定理 2.2 `[T]+[C]+[N]`）

定义 $d\mu_1$ 上的无孪生最优 $L^\infty$ 变分常数：
$$C_{\mathrm{notwin}}^*(\theta) \;:=\; \inf\Bigl\{\|f\|_\infty : 0 \le f \text{ on } d\mu_1,\; f(P_1) = 0,\; f - 1 \in \mathcal{V}_\theta^\perp\Bigr\}.$$

**定理 2.2（精确等价、闭式次-$2$ 证人与 `SV-85` `Poly8` 缺口封口 `[T]+[C]+[N]`）**：
1. **精确等价（`[T]`）**：对每个奇无平方因子模 $d \le x^\theta$，孪生移位条件 $d \mid (p+2)$ 唯一选定互素剩余类 $p \equiv -2 \pmod d$（局部密度 $1/\varphi(d)$，与哥猜镜面 $N - p \equiv 0 \pmod d$ 完全同构），而孪生事件 $p+2 \in \mathbb{P}$ 恰为单部层 $P_1 = \{(1)\}$。故对一切 $\theta \in (0, 1)$ 恒有 $C_{\mathrm{notwin}}^*(\theta) \equiv M_{+,U}^*(\theta)$。
2. **10 行闭式次-$2$ 证人 $f_{\mathrm{sub2}} \in [\frac{2}{5}, \frac{8}{5}]$ 与 $f_{\mathrm{sub2},36} \in [t_{36}, 2 - t_{36}]$（`[T]+[C]`）**：令 $V_{\mathrm{lin}}(\mathbf{x}) := 1 - 2\sum_{x_i \le 1/2} x_i \in \mathcal{V}_{1/2}$（$|V_{\mathrm{lin}}| \le 1$），$h_\triangle((1)) = -1$，$h_\triangle((1-u,u)) = 12 u^2(1-u)$（$u \le 1/2$），内三部 $T_{<1/2}$ 上 $h_\triangle = -24 x_1 x_2 x_3$，其余为零。直接积分验得 $h_\triangle \in \mathcal{V}_{1/2^-}^\perp$；结合引理 2.1（$\lambda V_{\mathrm{lin}} \in \mathcal{V}_{1/2^-}^\perp$），得
   $$f_{\mathrm{sub2}}(\mathbf{x}) \;:=\; \frac{3}{5}\bigl(1 + \lambda(\mathbf{x})V_{\mathrm{lin}}(\mathbf{x})\bigr) + \frac{2}{5}\bigl(1 + h_\triangle(\mathbf{x})\bigr) \;\in\; 1 + \mathcal{V}_{1/2^-}^\perp,$$
   满足 $f_{\mathrm{sub2}}(P_1) = 0$，且在全体合数层上 $f_{\mathrm{sub2}} \in [\frac{2}{5}, \frac{8}{5}]$（无条件给出 $C_{\mathrm{notwin}}^*(1/2^-) \le \frac{8}{5} = 1.60$）。再叠入 $36 h_\square$（[SV-85](../20261225-nap-已证GRH变分常数双向夹逼与CFZ套叠及Volterra/README.md) §3.1，符号正交 `0/1` 见 `Suite 3B`）得 $f_{\mathrm{sub2},36} \in 1 + \mathcal{V}_{1/2^-}^\perp$，在全体合数层上严格落于 $[t_{36}, 2 - t_{36}] = [0.41799136, 1.58200864]$。
3. **封口 `SV-85` `Poly8` 保矩缺口（`[T]+[C]`）**：在 [SV-85](../20261225-nap-已证GRH变分常数双向夹逼与CFZ套叠及Volterra/README.md) §3.3 与 [有限证书](../../certificates/finite/sv85/README.md) 的 `Poly8` 构造中，二次调制因子
   $$V_{\mathrm{exact}}^{(2)}(\mathbf{x}) \;=\; 1 - 2\sum_{x_i \le 1/2} x_i + \sum_{\substack{i < j \\ x_i, x_j \le 1/2}} w(x_i + x_j)\,2 x_i x_j\left(\frac{1}{1 - x_i} + \frac{1}{1 - x_j}\right)$$
   为显式 $\le 2$ 次除子和，满足 $|\phi_1(x)| = 2x$、$|\phi_2(x, y)| \le 8xy$ 及 $|V_{\mathrm{exact}}^{(2)}| \le 1$ 处处成立（`Suite 3B` 精确有理复核）。因为 $\sum_{x_i \le 1/2}|\phi_1(x_i)| \le 2$ 且 $\sum_{x_i+x_j < 1/2}|\phi_2(x_i,x_j)| \le 2$，引理 2.1（Palm + Fubini + Dickman 截断）直接证明 $\lambda V_{\mathrm{exact}}^{(2)} \in \mathcal{V}_{1/2^-}^\perp$（并对连续边界测试权含 $W_1 - cW_2, W_{\mathrm{Mob}}$ 精确保矩）。合并 `SV-85` 已认证的 87 叶片精确 Bernstein 值域上确界 $M_0 = \frac{6209621}{4098500}$、纤维正交恒等式，以及既有的单侧定向积分下界（`SV-85` 已证 `1.334324314145994120`，零求积 Darboux 基准 `1.335047747832079`），在 $d\mu_1$ 上严格建立：
   $$\mathbf{1.334324314145994120} \;<\; \mathbf{1.335047747832079} \;\le\; C_{\mathrm{notwin}}^*(1/2^-) \;\equiv\; M_{+,U}^*(1/2^-) \;\le\; \frac{6209621}{4098500} \;=\; \mathbf{1.51509601\dots} \;<\; 1.5152 \;<\; 2.$$
   *诚实范围说明 `[N]`*：本定理完全封口了连续 $d\mu_1$ 模型上的 `Poly8` 保矩缺口；将 `1.5151` 或 `1.60` 权转移至真实移位素数 $p+2$ 仍依赖 $\lambda V$ 项在 AP 上的移位 Liouville 相消与 $O(1/\log x)$ 离散化控制。 $\square$

---

## 3. 同步 $H$ 元 Polignac 杀灭标度与 `H = 17` 精确越过 `2`

考察在 $d\mu_1^{\otimes H}$ 上同步杀灭 $H \ge 1$ 个 Polignac 移位 $(p + 2h_1, \dots, p + 2h_H)$，要求 $0 \le F(\mathbf{x}^{(1)}, \dots, \mathbf{x}^{(H)}) \le C$ 且 $F|_{E_H} = 0$，其中 $E_H := \{\exists\, h \in [H] : \mathbf{x}^{(h)} = P_1\}$。区分两个自然除子空间：
- **总度空间 $\mathcal{V}_\theta^{(H)}$**（$\sum_{h=1}^H \sigma(S_h) \le \theta$）：对应真实 Bombieri–Vinogradov / 已证 GRH 水平（单个模 $q = d_1 \cdots d_H \le x^\theta$ 跨 $H$ 个移位分配）；
- **逐坐标张量空间 $\mathcal{V}_\theta^{\otimes H}$**（$\max_{1 \le h \le H} \sigma(S_h) \le \theta$，总模 $\le x^{H\theta}$）。

**定理 3.1（同步 $H$ 元 Polignac 标度、多维 Maynard–Tao 算子对偶与 `H = 17` 精确越界 `[T]+[C]`）**：
1. **多维 Selberg 全合数算子恒等式（`[T]`）**：对支集在单纯形 $\Delta_H = \{t_h \ge 0,\, \sum_{h=1}^H t_h \le 1\}$ 上的光滑 Maynard–Tao 权 $W_{\mathrm{MT}}(\mathbf{X}) := (\Lambda_F(\mathbf{X}))^2 \in \mathcal{V}_\theta^{(H)}$，令 $g(\mathbf{t}) := (-1)^H \frac{\partial^H F}{\partial t_1 \cdots \partial t_H} \in L^2(\Delta_H)$，定义 $L^2([0, 1]^H)$ 上两两交换的正交投影 $(K_h g)(\mathbf{t}) := \mathbf{1}_{[0,1]}(t_h)\int_0^1 g(t_1, \dots, u_h, \dots, t_H)\,du_h$ 及严格正算子 $\mathcal{M}_\theta^{(H)} := \prod_{h=1}^H (I - \frac{\theta}{2} K_h)$。则对任意非负可行权 $F$，
   $$\mathbb{E}[W_{\mathrm{MT}}] = \left(\frac{2}{\theta}\right)^H \|g\|_{L^2(\Delta_H)}^2, \qquad \mathbb{E}\!\left[W_{\mathrm{MT}}\,\mathbf{1}_{E_H^c}\right] = \left(\frac{2}{\theta}\right)^H \left\langle g,\, \mathcal{M}_\theta^{(H)} g \right\rangle,$$
   从而
   $$C_{\mathrm{Pol}, H}^{\mathrm{tot}}(\theta) \;\ge\; \sup_{0 \neq g \in L^2(\Delta_H)} \frac{\|g\|_2^2}{\bigl\langle g,\, \mathcal{M}_\theta^{(H)} g \bigr\rangle} \;=\; \frac{1}{\lambda_{\min}\!\left(\Pi_{\Delta_H}\,\mathcal{M}_\theta^{(H)}\,\Pi_{\Delta_H}\right)}.$$
   *证明*：按 1D Selberg 等距公式，未固定坐标 $h \notin A$ 贡献 $\frac{2}{\theta}\int_0^1 (\partial_{t_h}\cdot)^2\,dt_h$，固定 $\mathbf{x}^{(h)} = P_1$（$h \in A$）将 $\Lambda_F$ 估值于 $t_h = 0$（以 $-\int_0^1 (\cdot)\,du_h$ 替代 $\partial_{t_h}$ 并省去因子 $\frac{2}{\theta}$），得 $\mathbb{E}[W_{\mathrm{MT}}\prod_{h\in A}\mathbf{1}_{\mathbf{x}^{(h)}=P_1}] = (\frac{2}{\theta})^{H-|A|}\langle g, (\prod_{h\in A}K_h)g\rangle$；对 $\mathbf{1}_{E_H^c} = \prod_{h=1}^H(1 - \mathbf{1}_{\mathbf{x}^{(h)}=P_1})$ 做容斥即得 $\mathcal{M}_\theta^{(H)}$。 $\square$
2. **精确有理矩阵与 **`H = 17`** 首次越过 `2`（`[T]+[C]`）**：对径向单项式基 $g_a(\mathbf{t}) = (1 - \sum_{h=1}^H t_h)^a \mathbf{1}_{\Delta_H}$，所有积分有精确有理闭式（经二维 Gauss–Legendre 核验 `< 1e-14`）：
   $$G_{a, b} = \frac{(a + b)!}{(H + a + b)!}, \qquad M_{a, b} = \sum_{r=0}^H (-1)^r \binom{H}{r}\left(\frac{\theta}{2}\right)^r \frac{a!\,b!\,(a + b + 2r)!}{(a + r)!\,(b + r)!\,(H + a + b + r)!}.$$
   在 $\theta = 1/2$ 处：$g_0 \equiv 1$ 依次给 $\frac{4}{3}, \frac{96}{67}, \frac{1920}{1303}, \frac{71680}{47969}$（极限 $e^{1/2}/I_0(1/2) \approx 1.550303$）；单项式 $(1-s)^2$ 在 **`H = 24`** 越过 `2`（`2.003773 > 2`）；而在径向多项式空间中，**精确越过 `2` 的临界维数为 `H = 17`**——5 项精确有理 Rayleigh 商即达 **`2.001954 > 2`**（8 项 **`2.002039 > 2`**），而 **`H = 16`** 即使取至 8 项仍严格 `< 2`（`1.986130`）！
3. **无条件渐近增长 $H^{\frac{\theta}{2} - o(1)}$（`[T]+[C]`）**：对任意 $\theta \in (0, 1)$ 与 $\varepsilon \in (0, 1/2)$，取乘积试函数 $g_0(\mathbf{t}) := \prod_{h=1}^H (1 + A H t_h)^{-1}\mathbf{1}_{[0, T/H]}(t_h)$，其中 $T = \frac{\varepsilon H}{4\log H}$、$A = (1 - \varepsilon)^{-1}(\log H + O(\log\log H))$，并截断至单纯形 $g := \Pi_{\Delta_H} g_0 = g_0 - g_{\mathrm{tail}}$。由 $0 \le \mathcal{M}_\theta^{(H)} \le I$ 的三角不等式：
   $$\|g\|_{\mathcal{M}} \;\le\; \left((1 - \rho_H)^{H/2} + \sqrt{\Pr\!\left(\sum_{h=1}^H u_h > H\right)}\right)\|g_0\|_2, \qquad \rho_H = \frac{\theta(1 - \varepsilon)\log H - O(\log\log H)}{2H}.$$
   在密度 $\phi^2/I_1$ 下，$\mu = 1 - \varepsilon - o(1)$、$\mathrm{Var}(u_h) \le T/A \ll \varepsilon H/(\log H)^2$，Bernstein 不等式给出 $\Pr(\sum u_h > H) \le H^{-6 + o(1)} \ll (1 - \rho_H)^H$，取倒数即无条件证出：
   $$\boxed{H^{\frac{\theta}{2} - o(1)} \;\le\; C_{\mathrm{Pol}, H}^{\mathrm{tot}}(\theta) \;\le\; C_{\mathrm{Pol}, H}^{\otimes}(\theta) \;\le\; \bigl(M_{+,U}^*(\theta)\bigr)^H \;\le\; 2^H,}$$
   且张量空间有精确指数双边夹逼 $(\frac{2}{2-\theta})^H \le C_{\mathrm{Pol}, H}^{\otimes}(\theta) \le (M_{+,U}^*(\theta))^H$（`Suite 4B` 在 $\theta = 1/2$ 认证 $H = 500 \mapsto 2.3578 > 2$，$H = 100{,}000 \mapsto 8.0514$）。
4. **离散 `Ewens(L)^2` 精确原对偶强对偶分离与实素数 `{2, 6}` 双移位（`[T]+[C]`）**：经显式精确有理原对偶 LP 证书（零依赖单纯形终止）：`Ewens(4)^2, r = 2` 给 $C_{\mathrm{Pol},2}^{\mathrm{tot}} = C_{\mathrm{Pol},2}^{\otimes} = 4$；**`Ewens(5)^2, r = 2`** 证出严格分离 $C_{\mathrm{Pol},2}^{\mathrm{tot}} = \frac{72000}{26293} = \mathbf{2.738371} < C_{\mathrm{Pol},2}^{\otimes} = \frac{225}{64} = (\frac{15}{8})^2 = \mathbf{3.515625}$。在实素数 $N \le 100{,}000$ 上同步杀灭 $2h \in \{2, 6\}$（孪生 + 性感素数），$f_{\mathrm{sub2}, \{2,6\}} \in [0, 2.56]$（非目标素数上 $\ge 0.16$）仅有 `180` 个小失败（`max = 2,626`）、**`[10k, 100k]` 零失败**，显著优于 $f_{\lambda,\{2,6\}} \in \{0, 4\}$（`355` 失败，`max = 19,288`，`[10k, 100k]` 仍有 `3` 个失败 `11894, 12566, 19288`）。 $\square$

---

## 4. 加性重权 BV 精确相变曲线 $c_C(\theta)$ 与奇无平方因子模 $+\infty$ 发散强化定理

设 $f = \mathbf{1}_{\mathbb{P}_{\mathrm{notwin}}} + g$ 为任意有界加性无孪生重权（在 $\mathbb{P}_{\mathrm{notwin}}$ 上 $0 \le g(p) \le C$，在 $\mathcal{T}$ 上 $g(p) = 0$，总量 $\sum_{p \le x} f(p) = \pi(x) + o(\pi_2(x))$）。本节确立其在 $q \le x^\theta$（$\theta \in (0, 1/2]$）上的精确 Buchstab 相变，并纳入敌对反审发现的**更强合数模发散定理**。

**定理 4.1（加性重权 BV 精确 Buchstab 相变曲线与奇无平方因子模 $+\infty$ 发散 `[T]+[C]`）**：
对任意 $C > 0$、$\theta \in (0, 1/2]$ 与 $Q := \lfloor x^\theta \rfloor$：
1. **有限-$x$ 贪心下界与精确相变曲线（`[T]+[C]`）**：交换求和次序得
   $$\sum_{\substack{3 \le q \le Q \\ q \in \mathbb{P}}} E_f(x; q, -2) \;=\; \sum_{\substack{p \in \mathbb{P}_{\mathrm{notwin}} \\ p \le x}} g(p)\,\omega_{\le Q}(p + 2) - \sum_{\substack{p \in \mathcal{T} \\ p + 2 \le Q}} 1.$$
   由于 $\omega_{\le Q}(p+2) = 0 \iff p \in \mathcal{R}_Q^{\mathrm{comp}}(x)$ 且其余非孪生素数均有 $\omega_{\le Q}(p+2) \ge 1$，将最大允许质量 $g \equiv C$ 堆满 $\mathcal{R}_Q^{\mathrm{comp}}(x)$ 唯一使和式取极小，无条件给出：
   $$\sum_{\substack{3 \le q \le x^\theta \\ q \in \mathbb{P}}} \max_{(a, q)=1} |E_f(x; q, a)| \;\ge\; \Bigl(\pi_2(x) - C\,|\mathcal{R}_{x^\theta}^{\mathrm{comp}}(x)|\Bigr)_+ - O\!\left(\frac{x^\theta}{(\log x)^2}\right) - o(\pi_2(x)).$$
   在 Buchstab 渐近律 $|\mathcal{R}_{x^\theta}^{\mathrm{comp}}(x)| \sim \rho_{\mathrm{rough}}(\theta)\,\pi_2(x)$（$\rho_{\mathrm{rough}}(\theta) := \frac{\omega(1/\theta)}{\theta} - 1$）下，精确渐近前因子为
   $$c_C(\theta) \;:=\; \left(1 - C\left(\frac{\omega(1/\theta)}{\theta} - 1\right)\right)_+,$$
   在唯一临界点 $\theta_{\mathrm{crit}}(C) \in (0, 1/2)$（解 $\frac{\omega(1/\theta)}{\theta} - 1 = \frac{1}{C}$）处连续开启。对一切 $C \ge 1/\ln 2 \approx 1.442695$（对应 $\theta \in [1/3, 1/2]$，$\rho_{\mathrm{rough}}(\theta) = \ln(\frac{1}{\theta} - 1)$），具有**初等闭式**：
   $$\theta_{\mathrm{crit}}(C) \;=\; \frac{1}{1 + e^{1/C}}, \qquad \theta_{\mathrm{crit}}(1) \;=\; \mathbf{0.280438309892\dots} \;\;(\text{精确匹配 `SV-85` 根 } \omega(1/\alpha_*) = 2\alpha_*!).$$
   当 $\theta \to 1/2^-$ 时最小零偏差加性超额 $C_{\mathrm{add}}^*(\theta) = \frac{1}{\ln(1/\theta - 1)} \sim \frac{1}{2(1-2\theta)} \to +\infty$；在端点 $\theta = 1/2$ 处 $\mathcal{R}_{\sqrt{x+2}}^{\mathrm{comp}}(x) = \emptyset$，故 $c_C(1/2) \equiv \mathbf{1}$ 对一切 $C > 0$（乃至无界 $g \ge 0$）一致成立。
2. **精确锐度的严格范围（`[T]+[C]`）**：常数 $c_C(\theta)$ 对以下两类量 **100% 锐达**：(i) 全部奇素数或奇无平方因子模的**带号 $a = -2$ 和** $\sum E_f(x; d, -2)$；(ii) **仅素数模** BV $L^1$ 范数 $\sum_{3 \le q \le x^\theta,\, q \in \mathbb{P}}\max_{(a,q)=1}|E_f(x; q, a)|$（将剩余质量 $(1 - C\rho_{\mathrm{rough}}(\theta))\pi_2(x)$ 置于仅有一个小素因子 $q_1 \le Q < q_2$ 的 $P_2$ 半素数上，其代价 $\omega_{\le Q} \equiv 1$）。
3. **经敌对反审确立的强化 No-Go 定理——奇无平方因子模与全模 BV $L^1$ 发散至 $+\infty$（`[T]+[C]`）**：与带号 $a=-2$ 和仅素数模情形截然不同，在 Buchstab 律下，对**任意** $C > 0$、**任意** $\theta \in (\theta_{\mathrm{crit}}(C), 1/2]$ 及**任意**有界加性重权 $0 \le g \le C$（$\sum_{p\le x} g = \pi_2(x) + o(\pi_2(x))$），恒有：
   $$\boxed{\liminf_{x \to \infty} \frac{1}{\pi_2(x)} \sum_{\substack{3 \le d \le x^\theta \\ d \text{ 奇无平方}}} \max_{(a, d)=1} \bigl|E_f(x; d, a)\bigr| \;=\; +\infty.}$$
   *证明（4 行）*：任取常数 $K \ge 5$，令 $P_K := \prod_{3 \le r \le K} r$，$Q_1 := \lfloor x^\theta / P_K \rfloor$。因 $\frac{\ln Q_1}{\ln x} = \theta - o_K(1)$ 且 $\rho_{\mathrm{rough}}$ 连续，由第 (1) 款在 $Q_1$ 处得 $\sum_{3 \le q \le Q_1,\, q \in \mathbb{P}} |E_f(x; q, -2)| \ge (c_C(\theta) - o_K(1))\pi_2(x)$。若至少一半质量落于 $q \le K$，取其中最大者 $q_*$ 并将其提升至全体与 $2q_*$ 互素的奇无平方因子模 $d = q_* m \le x^\theta$，由 $\varphi(m)\max_{(a, q_* m)=1}|E_f(x; q_* m, a)| \ge |E_f(x; q_*, -2)| - O_C(\omega(m))$ 立得 $\gg_{C, K} (\log x)\pi_2(x)$；否则至少一半质量落于 $K < q \le Q_1$，将每个此类素数 $q$ 提升至两两互异的奇无平方因子模 $d = m q \le x^\theta$（$m \mid P_K$，由最大素因子 $q = P^+(d)$ 唯一还原），使下界放大倍数为 $\frac{1}{2}\sum_{m \mid P_K}\frac{1}{\varphi(m)} = \frac{1}{2}\prod_{3 \le r \le K}\frac{r}{r - 1} \sim \frac{e^\gamma}{4}\ln K$。先令 $x \to \infty$ 再令 $K \to \infty$ 即证发散至 $+\infty$。 $\square$
4. **精确离散 `Ewens(2m)` 镜像（`[T]+[C]`）**：在 `Ewens(2m)` 上，要求 $f((2m)) = 0$、合数上 $1 \le f \le 1 + C$ 且 $f - 1 \in \mathcal{V}_r^\perp$，迫使 $g$ 支于 $\{\min(\pi) > r,\, \pi \neq (2m)\}$。在 $r = m - 1$ 处唯一此类划分为 $(m, m)$（概率 $\frac{1}{2m^2}$），给出精确闭式 $C_{\mathrm{add}}^*(\mathrm{Ewens}(2m), m - 1) \equiv \mathbf{m}$（`Suite 5C` 认证 $m = 2..6$）而 $C_{\mathrm{add}}^*(\mathrm{Ewens}(2m), m) \equiv \mathbf{+\infty}$；奇数阶亦有 $C_{\mathrm{add}}^*(\mathrm{Ewens}(2m+1), m - 1) = \frac{m(m+1)}{2m+1}$。 $\square$

**$C = 1$ 最优降序-$q_1$ 极值 $g^*$ 在 $7 < p \le 200{,}000$（$\pi_2 = 2{,}158$）上的带号锐度 vs. 合数模 $L^1$ 爆量对照（`Suite 5B [C]`）**：

| $\theta$ | $Q = \lfloor x^\theta \rfloor$ | 实测贪心下界 `c1_live` | 带号 $a=-2$（素数 = 奇无平方） | 仅素数模 `L1_prime / pi_2` | **奇无平方 `L1_odd_sqf / pi_2`** | **全模 `L1_ALL / pi_2`** |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `0.30` | `38` | `0.3387` | `0.3373` | `0.3930` | `0.4453` | `0.8489` |
| `0.35` | `71` | `0.5802` | `0.5778` | `0.6270` | `0.9286` | `1.7312` |
| `0.40` | `131` | `0.7776` | `0.7739` | `0.8133` | `1.4541` | `3.0334` |
| `0.45` | `242` | `0.9351` | `0.9282` | `0.9791` | **`2.0894`** | **`4.9583`** |
| **`0.50`** | **`447`** | **`1.0000`** | **`0.9903`** | `1.1877` | **`2.9625`** *(发散!)* | **`7.7929`** *(发散!)* |

---

# 第二编　进位深度过滤一级悬崖（$t^* = 1$）与无进位整数哥德巴赫奇偶不变性

## 5. 进位深度过滤（$t = 0, 1, 2, \dots, \infty$）与 $t^* = 1$ 瞬时悬崖

在特征 $2$ 多项式环 $\mathbb{F}_2[T]$ 的 Frobenius 切片 $F_a(T) = F_0(T)^2 + T = T^{2k} + \sum_{j=0}^{k-1} a_j T^{2j} + T$ 上，Swan 奇偶比特 $s_{\mathrm{Swan}}(a)$ 满足精确等权上限 $\sum_{j \in S}(k - j) \le 2k - 1$，致使其布尔 ANF 次数坍缩至 $< 2\sqrt{k}$；而在整数 $\mathbb{Z}$ 上同构嵌入的偶位 Cartier 切片上，$\lambda_{\mathbb{Z}}$ 爆满至线性次数 $k/k$。本编用三条完全规范的进位深度过滤精确回答：**从 $t = 0$（$\mathbb{F}_2[T]$）走向 $t = \infty$（$\mathbb{Z}$）是否存在随 $k$ 增长的延迟临界深度 $t^*(k)$？答案是否定的——相变在 $t^* = 1$（长度 $2$ 的 Witt 向量 $W_2(\mathbb{F}_2)$）处瞬时完成。**

### 5.1 进位深度-$t$ 加法 $+_t$、逆减法反馈爆炸与饱和深度 $t_{\max}(N)$（定理 5.1 `[T]+[C]`）

定义单步进位传播算子 $T(u, v) := (u \oplus v,\; (u \mathbin{\&} v) \ll 1)$。从 $(u_0, v_0) = (x, y)$ 出发令 $(u_t, v_t) := T^t(x, y)$，定义**深度-$t$ 进位截断加法** $x +_t y := u_t \oplus v_t$（$t = 0$: $\mathbb{F}_2[T]$ 异或；$t = 1$: $W_2(\mathbb{F}_2)$ 单步进位；$t \ge \text{bitlen}$: 精确 $\mathbb{Z}$ 加法）。

**定理 5.1（进位超前 ANF 定律、$t^* = 1$ 瞬时反馈爆炸与精确哥猜饱和深度 `[T]+[C]`）**：
记 $g_i := x_i y_i,\ p_i := x_i \oplus y_i \in \mathbb{F}_2$。
1. **前向进位精确闭式（`[T]`）**：对一切 $t \ge 0,\ j \ge 1$，进位比特 $c_j^{(t)}(x, y) := (x +_t y)_j \oplus x_j \oplus y_j$ 满足
   $$c_j^{(t)}(x, y) \;=\; \bigoplus_{r = 1}^{\min(t, j)} g_{j - r} \prod_{s = 1}^{r - 1} p_{j - s}, \qquad d_{\mathrm{ANF}}\!\bigl(c_j^{(t)}(x, y)\bigr) = \begin{cases} 0 & t = 0, \\ \min(t, j) + 1 & t \ge 1, \end{cases} \qquad \#\mathrm{ANF}\!\bigl(c_j^{(t)}\bigr) = 2^{\min(t, j)} - 1.$$
2. **唯一逆双射与偶数 $N$ 上的瞬时 $t^* = 1$ 反馈爆炸（`[T]`）**：对任意固定 $N \in \{0, \dots, 2^m - 1\}$ 与 $t \ge 0$，$x +_t y \equiv N \pmod{2^m}$ 定义 $\{0, 1\}^m$ 上的唯一三角双射 $y = N -_t x$。当 **$N$ 为偶数（$N_0 = 0$）** 时，逆进位比特 $c_j^{(t)}(x; N) := N_j \oplus x_j \oplus (N -_t x)_j$ 立即在 $t^* = 1$ 发生线性度爆炸：
   $$d_{\mathrm{ANF}}\!\bigl(c_j^{(t)}(x; N)\bigr) \;=\; \begin{cases} 0 & t = 0, \\ \mathbf{j} & \forall\, t \ge 1,\;\forall\, j \ge 1, \end{cases}$$
   且唯一最高单项式 $x_0 x_1 \cdots x_{j-1}$ 恒非零。（对奇数 $N = 2^m - 1$，恒有 $c_j^{(t)} \equiv 0$，证实偶数条件 $N_0 = 0$ 不可削弱。）
3. **精确哥猜饱和深度 $t_{\max}(N)$（`[T]`）**：对任意偶数 $N \ge 4$，使 $N -_t x \equiv N - x$ 对全部奇数 $x \in [1, N-1]$ 成立的最小深度恒为
   $$t_{\max}(N) \;=\; 1 + \max\!\bigl(\text{二进制 } N \text{ 在第 } 0 \text{ 位之上的最长连续 } 0\text{-比特游程}\bigr).$$
   特别地，$t_{\max}(2^m - 2) = \mathbf{1}$（$2^m - 2$ 的全部整数哥猜对在 $t = 1$ 即已 `100%` 精确！），$t_{\max}(30030) = 3$，$t_{\max}(2^m) = m$。

*证明*：**(1)** 对 $t$ 归纳证 $(v_t)_j = g_{j-t}\prod_{s=1}^{t-1} p_{j-s}$ 及 $(u_t)_j = p_j \oplus \bigoplus_{r=1}^{t-1} g_{j-r}\prod_{s=1}^{r-1} p_{j-s}$；关键消元恒等式 $g_{j-r}p_{j-r} = x_{j-r}y_{j-r}(x_{j-r}\oplus y_{j-r}) \equiv 0$ 精确杀灭所有 $r \le t-1$ 交叉项，且各 $r$ 项展开的 $2^{r-1}$ 个 $r+1$ 次单项式具有唯一最小双变量指标 $j-r$，故零相消。**(2)** 代入 $y_i = N_i \oplus x_i \oplus c_i^{(t)}$ 得 $p_i = N_i \oplus c_i^{(t)}$（与 $x_i$ 无关！）及 $g_i = x_i(1 \oplus N_i \oplus c_i^{(t)})$；因 $c_j^{(t)}$ 中一切 $r \ge 2$ 项均不依赖 $x_{j-1}$，形式偏导完全来自 $r=1$ 项：$\partial_{x_{j-1}} c_j^{(t)} = 1 \oplus N_{j-1} \oplus c_{j-1}^{(t)}$，由 $N_0 = 0 \implies c_1^{(t)} = x_0$ 归纳即得 $[x_0 \cdots x_{j-1}] c_j^{(t)} = 1$。**(3)** 精确整数加法中，进位链跨位 $i_0+1, \dots, i_0+L_0$ 传播当且仅当该段 $N_i = 0$，故上界为 $1 + L_0$；取到等号的显式构造（经敌对反审补全 $i_0 \ge 1$ 情形）：设最长 $0$-游程紧接于 $N_{i_0} = 1$（或 $i_0 = 0$）之上，令 $x_0 = y_0 = 1$，对 $1 \le k < i_0$ 取 $(x_k, y_k) = (1, N_k)$ 以强制底部进位链 $c_1 = \dots = c_{i_0} = 1$，在 $i_0$ 处取 $(x_{i_0}, y_{i_0}) = (1, 1)$（使 $x_{i_0}+y_{i_0}+c_{i_0} = 3$ 保持 $N_{i_0}=1$ 并送出 $c_{i_0+1}=1$），在 $0$-游程上取 $(1, 0)$，在游程终结 $1$-位取 $(0, 0)$，其上取 $(N_k, 0)$，即实现精确长度 $1 + L_0$ 的进位链。 $\square$

---

### 5.2 $t = 0$ 零进位基线延拓至 $k = 12$、进位跳原群与 $F_a^{(t)}$ 一步阶跃（定理 5.2–5.3 `[T]+[C]+[X]`）

1. **零进位 Frobenius 切片 $F_0^2 + T$ 延拓至 $k = 12$（$m = 24$，`Suite 6B [C]`）**：采用异次因式分解 DDF（与 Berlekamp 秩零偏差交叉核验）得到 $k = 12$ 时 Swan 奇偶比特保持坍缩 **`5/12`（`87/4096 = 2.12%`）**，其二次齐次部具有线性增长的 Dickson 辛秩 `8/12`，解释为何低 ANF 次数下仍有类高斯 Walsh $L^1$ 范数 $\|\widehat{s_{\mathrm{Swan}}}\|_1 / 2^6 = 0.7466$。同时**奇偶与不可约严格分化**：不可约指示 $\mathbf{1}_{\omega=1}(F_a)$ 在全部 $k = 5..12$ 上保持线性 ANF 次数 **`k - 2`**（$k = 12$ 为 `10/12`，`#ir = 136`）；$k = 4$ 处 $s_{\mathrm{Swan}}(a) = a_3(1 \oplus a_0 \oplus a_2 a_1)$ 在可容超平面 $\{a_0=1, a_1\oplus a_2\oplus a_3=0\}$ 上恒零，一行证出 `#ir = 0`。**反审修正 $T \mapsto T+1$ 偶性证明**：对合 $T \mapsto T+1$ 在 $F_0^2 + T$ 上**并非无不动点**——对每个偶 $k \ge 2$ 恰有 $2^{k/2}$ 个不动点 $G(T^2+T)$（$G(U) = H(U)^2 + U$），在 $k = 1, 2$ 处更存在不可约不动点使 `#ir = 1` 为奇；对偶 $k \ge 4$，`#ir` 为偶源于 Artin–Schreier 迹零障碍：因 $k - 1 \ge 3$ 为奇，恒有 $[U^{k-1}](H(U)^2 + U) = 0$，故不动点必可约。
2. **定理 5.2（进位跳乘法原群 $(\mathbb{N}_{\ge 1}, \star_t^{\mathrm{hop}})$ 与反审非单调反例 `[T]+[C]+[X]`）**：对列和向量 $s_r = \sum_{i+j=r} a_i b_j$ 施加 $t$ 步保权进位扩散 $(\mathcal{C}(v))_r := (v_r \bmod 2) + \lfloor v_{r-1}/2 \rfloor$ 并保留最高位 $D = d_a + d_b$ 及以上精确进位，定义 $a \star_t^{\mathrm{hop}} b$。对一切 $t \ge 0$，$\star_t^{\mathrm{hop}}$ 交换、有幺元 $1$、严格增长（$a \star_t^{\mathrm{hop}} b \ge 2^D > \max(a,b)$），在 $t = 0$ 为 $\mathbb{F}_2[T]$，在 **$t \ge D - 1$** 精确稳定为整数乘法 $\mathbb{Z}$。一旦开启 $t = 1$，结合律与唯一分解立即碎裂（最小非结合反例 $(3 \star_1 3) \star_1 9 = 81 \neq 73 = 3 \star_1 (3 \star_1 9)$；$m = 8, 10$ 上奇偶歧义元数达 `79, 484`）。**经反审修正**：歧义元数随 $t \ge 1$ **并非单调递减**——在 $m = 10$ 上全序列为 `[0, 484, 308, 124, 72, 27, 7, 0, 1, 0, 0]`，在 $t = 7 \to 8$ 经反例 $1025 = 5 \star_8 (5 \star_8 41) = 3 \star_8 683$ 从 `0` 回弹至 `1`；且 $t = 1$ 时无法在原群上规范定义 $\lambda_t$（取 `min_om` 与 `max_om` 会使 $k = 4$ 切片次数从 `4/4` 跌至 `2/4`）。
3. **定理 5.3（进位形变 Frobenius 切片 $F_a^{(t)}$ 在 $t^* = 1$ 的精确阶跃悬崖 `[C]`）**：保持环境环为 UFD $\mathbb{F}_2[T]$，仅将 Frobenius 平方形变为 $F_a^{(t)}(T) := T^{2k+2} + ((F_0 \star_t^{\mathrm{hop}} F_0) +_t T)$（$F_0 = 2^k + a$），$t = 0 \to 1$ 立即击穿全部低次结构并在 $t \ge 2$ 进入完全平坦高原（`Suite 6C`）：

| $k$ ($m = 2k+2$) | 进位深度 $t$ | $\mu_{\mathbb{F}_2}^2$ `deg` / `%ANF` / $\|\widehat{\cdot}\|_1$ | $\mathbf{1}_{\mu_{\mathbb{F}_2}=+1}$ `deg` / `%ANF` / $\|\widehat{\cdot}\|_1$ | 高斯白噪声 $L^1$ 标尺 |
| :---: | :---: | :---: | :---: | :---: |
| **`k = 8`** ($m = 18$) | `t = 0` $\to$ **`t = 1`** | `0/8 (0.4%, 1.00)` $\to$ **`8/8 (52.3%, 13.12)`** | `3/8 (12.5%, 11.00)` $\to$ **`7/8 (45.3%, 12.06)`** | `12.77` |
| **`k = 10`** ($m = 22$) | `t = 0` $\to$ **`t = 1`** | `0/10 (0.1%, 1.00)` $\to$ **`9/10 (47.1%, 24.45)`** | `4/10 (5.3%, 21.25)` $\to$ **`10/10 (49.8%, 22.98)`** | `25.53` |
| **`k = 12`** ($m = 26$) | `t = 0` $\to$ **`t = 1`** | `0/12 (0.0%, 1.00)` $\to$ **`11/12 (48.7%, 50.23)`** | `4/12 (2.5%, 47.25)` $\to$ **`12/12 (50.5%, 46.09)`** | `51.06` |

---

## 6. $W_2(\mathbb{F}_2)$ 单进位比特爆炸、素数域 Pellet 对照与 $\mathbb{Z}$ 无条件显式下界

### 6.1 单进位比特爆炸与奇 $k$ 真实 $W_2$ 进位修补（定理 6.1 `[T]+[C]`）

在 $W_2(\mathbb{F}_2)$ 中平方 $F_0(T) = T^k + \sum_{j=0}^{k-1} a_j T^j$ 产生二次 Witt 进位项 $c_{2\ell+1}^{(1)}(a) = \bigoplus_{i+j=2\ell,\, i<j} a_i a_j$ 注入奇次幂位 $T^{2\ell+1}$。

**定理 6.1（单进位比特精确爆炸定理及奇 $k$ 真实 $W_2$ 构造 `[T]+[C]`）**：
1. **形式单进位爆炸定理（$\forall k \ge 4$）**：令偶 $k$ 时 $\ell := k - 1$，奇 $k$ 时 $\ell := k - 2$（故 $\ell \ge 3$ 恒奇）。仅向零进位切片注入**一个单进位比特** $F_a^{\text{1-carry}}(T) := T^{2k} + \sum_{j=0}^{k-1} a_j T^{2j} + T + a_{k-2} T^{2\ell+1} \in \mathcal{M}_{2, 2k}$，则对**一切 $k \ge 4$ 无条件成立**：
   $$d_{\mathrm{ANF}}\!\bigl(\mu_{\mathbb{F}_2}^2(F_a^{(0)})\bigr) = 0 \quad\xrightarrow{\text{单个进位比特}}\quad d_{\mathrm{ANF}}\!\bigl(\mu_{\mathbb{F}_2}^2(F_a^{\text{1-carry}})\bigr) \;\equiv\; \mathbf{k - 1},$$
   且单项式 $a_0 a_1 \cdots a_{k-2}$ 恒为 $1$，最高次项 $a_0 \cdots a_{k-1}$ 恒为 $0$。
2. **经敌对反审修净的奇 $k$ 真实 $W_2(\mathbb{F}_2)$ 进位解剖（`[T]+[C]+[X]`）**：在 $W_2(\mathbb{F}_2)$ 中，最高奇次位的真实进位比特为 $c_{2k-1}^{(1)}(a) T^{2k-1} = a_{k-2} T^{2k-1}$（$\ell = k - 1$）。对**偶数 $k$** 这恰与第 (1) 款重合；但对**每个奇数 $k$**，$\ell = k - 1 = 2^r \ell_0$（$r \ge 1, \ell_0$ 奇）为偶，因 $\Phi_{\mathbb{F}_2}(U^\ell + 1) = 2^{\ell - \ell_0}\Phi_{\mathbb{F}_2}(U^{\ell_0}+1)$ 为偶且 $\gcd(F_0, U^\ell + 1) = 1 \iff \gcd(F_0, U^{\ell_0} + 1) = 1$，真实最高位 $T^{2k-1}$ 的 ANF 次数**坍缩至 $\ell_0 + 1$**（$k = 5, 9$ 及一切 $k = 2^r + 1$ 恒退化为 `2` 次；$k = 7$ 为 `4` 次；$k = 11$ 为 `6` 次）。而转取 $W_2(\mathbb{F}_2)$ 的**真实次高位进位比特** $c_{2k-3}^{(1)}(a) T^{2k-3} = (a_{k-4} \oplus a_{k-3} a_{k-1}) T^{2k-3}$（$\ell = k - 2$ 奇），则在全部奇数 $k = 5, 7, 9, 11$ 上均精确命中 **`d_ANF = k - 1`**（`4, 6, 8, 10`，`Suite 7A`）。

*定理 6.1(1) 证明*：$\mu_{\mathbb{F}_2}^2(F_a^{\text{1-carry}}) = 1 \oplus a_{k-2}(1 \oplus \mathbf{1}_{\gcd(F_0(U), U^\ell+1)=1})$。因 $\ell$ 为奇，$U^\ell + 1$ 无平方因子。**偶 $k$（$\ell = k-1$）**：在 $(k-2)$ 维子立方 $\{a_{k-2}=1, a_{k-1}=0\}$ 上，$F_0(U) \bmod (U^{k-1}+1)$ 双射跑遍全体 $k-2$ 次首一多项式；莫比乌斯反演中所有次数 $< k-2$ 的除子贡献偶数倍，唯一次数 $k-2$ 除子 $D^* = (U^{k-1}+1)/(U+1)$ 贡献奇数，故 $[a_0\cdots a_{k-3}] = 1$，乘 $a_{k-2}$ 得 $[a_0\cdots a_{k-2}] = 1$。**奇 $k$（$\ell = k-2$）**：在 $\{a_{k-2}=1, a_{k-1}=0\}$ 上，$F_0(U) \bmod (U^{k-2}+1)$ 跑遍全体次数 $< k-2$ 多项式，互素计数恰为 $\Phi_{\mathbb{F}_2}(U^{k-2}+1) = \prod_{P \mid (U^{k-2}+1)}(2^{\deg P}-1) \equiv 1 \pmod 2$，再次得 $[a_0\cdots a_{k-2}] = 1$。上界 $k-1$ 来自 $(a_0, a_{k-1})$（偶 $k$）或 $(a_1, a_{k-1})$（奇 $k$）仅通过线性异和进入多项式，故无法同时出现在同一单项式中。 $\square$

---

### 6.2 奇特征 Pellet 对照（素数域 vs 非素数域）与 $\mathbb{Z}$ 无条件显式下界（定理 6.2–6.3 `[T]+[C]`）

**定理 6.2（奇特征 Pellet Frobenius 切片——经反审严格区分素数域与扩域 `[T]+[C]+[X]`）**：
设 $\mathbb{F}_q$ 为特征 $p \ge 3$ 的有限域（$q = p^r$），考察 Frobenius 切片 $F(T) = F_0(T)^p + c_1 T + c_2 T^2 \in \mathcal{M}_{q, pk}$（$F_0(T) = T^k + \sum_{j=0}^{k-1} a_j T^j$）：
1. 若 $c_2 = 0,\ c_1 \neq 0$，则 $F'(T) \equiv c_1$，$\mathrm{disc}_{\mathbb{F}_q}(F) = (-1)^{pk(pk-1)/2} c_1^{pk}$ 在一切 $\mathbb{F}_{p^r}$ 上均为常数（代数次数 **`0`**）。
2. 若 $c_2 \neq 0$，则由 $F'(T) = c_1 + 2c_2 T$ 精确成立 $\mathrm{disc}_{\mathbb{F}_q}(F) = (-1)^{pk(pk-1)/2}(-1)^{pk}(2c_2)^{pk} F\!\left(-\frac{c_1}{2c_2}\right)$。
   - 在**素数域 $\mathbb{F}_p$（$r = 1$）** 上，费马小定理 $a_j^p = a_j$ 将 $F_0(\alpha)^p$ 线性化，使 $\mathrm{disc}_{\mathbb{F}_p}(F)$ 在系数 $(a_0, \dots, a_{k-1})$ 中的精确多项式次数恒为 **`1`**（与 $k$ 无关，Sylvester 行列式在 $\mathbb{F}_3, \mathbb{F}_5$ 上零误差验证）；
   - 在**非素数域 $\mathbb{F}_{p^r}$（$r \ge 2$）** 上，$a_j^p \neq a_j$，故 $\mathrm{disc}_{\mathbb{F}_q}(F)$ 在 $\mathbb{F}_q[a_0, \dots, a_{k-1}]$ 中的多项式次数为 **$p$**（仅在基域 $\mathbb{F}_p$-坐标下为线性，**并非 $\mathbb{F}_q$-仿射 `1` 次**！`Suite 7B` 在 $\mathbb{F}_9$ 上显式验证 $\mathrm{disc}_{\mathbb{F}_9}((T+a_0)^3 + T^2 + T) = 2 a_0^3$，穷举全部 81 个 $\mathbb{F}_9$-仿射函数零匹配）。 $\square$

**定理 6.3（整数 $k$-比特立方体无条件显式 ANF 与 Walsh $L^1$ 下界 `[T]+[C]`）**：
以 $a \in \{0, 1\}^k$ 编码奇数 $2a + 1 \in [1, 2^{k+1})$。
1. **$3 \mid (2a+1)$ 的精确最大次数与闭式指数 Walsh $L^1$ 范数（对照 $\mathbb{F}_2[T]$ 中 $(T+1) \mid F$ 的 $1$ 次与 $L^1 = 1$）**：对**一切 $k \ge 1$**，
   $$d_{\mathrm{ANF}}\!\bigl(\mathbf{1}_{3 \mid (2a+1)}\bigr) \;\equiv\; \mathbf{k}, \qquad \|\widehat{\mathbf{1}_{3 \mid (2a+1)}}\|_1 \;=\; \frac{1}{3}\!\left[\left(\frac{1+\sqrt{3}}{2}\right)^{k+1} + (-1)^{k+1}\left(\frac{\sqrt{3}-1}{2}\right)^{k+1} + 1 - \frac{1 + (-1)^k}{2^k}\right] \;\sim\; \frac{1+\sqrt{3}}{6}\left(\frac{1+\sqrt{3}}{2}\right)^k.$$
2. **奇素数指示 $\mathbf{1}_{\mathbb{P}}(2a+1)$ 的无条件线性 ANF 下界**：对**一切 $k \ge 3$**，
   $$d_{\mathrm{ANF}}\!\bigl(\mathbf{1}_{\mathbb{P}}(2a + 1)\bigr) \;\ge\; \left\lfloor\frac{k - 1}{2}\right\rfloor.$$
3. **Ax–McEliece 与 Hölder $U^2$ 通用下界**：对任意 $d$ 次布尔函数 $f$ 与任意 $\pm 1$ 函数 $h$，有 $v_2(\sum_{a \in C} f(a)) \ge \lceil \dim C / d \rceil - 1$（任意子立方 $C$），以及 $\|\widehat{h}\|_1 \ge \|h\|_{U^2(\mathbb{F}_2^k)}^{-2}$、$\|\widehat{h}\|_1 \ge (\max_S |\widehat{h}(S)|)^{-1}$。

*证明*：**(1)** 奇数 $3$ 的倍数个数为 $N_3(k) = \frac{2^k - (-1)^k}{3}$，因分子恒奇故 $N_3(k)$ 恒奇，直接强制 $[a_0 \cdots a_{k-1}] = 1$。将 $\mathbf{1}_{3\mid(2a+1)} = \frac{1}{3} + \frac{2}{3}\Re(\omega_3\prod_{j=0}^{k-1}\omega_3^{a_j 2^{j+1}})$ 做 Walsh 变换，每位因子 $z_j(0) = \frac{1}{2}e^{\mp i\pi/3}$、$z_j(1) = \frac{\sqrt{3}}{2}e^{\pm i\pi/6}$ 对模 $\pi/2$ 的相位增量完全一致（仅差 $\pi/2$），故全部 $2^k$ 个系数中 $|\cos\theta|$ 仅取 $\frac{1}{2}, \frac{\sqrt{3}}{2}$ 二值，满足精确 $2\times 2$ 递推 $\begin{pmatrix} 1/2 & \sqrt{3}/2 \\ \sqrt{3}/2 & 1/2 \end{pmatrix}$ 并扣除 $S = \emptyset$ 修正即得有限-$k$ 精确闭式（`Suite 7C` 核验 $k = 1..12$ 最大误差 `1.07e-14`）。**(2)** 令 $r := \lfloor(k-1)/2\rfloor$，取 $r$ 维仿射子空间 $V_3 := \{a_0 = 1,\ a_{2j-1} = a_{2j}\ (1 \le j \le r),\ \text{偶 } k \text{ 时 } a_{k-1} = 0\} \subseteq \mathbb{F}_2^k$。因 $2^{2j-1} + 2^{2j} = 3\cdot 2^{2j-1} \equiv 0 \pmod 3$，对一切 $a \in V_3$ 有 $2a + 1 = 3(1 + \sum_{j=1}^r a_{2j} 4^j)$，其中**唯一素数**为 $3$（在 $a = (1, 0, \dots, 0)$ 处），故 $\sum_{a \in V_3} \mathbf{1}_{\mathbb{P}}(2a+1) = 1 \equiv 1 \pmod 2$，迫使 $d_{\mathrm{ANF}} \ge \dim V_3 = r$。 $\square$

**统一归一化口径的四区对照总表（`k = 12`，`Suite 6–7 [C]`）**：

| 体制 | 进位深度 $t$ | 切片 / 函数 | 精确 ANF / 代数次数 | $k = 12$ Walsh $L^1$（明示归一化） |
| :--- | :---: | :--- | :--- | :--- |
| **(i) 素数域 $\mathbb{F}_p[T]$ Pellet** | $0$ | $F_0^p + c_1 T$ / $+ c_2 T^2$ | 次数 `0` / 次数 `1`（非素数域 $\mathbb{F}_{p^r}$ 为 $p$） | `1.00` |
| **(ii) $\mathbb{F}_2[T]$ Swan 切片** | $0$ | $s_{\mathrm{Swan}}(F_0^2+T)$ / $\mu_{\mathbb{F}_2}^2$ | `< 2\sqrt{k}`（`5/12 = 2.12%`）/ **`0`** | `47.78`（`{±1}`，Dickson 秩 `8/12`）/ `1.00`（`{±1}`） |
| **(iii) $W_2(\mathbb{F}_2)$（单比特 / 完整）** | $1$ | $F_a^{\text{1-carry}}$ / $F_a^{(1)}$ | **`k - 1` 精确** / **`11–12/12`（`50%`）** | `3.99`（`{±1}` 单比特）/ **`50.23`**（`{±1}` 高斯饱和） |
| **(iv) 精确整数 $\mathbb{Z}$** | $\infty$ | $\mathbf{1}_{3\mid(2a+1)}$, $\mathbf{1}_{\mathbb{P}}$, $\lambda_{\mathbb{Z}}$ | `k` `[T]`, $\ge \lfloor\frac{k-1}{2}\rfloor$ `[T]`（实测 `11–12/12`） | `19.56`（`{0,1}`）/ `38.78`（`{±1}`）; `20.48`（中心 `{0,1}`）; **`50.96`**（`{±1}` 二进块 $\lambda_{\mathbb{Z}}$） |

*开放缺口 `[N]`*：对 $\lambda_{\mathbb{Z}}(2a+1)$ 或 $\mu_{\mathbb{Z}}^2(2a+1)$ 在全部 $k$ 上给出无条件 $\Omega(k)$ ANF 下界或一致 Walsh 相消 $\max_S |\widehat{\lambda_{\mathbb{Z}}}(S)| \le 2^{-ck}$ 仍开放。

---

## 7. 反向迁移测试：无进位与最小进位整数哥德巴赫（$N \le 200{,}000$）

**定理 7.1（严格二进无进位无解、最小进位子立方与四进零进位计数 `[T]+[C]`）**：
设 $N \ge 4$ 为偶数，$v := v_2(N) \ge 1$，$w := w_2(N) \ge 1$。
1. **严格二进无进位偶哥猜 `0` 解**：对一切偶数 $N \ge 2$，不存在素数对 $(p, q)$ 满足 $p + q = N$ 且 $p \mathbin{\&} q = 0$（奇素数必有 $p_0 = q_0 = 1 \implies p \mathbin{\&} q \ge 1$；唯一偶素数对 $2 + 2 = 4$ 有 $2 \mathbin{\&} 2 = 2 \neq 0$）。对奇数 $N \ge 5$，$\{2, N-2\}$ 二进无进位当且仅当 $N \equiv 3 \pmod 4$ 且 $N-2 \in \mathbb{P}$（$< 200{,}000$ 精确 `8,977` 个）。
2. **最小进位子立方 $S_{\mathrm{mc}}(N)$**：由 Kummer 恒等式 $c_2(p, q) = s_2(p) + s_2(q) - w_2(N)$，一切奇数对 $p + q = N$ 均有强制进位 $c_1 = \dots = c_v = 1 \implies c_2(p, q) \ge v_2(N)$。等号成立（第 $v$ 位以上**零进位**）构成精确仿射子立方，势为
   $$|S_{\mathrm{mc}}(N)| \;=\; 2^{v_2(N) - 1}\cdot 2^{w_2(N) - 1} \;=\; \mathbf{2^{v_2(N) + w_2(N) - 2}}.$$
   极端情形：$N = 2^m + 2$ 仅容许 `2` 个最小进位奇数对；$N = 2^m - 2$ 容许 $2^{m-2}$ 个（占全部 $2^{m-1}-1$ 个奇数对的精确比例 $\frac{2^{m-2}}{2^{m-1}-1} > 50\%$，如 $N=6$ 为 `2/3`，$N=14$ 为 `4/7`）；$N = 2^m$ 上全部 $2^{m-1}$ 个奇数对恒有 $c_2 \equiv m$。
3. **严格四进零进位 $S_{\mathrm{cf4}}(N)$**：因 $1 + 1 = 2 < 4$，严格四进零进位奇数对存在当且仅当 $N \equiv 2 \pmod 4$；记 $N = 2 + \sum_{j \ge 1} N_j 4^j$（$N_j \in \{0, 1, 2, 3\}$），则精确计数为 $|S_{\mathrm{cf4}}(N)| = \prod_{j \ge 1}(N_j + 1)$（对 $N \equiv 0 \pmod 4$ 恒为 `0`）。 $\square$

**定理 7.2（精确 $2\times 2$ 进位转移矩阵、经修正期望闭式与显式截断局部因子 `[T]+[C]+[X]+[N]`）**：
1. **精确进位计数生成多项式（`[T]+[C]`）**：对一切偶数 $N = \sum_{j=0}^{L-1} N_j 2^j$，
   $$P_N(z) \;:=\; \sum_{\substack{1 \le p < N \\ p\text{ 奇}}} z^{c_2(p, N-p)} \;=\; \begin{pmatrix} 1 & 0 \end{pmatrix} \left(\prod_{j = L - 1}^{1} M_{N_j}(z)\right) \begin{pmatrix} 0 \\ z \end{pmatrix}, \qquad M_0(z) = \begin{pmatrix} 1 & 0 \\ z & 2z \end{pmatrix},\quad M_1(z) = \begin{pmatrix} 2 & 1 \\ 0 & z \end{pmatrix}.$$
   由 $P_{2^m-2}(z) = \frac{2^{m-1}z - z^m}{2 - z}$ 与 $P_{2^m+2}(z) = 2z + \sum_{r=0}^{m-2} 2^r z^{r+2}$ 直接求导并于 $z = 1$ 除以精确分母 $2^{m-1} \mp 1$，得**经敌对反审修正的精确闭式期望**（`Suite 8A` 核验 `< 1e-13`）：
   $$\mathbb{E}_{\mathrm{odd}}\!\bigl[c_2(p, 2^m - 2 - p)\bigr] \;=\; 2 - \frac{m - 1}{2^{m-1} - 1}, \qquad \mathbb{E}_{\mathrm{odd}}\!\bigl[c_2(p, 2^m + 2 - p)\bigr] \;=\; m - 1 - \frac{m - 3}{2^{m-1} + 1},$$
   以及 $c_2(p, 2^m - p) \equiv m$ 恒成立。
2. **精确 Fourier 局部概率与显式截断局部因子 $R_{\mathrm{mc}}(N; L_{\mathrm{cut}})$（`[T]+[X]+[C]/[N]`）**：对任意奇素数 $\ell$，子立方整除概率有精确特征和公式（`Suite 8B` 核验 `< 1e-12`）：
   $$P_{\mathrm{mc}}(\ell \mid p) \;=\; \frac{1}{\ell}\sum_{r=0}^{\ell-1}\left(\frac{1}{2^{v-1}}\sum_{\substack{1 \le u < 2^v \\ u\text{ 奇}}} e\!\left(\frac{ru}{\ell}\right)\right)\prod_{\substack{j > v \\ N_j = 1}} \frac{1 + e(r 2^j / \ell)}{2}.$$
   **无穷乘积发散障碍（`[X]`）**：对任意固定偶数 $N$ 与一切素数 $\ell > N$，因 $S_{\mathrm{mc}}(N) \subset [1, N-1]$ 恒有 $P_{\mathrm{mc}}(\ell \mid p) \equiv 0$，致使每一尾因子均等于 $\frac{\ell}{\ell - 2} > 1 + \frac{2}{\ell}$，由 Mertens 定理推出**无截断无穷乘积 $\prod_{\ell \ge 3}$ 按 $(\log L)^2$ 必然发散至 $+\infty$**（例如 $N = 14$ 上从 $L = 13$ 的 `1.053` 发散至 $L = 200{,}000$ 的 `18.651`）。因此奇异级数修正必须显式定义为截断小素数局部增幅：
   $$R_{\mathrm{mc}}(N; L_{\mathrm{cut}}) \;:=\; \prod_{3 \le \ell \le L_{\mathrm{cut}}} \frac{1 - (1 + \mathbf{1}_{\ell \nmid N}) P_{\mathrm{mc}}(\ell \mid p)}{1 - (1 + \mathbf{1}_{\ell \nmid N})/\ell} \qquad \bigl(L_{\mathrm{cut}} \ll \sqrt{N}\bigr),$$
   并配合阿基米德和 $J_{\mathrm{mc}}(N) := 2\sum_{p \in S_{\mathrm{mc}}(N),\, 3 \le p \le N-3}\frac{1}{\log p \log(N-p)}$ 构成启发式预测 $\mathfrak{S}_2(N)\,R_{\mathrm{mc}}(N; L_{\mathrm{cut}})\,J_{\mathrm{mc}}(N)$（`[C]/[N]`；取 $L_{\mathrm{cut}} = 80$ 在 $N = 174{,}762 = (222222222)_4$ 上给出 $R_{\mathrm{mc}} = 1.3509$、预测 `22.59` 对实测 `30`，在 $131{,}070$ 上给 `2159.5` 对实测 `2138`）。 $\square$

**定理 7.3（Selberg 奇偶敌手 $w_-$ 在一切进位限制子集上的精确不变性 `[T]+[C]+[X]`）**：
对**任意**由进位条件定义的偶数 $N$ 配对子集 $S \subseteq \{(p, N-p) : p \text{ 奇} < N\}$（含 $S_{\mathrm{mc}}(N)$、$S_{\mathrm{cf4}}(N)$ 与任意进位壳层 $\{c_2 = c\}$），Selberg 敌手 $w_-(p, q) = 1 - \lambda_{\mathbb{Z}}(p)\lambda_{\mathbb{Z}}(q) \ge 0$ 无条件满足 $r_{\mathbb{P}, w_-}^S(N) \equiv \mathbf{0}$ (`[T]`)；且在大尺度子集上实测保持算术级数统计正交 (`[C]`，注：极小子立方如 $|S_{\mathrm{mc}}(2^m+2)| = 2$ 不具备统计平均意义)：
- 二进最小进位 $S_{\mathrm{mc}}(131{,}070)$（$|S| = 32{,}768,\ r_{\mathbb{P}} = 2{,}138$）：$r_{\mathbb{P}}(w_-) = 0$，$\mathbb{E}[\lambda\lambda] = +0.00806$，$\max_{d \le 15}\text{AP} = 0.0476$；
- 进位壳 $c_2 = 2$ on $131{,}070$（$|S| = 16{,}384,\ r_{\mathbb{P}} = 1{,}120$）：$r_{\mathbb{P}}(w_-) = 0$，$\mathbb{E}[\lambda\lambda] = +0.00903$，$\max_{d \le 15}\text{AP} = 0.0549$；
- 严格四进零进位 $S_{\mathrm{cf4}}(196{,}606)$（$|S| = 49{,}152,\ r_{\mathbb{P}} = 1{,}016$）：$r_{\mathbb{P}}(w_-) = 0$，$\mathbb{E}[\lambda\lambda] = +0.00488$，$\max_{d \le 15}\text{AP} = 0.0311$；
- 中进位壳 $c_2 = 8$ on $199{,}998$（$|S| = 14{,}068,\ r_{\mathbb{P}} = 588$）：$r_{\mathbb{P}}(w_-) = 0$，$\mathbb{E}[\lambda\lambda] = -0.01621$，$\max_{d \le 15}\text{AP} = 0.0885$。

联立定理 5.1(3) 可见，即便在 $N = 2^m - 2$ 上 `100%` 哥猜对均在 $t = 1$ 完成且超半数对在第 $0$ 位之上零进位，整数**乘法内部**的进位（已由定理 5.3 与 6.1 在 $t^* = 1$ 彻底引爆）依然牢牢锁死 $w_-$，因此仅限制加法进位无法绕过整数奇偶壁垒。 $\square$

---

## 8. 综合结论与离线复算

两编结果共同刻画了整数 `1+1` 研究中“模型逃逸”与“代数壁垒”的两条精确界线：第一编证明在去除加性正性约束后，无孪生权可彻底突破加性 BV 障碍（甚至以 $L^\infty \le 1.5151 < 2$ 封口 `SV-85` 的 $d\mu_1$ 保矩缺口并在实素数上无条件保活哥德巴赫），而一旦要求加性正性，则合数模 BV $L^1$ 在越过 $\theta_{\mathrm{crit}}(C)$ 后必然发散至 $+\infty$；第二编证明 $\mathbb{F}_q[T]$ 上的低次代数坍缩是 $t = 0$ 零进位奇点，只要引入一步 $2$-进进位（$t^* = 1$）就会在加法逆反馈与乘法平方两端同时引爆线性 ANF 次数与高斯级 Walsh 复杂度，并在一切加法无进位子集上完整保留 $w_-$ 奇偶壁垒。

全部 8 组离线复算套件见 [verify.py](verify.py)，运行 `py -3 -E -S -B -X utf8 verify.py` 可离线确定性复现本文全部精确有理恒等式、原对偶 LP 证书、实素数普查与敌对反审修净项。
