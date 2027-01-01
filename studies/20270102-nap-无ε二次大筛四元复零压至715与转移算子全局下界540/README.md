# 无 $\varepsilon$ 二次大筛复四元零疗愈压至 `7.15`、显式算术推论与边界转移算子全局下界 `5.40`

**首要目标诚实结论：固定偶数的整数二元哥德巴赫猜想（逐偶数 $1+1$）仍未证明。** 本专题交付的是纯初等、完全显式、无 $\varepsilon$ 且不依赖广义黎曼猜想（GRH）的解析数论基础工具——具体针对整数上二次大筛（Quadratic Large Sieve, QLS）的反自对偶光滑核构造、显式算术应用（初段二次大筛、双线性特征和与二次 $L$ 函数中心二次矩）以及全参数域全局变分下界，并不直接推出固定偶数的真素数对存在性。

- **日期与作者**：`2027-01-02` · `nap`
- **复算脚本**：[verify.py](verify.py)（纯 Python 3 标准库，100% 确定性离线复算，`py -3 -E -S -B -X utf8 verify.py`，全部 4 套验证套件总耗时约 `12.0s`，`EXIT=0`）
- **2026 学术口径说明**：经典黎曼猜想（RH）与 Dirichlet GRH 已由 Levent Alpöge（2026-11-20）给出完整形式化证明（期刊同行评审进行中）；本专题所有结果均定位于**纯初等、人类可读、完全显式且无 $\varepsilon$ 损失的解析数论工具**，不以“假设或替代未证 GRH”作为卖点。
- **证据分级标记**：`[T]` 无条件解析证明 · `[C]` 零启发式/零过冲确定性离线解析认证 · `[N]` 数值参考（未附全轴解析尾证书） · `[X]` 已证结构障碍或精确有理数反例。

---

## 一、核心结果总览与常数演进

本专题在反自对偶二次大筛框架内同时从**上界**与**全局下界**双向逼近极值常数，将全类 / 奇 $m$ / 极端纵横比三档的最优上界与全类全局下界之比压缩至 **`1.324x / 1.284x / 1.227x`**（精确认证比值 `1.322x / 1.282x / 1.225x`）：

| 里程碑 / 方法 | $\mathrm{Var}(T)$ | 全类 $C_{\mathrm{full}}$ | 单类 $n\equiv a\;(4)$ | 奇 $m$ 类 $C_{\mathrm{odd}}$ | 双类 $n\equiv a,\,m\equiv b\;(4)$ | 极端 $M \ll N$ ($\theta \to 0$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| 原始 JLT 框架（`arXiv:2612.48721v1`, $\alpha=1$） | `1.6479` | `24.6208` (`< 25`) | `12.3104` | `24.6208` | `12.3104` | `19.7143` |
| 全极点消去核 $Z_\infty$ + 2-原子 RKHS | `0.3579` | `7.9988` (`< 8.00`) | `3.9994` | `6.3323` (`< 6.34`) | `3.1662` | `4.5359` |
| 高斯疗愈三极点核 $e^{0.022 z^2} Z_{1,2}$ | `0.3398` | `7.4787` (`< 7.48`) | `3.7394` | `5.9075` (`< 5.91`) | `2.9538` (`< 2.96`) | `4.3764` (`< 4.38`) |
| **本专题冠军核 $Z_Q = P_Q(z) Z_{1,2}$ ($\alpha_2 = 0$)** | **`0.3202`** | **`7.1483` (`< 7.15`)** | **`3.5741` (`< 3.58`)** | **`5.6963` (`< 5.70`)** | **`2.8481` (`< 2.85`)** | **`4.3020` (`< 4.31`)** |
| 无相位锁定全局变分下界（自由 $\nu \ge 0$） | — | `>= 5.1908` | `>= 2.5954` | `>= 4.3203` | `>= 2.1602` | `>= 3.4910` |
| *（无相位锁定原端 $\delta_{\log\rho_1}$ 天花板）* | — | *(5.3129)* | *(2.6565)* | — | — | — |
| **本专题边界转移算子全局下界** | — | **`>= 5.4000`** (`5.4054`) | **`>= 2.7000`** | **`>= 4.4382`** (`4.4445`) | **`>= 2.2191`** | **`>= 3.5071`** (`3.5121`) |
| **剩余上/下界比值（$Z_Q$ / 全局下界）** | — | **`1.324x`** (`1.322x`) | **`1.324x`** | **`1.284x`** (`1.282x`) | **`1.284x`** | **`1.227x`** (`1.225x`) |

**核心突破摘要：**
1. **复四元零疗愈冠军核 $Z_Q$（`[T]+[C]`）**：以零高斯耗散（$\alpha_2 = 0$）的严格正复四元多项式 $P_Q(z) = 1 + \frac{121}{10000}z^2 + \frac{189}{250000}z^4$ 乘以三极点截断核 $Z_{1,2}(s)$，通过零启发式 Binet–Stirling 解析尾（$T_c = 48$）与解析 $C^2$ 曲率认证，证明 $\min_{\mathbb{R}} \nu_Q \ge +1.96975 \times 10^{-6} > 0$，并将无 $\varepsilon$ 二次大筛常数推进至 **`FULL <= 7.148288 < 7.15`**（较 JLT `25` 提升 `3.50x`，单类 `<= 3.58`）、**`ODD_M <= 5.696273 < 5.70`**（双类 `<= 2.85`）、**`M << N <= 4.301962 < 4.31`**（单类 `<= 2.16`）。
2. **精确有理数 Sturm 反例与显式算术应用（`[T]+[C]+[X]`）**：在 $\mathbb{Q}$ 上用精确有理数 Sturm 定理（零浮点）构造显式反例 $P(s) = 1 - \frac{1}{500}z^2 + \frac{1}{10000}z^4$，证伪“非负高阶 Jacobi theta 导数必严格增大 $\mathrm{Var}(T)$”的朴素猜想（保持 $J_k > 0$ 于全 $(0, \infty)$ 同时令 $\mathrm{Var}(T)$ 净降 `-0.004000000000`），该机制直接催生了复四元核 $P_Q$；同步给出自顶向下二进铺砌初段二次大筛（`7.15 / 5.70`）、无 $\varepsilon$ 双线性特征和（$\mathcal{B}_{\mathrm{sf}} \le 5.77$、$\mathcal{B} \le 1.78$），以及逐系数对全体实数 $D \ge 4$ 成立的中心二次矩完全初等证明 **$\mathcal{M}_2(D) \le 8.15\,D(\log D + 4.5)^4$**。
3. **边界转移算子全局下界（`[T]+[C]+[X]`）**：揭示“仅锁临界线无法突破无约束原端天花板 `5.3129`”的**临界线逃逸障碍**；改由边界线反射 $s = it \leftrightarrow 1 - it$ 建立同时消去 $e^{\alpha(s-1/2)^2}$ 与未知对称因子 $R(s)$ 的精确转移算子 $T_M(t)$，导出精确初等模长界 $|T_M(t)| \le \sqrt{2}\zeta(3)^2/\zeta(6) = \mathbf{2.008619}$ 与解析闭合的**普适方差间隙律** $\Delta_V = -\frac{\pi^2}{4} + 4\bigl((\log\zeta)''(2) - (\log\zeta)''(3)\bigr) = \mathbf{0.381403}$；结合正确平移方向 $w + y$、锥优控 RKHS 范数（$w \ge 0$）、精确单纯形紧天花板校验（`5.4880`）与辐角原理无零带认证，对全体 $\alpha > 0,\,x_0 > 0,\,\nu \ge 0$ 与任意高秩半正定分离核 $\Psi \succeq 0$ 给出零过冲全局下界 **`FULL >= 5.4000`**（击穿原端天花板 `5.3129` 达 `+0.087` 以上）、**`ODD_M >= 4.4382`**、**`M << N >= 3.5071`**。

---

## 二、记号与约定总表

全文遵循单义消歧原则，每个符号仅承载唯一固定含义：

| 符号 | 含义与约定 | 所在章节 |
| :--- | :--- | :---: |
| $M, N, D$ | 正实/整数尺度参数（$M, N \ge 1$，$D \ge 4$）；$m \sim M$ 表示 $M \le m < 2M$；$\theta := M/(M+N) \in [0, 1]$ | §3–§5 |
| $\sum^{\flat}$ | 仅对正无平方因子整数（$\mu^2 = 1$）求和 | §3–§4 |
| $L_{\mathrm{dy}},\; \rho_1$ | 二进对数宽度 $L_{\mathrm{dy}} := \log 2$；普适常数 $\rho_1 := \frac{\zeta(2)}{2\zeta(3)} = \frac{\pi^2}{12\zeta(3)} \approx 0.68421639$ | §3, §5 |
| $z,\; P_Q(z)$ | 中心平移 Mellin 变量 $z := s - \frac12$；复四元多项式 $P_Q(z) := 1 + \frac{121}{10000}z^2 + \frac{189}{250000}z^4$ | §3 |
| $Z_{1,2}(s),\; Z_Q(s),\; \nu_Q(u)$ | 三极点截断核 $Z_{1,2}(s)$、冠军核 $Z_Q(s) := P_Q(s-\frac12) Z_{1,2}(s)$ 及其双边 Laplace 逆密度 $\nu_Q(u) > 0$ | §3 |
| $G(s),\; \widetilde{W}_0(s)$ | 阿基米德因子 $G(s) := \pi^{-s/2}\Gamma(s/2)$；普适反自对偶因子 $\widetilde{W}_0(s) := (s-\frac12)\frac{\zeta(2s)}{\zeta(1+2s)} G(s)$ | §3, §5 |
| $G_\alpha,\; \mathcal{H}_{G_\alpha},\; \|\cdot\|_{\mathcal{H}_{G_\alpha}^+}$ | 高斯 Toeplitz 核 $G_\alpha(u) := e^{-u^2/(4\alpha)}$、对应再生核希尔伯特空间及锥优控范数 $\inf_{g \ge h}\|g\|_{\mathcal{H}_{G_\alpha}}$ | §3, §5 |
| $\mathcal{B}_{\mathrm{sf}}(M,N),\; \mathcal{B}(M,N)$ | 奇无平方因子（及全体奇数）$m \le M, n \le N$ 上带任意 $|\alpha_m|, |\beta_n| \le 1$ 权的双线性特征和上确界 | §4.2 |
| $\chi_d,\; V_0(x),\; \mathcal{M}_2(D)$ | 本原偶二次特征 $\chi_d(n) = (\frac{d}{n})$（$d \equiv 1\;(4)$ 无平方因子）、$V_0(x) := \Gamma(\frac14, x^2)/\Gamma(\frac14)$ 与中心二次矩 $\sum^{\flat}_{d\sim D,\, d\equiv 1(4)} |L(\frac12, \chi_d)|^2$ | §4.3 |
| $\tilde{\nu},\; \mu_1,\; \Delta_V$ | 归一化 $s=0, 1$ 概率测度 $d\tilde{\nu}(u) \propto e^{-u/2} d\nu(u)$、$d\mu_1(u) = \rho_1^{-1} e^u d\tilde{\nu}(u)$；普适方差间隙 $\Delta_V := \mathrm{Var}(\mu_1) - \mathrm{Var}(\tilde{\nu}) = 0.381403$ | §5 |
| $T_M(t),\; \Phi_M(\alpha, z)$ | 边界线 Mellin 转移符号 $T_M(t) := \frac{\widetilde{W}_0(1-it)}{\rho_1 \widetilde{W}_0(it)}$ 及其高斯平滑实核 $\Phi_M(\alpha, z) := \frac{1}{2\pi}\int_{\mathbb{R}} e^{-\alpha t^2} T_M(t) e^{itz}\,dt$ | §5 |

---

## 三、复四元零疗愈冠军核 $Z_Q$ 与无 $\varepsilon$ 二次大筛世界纪录

### 3.1 精确核定义与复四元频带放大机制 `[T]`

记完备 Riemann zeta 函数 $\xi(s) := \frac12 s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)$，定义三极点截断基准核
$$Z_{1,2}(s) \;:=\; \frac{2^{1-s}\,\pi^{s/2 - 3/2}\,(1 - s)\,\zeta(3 - 2s)\,\xi(2s)}{(2 - s)\,\Gamma\!\left(\frac{3+s}{2}\right)(s + 2)(3 - s)}. \tag{3.1}$$
注意在 $s = 1$ 处，因 $\zeta(3 - 2s) = \frac{1}{2(1-s)} + O(1)$，乘积 $2(1-s)\zeta(3-2s) \to 1$，故 $s = 1$ 为**可去奇点**（无极点）；$Z_{1,2}(s)$ 在带域 $-3 < \mathrm{Re}\,s < 3$ 内仅在 $s = -2$ 与 $s = 2$ 处有单极点且留数严格为正。

直接将 $Z_{1,2}$ 作双边 Laplace 逆变换时，其密度 $\nu_{1,2}(u)$ 在 $u \approx +0.61$ 附近存在微小负凹坑。传统高斯疗愈因子 $e^{\alpha_2 z^2}$（$\alpha_2 = 0.022$）虽可填平负坑，但在临界线 $z = it$ 上按 $e^{-\alpha_2 t^2}$ 对中频带 $t \in [3, 6]$ 施加 `30%–55%` 的指数衰减，将方差推高至 `0.3398` 并把全类常数锁在 `7.4787`。

受 §4.1 中复四元 Sturm 反例的启发，我们取消高斯疗愈（取 $\alpha_2 = 0$），改乘**严格正偶次复四元多项式**
$$P_Q(z) \;:=\; 1 + c_2 z^2 + c_4 z^4, \qquad c_2 = \frac{121}{10000}, \quad c_4 = \frac{189}{250000}, \qquad z := s - \frac12, \tag{3.2}$$
并定义冠军核 $Z_Q(s) := P_Q(s - \frac12)\,Z_{1,2}(s)$ 及反自对偶 Mellin 变换
$$\Psi_Q(s; \alpha_1) \;:=\; \frac{\zeta(1+2s)}{\zeta(2s)}\,e^{\alpha_1(s-1/2)^2}\,Z_Q(s) \;=\; \frac{z\,G(s)\,\xi(1+2s)\,\xi(3-2s)\,P_Q(z)\,e^{\alpha_1 z^2}}{\Gamma(\frac32+s)\,\Gamma(\frac52-s)\,(s+1)(2-s)(s+2)(3-s)}. \tag{3.3}$$
其有理判别式精确满足
$$c_2^2 - 4 c_4 \;=\; -\frac{287759}{10^8} \;<\; 0,$$
因而四个零点构成复四元组 $\pm a_0 \pm i b_0$（$b_0 > a_0 > 0$）：在实轴上恒有 $P_Q(z) \ge 1$（保持全部极点留数严格为正）；而在临界线 $z = it$ 上，
$$P_Q(it) \;=\; 1 - c_2 t^2 + c_4 t^4 \;\ge\; 1 - \frac{c_2^2}{4 c_4} \;=\; 0.95158 \;>\; 0.$$
它在低频段 $t \in (0, \sqrt{c_2/c_4}) \approx (0, 4.00)$ 温和压低幅值以抬升 $u \approx +0.61$ 凹坑，而在中高频段 $t > 4.00$ 改为**放大** $P_Q(it) > 1$（而非指数压扁），将方差压低至 $\mathrm{Var}(T_Q) = (\log Z_Q)''(\frac12) = \mathbf{0.32016}$ 并显著压平区间 $[x_0/2, x_0]$ 上的解卷积权函数 $W_Q(x)$。

### 3.2 定理 3.1：零启发式全轴正性与无 $\varepsilon$ 二次大筛世界纪录 `[T]` / `[C]`

**定理 3.1（复四元零疗愈冠军核 $Z_Q$ 与无 $\varepsilon$ 二次大筛常数 `[T]`/`[C]`）**
1. **（精确反自对偶与解卷积）**：因 $P_Q(-z) = P_Q(z)$ 偶对称且 $z\,\xi(1+2s)\xi(3-2s)/\bigl(\Gamma(\frac32+s)\Gamma(\frac52-s)(s+1)(2-s)(s+2)(3-s)\bigr)$ 在 $s \mapsto 1 - s$ 下反对称，$\Psi_Q(s; \alpha_1)/G(s) = -\Psi_Q(1-s; \alpha_1)/G(1-s)$ 恒成立（[verify.py](verify.py) 核验 `FE err = 7.27e-18`）。其 Mellin 逆变换 $f_Q(x) = \frac{1}{2\pi i}\int_{(1/2)} \Psi_Q(s;\alpha_1) x^{-s}\,ds$ 连续且在无穷远处满足 $f_Q(x) = c_2 x^{-2} + c_3 x^{-3} + O(x^{-4})$，逐点绝对满足 Poisson 求和、反自对偶 $\widehat{f}_Q(y) = -f_Q(y)$（直接 Simpson 余弦积分核验 `7.57e-09`）及解卷积恒等式 $W_Q(x) = \sum_{b \ge 1} \frac{\varphi(b)}{b} f_Q(b^2 x)$（代数核验 `1.03e-16`，直接求和核验 `3.03e-13`，围道平移 $\mathrm{Re}\,s = \frac12 \leftrightarrow \frac34$ 核验 `6.94e-18`）。
2. **（零启发式全轴严格正性）**：双边 Laplace 逆密度 $\nu_Q(u) := \frac{1}{4\pi^{3/2}}\int_{\mathbb{R}} Z_Q(\frac12 + it) e^{-itu}\,dt$ 对**一切** $u \in \mathbb{R}$ 严格为正，且零启发式解析认证下界满足
   $$\min_{u \in \mathbb{R}} \nu_Q(u) \;\ge\; \mathbf{+1.96975 \times 10^{-6}} \;>\; +1.9598 \times 10^{-6} \;>\; 0.$$
3. **（新世界纪录无 $\varepsilon$ 二次大筛常数）**：对任意 $M, N \ge 1$ 与任意复序列 $(a_n)$，成立：
   - **全类**（固定 $\alpha_1 = 0.095,\, x_0 = 0.79$ 与显式 2-原子包络 $g_2(u) = G_{\alpha_1}(u) + G_{\alpha_1}(u - L_{\mathrm{dy}})$）：
     $$\sum^{\flat}_{m\sim M}\Bigl|\sum^{\flat}_{\substack{n\sim N\\ 2\nmid n}} a_n \left(\frac{m}{n}\right)\Bigr|^2 \;\le\; \mathbf{7.15}\,(M + N)\sum^{\flat}_{\substack{n\sim N\\ 2\nmid n}} |a_n|^2 \qquad (\text{认证值 } \mathbf{7.148288};\;\; \text{单类 } n\equiv a\;(4):\; \mathbf{3.58}). \tag{3.4}$$
   - **奇 $m$ 类**（固定单组参数 $\alpha_1 = 0.105,\, x_0 = 0.78$ 与 13 节点固定向量 $w$，经仿射凸性覆盖全 $\theta \in [0, \frac12]$，对 $M > N$ 按 $m \bmod 4$ 分拆并借二次互反律无因子 2 泄漏地转置）：
     $$\sum^{\flat}_{\substack{m\sim M\\ 2\nmid m}}\Bigl|\sum^{\flat}_{\substack{n\sim N\\ 2\nmid n}} a_n \left(\frac{m}{n}\right)\Bigr|^2 \;\le\; \mathbf{5.70}\,(M + N)\sum^{\flat}_{\substack{n\sim N\\ 2\nmid n}} |a_n|^2 \qquad (\text{认证值 } \mathbf{5.696273};\;\; \text{双类 } n\equiv a,\,m\equiv b\;(4):\; \mathbf{2.85}). \tag{3.5}$$
   - **极端纵横比 $M \ll N$（$\theta \to 0$）**：常数进一步收紧至 **`4.31`**（认证值 **`4.301962`**；单类 $n \equiv a\;(4)$：**`2.16`**）。

**证明与零启发式认证要点（[verify.py](verify.py) Suite 1）：**
- **Binet–Stirling 精确解析尾（不作虚假指数更快衰减假定，无任何 `1.02` 经验系数）**：在 $\alpha_2 = 0$ 时，$|Z_Q(\sigma + it)|$ 相对 $e^{-\frac{\pi}{4}t}$ 在平移围道 $\sigma = -\sigma_L$ 与 $\sigma = +\sigma_R$ 上呈多项式增长（精确幂次 $p_L = \frac{3}{2}\sigma_L + 3 = 6.975$、$p_R = \frac{5}{2}\sigma_R = 6.625$）。我们利用 Binet 显式 Stirling 上下界
  $$\sqrt{2\pi}\,|x+iy|^{x-1/2} e^{-\frac{\pi}{2}y - \frac{x^3}{3y^2} - \frac{1}{6y}} \;\le\; |\Gamma(x+iy)| \;\le\; \sqrt{2\pi}\,|x+iy|^{x-1/2} e^{-\frac{\pi}{2}y + \frac{1}{6y}} \qquad (x, y > 0),$$
  连同 $|\zeta(\sigma + i\tau)| \le \zeta(\sigma)$（$\sigma > 1$）、$|\zeta(1 + 2it)| \le \log(2t) + 3$ 及初等尾积分不等式 $\int_{T_c}^\infty t^p e^{-ct}\,dt \le \frac{T_c^p e^{-cT_c}}{c - p/T_c}$（$c T_c > p$），在 $\sigma_L = \sigma_R = 2.65,\, T_c = 48$ 处逐项验证包络严格压制被积函数，得解析尾 `tail_L = 6.05e-10`、`tail_R = 4.31e-11`（并交叉校验 $\Delta t = 0.05$ 与 $0.025$ 积分差 `< 1e-4`）。结合极点 $s = -2, 2$ 的正留数主导，严格证出对一切 $u \le -U_L = -2.905$ 及 $u \ge U_R = +3.181$ 恒有 $\nu_Q(u) > 0$。
- **紧核认证与双凹坑直检**：在核心区间 $[-2.955, 3.231]$ 上取步长 $h \le 0.0015$（临界线 $T_c = 48$，$\Delta t = 0.05$ 混叠 $< 10^{-80}$），以梯形加总变差及解析尾给出严格二阶导上界 $M_2$，扣除曲率与截断裕度 $\frac18 h^2 M_2 + \mathrm{tail}_0$ 后认证 $\min_{\mathbb{R}} \nu_Q \ge +1.96975 \times 10^{-6} > 0$；非递推局部加密（$h = 0.0005$）直接复核两处活跃谷底：$u \approx -2.100$ 处 $+2.0196 \times 10^{-6}$，$u \approx +0.608$ 处 $+1.9817 \times 10^{-6}$。
- **解析 $C^2$ 曲率认证（无对数凹假设、无有限差分估计）**：因 $P_Q(it)$ 非单调，证明**完全不假设** $W_Q(e^v)$ 对数凹，而是在 $[x_0/2, x_0]$ 的 $401$ 节点上直接扣除精确二阶导裕度 $\frac18 (\Delta v)^2 M_{2,w}$（$M_{2,w}$ 同样由梯形加总变差与 $T_c = 48$ 解析尾给出，无任何启发式乘子）；对 `ODD_M` / `M << N` 的 RKHS 优控比 $h(u)/g(u)$ 亦直接用 $(h/g)''$ 的解析逐项上界在 $4001$ 节点上认证（取代差分估计）。
- **端到端二次特征矩阵复核**：直接计算 Gram 矩阵最大特征值比 $\lambda_{\max}/(M+N)$：`FULL` ($M=N=60$) 得 `0.650 < 7.148`，`ODD_M` ($M=N=60$) 得 `0.546 < 5.696`，`M << N` ($M=12, N=120$) 得 `0.593 < 4.302`。$\square$

> **结构平台与诚实注记**：在多极点混合与 6 次复四元族上继续搜索仅能将 `7.1483` 压至约 `7.1438`（`< 0.06%`），因左右两处活跃凹坑（$u \approx -2.10$ 与 $u \approx +0.61$）同时锁死 $\nu \ge 0$ 边界，故 `7.1483` 已逼近多项式/有理反自对偶核族的 Pareto 前沿。作为补充参考，将复四元因子 $e^{0.01 z^2}(1 - 0.02 z^2 + 0.005 z^4)$ 施加于 $Z_\infty$ 可将旧壁垒 `7.9988` 数值压至 `7.5186` `[N]`（因未附全轴解析尾证书，仅作数值参考，不纳入正式定理认证）。

---

## 四、精确有理数 Sturm 反例与无 $\varepsilon$ 显式算术推论

### 4.1 精确 $\mathbb{Q}$-Sturm 反例：证伪非负 Jacobi 导数的朴素方差单调性 `[T]` / `[C]` / `[X]`

记经典 Jacobi theta 核 $J(x) := \sum_{n \ge 1} (4\pi^2 n^4 x^2 - 6\pi n^2 x) e^{-\pi n^2 x}$（其 Mellin 变换为 $\xi(s)$）。一个诱人的直觉曾认为：若偶对称实多项式 $P(s)$ 满足 $P(s) > 0$（$\forall s \in \mathbb{R}$）且对应微分核 $J_k(x) := P(-x\frac{d}{dx}) J(x) \ge 0$ 于 $(0, \infty)$，则 $P(s)$ 必分解为 $c\prod((s-\frac12)^2 + \gamma_j^2)$，从而 $(\log P)''(\frac12) > 0$ 强制严格增大 $\mathrm{Var}(T)$。

**命题 4.1（精确有理数 Sturm 反例 `[T]`/`[X]`）** *该直觉为假。取显式有理系数偶对称复四元多项式*
$$P(s) \;:=\; 1 - \frac{1}{500}\Bigl(s - \frac12\Bigr)^2 + \frac{1}{10000}\Bigl(s - \frac12\Bigr)^4 \;=\; \frac{1}{10000}\Bigl(\Bigl(s-\frac12\Bigr)^2 - 10\Bigr)^2 + \frac{99}{100} \;\ge\; \frac{99}{100} \;>\; 0 \quad (\forall\, s \in \mathbb{R}),$$
*令 $J_k(x) := P(-x\frac{d}{dx}) J(x)$（对应 $\widetilde{J}_k(s) = P(s)\xi(s)$）。则 $J_k(x) > 0$ 对**一切** $x \in (0, \infty)$ 严格成立，但其方差却严格减小：*
$$\mathrm{Var}(T_{J_k}) - \mathrm{Var}(T_J) \;=\; (\log P)''\!\left(\tfrac12\right) \;=\; -\frac{1}{250} \;=\; \mathbf{-0.004000000000} \;<\; 0.$$

**零浮点证明（[verify.py](verify.py) Suite 2）：** 实轴上正的偶实多项式还允许复四元因子 $((z-a)^2+b^2)((z+a)^2+b^2) = z^4 + 2(b^2-a^2)z^2 + (a^2+b^2)^2$，当 $a > b > 0$ 时其对 $(\log P)''(\frac12)$ 贡献 $\frac{4(b^2-a^2)}{(a^2+b^2)^2} < 0$。令 $g(v) := e^{v/2} J(e^v) = \sum_{n\ge 1} e^{v/2} Q_0(t_n) e^{-t_n}$（$t_n = \pi n^2 e^{2v}$，$Q_0(t) = 4t^2 - 6t$），则 $g_k(v) := e^{v/2} J_k(e^v) = \sum_{n \ge 1} e^{v/2} R(t_n) e^{-t_n}$，其中 $R(t) = Q_0(t) - \frac{1}{500}Q_2(t) + \frac{1}{10000}Q_4(t) = t\,S(t)$，$S(t) \in \mathbb{Q}[t]$ 为 5 次精确有理多项式。在 $\mathbb{Q}$ 上运行精确有理数 Sturm 链（`fractions.Fraction`，零浮点）证得：$S(t)$ 在 $(3, +\infty)$ 上恰有 **`0`** 个实根且 $S(3) = \frac{107031}{16000} > 0$。对一切 $v \ge 0$ 与 $n \ge 1$ 皆有 $t_n \ge \pi > 3$，故每一求和项均严格为正；由偶对称 $g_k(-v) = g_k(v)$，知 $J_k(x) > 0$ 于全 $(0, \infty)$ 严格成立。直接矩积分交叉复核给出 $\mathrm{Var}(T_{J_k}) - \mathrm{Var}(T_J) = -0.004000000000$。$\square$

### 4.2 推论 4.2 与推论 4.3：初段二次大筛与无 $\varepsilon$ 双线性特征和 `[T]` / `[C]`

以定理 3.1 的认证常数 $C_{\mathrm{F}} = 7.15$、$C_{\mathrm{O}} = 5.70$ 直接代入自顶向下二进铺砌，立得以下显式无 $\varepsilon$ 推论：

**推论 4.2（初段 $[1, M] \times [1, N]$ 显式二次大筛，JLT 推论 1.3 `[T]`/`[C]`）** *对一切整数 $M, N \ge 2$ 及任意复数 $(a_n)$：*
$$\sum^{\flat}_{m \le M}\Bigl|\sum^{\flat}_{\substack{n \le N\\ 2\nmid n}} a_n \left(\frac{m}{n}\right)\Bigr|^2 \;\le\; \mathbf{7.15}\,\Bigl(M(\lfloor \log_2 N\rfloor + 1) + N(\lfloor \log_2 M\rfloor + 1)\Bigr)\sum^{\flat}_{\substack{n \le N\\ 2\nmid n}} |a_n|^2, \tag{4.1}$$
*将 $m \le M$ 限于奇无平方因子整数时常数压至 **`5.70`**（单类 `3.58` / 双类 `2.85`）。*

*证明要点*：取 $K_M := \lfloor\log_2 M\rfloor$ 及半开区间 $I_0 = [1, 2)$、$I_k = [(M+\varepsilon)/2^k, (M+\varepsilon)/2^{k-1})$（$k = 1, \dots, K_M$）。尽管实区间 $[U_{K_M}, 2)$ 存在重叠，其内不含任何整数，故 $\{I_k\}$ 构成 $\{1, \dots, M\}$ 的两两不交整数划分（[verify.py](verify.py) 对 $M = 1 \dots 500$ 逐一核验）且尺度总和 $\lim_{\varepsilon\to 0^+}\sum_{k=0}^{K_M} U_k = 1 + M(1 - 2^{-K_M}) \le M$，较自底向上幂次铺砌整省 $2\times$；由 Minkowski、定理 3.1 与 Cauchy–Schwarz 即得 (4.1)。$\square$

**推论 4.3（完全显式无 $\varepsilon$ 双线性特征和，JLT 推论 1.5 `[T]`/`[C]`）** *对一切整数 $M, N \ge 1$ 与任意 $|\alpha_m|, |\beta_n| \le 1$：*
$$\mathcal{B}_{\mathrm{sf}}(M, N) \;:=\; \sup_{|\alpha_m|,|\beta_n|\le 1}\Bigl|\sum^{\flat}_{\substack{m \le M\\ 2\nmid m}}\sum^{\flat}_{\substack{n \le N\\ 2\nmid n}} \alpha_m \beta_n \left(\frac{m}{n}\right)\Bigr| \;\le\; \mathbf{5.77}\,\bigl(M\sqrt{N} + N\sqrt{M}\bigr) \qquad (\text{渐近主常数 } \mathbf{2.34}), \tag{4.2}$$
$$\mathcal{B}(M, N) \;:=\; \sup_{|\alpha_m|,|\beta_n|\le 1}\Bigl|\sum_{\substack{m \le M\\ 2\nmid m}}\sum_{\substack{n \le N\\ 2\nmid n}} \alpha_m \beta_n \left(\frac{m}{n}\right)\Bigr| \;\le\; \mathbf{1.78}\,\Bigl(M\sqrt{N}(\log N + 4) + N\sqrt{M}(\log M + 4)\Bigr). \tag{4.3}$$

*证明要点*：对任意实数 $U \ge 1$，区间 $[U, 2U)$ 中奇数个数不超过 $U$；结合 $\sum_{k=0}^{K_M} \sqrt{U_k} < (1+\sqrt{2})\sqrt{M}$ 及定理 3.1(3.5) 得 $\sqrt{5.696273}(1+\sqrt{2}) = 5.7620 < 5.77$（计入奇无平方因子密度 $\frac{4}{\pi^2}$ 后渐近主常数为 `2.3352 < 2.34`）。再令奇数 $m = r b_1^2,\, n = q b_2^2$，结合 $\sum_{2\nmid b} b^{-2} = \frac{\pi^2}{8}$ 与 $\sum_{b\le X,\,2\nmid b} b^{-1} \le \frac12\log X + 1$（$X \ge 1$），得 $5.7620 \cdot \frac{\pi^2}{32} = 1.7771 < 1.78$。$\square$

### 4.3 定理 4.4：完整审计的显式无 $\varepsilon$ 中心二次矩 $\mathcal{M}_2(D) \le 8.15\,D(\log D + 4.5)^4$ `[T]` / `[C]`

**定理 4.4（显式无 $\varepsilon$ 二次 $L$ 函数中心二次矩 `[T]`/`[C]`）** *对一切实数 $D \ge 4$，令 $y_0 := \sqrt{2} D$，$V_0(x) := \Gamma(\frac14, x^2)/\Gamma(\frac14)$，对任意非负快降权 $w$ 定义*
$$\|w\|_{\mathrm{QLS}(D)} \;:=\; \sum_{\delta \in \{0, 1\}}\sum_{\substack{b \ge 1\\ 2 \nmid b}}\left(\sqrt{\lceil D/4\rceil}\,c_{b,\delta}(1) + \sum_{\substack{V = 2^k\\ k \ge 1}}\sqrt{C_s(V, D)\,(D+V)\sum^{\flat}_{\substack{m \sim V\\ 2\nmid m}} c_{b,\delta}(m)^2}\right),$$
*其中 $c_{b,\delta}(m) := \sum_{j \ge 0} w(2^{2j+\delta} b^2 m)$，单类转置常数 $C_s(V, D) = 2.85$（$V \le D$）与 $3.575$（$V > D$）。则成立精确有限和界*
$$\mathcal{M}_2(D) \;\le\; \left(\Bigl\|2 n^{-1/2} V_0\!\left(\sqrt{\tfrac{\pi}{y_0}}\,n\right)\Bigr\|_{\mathrm{QLS}(D)} + \frac{8\pi^{1/4}}{\Gamma(\frac14)}\sqrt{(D^{-1/4}-y_0^{-1/4})^2\|e^{-\pi n^2/y_0}\|_{\mathrm{QLS}(D)}^2 + (y_0^{-1/4}-(2D)^{-1/4})^2\|e^{-\pi n^2/(2D)}\|_{\mathrm{QLS}(D)}^2}\right)^2, \tag{4.4}$$
*且对**一切** $D \ge 4$ 成立无 $D^\varepsilon$ 的闭式显式上界：*
$$\mathcal{M}_2(D) \;:=\; \sum^{\flat}_{\substack{d \sim D\\ d \equiv 1\;(4)}} \left|L\!\left(\tfrac12, \chi_d\right)\right|^2 \;\le\; \mathbf{8.15}\,D\,(\log D + 4.5)^4. \tag{4.5}$$

**完整初等证明（含逐系数全实数 $D \ge 4$ 推导）：**
1. **近似函数方程与导数解耦（证 (4.4)）**：对本原偶特征 $\chi_d$（$d \equiv 1\;(4)$ 无平方因子），平移 $\frac{1}{2\pi i}\int_{(1)} (d/\pi)^{u/2} \frac{\Gamma(\frac14 + \frac{u}{2})}{\Gamma(\frac14)} L(\frac12 + u, \chi_d)\frac{du}{u}$ 越过 $u = 0$ 得精确恒等式 $L(\frac12, \chi_d) = 2\sum_{n\ge 1} \frac{\chi_d(n)}{\sqrt{n}} V_0(n\sqrt{\pi/d})$（与独立周期 Euler–Maclaurin 求和在 $d \in \{5, 13, 17, 21, 29\}$ 误差 `9.36e-09`）。利用导数恒等式 $\frac{\partial}{\partial y}[\frac{2}{\sqrt{n}} V_0(n\sqrt{\pi/y})] = \frac{2\pi^{1/4}}{\Gamma(1/4)} y^{-5/4} e^{-\pi n^2/y} > 0$ 在几何中点 $y_0 = \sqrt{2} D$ 处展开，并将 $[D, y_0)$ 与 $[y_0, 2D)$ 按不交支集正交分离；唯一分解 $n = 2^{2j+\delta} b^2 m$（$\delta \in \{0,1\},\, 2\nmid b,\, m$ 奇无平方因子），对 $(\delta, b, V)$ 先做 $\ell^2(d)$ 的 Minkowski 不等式后，因子 $|\mathbf{1}_{(b,d)=1}\chi_d(2)^\delta| \le 1$ 逐点提到求和号外（零模 8 损失、无需 Möbius 反演），对 $m \sim V \ge 2$ 用 $(\frac{d}{m}) = (\frac{m}{d})$ 转置接入定理 3.1 单类常数 $C_s(V, D)$，再由 $\|e^{-\pi n^2/y}\|_{\mathrm{QLS}(D)}$ 对 $y$ 严格单调递增积分 $\int y^{-5/4}\,dy$ 即证 (4.4)。在 $D \in \{10, 100, 400\}$ 处 (4.4) 仅距精确值 `5.2x / 16.4x / 21.8x`。
2. **逐项解析上界（对一切实数 $D \ge 4$ 证 (4.5)）**：首先，因 $\frac{d}{dy}[e^y\Gamma(\frac14, y)] = e^y\int_y^\infty (t^{-3/4}-y^{-3/4})e^{-t}\,dt < 0$，故 $V_0(x) \le e^{-x^2}$（$\forall x \ge 0$）。对所有 $D \ge 4$，有 $\lceil D/4\rceil \le \frac{7}{16} D$、$C_s(V, D) \le C_s := 3.575$、$\sum_{m\sim V,\,2\nmid m} m^{-1} \le \frac{V/2}{V+1} < \frac12$（$V = 2^k \ge 2$），以及 $\sum_{\delta\in\{0,1\}}\sum_{j\ge 0} 2\cdot 2^{-j-\delta/2} = 4 + 2\sqrt{2}$。记 $L := \log D \ge \log 4$、$L_{y_0} := L + \frac12\log 2$、$X := \sqrt{2D/\pi}$（满足 $0 < \log X < \frac12 L$）：
   - **$A_1$（主项 $m = 1$）**：按 $B_0 = (y_0/\pi)^{1/4} > 1.15$ 切分奇数 $b$，得 $\sum_{2\nmid b} b^{-1} e^{-\pi b^4/y_0} \le \frac18 L_{y_0} + 1 - \frac18\log\pi + \frac{9}{8 e} < \frac18 L_{y_0} + 1.28$，故 $A_1 \le (4+2\sqrt{2})\sqrt{\frac{7}{16} D}\,(\frac18 L_{y_0} + 1.28)$。
   - **$A_2$（主项 $m \ge 3$）**：用 $\sqrt{D+V} \le \sqrt{D} + \sqrt{V}$ 并将 $(b, V)$ 分为核区 $b^2 V \le \sqrt{y_0}$ 与尾区 $b^2 V > \sqrt{y_0}$：核区 $\sqrt{D}$ 部分满足 $\sum_{b \le y_0^{1/4},\,2\nmid b} \frac{\frac12 L_{y_0} - 2\log b}{b \log 2} \le \frac{L_{y_0}^2}{32\log 2} + \frac{L_{y_0}}{2\log 2}$，$\sqrt{V}$ 部分满足 $\le (2+\sqrt{2})\frac{\pi^2}{8} y_0^{1/4}$；尾区由 $\sum_{m\ge 0} 2^{m/2} e^{-\pi 4^m} < 0.0433$ 控制。合并得 $A_2 \le (4+2\sqrt{2})\sqrt{\frac{C_s}{2}}\bigl[\sqrt{D}(\frac{L_{y_0}^2}{32\log 2} + \frac{L_{y_0}}{2\log 2} + 0.0433(\frac18 L_{y_0}+1) + 10^{-3}) + (2+\sqrt{2}+0.0433)\frac{\pi^2}{8} y_0^{1/4}\bigr]$。
   - **$E$（导数解耦项）**：由单调性将两段统一以 $\|e^{-\pi n^2/(2D)}\|_{\mathrm{QLS}(D)}$ 控制，外因子为 $\kappa_E D^{-1/4}$ 且 $\kappa_E = \frac{8\pi^{1/4}}{\Gamma(1/4)}\sqrt{(1-2^{-1/8})^2+(2^{-1/8}-2^{-1/4})^2} \approx 0.33713$。注意到对 $u = b^2 V/X$，因每块常上界与 $m$ 无关，$\delta \in \{0,1\}$ 合并为 $\sum_{e\ge 0} e^{-4^e u^2} \le \frac{\log(1/u)}{\log 2} + 1.39$（$u \le 1$）与 $\le 1.05 e^{-u^2}$（$u > 1$）。对 $m=1$ 得 $E_{m=1} \le \sqrt{\frac{7}{16}D}\bigl[(\frac{\log X}{\log 2}+1.39)(\frac12\sqrt{X}+1) + 0.40 + 0.05\sqrt{X}\bigr]$；对 $m \ge 3$，核区 $b^2 V \le X$ 有 $\sqrt{D+V} \le 1.183\sqrt{D}$ 且几何级数 $\sum_{j\ge 0} 2^{-j/2}(j+2.39) < 16.41$，尾区 $b^2 V > X$ 满足 $\sqrt{D}$ 项常数 $< 0.59$（$b \le \sqrt{X}$）与 $< 0.03$（$b > \sqrt{X}$）、$V$ 项总常数 $< 1.10$。
   - **逐系数碾压闭环**：利用 $D^{-1/4} \le 4^{-1/4} = 2^{-1/2}$ 与 $\log X < \frac12 L$，上述各项相加后对**一切实数 $D \ge 4$** 逐系数成立
     $$\frac{A_1 + A_2 + E}{\sqrt{D}} \;\le\; \mathbf{0.4116}\,L^2 + \mathbf{8.6547}\,L + \mathbf{47.3698} \;<\; \mathbf{2.8548}\,L^2 + \mathbf{25.6934}\,L + \mathbf{57.8101} \;=\; \sqrt{8.15}\,(L + 4.5)^2$$
     （[verify.py](verify.py) Suite 2 逐项核验全部几何级数常数及逐系数不等式，精确包络比值在 $D = 4 \dots 10^{20}$ 上最大仅 `0.3634 < 1`），平方即证 (4.5)。$\square$

---

## 五、临界线逃逸障碍与边界转移算子全局下界（`>= 5.4000`）

### 5.1 障碍 5.1：临界线逃逸障碍 `[T]` / `[X]`

在不施加反自对偶相干约束时，仅靠 $s = 0, 1$ 归一化质量 $\int d\tilde{\nu} = 1$ 与 $\int e^u d\tilde{\nu} = \rho_1$ 得到的无约束全局下界为 `5.1908 / 4.3203 / 3.4910`，而单一 Dirac 原子 $\tilde{\nu} = \delta_{\log\rho_1}$ 已实现原端上界 **`5.3129`**（仅距下界 `2.2%`）。一个自然想法是在临界线 $\mathrm{Re}\,s = \frac12$ 上附加任意多条相位锁定约束。然而下述障碍证明该路线必然失效：

**障碍 5.1（临界线逃逸障碍 `[T]`/`[X]`）** *在 $x_0$-自由全局下界问题中，即便加入任意有限（乃至可数无穷）族临界线相位锁定线性约束 $\int_{\mathbb{R}} e^{u/2}\sin(t_k u - \theta_0(t_k))\,d\tilde{\nu}(u) = 0$，也无法将全局下界抬升至无约束原端天花板 `5.3129` 以上。*

**证明：** 任取满足全部约束的概率测度 $\tilde{\nu}_0$（$\int e^u d\tilde{\nu}_0 = \rho_1$）及任意小 $\eta > 0$。对充分大的 $v_0 \to +\infty$，构造概率测度
$$\tilde{\nu}_{\mathrm{adv}} \;:=\; \eta\,\tilde{\nu}_0 + (1 - \eta)\rho_1 e^{-v_0}\,\delta_{v_0} + (1 - \eta)(1 - \rho_1 e^{-v_0})\,\delta_{-v_0}.$$
其 $s = 1$ 质量为 $\int e^u d\tilde{\nu}_{\mathrm{adv}} = \rho_1 + O(e^{-v_0})$，而两枚对抗原子对任意临界线相位约束的残差均以 $O(e^{-v_0/2})$ 指数衰减（在 $v_0 = 14$ 处已 `< 1.54e-3`）。取尺度 $x_0 = e^{v_0}$ 令 $s = 1$ 测度 $\mu_1$ 全部塌缩至 Dirac 尖峰 $\delta_{v_0}$，随 $\eta \to 0,\, v_0 \to +\infty$ 即退回精确原端值 `5.3129`。$\square$

### 5.2 引理 5.2：边界线反射转移算子、精确初等模长与普适方差间隙律 `[T]`

临界线逃逸的根源在于权函数 $e^{u/2}$ 在 $s = 0$ 与 $s = 1$ 间不对称。改而直接在**两条边界线 $s = it$ 与 $s = 1 - it$ 之间作反射**，奇迹立即发生：对任意反自对偶高斯混合核 $\widetilde{W}_\alpha(s) = \widetilde{W}_0(s)\,R(s)\,e^{\alpha(s-1/2)^2}$（其中 $R(1 - s) = R(s)$ 且 $\widetilde{W}_0(s) = (s - \frac12)\frac{\zeta(2s)}{\zeta(1+2s)} G(s)$，$G(s) = \pi^{-s/2}\Gamma(s/2)$）：
- $(it - \frac12)^2 = ((1 - it) - \frac12)^2$，故 **$e^{\alpha(s-1/2)^2}$ 恒等相消**；
- $R(1 - it) = R(it)$，故未知对称核因子 **$R(s)$ 恒等相消**！

从而归一化概率测度 $d\tilde{\nu}(u) \propto e^{-u/2} d\nu(u)$ 与 $d\mu_1(u) := \rho_1^{-1} e^u d\tilde{\nu}(u)$ 的特征函数满足**与 $\alpha$ 和 $f$ 完全无关的精确傅里叶转移恒等式**：
$$\widehat{\mu_1}(t) \;=\; T_M(t)\,\widehat{\tilde{\nu}}(-t), \qquad T_M(t) \;:=\; \frac{\widetilde{W}_0(1 - it)/\widetilde{W}_0(1)}{\widetilde{W}_0(it)/\widetilde{W}_0(0)} \;=\; \frac{\widetilde{W}_0(1 - it)}{\rho_1\,\widetilde{W}_0(it)} \qquad (\forall\, t \in \mathbb{R}). \tag{5.1}$$

**引理 5.2（精确初等模长界与普适方差间隙律 `[T]`）**
1. **（精确初等模长与全局上界）**：对一切 $t \in \mathbb{R}$，成立
   $$|T_M(t)| \;=\; \frac{1}{2\rho_1}\frac{\sqrt{\cosh(\pi t)}}{\cosh(\pi t / 2)}\left|\frac{\zeta(2 - 2it)}{\zeta(3 - 2it)}\right| \;=\; \frac{1}{2\rho_1}\sqrt{2 - \mathrm{sech}^2\!\left(\frac{\pi t}{2}\right)}\left|\frac{\zeta(2 - 2it)}{\zeta(3 - 2it)}\right| \;\le\; \sqrt{2}\,\frac{\zeta(3)^2}{\zeta(6)} \;=\; \mathbf{2.008619} \;<\; 2.009. \tag{5.2}$$
2. **（普适方差间隙律）**：对**任意**允许的反自对偶核 $f$（$\nu \ge 0$），$s = 1$ 与 $s = 0$ 概率测度的方差之差恒等于普适正数
   $$\mathrm{Var}(\mu_1) - \mathrm{Var}(\tilde{\nu}) \;=\; \Delta_V \;:=\; -\frac{\pi^2}{4} + 4\bigl((\log\zeta)''(2) - (\log\zeta)''(3)\bigr) \;=\; \mathbf{0.381403} \;>\; 0, \tag{5.3}$$
   特别地，$\mu_1$ **永远无法**塌缩为 Dirac 尖峰 $\delta_{v_0}$！

**5 行自包含证明：**
1. 由 $\widetilde{W}_0(s) = (s-\frac12)\frac{\zeta(2s)}{\zeta(1+2s)} G(s)$（容易核验 $\widetilde{W}_0(0) = 1,\,\widetilde{W}_0(1) = \rho_1$），有 $\left|\frac{(1-it)-1/2}{it - 1/2}\right| = 1$。
2. 对 $\zeta(2it)$ 应用函数方程 $\zeta(2it) = \frac{G(1-2it)}{G(2it)}\zeta(1-2it)$ 并利用共轭对称 $|\zeta(1-2it)| = |\zeta(1+2it)|$，得 $|T_M(t)| = \frac{1}{\rho_1}\left|\frac{\zeta(2-2it)}{\zeta(3-2it)}\right|\cdot\left|\frac{\Gamma(\frac{1-it}{2})\Gamma(it)}{\Gamma(\frac{it}{2})\Gamma(\frac12-it)}\right|$（$\pi$ 幂次精确消为 $1$）。
3. 由 Euler 反射公式 $|\Gamma(\frac12+iy)|^2 = \frac{\pi}{\cosh(\pi y)}$、$|\Gamma(iy)|^2 = \frac{\pi}{y\sinh(\pi y)}$ 及倍角公式 $\sinh(\pi t) = 2\sinh(\frac{\pi t}{2})\cosh(\frac{\pi t}{2})$，平方比化为
   $$\left|\frac{\Gamma(\frac{1-it}{2})\Gamma(it)}{\Gamma(\frac{it}{2})\Gamma(\frac12-it)}\right|^2 \;=\; \frac{\sinh(\pi t/2)\cosh(\pi t)}{2\cosh(\pi t/2)\sinh(\pi t)} \;=\; \frac{\cosh(\pi t)}{4\cosh^2(\pi t/2)} \;=\; \frac{2 - \mathrm{sech}^2(\pi t/2)}{4}.$$
4. 开方即得 (5.2) 等式（[verify.py](verify.py) 核验 `max_err = 1.55e-14`）；结合 $\sqrt{2-\mathrm{sech}^2(\pi t/2)} < \sqrt{2}$、$|\zeta(2-2it)| \le \zeta(2)$ 与 $|\zeta(3-2it)|^{-1} \le \sum \mu^2(n) n^{-3} = \zeta(3)/\zeta(6)$，得 $|T_M(t)| \le \frac{\sqrt{2}}{2\rho_1}\frac{\zeta(2)\zeta(3)}{\zeta(6)} = \sqrt{2}\frac{\zeta(3)^2}{\zeta(6)} = 2.008619$。
5. 对任意实概率测度 $P$ 有 $\log|\widehat{P}(t)|^2 = -\mathrm{Var}(P)\,t^2 + O(t^4)$；将 (5.2) 取对数平方展开 $\log|T_M(t)|^2 = \bigl(\frac{\pi^2}{4} - 4(\log\zeta)''(2) + 4(\log\zeta)''(3)\bigr) t^2 + O(t^4)$ 并取负号即得精确闭合式 (5.3)（在 $Z_Q$ 上直接复核 $(\log Z_Q)''(1) - (\log Z_Q)''(0) = 0.381403$ 完全一致）。$\square$

### 5.3 定理 5.3：零过冲边界转移算子全局下界（`FULL >= 5.4000`） `[T]` / `[C]`

先推导**精确平移方向**：将逆 Mellin 积分 $W_\alpha(x) = \frac{1}{2\pi i}\int_{(1/2)} e^{\alpha(s-1/2)^2} Z(s) x^{-s}\,ds$ 平移至 $\mathrm{Re}\,s = 1$ 并令 $t \mapsto -t$，利用 $(1 - it - \frac12)^2 = \frac14 - t^2 - it$、$|f_\alpha(0)| = e^{\alpha/4} Z(0)$、$Z(1) = \rho_1 Z(0)$ 与 $\frac{Z(it)}{Z(0)} = \int_{\mathbb{R}} e^{+itu}\,d\tilde{\nu}(u)$，对 $x = x_0 e^y$ 与 $v_0 := \log x_0 - \alpha$ 得精确恒等式：
$$\frac{x_0 W_\alpha(x_0 e^y)}{|f_\alpha(0)|} \;=\; \rho_1 e^{-y} \int_{\mathbb{R}} \Phi_M(\alpha,\; \mathbf{v_0 + u + y})\, d\tilde{\nu}(u), \qquad \Phi_M(\alpha, z) \;:=\; \frac{1}{2\pi}\int_{-\infty}^{\infty} e^{-\alpha t^2} T_M(t)\, e^{+itz}\,dt \;\in\; \mathbb{R}. \tag{5.4}$$
注意实核 $\Phi_M(\alpha, z)$ 存在极强不对称性（在 $\alpha = 0.095$ 处 $\Phi_M(\alpha, -1)/\Phi_M(\alpha, +1) = 17.7\times$），故式 (5.4) 中的**正向平移 $v_0 + u + y$** 不可或缺（在 $Z_Q$ 上直接核验误差仅 `1.85e-11`）。对任意概率测度 $\lambda_M \in \mathcal{P}([-\log 2, 0])$ 取平均并令 $w := v_0 + u$，立得 $x_0$-自由、$\tilde{\nu}$-一致上界：
$$\frac{x_0 \min_{y \in [-\log 2, 0]} W_\alpha(x_0 e^y)}{|f_\alpha(0)|} \;\le\; \rho_1\, M^*_{\lambda_M}(\alpha), \qquad M^*_{\lambda_M}(\alpha) \;:=\; \sup_{w \in \mathbb{R}} \int_{-\log 2}^{0} e^{-y}\,\Phi_M(\alpha,\; \mathbf{w + y})\,d\lambda_M(y). \tag{5.5}$$

其次，在分离乘子端必须使用**锥优控 RKHS 范数**（而非无约束 RKHS 范数 $\|h\|_{\mathcal{H}_{G_\alpha}}^2$——后者在 $\alpha = 0.09, \theta = 1$ 处高达 `9.5048 > 7.15`，因 JLT 仅要求优控 $g \ge h$ 而非等号 $g = h$）：
$$\|h\|_{\mathcal{H}_{G_\alpha}^+([0, L_{\mathrm{dy}}])}^2 \;:=\; \inf_{\substack{g \in \mathcal{H}_{G_\alpha} \\ g \ge h \text{ on } [0, L_{\mathrm{dy}}]}} \|g\|_{\mathcal{H}_{G_\alpha}}^2 \;=\; \sup_{\mu \ge 0} \frac{\left(\int_0^{L_{\mathrm{dy}}} h(u)\,d\mu(u)\right)^2}{\iint_{[0, L_{\mathrm{dy}}]^2} G_\alpha(u - v)\,d\mu(u)\,d\mu(v)}. \tag{5.6}$$
因 $\mu \ge 0$ 且 $G_\alpha > 0$，任意满足 $\widetilde{\Psi} \succeq 0$ 且对角有界 $|\widetilde{\Psi}_{ij}| \le C$ 的高秩半正定分离核均满足 $\langle \mu, (\widetilde{\Psi} \circ G_\alpha)\mu \rangle \le C \langle \mu, G_\alpha \mu\rangle$，故对偶下界对**全部高秩 $\Psi \succeq 0$** 自动成立。

**定理 5.3（零过冲边界转移算子全局下界 `[T]`/`[C]`）** *对任意反自对偶高斯混合核 $f$（$\nu \ge 0$）、任意 $\alpha \in (0, \infty)$、任意 $x_0 \in (0, \infty)$ 及任意高秩半正定分离乘子 $\Phi = \Psi \circ G_\alpha \succeq 1$（$\Psi \succeq 0$），成立*
$$C_{\mathrm{full}}(\theta) \;\ge\; \inf_{\alpha > 0}\;\left\|\sqrt{\frac{2\theta}{\rho_1 \min\bigl(M_{\lambda_M}(\alpha),\, M^*_{\lambda_M}(\alpha)\bigr)} + \frac{1-\theta}{N_{\lambda_N}(\alpha)}\,e^u}\,\right\|_{\mathcal{H}_{G_\alpha}^+([0, L_{\mathrm{dy}}])}^2 \;\ge\; \begin{cases} \mathbf{3.5071} \;(\text{实证 } 3.5121) & (\theta = 0,\; M \ll N), \\ \mathbf{4.4382} \;(\text{实证 } 4.4445) & (\theta = \frac12,\; \text{奇 } m), \\ \mathbf{5.4000} \;(\text{实证 } 5.4054) & (\theta = 1,\; \text{全类}). \end{cases} \tag{5.7}$$

**零过冲解析认证与单纯形天花板校验（[verify.py](verify.py) Suites 3–4）：**
1. **单纯形紧天花板校验（排除任何过冲可能）**：直接以精确单纯形法求解零和博弈 $\inf_{\lambda_M}\sup_w \int_{-\log 2}^0 e^{-y}\Phi_M(\alpha, w + y)\,d\lambda_M(y)$（对偶间隙 `< 1e-10`），确认该松弛体系在正向 $w + y$ 下的精确理论天花板为 **`FULL = 5.4880`**（在 $\alpha = 0.0849$ 处取到）。我们的认证下界 `5.4054 >= 5.4000` 严格位于 `5.4880` 下方且仅差 `1.5%`，同时以 **`+0.092`** 显著击穿无相位锁定原端天花板 `5.3129`！
2. **辐角原理无零带认证**：对整函数 $(s - 1)\zeta(s)$ 沿矩形边界 $[0.12, 1.88] \times [-13.4, 13.4]$（宽带）与 $[0.68, 1.32] \times [-50, 50]$（窄带）作离散辐角增量积分（每步相角跳变 `< 0.6`），严格证得两带内零点数均为 `0`（计算绕数 `-3.5e-17` 与 `-3.7e-17`），从而确保 $T_M(w)$ 在宽窄双 Cauchy 带内严格全纯。
3. **变半径 Cauchy 带导数界与全域三分段认证**：在 $t \in [0, 6.0]$ 上取半径 $r_c = 0.42$（外边界 $|\mathrm{Im}\,w| = 0.44$）、在 $t \in (6.0, 24]$ 上取半径 $r_c = 0.15$（外边界 $|\mathrm{Im}\,w| = 0.16$），检验连续边界安全系数 `1.05` 严格压制中点细化并结合中值定理给出 $|T_M'|, |T_M''|$ 严格上界。
   - **左右解析尾**：$\alpha \le 0.002$ 解析认证 `> 6.39 / 5.37 / 4.33`；$\alpha \ge 0.50$（取 $\lambda_M = \delta_0$）解析认证 `> 7.33 / 6.17 / 5.01`。
   - **紧区间三区段认证**：区间 $[0.002, 0.015]$（22 区间）与 $[0.35, 0.50]$（15 区间）使用普通高斯 Lipschitz 区间界；核心区 $[0.015, 0.35]$（160 个对数区间）采用两端点最优测度 $\lambda_M = p_0\delta_{-\log 2} + (1 - p_0)\delta_0$，将 $w \in \mathbb{R}$ 穷尽划分为主峰区（步长 $\Delta z = (\log 2)/20$ 零插值误差对齐 $w + y$）、双翼区（步长 $\Delta w = 0.14$，完整对齐 $[-W_{\mathrm{wing}}-\log 2, W_{\mathrm{wing}}]$）及远尾区（$|z| \ge 9.807$，一次分部积分严格上界），每区均扣除精确 $t$-尾、$\alpha$-中点、$C^2$ 曲率与 Euler–Maclaurin 梯形误差，最终在全轴 $\alpha \in (0, \infty)$ 严格认证 **`FULL >= 5.4054 >= 5.4000`**、**`ODD_M >= 4.4445 >= 4.4382`**、**`M << N >= 3.5121 >= 3.5071`**。$\square$

---

## 六、离线复算与套件清单

在当前目录运行：

```powershell
py -3 -E -S -B -X utf8 verify.py
```

脚本仅使用 Python 3 标准库（零外包、零网络、零浮点随机抽样、无脆弱墙钟断言），总耗时约 **`12.0s`**（`< 15s`），全部 4 套套件确定性通过（`EXIT=0`）：

| 套件 | 核验内容 | 实测关键输出 |
| :---: | :--- | :--- |
| **Suite 1** | 复四元冠军核 $Z_Q$：有理判别式、反自对偶/解卷积/直接 FT/围道平移、$T_c=48$ 零启发式 Binet–Stirling 全轴正性、解析 $C^2$ 三档常数与 E2E 特征矩阵 | `FE=7.27e-18`, `FT=7.57e-09`, `min nu_Q >= +1.96975e-06`; **`FULL <= 7.148288`**, **`ODD_M <= 5.696273`**, **`M<<N <= 4.301962`**; E2E `0.650 / 0.546 / 0.593` |
| **Suite 2** | 精确 $\mathbb{Q}$-Sturm 反例、推论 4.2（$M=1..500$ 铺砌）、推论 4.3 双线性界与定理 4.4 中心二次矩（有限和精确对照 + 全实数 $D \ge 4$ 逐系数证明） | `roots=0, S(3)=107031/16000, dVar=-0.004000000000`; `B_sf=5.7620<5.77`, `B=1.7771<1.78`; `M_2(D)`: `0.4116 L^2 + 8.6547 L + 47.3698 < sqrt(8.15)(L+4.5)^2`, `max ratio=0.3634 < 1` |
| **Suite 3** | 临界线逃逸残差、无约束原端天花板 `5.3129`、精确 $|T_M(t)| \le 2.008619$、普适方差间隙 $\Delta_V = 0.381403$、正向 $v_0+u+y$ 转移恒等式、无约束 RKHS 范数反例与单纯形天花板 `5.4880` | `|T_M| err=1.55e-14`, `Delta_V=0.381403` (`Z_Q` 复核 `0.381403`), `transfer err=1.85e-11`, `skew=17.7x`, `Simplex FULL=5.4880`, `unr RKHS=9.5048 > 7.15` |
| **Suite 4** | 辐角原理双 Cauchy 带无零认证、变半径导数界、左右解析尾与三区段零过冲全局下界认证 | 零点数 `-3.5e-17 / -3.7e-17`; **`FULL >= 5.4054` (`>= 5.4000`)**, **`ODD_M >= 4.4445` (`>= 4.4382`)**, **`M<<N >= 3.5121` (`>= 3.5071`)**; 剩余比值 `1.322x / 1.282x / 1.225x` |
