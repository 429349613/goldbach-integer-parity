# $6/11$ 七引擎障碍与双向尖点对 Kuznetsov 定理（SV-94 第一篇）

2026-12-26 · mars102574-max · [专题总览](README.md) · [双边 HB 三分解与条件权 8 $8/7$](20261226-mars102574-max-双边HB三分解破CoreI十成与条件权8八分之七.md) · [独立敌对反审](20261226-mars102574-max-独立敌对反审记录.md) · [复算脚本](verify.py)

> **口径隔离与诚实声明。**
> 1. **整数二元哥德巴赫 $1+1$ 尚未证明，逐偶数 $w_- = 1 - \lambda \otimes \lambda$ 奇偶壁垒未打破。**
> 2. **Tier I-B（100% 已发表同行评审 $\mathrm{GL}_2$，零猜想）：** 本文 §1.1–1.2 与 §2 全部处于无条件已发表 $\mathrm{GL}_2$ 口径（仅使用 Deshouillers–Iwaniec 1982 定理 1–2、Iwaniec 2002 定理 9.3、Atkin–Lehner 1970 / Atkin–Li 1978、Deligne 1974、Kim–Sarnak 2003 $\theta_{\mathrm{KS}} = 7/64$、Blomer–Milićević 2015 / Young 2019，以及 [SV-91](../20261226-mars102574-max-双边Vaughan破十三分之七至十一分之六与预分解CoreI/20261226-mars102574-max-Kuznetsov旧形式Gram逆与十一分之六推进.md) 引理 2.1–2.4 与定理 2.5）。无条件对角阈值牢守 $\alpha^* = 6/11$。
> 3. **严格隔离的条件谱桥（仅 §1.3）：** §1.3 中的六次矩界 $\kappa_6$ 与扭转二次矩界 $\kappa_{\mathrm{tw}}$ 属于未证谱假设，仅用于精确定位跨越 $6/11$ 的最小缺失输入，绝不混入无条件定理。

---

## 1. Heath-Brown $K=3$ 对角归约与 $6/11$ 接缝处七类解析引擎审计

### 1.1 命题 1.1：Heath-Brown $K=3$ 在 $[6/11, 505/896)$ 上的精确结构归约

在对角线 $u = v = \alpha \ge 6/11$ 上，记 $h = 2\alpha - 1$，$T(\alpha) = 1 - \frac{3}{2}\alpha$。由 [SV-91 定理 2.5](../20261226-mars102574-max-双边Vaughan破十三分之七至十一分之六与预分解CoreI/20261226-mars102574-max-Kuznetsov旧形式Gram逆与十一分之六推进.md)（Tier I-B，100% 已发表 $\mathrm{GL}_2$），开放 Type II 区间 $(h, \mathrm{hi}(\alpha))$（连同其反射 $(\alpha - \mathrm{hi}(\alpha), \alpha - h)$）的上端点为
$$
\mathrm{hi}(\alpha) = \max\!\bigl(\mathrm{hi}_{I_{\mathrm{H4}}}(\alpha),\, \mathrm{hi}_{I_{\mathrm{H2}}}(\alpha)\bigr) = \begin{cases}
1 - \frac{4}{3}\alpha, & \alpha \in [6/11,\, 71/128],\\[4pt]
\frac{121}{192} - \frac{2}{3}\alpha, & \alpha \in [71/128,\, 73/128],\\[4pt]
\frac{105}{128} - \alpha, & \alpha \in [73/128,\, 233/384).
\end{cases}
$$
解不等式 $2h < \mathrm{hi}(\alpha)$ 得精确阈值：
- **Tier I-B0（纯 $I_{\mathrm{H4}}$，零 $\theta_{\mathrm{KS}}$）：** $4\alpha - 2 < 1 - \frac{4}{3}\alpha \iff \alpha < \mathbf{\frac{9}{16} = 0.5625}$；
- **Tier I-B（$I_{\mathrm{H4}} \cup I_{\mathrm{H2}}$）：** $4\alpha - 2 < \frac{121}{192} - \frac{2}{3}\alpha \iff \frac{14}{3}\alpha < \frac{505}{192} \iff \alpha < \mathbf{\frac{505}{896} \approx 0.563616}$。

**命题 1.1（Heath-Brown $K=3$ 越过 $6/11$ 的对角归约）。**
*任取 $\alpha \in [6/11, 505/896)$（Tier I-B）或 $\alpha \in [6/11, 9/16)$（Tier I-B0），对 $a \sim N^\alpha$ 上的 $\mu(a)$ 施用 $K = 3$、$Z = (2U)^{1/3} = (2 N^\alpha)^{1/3}$ 的 Heath-Brown 恒等式：*
$$
\mu(a) = \sum_{j=1}^3 (-1)^{j-1}\binom{3}{j} (\mu_{\le Z}^{*j} * \mathbf 1^{*(j-1)})(a).
$$
*则**每一个**二进块均被 `SV-91` 的 Type I（$d < T(\alpha)$）与 Type II（$(h, \mathrm{hi}(\alpha)) \cup (\alpha - \mathrm{hi}(\alpha), \alpha - h)$）以严格幂次节省覆盖，**唯一例外**是来自 $j = 3$ 的单一 Type-I$_2$（$\tau$-型）块：*
$$
a = d_0 m_1 m_2, \qquad 0 \le \log_N d_0 \le \alpha - 2\mathrm{hi}(\alpha) < h, \qquad \log_N m_1,\, \log_N m_2 \in [\mathrm{hi}(\alpha),\, \alpha - \mathrm{hi}(\alpha)] \text{ 均光滑。}
$$
*在接缝 $\alpha = 6/11$ 处，$\alpha - 2\mathrm{hi}(6/11) = 0$，仅余 $d_0 = N^{o(1)}$ 与 $m_1, m_2 = N^{3/11 + o(1)}$（单侧为非平衡 $(3/11, 3/11, 5/11)$ 的 $\tau_3$ 等差数列问题，双侧为 $\tau_3 \times \tau_3$ 移位卷积）。*

**证明。** 在 $[6/11, 505/896)$ 上严格成立三条不等式（见 [verify.py](verify.py) Suite 1，200 个有理格点与 10,000 次随机敌对 $j=3$ 五元组检验全过）：
$$
2h < \mathrm{hi}(\alpha), \qquad \frac{\alpha}{3} < \mathrm{hi}(\alpha), \qquad h < T(\alpha) \quad (\text{因 } 505/896 < 4/7).
$$
记各因子的对数指数仍为对应字母。
1. **$j = 1$（$\mu_{\le Z}(a)$）：** 因 $a \sim N^\alpha > Z = (2 N^\alpha)^{1/3}$，此项为空。
2. **$j = 2$（$a = x_1 x_2 y_1$，$x_1, x_2 \le \alpha/3$，$y_1$ 光滑）：** 若存在 $x_i > h$，则 $x_i \in (h, \alpha/3] \subset (h, \mathrm{hi}(\alpha))$（Type II）。否则 $x_1, x_2 \le h$，于是 $d_0 := x_1 + x_2 \le 2h < \mathrm{hi}(\alpha)$：若 $d_0 \le h < T(\alpha)$，对光滑变量 $y_1$ 用 Type I；若 $d_0 \in (h, 2h]$，直接落入 Type II。
3. **$j = 3$（$a = x_1 x_2 x_3 y_1 y_2$，$x_i \le \alpha/3$，$y_1, y_2$ 光滑）：**
   - 若任一 $x_i > h$，则 $x_i \in (h, \alpha/3] \subset (h, \mathrm{hi}(\alpha))$（Type II）。故 $x_1, x_2, x_3 \le h$。
   - 若任一两项和 $x_i + x_j > h$，则 $x_i + x_j \in (h, 2h] \subset (h, \mathrm{hi}(\alpha))$（Type II）。故三对两项和均 $\le h$，迫使 $d_0 := x_1 + x_2 + x_3 = \frac{1}{2}\sum_{i<j}(x_i + x_j) \le \frac{3}{2}h < 2h < \mathrm{hi}(\alpha)$。
   - 若 $d_0 > h$，则 $d_0 \in (h, \frac{3}{2}h] \subset (h, \mathrm{hi}(\alpha))$（Type II）。故 $d_0 \le h$。
   - 考察光滑变量 $y_1, y_2$（满足 $d_0 + y_1 + y_2 = \alpha$）：
     * 若 $y_1 \le h$（或 $y_2 \le h$），则 $d_0 + y_1 \le 2h < \mathrm{hi}(\alpha)$：当 $d_0 + y_1 \le h < T(\alpha)$ 时对 $y_2$ 用 Type I，当 $d_0 + y_1 \in (h, 2h]$ 时用 Type II。
     * 若 $y_1 \in (h, \mathrm{hi}(\alpha))$ 或 $y_1 \in (\alpha - \mathrm{hi}(\alpha), \alpha - h)$，直接为 Type II（或反射 Type II）。
     * 若 $y_1 \ge \alpha - h$，则 $d_0 + y_2 = \alpha - y_1 \le h < T(\alpha)$，对 $y_1$ 用 Type I。
   - **唯一存活情形**为 $y_1, y_2 \in [\mathrm{hi}(\alpha), \alpha - \mathrm{hi}(\alpha)]$ 且 $d_0 = \alpha - y_1 - y_2 \le \alpha - 2\mathrm{hi}(\alpha) < h$（因为 $\alpha - 2\mathrm{hi}(\alpha) < h \iff 1 - \alpha < 2\mathrm{hi}(\alpha)$：在 $\alpha \le 71/128$ 时 $2\mathrm{hi}(\alpha) - (1-\alpha) = 1 - \frac{5}{3}\alpha > 0 \iff \alpha < 3/5$；在 $\alpha \in [71/128, 505/896)$ 时 $2\mathrm{hi}(\alpha) - (1-\alpha) = \frac{25}{96} - \frac{1}{3}\alpha > 0 \iff \alpha < 25/32$）。
4. **与 $K = 4$ 对照：** 因 $[6/11, 505/896)$ 上恒有 $3\mathrm{hi}(\alpha) > \alpha$，三个光滑变量不可能同时落入 $[\mathrm{hi}(\alpha), \alpha - \mathrm{hi}(\alpha)]$，因此 $K = 4$ 留下完全相同的双光滑 Type-I$_2$ 块。而在边界 $\alpha = 505/896$ 处，$2h = \mathrm{hi}(\alpha)$，$x_1 = x_2 = h$ 跳过 $(h, \mathrm{hi}(\alpha))$。$\square$

---

### 1.2 $\alpha = 6/11$ 接缝处七类独立解析引擎的诚实审计

在 $\alpha = 6/11$ 处，唯一未覆盖块为非平衡 $\tau_3$ 同余和（$m_1, m_2 \sim N^{3/11}$，$m_3 \sim N^{5/11}$，$q \sim N^{6/11}$，$H_0 = N^{1/11}$）：
$$
\mathcal S_{\mathrm{I}_2} = \sum_{q \sim N^{6/11}} c_q \left(\sum_{m_1 m_2 m_3 \equiv N \pmod q} W_1\!\left(\frac{m_1}{N^{3/11}}\right) W_2\!\left(\frac{m_2}{N^{3/11}}\right) W_3\!\left(\frac{m_3}{N^{5/11}}\right) - \mathrm{MT}\right),
$$
及其双边对应 $\sum_{m_1 m_2 m_3 + n_1 n_2 n_3 = N} W(\cdots)$。以下 **7 类独立解析引擎**在无条件口径下全部于 $\le 6/11$ 遭遇尖锐障碍（逐项核验见 [verify.py](verify.py) Suite 2）：

1. **直接对 $\tau_3 \times \tau_3$ 施用双向尖点对 Kuznetsov（`Attack B1`）：**
   取 $r = m_2 \sim N^{3/11}$，$s = n_1 \sim N^{3/11}$（$m_1, n_2$ 光滑），下文定理 E.1 的基础指数为 $r_0 + s_0 - \frac{1}{2} = \frac{6}{11} - \frac{1}{2} = +\frac{1}{22} > 0$。即便在 $\theta = 0$ 下同样失败（本质对应固定 $(A_1, B_1)$ 的二元移位除数误差 $A_1 B_1 N^{-1/2} = N^{+1/22}$）。
2. **Linnik / Bombieri–Friedlander–Iwaniec 色散 + $\Gamma_0(q_2 q_2')$ Kuznetsov（$I_{\mathrm{H4}}$）：**
   分解 $q = q_1 q_2$，外层对 $(q_1, a)$ 施用 Cauchy–Schwarz、内层对 $(q_2, m_3)$ 展开并经 CRT/互反化为 $S(h N, k; q_1 q_2 q_2') e_{q_2'}(-k \ell \overline{q_2})$，即使对 $a_0 = N$ 其阿基米德相位 $h N / (m_3 q_1 q_2 q_2') \asymp 1$ 仍保持有界。
   - 初等 Weil 色散仅达 $\alpha < 8/15 \approx 0.5333$（在 $6/11$ 处对 $d$ 缺 $1/11$，对 $|\mathcal S|$ 缺 $1/22$）。
   - 对 $\Gamma_0(q_2 q_2')$ 施用 Kuznetsov $I_{\mathrm{H4}}$ 精确复现 `SV-91` 的 $I_{\mathrm{H4}}(\alpha, \alpha)$：基础节省 $D H_0 / (M^{1/2} V^{1/2}) = N^{-1/22}$ 与 $C_4 = H_0^{1/2} = N^{+1/22}$ 恒等抵消。
   - **为何 BFI (1986) $4/7$、Maynard Part II $3/5$、Lichtman $66/107$ 与 Pascadi $5/8$ 不适用于 $a = N$：** 上述结果全部依赖固定/小剩余类 $a = O(1)$，以规避 $S(a h, k; q_1 q_2 q_2')$ 中的大 Hecke 本征值 $\lambda_f(N)$。对 $a$ 一致的 Maynard Part III（*Memoirs AMS* 2025）在可充分分解 / Type-I$_2$ 模上达到 $11/21 \approx 0.5238 < 6/11$（一般素数一致水平为 $1/2 + 1/58$）。
3. **单模 $\mathrm{Kl}_3$ 双线性界与 Burgess 位移界（Friedlander–Iwaniec 1985 / Heath-Brown 1986 / Fouvry–Kowalski–Michel 2015 / Kowalski–Michel–Sawin 2017）：**
   对 $m_1, m_2, m_3 \bmod q$（$q = N^{6/11}$）完全化得对偶长度 $K_1 = q^{1/2}$、$K_2 = q^{1/2}$、$K_3 = H_0 = q^{1/6}$，在 $\sum \mathrm{Kl}_3(N k_1 k_2 k_3; q)$ 中需较平凡界 $K_1 K_2 K_3$ 严格节省超过 $q^{1/6}$。
   - 平衡二次矩 Cauchy–Schwarz（FKM/KMS 双线性 $\mathrm{Kl}_3$）要求 $X Y < q^{7/6}$；此处 $X = K_1 = q^{1/2}$ 与 $Y = K_2 K_3 = q^{2/3}$ 满足 $X Y = q^{7/6}$（在 $\alpha = 6/11$ 处精确打平），直接 Cauchy–Schwarz 仅省 $q^{1/12} < q^{1/6}$。
   - $2r$ 阶矩乘性/加性 Burgess 位移在 $X = q^{1/2}$ 上至多省 $(r - 1)/(4 r^2) \le 1/16$（$r = 2$），即便在 $Y = q^{2/3}$ 上也至多省 $(5r - 3)/(12 r^2) \le 7/48 < 1/6$，全线不足 $1/6$。
4. **模平均 $\mathrm{Kl}_3$ + 对 $(d_0, n)$ 的 Cauchy–Schwarz + 对 $n$ 的 Poisson 求和（`Variant U1`）：**
   在**显式互素条件 $(A, q) = 1$**下（必须要求——例如 $q = 6, A = 2, h = 2$ 时左端 $= 12 \ne 0 =$ 右端！），有精确有限群 Fourier 恒等式（[verify.py](verify.py) Suite 2 在 $q \in \{4, 5, 6, 8, 9, 10, 12, 15, 16, 18\}$ 共 273 组含偶数与非平方自由模情形下核验最大误差 $8.86 \times 10^{-14}$）：
   $$
   \sum_{x \bmod q} \mathrm{Kl}_3(A x; q)\, e_q(h x) = q\, S(1, -A \bar h; q)\, \mathbf 1_{(h, q) = 1} \qquad ((A, q) = 1).
   $$
   尤为值得注意的是零频 $\ell = 0$ 恒为零。但在非对角和 $S_{\mathrm{off}} = \sum_{q_1, q_2 \sim V} c_{q_1} \overline{c_{q_2}} \sum_{\ell \sim L} S(1, -A q_2 \bar\ell; q_1) S(1, -A q_1 \bar\ell; q_2)$（$V = N^\alpha, L = N^{1-\alpha}$）上：
   - Weil 界给出 $d_0 + 4v < 1 + 2u \implies \alpha < 1/2$（在 $\alpha = 6/11$ 处平方亏损 $2\alpha - 1 = 1/11$）。
   - 施用 $q$-van der Corput $AB$ 法：分解 $q_1 = r_1 s_1$（$s_1 \sim N^\rho$），对 $(q_2, r_1)$ 用 Cauchy–Schwarz 并对 $\ell \sim L$ 模 $s_1 s_1' q_2$（尺度 $N^{2\rho + \alpha}$）完全化，在 $|S_{\mathrm{off}}|$ 上至多节省 $\min(\frac{\rho}{2}, \frac{2 - 3\alpha - 2\rho}{4})$；对 $\rho$ 优化得 $\rho^* = \frac{2 - 3\alpha}{4} = \frac{1}{11}$ 与最大节省 $\frac{2 - 3\alpha}{8} = \frac{1}{22}$，恰好仅补回所需亏损 $2\alpha - 1 = \frac{1}{11}$ 的一半。
5. **Dirichlet 特征 / Mellin $L$-函数矩：**
   对 $\frac{N^{1/2}}{V} \sum_{q \sim V} \sum_{\chi \ne \chi_0} |L(1/2 + it_1, \chi) L(1/2 + it_2, \chi) L(1/2 + it_3, \chi)|$ 取绝对值给出 $N^{1/2} V < N \iff V < N^{1/2}$，即使在 GRH / Lindelöf 猜想下亦在 $6/11$ 失效。
6. **`SV-91` 连续 Hölder 优化 + 放大二次矩 + 水平平均谱互反：**
   在 `SV-91` 中令 $S_C$ 于 $L^2$（$1 - \beta_2$）与 $L^4$（$\beta_2$）间插值、$S_K$ 于 $L^2$（$1 - \beta_3$）与 $L^4$（$\beta_3$）间插值，恒等匹配 $|\nu_f(1)|^0$，而在 $\alpha = 6/11$ 处的残余亏损为
   $$
   \mathrm{Loss}(\beta_2, \beta_3) = \left(1 - \frac{\beta_2 + \beta_3}{2}\right)\frac{7}{64} + \frac{\beta_2}{22} \ge \mathrm{Loss}(\beta_2, 1) = (1 - \beta_2)\frac{7}{128} + \beta_2\frac{1}{22} \ge \frac{1}{22}.
   $$
   故 $\max(I_{\mathrm{H4}}, I_{\mathrm{H2}})$ 在全体 $p_3 \le 4$ 中已达全局最优。$\Gamma_0(m)$ 上的水平平均四次矩谱互反则卡在 $A / R = N^{5/11}$。
7. **DFI $\delta$-方法与 $\tau_3 \times \tau_2$ 移位卷积：**
   DFI $\delta$-方法（$Q \ge N^{1/2}$）经三维 Poisson 给出 $q S(1, -\bar a k_1 k_2 k_3; q)$，平凡 $a$-和为 $Q^{3/2}$，总尺度 $Q^{5/2} \ge N^{5/4} \gg N$。固定 $n_1 \sim N^{3/11}$ 后的 $\tau_3 \times \tau_2$ 移位卷积模长为 $B_1 n_2 = N^{6/11} > N^{1/2}$。

---

### 1.3 严格隔离：跨过 $\alpha = 6/11$ 的两条精确条件谱桥

> **严格隔离提示：** 本小节两条谱桥分别依赖未证的 $L$-函数六次矩界 $\kappa_6 < 1/6$ 与一致扭转二次矩界 $\kappa_{\mathrm{tw}} < 1/6$，不构成无条件进展。

在 [SV-91 §1.1–1.2](../20261226-mars102574-max-双边Vaughan破十三分之七至十一分之六与预分解CoreI/20261226-mars102574-max-Kuznetsov旧形式Gram逆与十一分之六推进.md) 中，外层对 $(m, q)$ 的 Cauchy–Schwarz 丢弃 $\beta_m$ 与 $c_q$ 后，作为 $q$ 的对偶和，$\Gamma_0(r_1)$（$r_1 = r / L \mid D^2 = N^{2d}$，对角线 $u = v = \alpha$ 上 $K_1 = N^{\alpha - d}\cdot N^{2d}/N^\alpha = D = N^d$）上的 $K$-和 $S_K(f)$ **天然就是光滑和**（即使对任意一般 Type II 序列也成立，并不依赖命题 1.1 中 $m_2$ 的光滑性！）。经 Mellin 反演即得 $S_K(f) = \nu_f(1) K_1^{1/2} L(1/2 + it, f)$，由此导出两条跨过 $6/11$ 的精确条件谱桥（一般 $d \ge 1/4$ 推导见 Suite 2）：

- **条件谱桥 1（$\Gamma_0(r_1)$ 上 $L(1/2 + it, f)$ 的六次矩）：**
  设 $\sum_{f \in \mathcal B^*(r_1)} \omega_f |L(1/2 + it, f)|^6 \ll_\varepsilon (1 + |t|)^C r_1^{\kappa_6 + \varepsilon}$，其中调和权 $\omega_f = |\nu_f(1)|^2 / \cosh(\pi t_f)$。以指数 $(1/2, 1/6, 1/6, 1/6)$ 施用四因子 Hölder 不等式于
  $$
  |\nu_f(1)|^{-1} |\nu_f(A)| \cdot |S_C|^{1/3} \cdot |S_C|^{2/3} \cdot |S_K|
  = (|\nu_f(A)|^2)^{1/2} (|S_C|^2)^{1/6} (|\nu_f(1)|^{-2} |S_C|^4)^{1/6} (|\nu_f(1)|^{-4} |S_K|^6)^{1/6},
  $$
  则 $|\nu_f(1)|$ 幂次精确匹配（$0 + 0 - \frac{1}{3} - \frac{2}{3} = -1$），第四因子为 $|\nu_f(1)|^{-4} |S_K|^6 = |\nu_f(1)|^2 K_1^3 |L(1/2 + it, f)|^6$，旧形式水平因子为
  $$
  L^{-1} L^{1/2 + 1/6 + 1/6} (r / L)^{\kappa_6 / 6} = r^{\kappa_6 / 6} \cdot \mathbf{L^{-1/6 - \kappa_6 / 6}}
  $$
  （严格优于 $L^0$！），且 $g$-级数按 $g^{-3/2 - \kappa_6/6}$ 绝对收敛。对角线 $u = v = \alpha$ 上一般 $d \ge 1/4$ 的 Type II 上端点为
  $$
  \mathrm{hi}_{\mathrm{B1}}(\alpha) = \frac{8 - 10\alpha}{9 + 2\kappa_6}, \qquad \mathrm{hi}_{\mathrm{B1}}(\alpha) > \frac{\alpha}{2} \iff \alpha < \frac{16}{29 + 2\kappa_6}.
  $$
  * **只要 $\kappa_6 < 1/6$ 即无条件打破 $6/11$！** 在 $\kappa_6 = 0$（Lindelöf / 六次矩猜想）下覆盖整条对角线直至 **$\alpha < 16/29 \approx 0.551724$**。
  * 当前已发表的一般水平 $\mathrm{GL}_2$ Maass 形式次凸界为 Burgess 型 $r_1^{3/16 + \varepsilon}$（Blomer–Harcos 2008 / Michel–Venkatesh 2010），对应 **$\kappa_6 = 3/8$**，给出 $\alpha < \mathbf{64/119 \approx 0.537815} < 6/11$（Weyl 界 $\kappa_6 = 1/3$ 目前仅在水平方向上对 Dirichlet $L$-函数获证，Petrow–Young 2020/2023）；而 Hecke 立方仅给 $\kappa_6 = 1/2$（$\alpha < 8/15$）。

- **条件谱桥 2（$\Gamma_0(r_1)$ 上一致扭转二次矩）：**
  设对所有 $A \le N$ 一致成立 $\sum_{f \in \mathcal B^*(r_1)} \omega_f |\lambda_f(A)|^2 |L(1/2 + it, f)|^2 \ll_\varepsilon (1 + |t|)^C r_1^{\kappa_{\mathrm{tw}} + \varepsilon}$。对 $|S_C|^2$ 施用 Cauchy–Schwarz 与 DI82 定理 2（彻底消去四次矩 $C_4$！），得一般 $d \ge 1/4$ 的 Type II 上端点
  $$
  \mathrm{hi}_{\mathrm{B2}}(\alpha) = \frac{2 - 2\alpha}{3 + 2\kappa_{\mathrm{tw}}}, \qquad \mathrm{hi}_{\mathrm{B2}}(\alpha) > \frac{\alpha}{2} \iff \alpha < \frac{4}{7 + 2\kappa_{\mathrm{tw}}}.
  $$
  * **只要 $\kappa_{\mathrm{tw}} < 1/6$ 即打破 $6/11$！** 在 $\kappa_{\mathrm{tw}} = 0$ 下覆盖整条对角线直至 $\alpha < 4/7$。

---

## 2. Poisson 前坏素数截断（引理 2.0）与双向尖点对 Kuznetsov 定理（`Attack B1`）

尽管对角接缝 $6/11$ 抵御了 `Attack B1`（因 $r_0 + s_0 = 6/11 > 1/2$），但在**非对角 Type-I $\times$ Type-I 区域**（$x < y$，侧 1 有 $d_1 \le N^h$，侧 2 有光滑因子 $c \sim N^{y - s_0}$）中，可以做到 $r_0 + s_0 < 1/2$！以下严格拆分**Poisson 求和前**的坏素数互素剥离（引理 2.0）与**Poisson 求和后**的双向谱估计（定理 E.1）。

### 2.1 引理 2.0（双边 Vaughan V2 与权 8 模形式 M3 的 Poisson 前序贯坏素数截断）

**引理 2.0（Poisson 前序贯坏素数截断）。**
*固定任意小参数 $\rho > 0$。*
1. **（双边 Vaughan V2）：** *在 [SV-89 V2](../20261226-429349613-双边Vaughan联合模倒数能量与权8模形式及ASDA零污染恒等式/20261226-429349613-双边Vaughan分解与联合模估计.md) 步骤 1 通过 $r_0 \mid \operatorname{rad}(N)$（$r_0 \le N^\rho$）消除 $(m_3 n_3, N) = 1$ 后，考虑 $r_0$-约化物理双边 Type-I $\times$ Type-I 和（$N' = N / r_0$，$U = R M_1 = N^x$，$V = S C = N^y$）：*
   $$
   S_{r_0} = \sum_{\substack{r \sim R,\, s \sim S \\ (r, s) = 1,\, (r s, N) = 1}} \alpha_r \beta_s \sum_{\substack{m_1 \sim M_1,\, c \sim C \\ (r m_1, s c) = 1,\, (m_1 c, N) = 1}} W_1\!\left(\frac{m_1}{M_1}\right) W_2\!\left(\frac{c}{C}\right) \sum_{r m_1 m_3' + s c n_3' = N'} \Phi\!\left(\frac{s c n_3'}{N'}\right),
   $$
   *以及相应的零频主项 $M_{r_0}$。在施用 Poisson 求和**之前**按序贯方式展开：第一步保持 $\mathbf 1_{(c, N) = 1}$ 不动，展开 $\mathbf 1_{(m_1, N) = 1} = \sum_{u_1 \mid (m_1, \operatorname{rad}(N)),\, u_1 \le N^\rho} \mu(u_1) + \sum_{u_1 > N^\rho} \mu(u_1)$；第二步对每个 $u_1 \le N^\rho$ 展开 $\mathbf 1_{(c, N) = 1} = \sum_{v_1 \mid (c, \operatorname{rad}(N)),\, v_1 \le N^\rho} \mu(v_1) + \sum_{v_1 > N^\rho} \mu(v_1)$。则物理尾项与主项截断尾项（$u_1 > N^\rho$ 或 $v_1 > N^\rho$）的总贡献至多为 $O_\varepsilon(N^{1 - \rho + 2\varepsilon})$，对一切偶数 $N$（含 $N = 2^k$ 与素数阶乘）一致成立。对每组存活的 $u_1, v_1 \le N^\rho$（自动满足 $(u_1, v_1) = (u_1, s) = (v_1, r) = 1$），记 $m_1 = u_1 m_1'$、$c = v_1 c'$、$r' := r u_1$、$s' := s v_1$，再对 $m_3' \bmod s' c'$ 施用 V2 步骤 2 Poisson 求和，即得不含任何 $(m_1' c', N) = 1$ 约束的干净后-Poisson 指数和（仅保留 $(r' m_1', s' c') = 1$），且 $(r', s') = 1$，$g_0 := (r' s', N') \mid u_1 v_1 \le N^{2\rho}$ 为**无平方因子整数**并满足 $(g_0, r' s' / g_0) = 1$。*
2. **（权 8 模形式 M3）：** *在 [SV-89 M3](../20261226-429349613-双边Vaughan联合模倒数能量与权8模形式及ASDA零污染恒等式/20261226-429349613-权8模形式与极值因子对偶尾和.md) 步骤 2 固定短因子 $a, c, i, j, c_1, c_2 \le N^\rho$（$Z' = N / [c_1, c_2]$，$X' = t_1 m_0$，$Y' = t_2 n_0$，$(X', Y') = 1$，$(X' Y', Z') = 1$）之后，光滑因子 $m_1 \mid m_0$ 与 $c \mid n_0$ 上残留的互素条件为 $(m_1, F_1) = 1$ 与 $(c, F_2) = 1$，其中 $F_\ell := \operatorname{rad}(r_\ell (N / c_\ell)) \mid \operatorname{rad}(N)$，而 $(r, F_1) = (s, F_2) = 1$ 与 $(r s, Z') = 1$ 自动成立。在 M2 Poisson 求和之前对 $K - E$ 施用完全相同的序贯 Möbius 截断（$u_1 \mid F_1, v_1 \mid F_2$，$u_1, v_1 \le N^\rho$），物理项与 $E$-主项尾项总贡献至多 $O_\varepsilon(N^{7 - \rho + 2\varepsilon})$，并同样得到 $(r', s') = 1$ 及无平方因子 $g_0 := (r' s', Z') \mid u_1 v_1 \le N^{2\rho}$ 满足 $(g_0, r' s' / g_0) = 1$。*

**证明。** 在 $S_{r_0}$ 中，任一满足 $u_1 \mid m_1$ 且 $u_1 > N^\rho$ 的和项均有 $u_1 \mid (r m_1 m_3') = n < N'$，故 $u_1 > N^\rho$ 物理尾项平凡受控于
$$
\sum_{\substack{u_1 \mid \operatorname{rad}(N) \\ u_1 > N^\rho}} \sum_{\substack{n < N' \\ u_1 \mid n}} \tau_4(n)\tau_4(N' - n) N^\varepsilon \ll_\varepsilon \tau(N) N^{1 - \rho + \varepsilon} \ll_\varepsilon N^{1 - \rho + 2\varepsilon},
$$
该界对包括素数阶乘在内的一切 $N$ 一致成立（因 $\tau(N) \ll_\varepsilon N^\varepsilon$）。其次，对 $u_1 \le N^\rho$，每个正整数 $m_1$ 至多有 $\tau(m_1) \ll_\varepsilon N^\varepsilon$ 个因子 $u_1 \mid m_1$，从而 $v_1 > N^\rho$ 物理尾项（此时 $v_1 \mid s c n_3' = N' - n$）服从完全相同的 $O_\varepsilon(N^{1 - \rho + 2\varepsilon})$ 界。对应 $j = 0$ 主项尾项满足 $\sum_{u_1 > N^\rho}\sum_{v_1} \frac{N'}{u_1 v_1} N^\varepsilon \ll_\varepsilon \tau(N)^2 N^{1 - \rho + \varepsilon} \ll_\varepsilon N^{1 - \rho + 2\varepsilon}$。对权 8 M3，在 $K$ 中（乘以 $N^6 L^2$）与在 $E$ 中（用 `SV-89` M3 步骤 2 的 $\sum_{u < N, d \mid u i} 1/(u i) \le (1 + L)/d$）的同类计数给出 $O_\varepsilon(N^{7 - \rho + 2\varepsilon})$。最后，由 $\mu(u_1)\mu(v_1) \ne 0$、$(u_1, v_1) = 1$ 及 $(r s, N) = 1$（权 8 为 $(r s, Z') = 1$ 且 $(r, F_1) = (s, F_2) = 1$），可知 $u_1 v_1$ 无平方因子且与 $r s$ 互素，因而每个素因子 $p \mid g_0$ 必**恰好一次整除** $r' s' = r s u_1 v_1$（$p \parallel r' s'$），即便 $2^{1000} \mid N$ 亦然（见 [verify.py](verify.py) Suite 3c）。$\square$

---

### 2.2 主定理 E.1（后-Poisson 双向尖点对 Kuznetsov `Attack B1`）

经引理 2.0 约化后，考察不含任何 $(m_1' c', N) = 1$ 限制的干净后-Poisson 指数和：
$$
\mathcal B_{\mathrm{I}\times\mathrm{I}}' = \sum_{|j| \sim H_0} \nu_j \sum_{\substack{r' \sim R',\, s' \sim S' \\ (r', s') = 1}} \alpha_{r'} \beta_{s'} \sum_{\substack{m_1' \sim M_1',\, c' \sim C' \\ (r' m_1',\, s' c') = 1}} W_1\!\left(\frac{m_1'}{M_1'}\right) W_2\!\left(\frac{c'}{C'}\right) e_{s' c'}(A j \overline{r' m_1'}),
$$
其中 $U = R' M_1' = N^x$，$V = S' C' = N^y$（$0 < x \le y < 1$，$h = x + y - 1 \ge 0$），$H_0 \le \lambda H_*$，$H_* = U V / A = N^h$（$1 \le A \le N$），$r_0 := \log_N R'$，$s_0 := \log_N S'$，$W_1, W_2 \in C_c^\infty([1/2, 4])$ 满足 $\|W_i^{(k)}\|_\infty \ll_k N^{k \eta_0}$，$\nu_j, \alpha_{r'}, \beta_{s'}$ 具约数界，且 **$(r' s', A) = g_0 \le N^{2\rho}$ 无平方因子并满足 $(g_0, r' s' / g_0) = 1$**。

**定理 E.1（双向尖点对 Kuznetsov $I_{\mathrm{H4}}$，100% 已发表 $\mathrm{GL}_2$）。**
*定义正向与反向 $I_{\mathrm{H4}}$ 指数：*
$$
E_{\mathrm{H4}}^{\mathrm{fwd}} := \begin{cases}
\bigl(r_0 + s_0 - \tfrac{1}{2}\bigr) + \tfrac{1}{2}\bigl(\tfrac{1}{2} - r_0 - s_0\bigr)_+ + \tfrac{1}{4}(2h - r_0 - s_0)_+ + \tfrac{1}{4}\bigl(2(y - x) + r_0 - s_0\bigr)_+, & y - x + r_0 > 0,\\
x - 1, & y - x + r_0 \le 0,
\end{cases}
$$
$$
E_{\mathrm{H4}}^{\mathrm{rev}} := \begin{cases}
\bigl(r_0 + s_0 - \tfrac{1}{2}\bigr) + \tfrac{1}{2}\bigl(\tfrac{1}{2} - r_0 - s_0\bigr)_+ + \tfrac{1}{4}(2h - r_0 - s_0)_+ + \tfrac{1}{4}\bigl(-(2(y - x) + r_0 - s_0)\bigr)_+, & x - y + s_0 > 0,\\
y - 1, & x - y + s_0 \le 0.
\end{cases}
$$
*则对任意固定 $\delta_0 > 0$，只要*
$$
r_0 + s_0 \le \min\!\left(\frac{1}{2},\, 1 - 2h\right) - \delta_0
\qquad \Bigl(\text{当 } h < \frac{1}{4} \text{ 时即 } \frac{1}{2} - \delta_0\Bigr),
$$
*就成立精确尖锐不等式 **$\min(E_{\mathrm{H4}}^{\mathrm{fwd}}, E_{\mathrm{H4}}^{\mathrm{rev}}) \le -\frac{1}{4}\delta_0 < 0$**（见 [verify.py](verify.py) Suite 3d 在 $0 \le h < 1/2$ 上的 8,451 点核验）。取 $\rho, \eta_0, \sigma \ll \delta_0$，则无条件（仅用 DI82 定理 1–2、Iwaniec 定理 9.3、Atkin–Lehner 1970 / Atkin–Li 1978、Deligne、Kim–Sarnak $\theta_{\mathrm{KS}} = 7/64$、Young 2019 / Blomer–Milićević 2015 与 `SV-91` 引理 2.1–2.4）：*
1. *对双边 Vaughan（$\lambda = N^\sigma$）：* $|\mathcal B_{\mathrm{I}\times\mathrm{I}}'| \ll_\varepsilon U V N^{-\delta_0 / 8}$。
2. *对权 8 模形式 M2（在 $|h| \sim \lambda H_*$、$\lambda \ge 1$ 上附权 $\widehat W(h Z' / (X' Y'))$）：* 第 $\lambda$ 层贡献 $\ll_\varepsilon \lambda^{-1} U V N^{-\delta_0 / 8}$（从而 $\sum_{\lambda = 2^j \ge 1} \lambda^{-1} < \infty$ 绝对收敛！）。

---

### 2.3 定理 E.1 的完整逐行证明

#### 步骤 1：双向选择、Poisson 求和与 $k_1 = 0$ Ramanujan 界
选取使 $K_4$ 项恒为零的方向：
- **正向（Forward）：** 若 $2(y - x) + r_0 - s_0 \le 0$，保留 $(m_1', s' c') = 1$ 对 $m_1' \sim M_1'$ 模 $s' c'$ 施用 Poisson 求和；
- **反向（Reverse）：** 若 $2(y - x) + r_0 - s_0 > 0$，先施用互反律 $e_{s' c'}(A j \overline{r' m_1'}) = e_{r' m_1'}(-A j \overline{s' c'})\, e(A j / (r' m_1' s' c'))$，再交换 $(r', M_1', x) \leftrightarrow (s', C', y)$，对 $c' \sim C'$ 模 $r' m_1'$ 施用 Poisson 求和。

以下写出正向推导（反向完全对称，互反相位 $e(A j / (r' m_1' s' c'))$ 导数阶为 $\lambda$，在步骤 6 统一处理）。对 $m_1' \bmod s' c'$ 施用 Poisson 求和得
$$
\sum_{\substack{m_1' \\ (m_1', s' c') = 1}} W_1\!\left(\frac{m_1'}{M_1'}\right) e_{s' c'}(A j \overline{r' m_1'})
= \frac{1}{s' c'} \sum_{k_1 \in \mathbb Z} S(A j \overline{r'}, k_1; s' c') \int_{\mathbb R} W_1\!\left(\frac{u}{M_1'}\right) e\!\left(-\frac{k_1 u}{s' c'}\right) du.
$$
记 $K_1^{(0)} := V / M_1' = N^{y - x + r_0}$。
- **高频尾项：** 反复分部积分截断至 $|k_1| \ll K_1^{(0)} N^{2\eta_0 + \varepsilon}$（若 $K_1^{(0)} \le N^{-\delta_0 / 4}$ 且 $\eta_0 \ll \delta_0$，则全部 $k_1 \ne 0$ 均为 $O_J(N^{-J})$，仅余 $k_1 = 0$！）。
- **零频项（$k_1 = 0$）：** 由 $|S(A j \overline{r'}, 0; s' c')| = |c_{s' c'}(A j)| \le (A j, s' c')$，对 $r', s', c', j$ 求和得 $\frac{M_1'}{V} R' H_0 V N^\varepsilon = H_0 U N^\varepsilon$；除以 $U V$ 得 $\frac{H_0}{V} \ll \frac{U}{A} \ll N^{x - 1 + \rho} \le N^{-1/4}$（因 $H_* = U V / A$ 且 $A \asymp N / r_0$，$r_0 \le N^\rho$；反向同理为 $N^{y - 1 + \rho}$）。

#### 步骤 2：尖点对 Kloosterman 恒等式、四象限分号与二维 $(w_+, w_-)$ 分离
将非零频按 **4 个符号象限** $(\operatorname{sgn}(j), \operatorname{sgn}(k_1)) \in \{\pm\}^2$（同号对应 $J$-Bessel + 全纯 Kuznetsov，异号对应 $K$-Bessel Kuznetsov）及二进壳 $|j| \sim H_0$、$|k_1| \sim K_0$ 拆分。

对固定的 $(r', s')$（$(r', s') = 1$），考察 $\Gamma_0(r' s')$ 的尖点 $\mathfrak a = \infty$（$\sigma_\infty = I$）与 $\mathfrak b = 1 / s'$，取缩放矩阵 $\sigma_{1/s'} = \begin{pmatrix} \sqrt{r'} & 0 \\ s' \sqrt{r'} & 1 / \sqrt{r'} \end{pmatrix} \in \mathrm{SL}_2(\mathbb R)$（宽度 $r'$）。$\sigma_\infty^{-1} \gamma \sigma_{1/s'}$（$\gamma \in \Gamma_0(r' s')$）允许的左下角元恰好为 $c' s' \sqrt{r'}$，其精确条件为 **$(c', r') = 1$ 且对 $(c', s')$ 没有任何限制**，与我们的 $c'$-求和一字不差！模 $r' \cdot (s' c')$ 的 CRT 给出**精确恒等式**（DI82 §1.2；[verify.py](verify.py) Suite 3a 检验 **3,416 组**含非平方自由 $r', s'$、$(c', s') > 1$、$r'=1, s'=1$ 与 $(m, r' s') > 1$ 情形，最大误差 $2.62 \times 10^{-12}$）：
$$
S_{\infty, 1/s'}(k_1, m; c' s' \sqrt{r'}) = e\!\left(\frac{m \overline{s'}}{r'}\right) S(m \overline{r'}, k_1; s' c') \qquad (\forall\, m, k_1 \in \mathbb Z,\ (c', r') = 1).
$$
为把光滑权 $W_2(c'/C')\widehat{W_1}(k_1 M_1' / (s' c'))$ 纯粹表达为 Kuznetsov 变量 $x := \frac{4\pi\sqrt{|A j k_1|}}{c' s' \sqrt{r'}}$ 的函数，仿照 `SV-91` §2 在对数和差坐标 $(w_+, w_-) = (\frac{1}{2}\log\frac{|j k_1|}{H_0 K_0},\, \frac{1}{2}\log\frac{|k_1| H_0}{K_0 |j|})$ 上作**二维 Fourier 分离**：写 $c' / C' = (X_0 / x) e^{w_+}$ 与 $\frac{k_1 M_1'}{s' c'} \propto \frac{x}{X_0} e^{w_-}$，二维 Fourier 反演（$L^1$ 代价 $O(N^{O(\eta_0 + \sigma)})$，被 $N^{-\delta_0 / 8}$ 吸收）产出支于 $x \asymp X_0 := \frac{4\pi\sqrt{A H_0 K_0}}{C' S' \sqrt{R'}} = 4\pi \sqrt{\frac{H_0}{H_*}} \sqrt{\frac{K_0}{K_1^{(0)}}}$、谱截断 $T \asymp N^{\eta_0 + \sigma + \varepsilon}$（双边 Vaughan $\lambda = N^\sigma$）的纯检验函数 $\phi(x)$：
$$
\sum_{\substack{c' \sim C' \\ (c', r') = 1}} \frac{1}{c' s' \sqrt{r'}} S_{\infty, 1/s'}(k_1, A j; c' s' \sqrt{r'})\, \phi\!\left(\frac{4\pi\sqrt{|A j k_1|}}{c' s' \sqrt{r'}}\right),
$$
外层系数为 $M_1' \sqrt{r'} \cdot e(-A j \overline{s'} / r')$（相位 $e(-A j \overline{s'} / r')$ 对固定 $(r', s')$ 仅依赖 $j$，吸收进 $\nu_j$）。

#### 步骤 3：非平方自由 Atkin–Lehner $W_{r_1}$ 旧形式尖点切换引理
在 $\Gamma_0(q)$（$q = r' s'$）的 Maass（及全纯）谱侧，使用 `SV-91` 引理 2.2 的 AR(2) 五对角 Gram 逆 $(G_f^{-1})_{e_1, e_2}$（新形式 $f \in \mathcal B^*(q_1)$，$q_1 \mid q$，$L = q / q_1$，$\sup_f |(G_f^{-1})_{e_1, e_2}| \ll_\varepsilon L^\varepsilon$）展开。分解 $q_1 = r_1 s_1$（$r_1 \mid r', s_1 \mid s'$），$L = L_r L_s$（$L_r = r'/r_1, L_s = s'/s_1$），$e = e_r e_s \mid L$（$e_r \mid L_r, e_s \mid L_s$）。

**引理 2.1（精确 Atkin–Lehner 旧形式尖点切换）。**
*因为 $(r', s') = 1$，必有 $(r_1, s_1) = 1$（即便 $r_1, s_1$ 非平方自由，$r_1 \| q_1$ 仍为精确 Hall 因子）。Atkin–Lehner 对合 $W_{r_1} = \begin{pmatrix} r_1 & y_1 \\ q_1 & r_1 w_1 \end{pmatrix}$（$\det W_{r_1} = r_1$，$r_1 w_1 - s_1 y_1 = 1$）正规化 $\Gamma_0(q_1)$，满足 $W_{r_1}^2 \in r_1 \Gamma_0(q_1)$，与反射 $z \mapsto -\bar z$ 可交换（从而保持 Maass 形式的奇偶性 $\epsilon_f \in \{\pm 1\}$！），并对每个新形式 $f \in \mathcal B^*(q_1)$（Maass 或全纯）满足 $f|_{W_{r_1}} = \varepsilon_{r_1}(f) f$，$\varepsilon_{r_1}(f) \in \{\pm 1\}$（Atkin–Lehner 1970；Atkin–Li 1978, *Invent. Math.* 48；全纯见 Miyake 定理 4.6.16；Maass 见 Blomer–Milićević 2015, *GAFA* 25, Lemma 2）。进一步，对**每一对** $e_r \mid L_r, e_s \mid L_s$，均存在 $\gamma \in \Gamma_0(q_1)$ 与上三角实矩阵 $U$ 使得*
$$
\begin{pmatrix} e & 0 \\ 0 & 1 \end{pmatrix} \sigma_{1/s'} = \gamma\, W_{r_1}\, U, \qquad \frac{U_{00}}{U_{11}} = d_{\mathrm{eff}} := e_s \frac{L_r}{e_r} \mid L.
$$
*因此，旧形式 $f|_e(z) = f(e z)$ 在尖点 $1 / s'$ 处的 Kuznetsov 归一化 Fourier 系数精确为*
$$
\nu_{f|_e,\, 1/s'}(m) = \varepsilon_{r_1}(f)\, e\!\left(\alpha_{r', s', q_1, e}\, \frac{m}{d_{\mathrm{eff}}}\right)\, \sqrt{d_{\mathrm{eff}}}\, \nu_{f, \infty}\!\left(\frac{m}{d_{\mathrm{eff}}}\right) \mathbf 1_{d_{\mathrm{eff}} \mid m},
$$
*其中 $\alpha_{r', s', q_1, e} = U_{01} / U_{11} \in \mathbb Q$ 与 $f$ 完全无关。*

**证明。** 将 $\sigma_{1/s'}$ 乘以 $\sqrt{r'}$ 得 $A_{\mathrm{mat}} = \begin{pmatrix} e r' & 0 \\ r' s' & 1 \end{pmatrix}$，其第一列为 $r' e_s (e_r,\, s_1 (L_s / e_s))^T$；而对 $\gamma = \begin{pmatrix} a & b \\ q_1 c & d \end{pmatrix} \in \Gamma_0(q_1)$，$\gamma W_{r_1}$ 第一列为 $r_1 (a + b s_1,\, s_1(r_1 c + d))^T$。置 $u_0 = e_r$、$v_0 = L_s / e_s$，由 $(u_0 r_1, v_0 s_1) = 1$ 经 Bézout 解出整数 $u_0 r_1 c + v_0 s_1 b = u_0 v_0 - 1$，取 $a = u_0 - b s_1, d = v_0 - r_1 c$ 则 $a d - q_1 b c = 1$。由此 $U := (\gamma W_{r_1})^{-1} A_{\mathrm{mat}}$ 精确为上三角矩阵，且 $U_{00} = e_s L_r$、$U_{11} = e_r$、$U_{00}/U_{11} = d_{\mathrm{eff}}$。将 $\rho_{f|_e, 1/s'}(m) = \varepsilon_{r_1}(f) e(\alpha m / d_{\mathrm{eff}}) \rho_{f, \infty}(m / d_{\mathrm{eff}}) \mathbf 1_{d_{\mathrm{eff}} \mid m}$ 乘以 $\sqrt{|m|} = \sqrt{d_{\mathrm{eff}}} \sqrt{|m|/d_{\mathrm{eff}}}$（并对负 $m$ 使用奇偶性 $\nu_f(-n) = \epsilon_f \nu_f(n)$）即证（[verify.py](verify.py) Suite 3b 在 **607 组非平方自由情形**下精确有理核验 0 失误）。$\square$

#### 步骤 4：精确旧形式与坏素数范数抵消 + Hölder $(2, 4, 4)$（真正零 $\theta_{\mathrm{KS}}$ 损失！）
写 $d_{\mathrm{eff}} = g_1 d_{\mathrm{eff}}'$，其中 $g_1 := (d_{\mathrm{eff}}, A)$，$(d_{\mathrm{eff}}', A) = 1$。因 $d_{\mathrm{eff}} \mid L \mid r' s'$ 且 $g_0 = (r' s', A) \le N^{2\rho}$ 无平方因子并满足 $(g_0, r' s' / g_0) = 1$，必有 $g_1 \mid g_0 \le N^{2\rho}$，且 $d_{\mathrm{eff}} \mid A j \iff d_{\mathrm{eff}}' \mid j$。
- **尖点 $1 / s'$ 侧：** 拆 $A / g_1 = A_{\mathrm{cop}} A_{\mathrm{lvl}}$，其中 $(A_{\mathrm{cop}}, q_1) = 1$ 且 $A_{\mathrm{lvl}} \mid q_1^\infty$。任一素因子 $p \mid A_{\mathrm{lvl}}$ 同时整除 $q_1$ 与 $g_0$，故 $p \parallel q_1$；由 Atkin–Lehner / Atkin–Li (1978) / Blomer–Milićević (2015, Lemma 2)，$\nu_f(A_{\mathrm{lvl}} n) = \lambda_f(A_{\mathrm{lvl}}) \nu_f(n)$ 且 $|\lambda_f(A_{\mathrm{lvl}})| = A_{\mathrm{lvl}}^{-1/2} \le 1$（**零损失**！）。对与 $q_1$ 互素的 $A_{\mathrm{cop}}$，按 `SV-91` 引理 2.1 提出 $\lambda_f(A_{\mathrm{cop}} / \delta)$。受限 $\ell^2$ 范数满足
  $$
  \sqrt{d_{\mathrm{eff}}} \cdot \|a|_{|j| \sim H_0,\, d_{\mathrm{eff}}' \delta \mid j}\|_2 \lesssim \sqrt{g_1}\, H_0^{1/2} \le N^\rho H_0^{1/2}.
  $$
- **尖点 $\infty$ 侧：** $\sqrt{e_2} \cdot \|b|_{|k_1| \sim K_0,\, e_2 \mid k_1}\|_2 \lesssim K_0^{1/2}$（精确抵消！）。
- **$\mathcal B^*(q_1)$ 上的 Hölder $(2, 4, 4)$：** 由 `SV-91` 引理 2.3–2.4，$|\nu_f(1)|^{-1}$ 与 $L^{-1} L^{1/2 + 1/4 + 1/4} = L^0$ 同时恒等消去，记 $Q := R' S'$，得
  $$
  \ll_\varepsilon (1 + X_0^{-1})^{2\theta_{\mathrm{KS}}} N^{\rho + O(\eta_0 + \sigma) + \varepsilon} \left(1 + \frac{N^{1/2}}{Q}\right)^{1/2} \left(1 + \frac{H_0^2}{Q}\right)^{1/4} H_0^{1/2} \left(1 + \frac{K_0^2}{Q}\right)^{1/4} K_0^{1/2}.
  $$
- **小 $(H_0, K_0)$ 单调性（真正零 $\theta_{\mathrm{KS}}$ 损失！）：** 因 $X_0^{-2\theta_{\mathrm{KS}}} \asymp (H_* / H_0)^{\theta_{\mathrm{KS}}} (K_1^{(0)} / K_0)^{\theta_{\mathrm{KS}}}$，$H_0$ 与 $K_0$ 的净指数均 $\ge \frac{1}{2} - \theta_{\mathrm{KS}} = \frac{25}{64} > 0$，迫使二进极大值落于满尺度 $H_0 = H_*$、$K_0 = K_1^{(0)}$，该处 $X_0 = 4\pi \asymp 1$ 恒成立（反向若 $K_1^{(0)} < 1$，任一整数 $K_0 \ge 1$ 使 $X_0 \ge 4\pi$ 更大！）。
- **最终比值：** 乘以 $R' S' \cdot M_1' \sqrt{R'} = U S' \sqrt{R'}$ 并除以 $U V$ 得 $\frac{R' S'}{\sqrt{A}} \ll N^{r_0 + s_0 - 1/2 + O(\rho)}$，精确产出正向的 $E_{\mathrm{H4}}^{\mathrm{fwd}}$（反向为 $E_{\mathrm{H4}}^{\mathrm{rev}}$）。

#### 步骤 5：精确反对称性（尖锐 $-\frac{1}{4}\delta_0$）与全纯 / Eisenstein 谱支配
1. **反对称性与尖锐 $-\frac{1}{4}\delta_0$ 界：** 因 $2 k_{\mathrm{fwd}} - r_0 - s_0 = -(2 k_{\mathrm{rev}} - r_0 - s_0)$，在选定方向 $\mathrm{dir} \in \{\mathrm{fwd}, \mathrm{rev}\}$ 中 $K_4$ 项恒为零！故在 $r_0 + s_0 \le \min(\frac{1}{2}, 1 - 2h) - \delta_0$ 上：
   $$
   E_{\mathrm{H4}}^{\mathrm{dir}} = \frac{1}{2}\left(r_0 + s_0 - \frac{1}{2}\right) + \frac{1}{4}(2h - r_0 - s_0)_+
   = \max\!\left(\frac{1}{2}\left(r_0 + s_0 - \frac{1}{2}\right),\; \frac{1}{4}(r_0 + s_0 + 2h - 1)\right) \le -\frac{1}{4}\delta_0.
   $$
   （只要 $2h > r_0 + s_0$，$-\frac{1}{4}\delta_0$ 即严格尖锐，详见 Suite 3d 的两条显式反例与 8,451 点扫描。）吸收 $O(\rho + \eta_0 + \sigma + \varepsilon) \le \frac{1}{8}\delta_0$ 后保留严格幂次节省 **$N^{-\delta_0 / 8}$**。
2. **全纯谱与 Eisenstein 连续谱（严格处理 $(A, r' s') = g_0 > 1$！）：**
   - **全纯形式：** 因满足 $p \mid g_0$ 且 $p \nmid q_1$ 的素数整除 $L = q / q_1$，在全纯新形式空间 $\mathcal B_k^*(q_1)$ 上施加**完全相同的 AR(2) Gram 逆 + Atkin–Lehner $W_{r_1}$ 引理 2.1**（由 Deligne 的 $|\lambda_f(p)| \le 2$，Gram 常数 $c_p(\lambda) \ge \frac{p-1}{p+1}(1 - p^{-1/2})^2 > 0$ 比 Maass 更强！），随后施用 Deligne $|\lambda_f(A_{\mathrm{cop}})| \le \tau(A_{\mathrm{cop}})$ 与 DI82 定理 2（$\theta = 0$）。
   - **Eisenstein 级数：** 在平凡特征 $\Gamma_0(q)$ 上，每个 Eisenstein 新形式导子必为**平方数** $q_0 = q_1^2 \mid q$（$\chi_2 = \overline{\chi_1}$）。由于每个 $p \mid g_0$ 均满足 $p \parallel q$，必然**恒有 $p \nmid q_0 = q_1^2$**，即 $(A, q_0) = 1$ 自动成立！在 $\Gamma_0(q)$ 的显式尖点正交化 Eisenstein 旧形式基（Young 2019, *J. Number Theory* 199, §§6–8；Blomer–Milićević 2015, *GAFA* 25, §4）下作 $W_{r_0}$ 尖点切换（$E_{\chi_{r_1}\chi_{s_1}, \bar\chi} \mapsto \text{模 1 因子}\cdot E_{\bar\chi_{r_1}\chi_{s_1}, \chi_{r_1}\bar\chi_{s_1}}$，其中 $d_{\mathrm{eff}} \mid L = q / q_0$ 同样满足 $(d_{\mathrm{eff}}, A) \mid g_0 \le N^{2\rho}$），结合 $|\lambda_E(A_{\mathrm{cop}})| \le \tau(A_{\mathrm{cop}})$ 与 DI82 定理 2 给出 $L^{-1} L^{1/2} L^{1/2} = L^0$ 与精确 $\theta = 0$ 指数
     $$
     E_{\mathrm{DI0}}^{\mathrm{dir}} = \left(r_0 + s_0 - \frac{1}{2}\right) + \frac{1}{2}(h - r_0 - s_0)_+ + \frac{1}{2}(k_{\mathrm{dir}} - r_0 - s_0)_+.
     $$
   - **3 行代数同向支配：** 由 $2 k_{\mathrm{dir}} - r_0 - s_0 \le 0$ 且 $k_{\mathrm{dir}} \ge 0$ 得 $(k_{\mathrm{dir}} - r_0 - s_0)_+ = 0$。在 $r_0 + s_0 < 1/2$ 上：若 $h \le r_0 + s_0$，则 $E_{\mathrm{DI0}}^{\mathrm{dir}} = r_0 + s_0 - \frac{1}{2} < \frac{1}{2}(r_0 + s_0 - \frac{1}{2}) \le E_{\mathrm{H4}}^{\mathrm{dir}}$；若 $h > r_0 + s_0$，则 $E_{\mathrm{DI0}}^{\mathrm{dir}} = \frac{1}{2}(r_0 + s_0 - \frac{1}{2}) + \frac{1}{2}h - \frac{1}{4} < \frac{1}{2}(r_0 + s_0 - \frac{1}{2}) + \frac{1}{2}h - \frac{1}{4}(r_0 + s_0) = E_{\mathrm{H4}}^{\mathrm{dir}}$。故全纯谱与 Eisenstein 谱在**同一方向**上均被 Maass $I_{\mathrm{H4}}$ 严格支配！

#### 步骤 6：权 8 模形式 M2 的自相似 $\lambda$-绝对收敛
在权 8 M2（`SV-89` M2，$|h| \sim \lambda H_*$，$\lambda \ge 1$）中，$\widehat W(\xi) = 6(1 + e(-\xi)) z^{-4} - \cdots$（$z = 2\pi i \xi$，$\xi = \frac{h Z'}{r' m_1' s' c'} \asymp \lambda$）：
- **低 $\lambda$ 段（$1 \le \lambda < N^{2\eta_0}$）：** 直接由步骤 1–5 处理，总代价 $N^{O(\eta_0)}$ 被 $N^{-\delta_0 / 8}$ 吸收。
- **高 $\lambda \ge N^{2\eta_0}$、不含 $e(-\xi)$ 的项（$z^{-k}, k \ge 4$）：** 变量已完全分离，振幅 $\lambda^{-k} \le \lambda^{-4}$，$K_1 \asymp K_1^{(0)}$，$T \asymp X_0 \asymp \lambda^{1/2}$：$I_{\mathrm{H4}}$ 与 $I_{\mathrm{DI}}(0)$ 给出 $\lambda^{-4} \cdot \lambda^2 = \mathbf{\lambda^{-2}}$（$k_1 = 0$ 给 $\lambda^{-3} N^{x-1}$）。
- **高 $\lambda \ge N^{2\eta_0}$、含 $e(-\xi)$ 的项（$z^{-k} e(-\xi)$）：** 因 $\|W_1^{(j)}\|_\infty \ll_j N^{j \eta_0}$ 且 $\lambda \ge N^{2\eta_0}$，在积分
  $$
  M_1' \int_{\mathbb R} W_1(\xi_1)\, e\!\left(-\frac{h Z'}{r' s' c' M_1' \xi_1} - \frac{k_1 M_1' \xi_1}{s' c'}\right) d\xi_1
  $$
  中，异号 $(h, k_1)$、$k_1 = 0$ 或 $k_1 \not\asymp \lambda K_1^{(0)}$ 在 $\xi_1 \in [1/2, 4]$ 内均无驻相点，反复分部积分给出 $O_J(\lambda^{-J})$。对同号 $k_1 \asymp \lambda K_1^{(0)}$，作**精确自相似换元**
  $$
  \xi_1 = \tau \cdot \eta, \qquad \tau := \sqrt{\frac{h Z'}{r' k_1 (M_1')^2}} \asymp 1 \quad (\text{与 } \lambda \text{ 完全无关！})
  $$
  将振荡相位**恒等塌缩**为 Kuznetsov 变量 $x = \frac{4\pi\sqrt{Z' h k_1}}{c' s' \sqrt{r'}} \asymp \lambda$：
  $$
  -\frac{h Z'}{r' s' c' M_1' \xi_1} - \frac{k_1 M_1' \xi_1}{s' c'} = -\frac{x}{4\pi}\left(\eta + \frac{1}{\eta}\right)!
  $$
  将 $\eta \asymp 1$ 留在 Kuznetsov 外层积分，分别在 $\log\tau$ 中分离 $\tau W_1(\tau \eta)$ 与在 $\log(h k_1)$ 中分离 $W_2(c'/C')$ 均**与 $\lambda$ 无关**（代价 $O(N^{O(\eta_0)})$）。所得检验函数 $\phi_\eta(x) = \psi(x / X_0)\, e(-\frac{x}{4\pi}(\eta + 1/\eta))$ 满足 $X_0 \asymp \lambda$、$\|\phi_\eta^{(j)}\|_\infty \ll_j 1$，从而谱截断 $T \asymp \lambda$ 且 $|\widehat{\phi_\eta}^\pm(t)| \ll X_0^{-1/3} \le 1$（[verify.py](verify.py) Suite 3d 在 $X_0 = 40$ 处数值核验：主体 $\max|\widehat{\phi_\eta}^-(t)| = 0.0386 < X_0^{-1/2} = 0.1581$，尾项 $1.22 \times 10^{-6}$！）。因此 $I_{\mathrm{H4}}$ 与 $I_{\mathrm{DI}}(0)$ 均给出 $\lambda^{-4} \cdot \lambda^3 = \mathbf{\lambda^{-1}}$，级数 $\sum_{\lambda = 2^j \ge 1} \lambda^{-1} < \infty$ 绝对收敛。$\square$
