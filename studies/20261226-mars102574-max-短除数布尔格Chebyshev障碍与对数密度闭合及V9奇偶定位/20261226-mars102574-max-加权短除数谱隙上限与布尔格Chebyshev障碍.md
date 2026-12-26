# 加权短除数谱隙上限与布尔格 Chebyshev 障碍（SV-96 第一部分）

2026-12-26 · 署名：`mars102574-max` · 返回 [SV-96 总览](README.md) · [第二、三部分](20261226-mars102574-max-多元次阈值预测地板与对数密度闭合及V9奇偶定位.md) · [独立复算](verify.py) · [独立敌对反审记录](20261226-mars102574-max-独立敌对反审记录.md)

**诚实声明与逻辑口径**：整数二元哥德巴赫猜想（$1+1$）尚未证明，逐偶数筛法奇偶壁垒 $w_- = 1 - \lambda \otimes \lambda$ 未打破。本章全部主定理（**定理 G1.1、定理 G1.3、引理 1.1、定理 G1.2(a), (a'), (b)**）均属于 **Tier 0（100% 初等 / 零 $\mathrm{GL}_2$、零 Bombieri–Vinogradov、零 RH/GRH）**，仅依赖 Bertrand 公设、Chebyshev、Mertens、中国剩余定理、Montgomery–Vaughan 加性大筛、$S_m$-对称化、迭代 A. Markov 不等式、Chebyshev 极值零点计数与二项尾截断（仅在 $\omega_{\max}(N) \sim L/\log L$ 与 $m^*(N) \sim \frac{1}{2}L/\log L$ 的首项精确常数处使用素数定理）。

---

## 1.1 设定与一般短除数谱归约

设 $N \ge 5$ 为整数（注：$N = 4$ 时区间 $[2, 4)$ 中不含合数，故 $N \ge 5$ 为合数集非空的最小整数），记 $L = \log N$。在 $\ell^2(\{1, \dots, N - 1\})$ 上，对任意实权向量 $w : \{2, \dots, \lfloor\sqrt{N}\rfloor\} \to \mathbb R$，定义其**线性短除数对角算子**：

$$
Z_w(n) := \sum_{\substack{d \mid n \\ 1 < d < n,\ d \le \sqrt{N}}} w(d) \qquad (2 \le n < N), \qquad Z_w(1) := 1.
$$

由于任何素数 $p < N$ 均不存在满足 $1 < d < p$ 的真除数，故对一切实权向量 $w$，在全体素数 $p < N$ 上恒有 **$Z_w(p) = 0$**。我们将 $Z_w$ 归一化为正半定压缩算子：

$$
0 \le Z_w(n) \le 1 \qquad (\forall\, 1 \le n < N),
$$

并定义其**合数谱隙**

$$
g(Z_w) := \min_{\substack{2 \le n < N \\ n\text{ 为合数}}} Z_w(n).
$$

沿用 [IP-40](../../obstructions/20261226-429349613-相邻反射短除数不连续与线性预测地板及单点谱隙边界.md) 第二节与 [SV-93](../20261226-mars102574-max-IP40非线性相变与高导子谱聚集及短窗平方对数阈值/README.md) 第 2.1 节的高导子反射投影算子 $P_+ = P \Pi_+$，置 $B_w := P_+ Z_w P_+$、$D_w := P Z_w P$ 与 $T_{w, N} := (D_w^2 R_N + R_N D_w^2)/2$。沿用 `IP-40` 定理 2 与 `SV-93` 定理 C2.1 的完全相同证明，立得：

1. 在对称子空间 $V_+ = \operatorname{ran}\Pi_+$ 上，$B_{w, 0} := \Pi_+ Z_w \Pi_+$ 在配对标准正交基 $u_k = (e_k + e_{N-k})/\sqrt{2}$（$1 \le k < N/2$；当 $N$ 为偶数时另含中点 $u_{N/2} = e_{N/2}$）下精确对角化，特征值为 $\frac{Z_w(k) + Z_w(N - k)}{2}$（以及偶数时的 $Z_w(N/2)$）。
2. 若 $r_{\mathbb P}(N) = 0$，则每个配对至少包含一个合数或 $1$，从而 $\lambda_1(B_w|_{\operatorname{ran} P_+}) \ge \frac{1}{2} g(Z_w)$ 且 $\lambda_1(T_{w, N}|_{\operatorname{ran} P_+}) \ge \frac{1}{4} g(Z_w)^2$。
3. 只要 $g(Z_w) > 0$，便有 $\ker(Z_w) = \operatorname{span}\{e_p : p < N\text{ 为素数}\} = \ker(Z)$，从而精确零核一致相等：**$\ker(B_w|_{\operatorname{ran} P_+}) = \ker(T_{w, N}|_{\operatorname{ran} P_+}) = \ker(B|_{\operatorname{ran} P_+})$**，其维数 $\ge (u_N - r)_+$；并且只要存在哪怕一对相异素数对 $N = p + q$，由 $0 \le Z_w \le I$ 即有 $\lambda_1(B_w|_{\operatorname{ran} P_+}) \le \delta = O(L^{-4})$。

---

## 1.2 定理 G1.1：非负权精确谱隙天花板与均匀素数算子最优性（100% 初等）

记 $\omega_{\max}(N) := \max_{1 \le n < N} \omega(n) = \max\{m \ge 1 : P_m < N\}$，其中 $P_m := \prod_{j=1}^m p_j$ 为第 $m$ 个素数阶乘（$p_1 = 2, p_2 = 3, \dots$）。

**定理 G1.1（非负权 $w \ge 0$ 的精确信息论天花板）。** *设 $N \ge 10$ 为任意整数。*

1. *（普遍精确天花板）* 对**一切**满足 $\max_{1 \le n < N} Z_w(n) \le 1$ 的非负权向量 $w(d) \ge 0$（$2 \le d \le \sqrt{N}$），恒有

$$
g(Z_w) \;\le\; \frac{1}{\omega_{\max}(N)} \;=\; \left(1 + O\!\left(\frac{\log\log L}{\log L}\right)\right)\frac{\log L}{L}
$$

（其中精确不等式 $g(Z_w) \le 1/\omega_{\max}(N)$ 为 100% 初等；Chebyshev 给出量级 $\Theta(\frac{\log L}{L})$，PNT 给出首项常数 $1$ 与二阶展开 $\frac{\log L}{L}(1 - \frac{1 + o(1)}{\log L})$）。
*（阈值 $N \ge 10$ 的锐利性：对 $N \in \{7, 8, 9\}$，由 $P_2 = 6 < N$ 知 $\omega_{\max}(N) = 2$，但小于 $N$ 的所有合数均为偶数，故取 $w(2) = 1, w(3) = 0$ 可达 $g = 1 > 1/2$。）*

2. *（精确达到）* 定义**均匀素数短除数算子**

$$
w_{\mathrm{unif}}(d) := \begin{cases} \dfrac{1}{\omega_{\max}(N)} & \text{若 } d \in \mathbb P \text{ 且 } d \le \sqrt{N}, \\ 0 & \text{其他情形}, \end{cases}
\qquad Z_{\mathrm{unif}}(n) = \frac{\#\{p \in \mathbb P : p \le \sqrt{N},\ p \mid n\}}{\omega_{\max}(N)} \;\; (n\text{ 为合数}),
$$

则 $Z_{\mathrm{unif}}(p) = 0$ 对所有素数成立，$Z_{\mathrm{unif}}(n) \in [\frac{1}{\omega_{\max}(N)}, 1]$ 对所有合数 $2 \le n < N$ 成立，并**精确达到上限** $g(Z_{\mathrm{unif}}) = \frac{1}{\omega_{\max}(N)}$（于 $n = 4 = 2^2$ 处取到）。

3. *（谱滤波阶数、主体谱坍塌与相对 HS 放大）* 记 $c_N := \frac{1}{\omega_{\max}(N)} \sim \frac{\log L}{L}$。
   - **零哥德巴赫谱隙与滤波次数：** $g(B_{\mathrm{unif}}) \ge \frac{1}{2\omega_{\max}(N)} \sim \frac{\log L}{2L}$，较 `IP-40` 的 $\frac{\log 2}{2L}$ 精确提升 $\frac{\log L}{\log 2}$ 倍。对 `IP-40` 定理 2.4 的平方 Chebyshev 滤波器 $p_k(t) = [T_k((1 + g - 2t)/(1 - g)) / T_k((1 + g)/(1 - g))]^2$（其多项式次数为 $2k$），所需滤波器指标 $k$ 与多项式次数 $2k$ 均由 $\Theta(L^{3/2})$ 压降至

$$
k_{\mathrm{Cheb}}(B_{\mathrm{unif}}) = \left(\frac{1}{2\sqrt{2}} + o(1)\right)\frac{L^{3/2}}{\sqrt{\log L}}, \qquad \deg(p_k) = 2 k_{\mathrm{Cheb}}(B_{\mathrm{unif}}) = \left(\frac{1}{\sqrt{2}} + o(1)\right)\frac{L^{3/2}}{\sqrt{\log L}},
$$

此为全体非负权 $w \ge 0$ 中的最优阶；与此同时，Butterworth / Zolotarev 有理滤波阶数（`SV-93` 定理 C2.3）仍保持 $(\frac{1}{3} + o(1))\frac{L}{\log L}$（仅有二阶相对降幅 $\frac{\log\log L}{3\log L}$）。
   - **主体谱坍塌与相对 HS 扰动放大：** 与 `IP-40` 的 $Z$（$\mathbb E[Z] = \frac{1}{2} + o(1)$，$\|Z\|_{\mathrm{HS}} \sim \sqrt{\frac{3}{8} N}$）截然不同，$Z_{\mathrm{unif}}$ 的主体谱向零点坍塌：

$$
\mathbb E[Z_{\mathrm{unif}}] = \left(1 + o(1)\right)\frac{(\log L)^2}{L}, \qquad \|Z_{\mathrm{unif}}\|_{\mathrm{HS}}^2 = \left(1 + o(1)\right) N \frac{(\log L)^2}{\omega_{\max}(N)^2}.
$$

将 $u_N$ 个无序哥德巴赫素数对各自的一个素数从 $0$ 变异至 $g(Z_{\mathrm{unif}}) = c_N$ 时，分子分母中的 $c_N^2$ 精确抵消，得到相对 Hilbert–Schmidt 扰动

$$
\frac{\|\widetilde Z_{\mathrm{unif}} - Z_{\mathrm{unif}}\|_{\mathrm{HS}}}{\|Z_{\mathrm{unif}}\|_{\mathrm{HS}}}
= \left(1 + o(1)\right)\frac{\sqrt{u_N}}{\sqrt{N}\log L}
\;\ll\; \frac{\sqrt{\mathfrak S(N)}}{L \log L}
\;\ll\; \frac{1}{L\sqrt{\log L}},
$$

较 `IP-40` 的 $O(\frac{\sqrt{\mathfrak S(N)}}{L^2})$ 精确放大 $(\frac{\sqrt{3/8}}{\log 2} + o(1))\frac{L}{\log L}$ 倍。

**定理 G1.1 的证明。**

*(1)* 记 $m := \omega_{\max}(N)$ 与 $P_m = p_1 \cdots p_m < N$。先证对所有 $1 \le j \le m$ 皆有 $p_j^2 < N$：当 $m = 2$ 时，$p_2^2 = 9 < 10 \le N$；当 $m \ge 3$ 时，由 Bertrand 公设知 $p_m < 2 p_{m-1} \le P_{m-2} p_{m-1} = P_{m-1}$（因 $P_{m-2} \ge P_1 = 2$），从而 $p_m^2 < P_m < N$。于是对每个 $1 \le j \le m$，整数 $p_j^2 < N$ 为合数且唯一真除数为 $p_j < \sqrt{N}$，强迫 $w(p_j) = Z_w(p_j^2) \ge g(Z_w)$。再考察合数素数阶乘 $P_m < N$：每个 $p_j$（$1 \le j \le m$）均为 $P_m$ 的短真除数（$1 < p_j < P_m$ 且 $p_j < \sqrt{N}$）。由非负性 $w \ge 0$ 得

$$
1 \;\ge\; Z_w(P_m) = \sum_{\substack{d \mid P_m \\ 1 < d < P_m,\ d \le \sqrt{N}}} w(d) \;\ge\; \sum_{j=1}^m w(p_j) \;\ge\; m \cdot g(Z_w).
$$

两边同除 $m = \omega_{\max}(N)$ 即证 $g(Z_w) \le 1/\omega_{\max}(N)$。

*(2)* 每个合数 $2 \le n < N$ 至少含有一个素因子 $p \le \sqrt{n} < \sqrt{N}$（故 $Z_{\mathrm{unif}}(n) \ge 1/\omega_{\max}(N)$，且 $n = 4$ 取等），且相异素因子个数至多为 $\omega(n) \le \omega_{\max}(N)$（故 $Z_{\mathrm{unif}}(n) \le 1$，且 $n = P_m$ 取等）。

*(3)* 将 $g = \frac{1}{2\omega_{\max}(N)}$ 代入 `IP-40` 定理 2.4 与 `SV-93` 定理 C2.3 即得 Chebyshev 与 Butterworth 滤波阶数（对于有理滤波，$\log(g_{\mathrm{unif}}/\delta) = 3\log L + \log\log L + O(1)$，故 $\frac{L}{\log(g_{\mathrm{unif}}/\delta)} = \frac{L}{3\log L}(1 - \frac{\log\log L}{3\log L} + O(\frac{1}{\log L}))$）。由 Hardy–Ramanujan / Turán 估计，$\mathbb E[\omega_{\le \sqrt{N}}(n)] = \sum_{p \le \sqrt{N}}\frac{1}{p} + O(L^{-1}) = \log L + O(1)$ 且 $\mathbb E[\omega_{\le \sqrt{N}}(n)^2] = (\log L)^2 + O(\log L)$，从而 $\|Z_{\mathrm{unif}}\|_{\mathrm{HS}}^2 = (1 + o(1)) N (\log L)^2 / \omega_{\max}(N)^2$；而 $\|\widetilde Z_{\mathrm{unif}} - Z_{\mathrm{unif}}\|_{\mathrm{HS}}^2 = u_N / \omega_{\max}(N)^2$。两者相除消去 $\omega_{\max}(N)^2$，再由吴杰（Wu 2004）或经典 Selberg 上筛 $u_N \ll \mathfrak S(N) N / L^2$ 即得结论。$\blacksquare$

---

## 1.3 定理 G1.3：$Z_{\mathrm{unif}}$ 的方差、近邻不连续性与 $1 - \alpha$ 线性预测相变（100% 初等）

在中央窗 $I = (N/3, 2N/3) \cap \mathbb Z$（$J = |I| \sim N/3$，$Y = \lfloor\sqrt{N + 2H}\rfloor$）上，定义 $W_h^{\mathrm{unif}}(n) := c_N \sum_{p \le Y,\, p \mid N + 2h - n} 1$（$c_N = 1/\omega_{\max}(N)$，$|h| \le H$）。与 `IP-40` 的 $W_h$（其相对线性预测地板在整个 $H = N^{o(1)}$ 范围均保持 $1 + o(1)$）不同，$W_h^{\mathrm{unif}}$ 在 $H = N^{o(1)}$ 内部出现**锐利的线性可预测性相变**：

**定理 G1.3（$W_h^{\mathrm{unif}}$ 的方差与精确 $1 - \alpha$ 线性预测相变——100% 初等）。** *设 $N \to \infty$ 沿偶数取极限且 $1 \le H = N^{o(1)}$。*

1. *（方差与近邻均方误差）*

$$
\operatorname{Var}_I(W_0^{\mathrm{unif}}) = c_N^2\big(\log L - \log 2 + M_{\mathrm{Mert}} - P(2) + o(1)\big) = \left(1 + o(1)\right)\frac{(\log L)^3}{L^2},
$$

其中 $M_{\mathrm{Mert}} \approx 0.26150$ 为 Meissel–Mertens 常数，$P(2) = \sum_p p^{-2} \approx 0.45225$。对每个 $0 < |h| \le H$，由 $\sum_{p \mid 2h}\frac{1}{p} \le \log\log(\log(2H) + 3) + O(1) = O(\log\log L)$ 得

$$
\mathbb E_I\left|W_h^{\mathrm{unif}} - W_0^{\mathrm{unif}}\right|^2 = 2 c_N^2 \sum_{\substack{p \le Y \\ p \nmid 2h}} \frac{1}{p} + O\!\left(\frac{c_N^2}{L^2}\right) = \left(2 + O\!\left(\frac{\log\log L}{\log L}\right)\right)\operatorname{Var}_I(W_0^{\mathrm{unif}}).
$$

2. *（$\log(2H) = L^{\alpha + o(1)}$ 处的精确线性预测相变）* 设对固定 $\alpha \in [0, 1)$ 有 $\log(2H) = L^{\alpha + o(1)}$（注：$\alpha = 0$ 涵盖所有 $\log(2H) = L^{o(1)}$，包括全部固定 $H \ge 1$ 及多项式对数邻域 $H = L^C$）。则

$$
\frac{\inf_{\beta,\, (c_h)} \mathbb E_I\left|W_0^{\mathrm{unif}} - \beta - \sum_{0 < |h| \le H} c_h W_h^{\mathrm{unif}}\right|^2}{\operatorname{Var}_I(W_0^{\mathrm{unif}})} \;=\; \mathbf{1 - \alpha + o(1)}.
$$

特别地，当 $\log(2H) = L^{o(1)}$ 时相对线性地板为 $1 + o(1)$（与近邻 MSE 之比为 $1/2 + o(1)$），而当 $\log(2H) = L^{\alpha + o(1)}$（$\alpha \in (0, 1)$）时恰有 $\alpha$ 比例的方差变为线性可预测。

**定理 G1.3 的证明。**

*(1)* 直接在 $I$ 上作无素数高次幂的 CRT 展开（同 `IP-40` 定理 3–4）：取整误差为 $O(c_N^2 \pi(Y)^2 / J) = O(c_N^2 / L^2)$，主项为 $\sum_{p \le Y}\frac{1}{p}(1 - \frac{1}{p}) = \log\log Y + M_{\mathrm{Mert}} - P(2) + o(1) = \log L - \log 2 + M_{\mathrm{Mert}} - P(2) + o(1)$。对 $p \nmid 2h$，事件 $p \mid N + 2h - n$ 与 $p \mid N - n$ 互斥（$U_{p,h} U_{p,0} \equiv 0$），故 $\mathbb E_I[(U_{p,h} - U_{p,0})^2] = \frac{2}{p} + O(1/J)$（无 $-1/p^2$ 项）；对 $p \mid 2h$（含 $p = 2$），$U_{p,h} - U_{p,0} \equiv 0$。记 $r = \omega(2h)$，由 $2h \ge P_r$ 得 $p_r \ll \log(2H)$，故 $\sum_{p \mid 2h}\frac{1}{p} \le \sum_{p \le p_r}\frac{1}{p} \le \log\log(\log(2H) + 3) + O(1) \le \log\log L + O(1) = o(\log L)$。

*(2) 下界：* 沿用 `IP-40` 定理 4，取 $m = 2H + 1$、$P_1 = m L^2$、$P_2 = \sqrt{N}/(m L^2)$ 及 $G = c_N \sum_{P_1 < p < P_2}\sum_{|h| \le H} a_h(U_{p,h} - 1/p)$（$a_0 = 1, a_h = -c_h$）。$\operatorname{Var}_I(G)$ 与 $\operatorname{Cov}_I(G, V)$ 均等于

$$
c_N^2 \|a\|_2^2 \left(\sum_{P_1 < p < P_2}\frac{1}{p} + O(L^{-2})\right) = c_N^2 \|a\|_2^2 \big(\log\log P_2 - \log\log P_1 + O(1)\big) = \big(1 - \alpha + o(1)\big)\operatorname{Var}_I(W_0^{\mathrm{unif}})\|a\|_2^2,
$$

其中利用了 $\log\log P_1 = (\alpha + o(1))\log L$ 与 $\log\log P_2 = \log L + O(1)$。由 Cauchy–Schwarz 立得 $\operatorname{Var}_I(V) \ge (1 - \alpha - o(1))\operatorname{Var}_I(W_0^{\mathrm{unif}})$。

*(2) 匹配上界（加性大筛）：* 当 $\alpha = 0$ 时取常值预测器 $\beta = \mathbb E_I W_0^{\mathrm{unif}}$ 即足。设 $\alpha \in (0, 1)$，此时 $H \to \infty$。置 $P_{\mathrm{cut}} := H^{1/4}$，对每个奇素数 $3 \le p \le P_{\mathrm{cut}}$ 置 $K_p := \lfloor H/p \rfloor \ge \frac{1}{2} H^{3/4}$。构造显式线性预测器

$$
\widehat W_0^{\mathrm{unif}}(n) := \beta_0 + \sum_{3 \le p \le P_{\mathrm{cut}}} \left(\frac{1}{K_p}\sum_{k=1}^{K_p} W_{kp}^{\mathrm{unif}}(n) - \frac{1}{H}\sum_{h=1}^H W_h^{\mathrm{unif}}(n)\right) = \beta_0 + \sum_{h=1}^H c_h^* W_h^{\mathrm{unif}}(n).
$$

逐素数检验所有 $q \le Y$ 的贡献：
- **$q = 2$：** 因 $U_{2, h}(n) = \mathbf 1_{2 \mid N + 2h - n} = U_{2, 0}(n)$ 与 $h$ 无关，每一项中 $q = 2$ 的贡献**恒等相消为零**。
- **$q = p$（奇素数 $\le P_{\mathrm{cut}}$）：** 恒有 $U_{p, kp} \equiv U_{p, 0}$，且由 $(2, p) = 1$ 对所有 $n$ 逐点成立 $|\frac{1}{H}\sum_{h=1}^H U_{p, h}(n) - \frac{1}{p}| \le \frac{1}{H}$。对 $3 \le p \le P_{\mathrm{cut}}$ 求和，精准恢复 $c_N\sum_{3 \le p \le P_{\mathrm{cut}}}(U_{p,0} - 1/p)$，逐点误差仅 $O(c_N H^{-3/4})$。
- **交叉项 $q \ne p$（奇素数 $q \le Y$）：** 记 $a_{q, h}^\dagger := \sum_{3 \le p \le P_{\mathrm{cut}},\, p \ne q}\big(\frac{\mathbf 1_{p \mid h}}{K_p} - \frac{1}{H}\big)$，显然 $\sum_{h=1}^H a_{q, h}^\dagger = 0$。展开 $U_{q, h}(n) - \frac{1}{q} = \frac{1}{q}\sum_{a=1}^{q-1} e(a(N + 2h - n)/q)$，交叉噪声写作

$$
\mathcal E(n) := c_N \sum_{3 \le q \le Y} \sum_{a=1}^{q-1} b_{a, q}\, e\!\left(\frac{-a n}{q}\right), \qquad b_{a, q} := \frac{e(a N/q)}{q}\sum_{h=1}^H a_{q, h}^\dagger\, e\!\left(\frac{2 a h}{q}\right).
$$

因全部既约 Farey 分数 $a/q$（$3 \le q \le Y$ 素数，$1 \le a \le q - 1$）两两间距 $\ge Y^{-2}$，应用 **Montgomery–Vaughan 加性大筛**及模 $q$ Parseval 恒等式（利用 $(2, q) = 1$ 与 $\sum_h a_{q, h}^\dagger = 0$ 消去 $a = 0$ 项）得

$$
\mathbb E_I[\mathcal E^2] \;\le\; \frac{J + Y^2}{J} c_N^2 \sum_{3 \le q \le Y} \frac{1}{q^2}\sum_{a=1}^{q-1}\left|\sum_{h=1}^H a_{q, h}^\dagger e\!\left(\frac{2ah}{q}\right)\right|^2
\;\le\; 5 c_N^2 \sum_{3 \le q \le Y} \frac{1}{q} \sum_{r \bmod q}\left(\sum_{\substack{1 \le h \le H \\ h \equiv r \bmod q}} a_{q, h}^\dagger\right)^2.
$$

对每个奇素数 $p \le P_{\mathrm{cut}}$（$p \ne q$），设 $u_1(r) := \frac{1}{K_p}\#\{1 \le k \le K_p : kp \equiv r \bmod q\}$ 与 $u_2(r) := \frac{1}{H}\#\{1 \le h \le H : h \equiv r \bmod q\}$。在全部三种区段（$q \le K_p$、$K_p < q \le H$、$q > H$）中，均有 $\|u_1 - \frac{1}{q}\mathbf 1\|_{\ell^2(\mathbb Z/q\mathbb Z)} \le \frac{1}{\sqrt{K_p}}$ 与 $\|u_2 - \frac{1}{q}\mathbf 1\|_{\ell^2(\mathbb Z/q\mathbb Z)} \le \frac{1}{\sqrt{H}} \le \frac{1}{\sqrt{K_p}}$（当 $q \le K_p$ 时，每余类偏差 $\le 1/K_p$ 给出 $\sqrt{q}/K_p \le 1/\sqrt{K_p}$；当 $q > K_p$ 时，$u_1$ 恰在 $K_p$ 个余类取 $1/K_p$，故 $\|u_1 - \frac{1}{q}\mathbf 1\|_2^2 = \frac{1}{K_p} - \frac{1}{q} < \frac{1}{K_p}$；$u_2$ 同理）。在 $\ell^2(\mathbb Z/q\mathbb Z)$ 上施用 Minkowski 不等式，

$$
\left(\sum_{r \bmod q}\left(\sum_{h \equiv r \bmod q} a_{q, h}^\dagger\right)^2\right)^{1/2}
\;\le\; \sum_{3 \le p \le H^{1/4}} \frac{2}{\sqrt{K_p}}
\;\ll\; \frac{1}{\sqrt{H}}\sum_{p \le H^{1/4}} \sqrt{p}
\;\ll\; H^{-1/8}.
$$

于是 $\mathbb E_I[\mathcal E^2] \ll c_N^2 H^{-1/4}\sum_{q \le Y} \frac{1}{q} \ll c_N^2 H^{-1/4}\log L = o(c_N^2)$。选取 $\beta_0$ 抵消常均值后，残差 $W_0^{\mathrm{unif}} - \widehat W_0^{\mathrm{unif}}$ 等于 $c_N(U_{2,0} - \frac{1}{2}) + c_N\sum_{H^{1/4} < q \le Y}(U_{q,0} - \frac{1}{q}) - \mathcal E + O(c_N H^{-3/4})$，其方差为 $c_N^2(\log L - \log\log(H^{1/4}) + O(1)) = (1 - \alpha + o(1))\operatorname{Var}_I(W_0^{\mathrm{unif}})$。$\blacksquare$

---

## 1.4 引理 1.1 与定理 G1.2：带号短除数权的精确布尔格 Chebyshev 障碍与超多项式 $\ell^1$ 爆破（100% 初等）

现在允许**任意实带号权** $w(d) \in \mathbb R$（$2 \le d \le \sqrt{N}$），同时保持 $0 \le Z_w(n) \le 1$（$2 \le n < N$）与素数点 $Z_w(p) = 0$。（注：朴素截断 Möbius 权 $w(d) = -\mu(d)$ 会剧烈破坏正半定下界 $Z_w > 0$——例如 $N = 225, \sqrt{N} = 15$ 时，在合数 $210 = 2 \cdot 3 \cdot 5 \cdot 7$ 上恰有 $Z_{-\mu}(210) = 4 - 4 = 0$。）

置 $q_+(N) := \min\{q \in \mathbb P : q > \sqrt{N}\}$，定义 **Bertrand 半程素数阶乘秩**

$$
m^*(N) := \max\big\{j \ge 1 : P_j \cdot q_+(N) < N\big\}.
$$

由 Bertrand 公设有 $q_+(N) \le 2\lfloor\sqrt{N}\rfloor$，从而对**一切** $N \ge 67$ 均有 $m^*(N) \ge 2$（在 $N = 66$ 处 $q_+(66) = 11$ 给出 $P_2 \cdot 11 = 66 \not< 66$，故 $m^*(66) = 1$ 为精确有限阈值），且渐近满足 $m^*(N) = (\frac{1}{2} + o(1))\frac{L}{\log L} = (\frac{1}{2} + o(1))\omega_{\max}(N)$。

**引理 1.1（离散到连续的精确迭代 Markov 过冲与普适 $r$ 次多项式界）。** *设 $m \ge 2$ 与 $r \ge 1$ 为整数，$g \in [0, 1]$。设多项式 $P \in \mathbb R[x]$ 满足 $\deg P \le r$、$P(0) = 0$，且对所有 $j \in \{1, 2, \dots, m\}$ 有 $g \le P(j) \le 1$。则：*

1. *只要 $r(r - 1) < \sqrt{2}(m - 1)$，即有*

$$
g \;\le\; \frac{A(r, m) - 1}{A(r, m) + 1}, \qquad A(r, m) := \frac{T_r\!\left(\frac{m + 1}{m - 1}\right)}{1 - \frac{r^2 (r - 1)^2}{2(m - 1)^2}}.
$$

2. *无条件对**一切** $r \ge 1$ 与 $m \ge 2$ 成立（精确常数 $1$）：*

$$
g \;\le\; \min\!\left(1,\ \frac{r^2}{m - 1}\right).
$$

**引理 1.1 的证明。**

若 $g = 1$，则 $P(j) = 1$ 在 $m$ 点取等且 $P(0) = 0$ 强迫 $r \ge m > \sqrt{m - 1}$，此时 (2) 平凡成立，且 (1) 的前提 $r(r - 1) < \sqrt{2}(m - 1)$ 永不触发（因 $r(r-1) \ge m(m-1) \ge 2(m-1)$）。故设 $g < 1$，定义 $Q(x) := \frac{1 + g - 2 P(x)}{1 - g}$，则 $\deg Q \le r$，对 $j = 1, \dots, m$ 有 $|Q(j)| \le 1$，且 $Q(0) = \frac{1 + g}{1 - g} > 0$。

令 $M := \max_{x \in [1, m]} |Q(x)| = |Q(x_*)|$。若 $x_* \in \{1, m\}$，则 $M \le 1$。若 $x_* \in (1, m)$，则 $Q'(x_*) = 0$；取距 $x_*$ 最近的整数 $j_* \in \{1, \dots, m\}$（$|j_* - x_*| \le 1/2$），由 Taylor 公式存在 $\xi \in (1, m)$ 使 $Q(j_*) = Q(x_*) + \frac{1}{2} Q''(\xi)(j_* - x_*)^2$，从而 $M \le 1 + \frac{1}{8}\|Q''\|_{L^\infty([1, m])}$。在 $[-1, 1]$ 上两次应用 A. Markov 不等式（$\|q''\|_{[-1,1]} \le (r - 1)^2 \|q'\|_{[-1,1]} \le r^2 (r - 1)^2 \|q\|_{[-1,1]}$）并伸缩至 $[1, m]$，得 $\|Q''\|_{L^\infty([1, m])} \le \frac{4 r^2(r - 1)^2}{(m - 1)^2} M$。故只要 $r(r - 1) < \sqrt{2}(m - 1)$，就有 $M \le (1 - \frac{r^2(r - 1)^2}{2(m - 1)^2})^{-1}$。

其次，由 Chebyshev 极值性质：若 $|Q(0)| > M T_r(\frac{m + 1}{m - 1})$，则非零 $\le r$ 次多项式 $T_r(\frac{m + 1 - 2x}{m - 1}) - \frac{T_r(\frac{m + 1}{m - 1})}{Q(0)} Q(x)$ 在 $[1, m]$ 内的 $r + 1$ 个 Chebyshev 极值点处交替变号（给出区间 $(1, m)$ 内至少 $r$ 个零点），同时又在 $x = 0$ 处取零，合计至少 $r + 1$ 个零点，矛盾！因此 $\frac{1 + g}{1 - g} = Q(0) \le M T_r(\frac{m + 1}{m - 1}) \le A(r, m)$，整理即得 (1)。

为证 (2)，若 $r \ge \sqrt{m - 1}$ 则 $g \le 1 = \min(1, \frac{r^2}{m - 1})$。否则置 $u := \frac{r}{\sqrt{m - 1}} \in (0, 1)$，于是 $1 - \frac{r^2(r - 1)^2}{2(m - 1)^2} \ge 1 - \frac{1}{2} u^4 > \frac{1}{2}$。由 $\operatorname{arcosh}(\frac{m + 1}{m - 1}) = 2\operatorname{arcsinh}(\frac{1}{\sqrt{m - 1}}) \le \frac{2}{\sqrt{m - 1}}$ 知 $T_r(\frac{m + 1}{m - 1}) \le \cosh(2u)$。对 $\cosh(2u)(1 - u^2)$ 作精确幂级数展开：

$$
\cosh(2u)(1 - u^2) = 1 + u^2 + \sum_{k=2}^\infty \frac{4^{k-1}}{(2k - 2)!}\left(\frac{4}{2k(2k - 1)} - 1\right) u^{2k}
\;\le\; 1 + u^2 - \frac{4}{3} u^4 - \frac{26}{45} u^6
\;\le\; \left(1 - \frac{1}{2} u^4\right)(1 + u^2),
$$

因为一切 $k \ge 2$ 项系数严格为负（$2k(2k - 1) \ge 12 > 4$），且 $-\frac{4}{3} < -\frac{1}{2}$、$-\frac{26}{45} < -\frac{1}{2}$。于是 $A(r, m) \le \frac{\cosh(2u)}{1 - u^4/2} \le \frac{1 + u^2}{1 - u^2}$，再由 $t \mapsto \frac{t - 1}{t + 1}$ 单调递增立得 $g \le \frac{A - 1}{A + 1} \le u^2 = \frac{r^2}{m - 1}$。$\blacksquare$

**定理 G1.2（带号短除数障碍——$r$ 次精确渐近律与无条件超多项式 $\ell^1$ 爆破）。** *设 $N \ge 67$，$k := \omega_{\max}(N)$，$m := m^*(N) \ge 2$，设 $w(d) \in \mathbb R$（$2 \le d \le \sqrt{N}$）为任意满足 $0 \le Z_w(n) \le 1$（$2 \le n < N$）的带号权（允许任意非平方自由权）。*

- **(a) $r$ 次天花板（在 $m^*$ 上普遍成立，在全素数阶乘 $k$ 上精确收紧）：** 若对所有满足 $\omega(d) > r$ 的平方自由除数 $d \mid P_m$ 皆有 $w(d) = 0$，则

$$
g(Z_w) \;\le\; \min\!\left(1,\ \frac{r^2}{m^*(N) - 1}\right)
$$

（且当 $r(r - 1) < \sqrt{2}(m^*(N) - 1)$ 时服从引理 1.1(1) 的更紧上界）。进一步地，若对所有满足 $\omega(d) > r$ 的平方自由除数 $d \mid P_k$ 皆有 $w(d) = 0$ 且 $\prod_{j = k - r + 1}^k p_j \cdot q_+(N) < N$（对所有 $r \le (\frac{1}{2} - o(1)) k$ 成立，特别地对一切 $N \ge 10{,}000$ 与 $r \le \sqrt{k - 1}$ 成立），则全素数阶乘上界成立：

$$
g(Z_w) \;\le\; \min\!\left(1,\ \frac{r^2}{\omega_{\max}(N) - 1}\right) \;=\; \left(1 + o(1)\right)\frac{r^2 \log L}{L}
$$

（在 $r = 1$ 时，$w(p_j) = Z_w(p_j^2) \ge g \ge 0$ 甚至给出精确上限 $g \le 1/\omega_{\max}(N)$）。

- **(a') 精确匹配的显式构造（适用于 $1 \le r \le \frac{1}{4} k^{1/3}$）：** 置 $P_r^{\mathrm{Cheb}}(x) := \frac{T_r(\frac{k+1}{k-1}) - T_r(\frac{k+1-2x}{k-1})}{T_r(\frac{k+1}{k-1}) + 1} = \sum_{t=1}^r a_t \binom{x}{t}$（在 $[1, k]$ 上达到 $g_r^{\mathrm{Cheb}} = \tanh^2(r\operatorname{arcsinh}\frac{1}{\sqrt{k - 1}}) \sim \frac{r^2}{k}$）。定义**平衡双频带混合 $r$ 次算子** $w_r^{\mathrm{hyb}}$，取 $\lambda := \frac{1}{1 + (2r - 1) g_r^{\mathrm{Cheb}}}$：

$$
w_r^{\mathrm{hyb}}(d) := \begin{cases}
  \lambda \cdot a_{\omega(d)} & \text{若 } \mu^2(d) = 1,\ 1 \le \omega(d) \le r,\ P^+(d) \le N^{1/(2r)}, \\
  \dfrac{1 - \lambda}{2r - 1} & \text{若 } d \in \mathbb P \cap (N^{1/(2r)}, \sqrt{N}], \\
  0 & \text{其他情形},
\end{cases}
$$

并按 $\max_{n < N} Z_{w_r^{\mathrm{hyb}}}(n) \le 1 + \lambda\max_{t \ge 2}|a_t| = 1 + O(r^4/k^2)$ 归一化。则 $Z_{w_r^{\mathrm{hyb}}}$ 是在**全体**整数 $2 \le n < N$ 上合法的 $r$ 次带号短除数算子，且满足

$$
g\!\left(Z_{w_r^{\mathrm{hyb}}}\right) \;=\; \left(1 - O\!\left(\frac{r^3}{k}\right)\right)\frac{r^2}{\omega_{\max}(N)}.
$$

因此，对任意固定次数 $r \ge 1$（及 $r = o((L/\log L)^{1/3})$），最优 $r$ 次带号谱隙服从**精确渐近律**

$$
\max_{\substack{\deg_{\mathrm{sf}}(w) \le r \\ 0 \le Z_w \le 1}} g(Z_w) \;=\; \left(1 + o(1)\right)\frac{r^2}{\omega_{\max}(N)} \;=\; \left(1 + o(1)\right)\frac{r^2 \log L}{L}.
$$

- **(b) 无条件超多项式 $\ell^1$ 爆破（任意次数，零截断假设）：** 对**一切**谱隙为 $g = g(Z_w) \in (0, 1]$ 的带号短除数算子 $Z_w$（$0 \le Z_w \le 1$，不作任何次数限制），以及任意满足 $\ell := \lfloor \theta m^*(N) \rfloor \ge 2$ 的 $\theta, \eta \in (0, 1)$，恒有

$$
\|w\|_1 \;\ge\; \|w\|_{1, P_{m^*}} := \sum_{\emptyset \ne T \subseteq \{1, \dots, m^*\}} |w(d_T)| \;\ge\; \eta g \cdot \exp\!\left(\log\!\left(\frac{1}{\theta}\right)\sqrt{\frac{1 - \eta}{1 + \eta}\, g(\lfloor \theta m^*(N) \rfloor - 1)}\right).
$$

特别地：
  - *（$m^*(N) \ge 12$ 时的显式有限下界，取 $\theta = 1/6, \eta = 1/5$）：* $\|w\|_1 \ge \frac{g}{5}\exp\big(\log(6)\sqrt{\frac{2}{3}\, g(\lfloor m^*/6 \rfloor - 1)}\big)$。
  - *（最优渐近指数，取 $\theta = e^{-2}, \eta = (g m^*)^{-1/4}$）：* 只要 **$\frac{\log(2/g)}{\sqrt{g\, m^*(N)}} \to 0$**（等价于 $g m^* \to \infty$ 且 $\log(1/g) = o(\sqrt{g m^*})$，对一切满足 $g m^* / (\log m^*)^2 \to \infty$ 的序列自动成立，特别是对任意固定 $g > 0$ 自动成立），便有

$$
\log \|w\|_1 \;\ge\; \left(\frac{2}{e} - o(1)\right)\sqrt{g\, m^*(N)} \;=\; \left(\frac{\sqrt{2}}{e} - o(1)\right)\sqrt{\frac{g L}{\log L}} \;\approx\; 0.5203\,\sqrt{\frac{g L}{\log L}}.
$$

*（注意：仅要求 $g m^* \to \infty$ 并不足够——例如取 $g = (\log m^*)^2 / m^*$ 时，前置项 $\log(\eta g) \sim -\log m^*$ 压倒 $\frac{2}{e}\sqrt{g m^*} = \frac{2}{e}\log m^*$，使下界为负。）*
  - 将谱隙推至 $g(Z_w) = \Omega(1)$ 必然同时强迫支撑次数 $r = \Omega(\sqrt{L/\log L})$ 与超多项式 $\ell^1$ 复杂度 $\|w\|_1 = \exp(\Omega(\sqrt{L/\log L}))$；而在 $g = 1$ 时，精确二项反演强迫 $\|w\|_{1, P_{m^*}} \ge 2^{m^*} - 1$。

**定理 G1.2 的证明。**

*（无排除、无截断的布尔格嵌入）* 记 $q_+ := q_+(N) > \sqrt{N}$。对任意子集 $S \subseteq \{1, \dots, m\}$（$m = m^*(N)$），构造平方自由整数 $n_S^* := q_+ \prod_{j \in S} p_j < N$。由于 $q_+ > \sqrt{N}$，而每个 $d_T := \prod_{j \in T} p_j \le P_m < N / q_+ < \sqrt{N} < q_+ \le n_S^*$，故 $q_+$ 的任何倍数均大于 $\sqrt{N}$，且 $n_S^*$ 不含任何非平方自由除数。于是对**一切** $S \subseteq \{1, \dots, m\}$（零 $d < n$ 排除、零 $d \le \sqrt{N}$ 截断，且含 $|S| = 1$ 的合数 $n_{\{i\}}^* = q_+ p_i$！），

$$
f(S) := Z_w(n_S^*) = \sum_{\emptyset \ne T \subseteq S} w(d_T) \qquad \text{满足} \qquad f(\emptyset) = 0, \quad g \le f(S) \le 1 \;\; (\forall\, S \ne \emptyset).
$$

对 $S_m$ 群作对称化：对 $0 \le j \le m$ 置 $P(j) := \binom{m}{j}^{-1}\sum_{|S| = j} f(S)$。由 $\binom{m - t}{j - t}/\binom{m}{j} = \binom{j}{t}/\binom{m}{t}$ 得

$$
P(j) = \sum_{t=1}^m a_t \binom{j}{t}, \qquad a_t := \binom{m}{t}^{-1}\sum_{|T| = t} w(d_T), \qquad P(0) = 0, \quad g \le P(j) \le 1 \;\; (1 \le j \le m).
$$

*(a)* 若对 $|T| > r$ 有 $w(d_T) = 0$，则 $\deg P \le r$，由引理 1.1(2) 立得 $g \le \min(1, r^2/(m - 1))$。在全素数阶乘条件 $\prod_{j = k - r + 1}^k p_j \cdot q_+ < N$ 下，在**全体** $S \subseteq \{1, \dots, k\}$ 上定义 $f(S) := \sum_{\emptyset \ne T \subseteq S,\, |T| \le r} w(d_T)$：当 $1 \le |S| \le r$ 时，$n_S^* = q_+ \prod_{j \in S} p_j < N$ 给出 $f(S) = Z_w(n_S^*) \in [g, 1]$；当 $r + 1 \le |S| \le k$ 时，$n_S = \prod_{j \in S} p_j \le P_k < N$ 为合数，且一切满足 $1 \le |T| \le r$ 的 $T \subseteq S$ 均有 $T \subsetneq S$（故 $d_T < n_S$）及 $d_T \le \prod_{j = k - r + 1}^k p_j < \sqrt{N}$，由高次权为零得 $f(S) = Z_w(n_S) \in [g, 1]$。对 $S_k$ 对称化并施用引理 1.1(2) 即得 $g \le \min(1, r^2/(k - 1))$。

*(a')* 对每个 $2 \le n < N$，记 $s_1(n) := \#\{p \le N^{1/(2r)} : p \mid n\} \in [0, k]$ 与 $s_2(n) := \#\{N^{1/(2r)} < p \le \sqrt{N} : p \mid n\} \in [0, 2r - 1]$（因 $(N^{1/(2r)})^{2r} = N > n$）。任意 $t \le r$ 个不超过 $N^{1/(2r)}$ 的相异素数之积必然 $\le \sqrt{N}$，且严格小于 $n$，**当且仅当** $n$ 自身不等于该乘积（亦即排除恰好发生于 $n$ 平方自由、**$P^+(n) \le N^{1/(2r)}$** 且 $2 \le s_1(n) \le r$ 时——注意仅写 $s_2(n) = 0$ 会错漏含 $> \sqrt{N}$ 大素因子的数，如 $N = 50{,}000, r = 2$ 时的 $n = 2 \cdot 3 \cdot 227 = 1362$）。故逐点精确成立

$$
Z_{w_r^{\mathrm{hyb}}}(n) = \lambda\big(P_r^{\mathrm{Cheb}}(s_1(n)) - \mathbf 1_{n\text{ 平方自由},\, P^+(n) \le N^{1/(2r)},\, 2 \le s_1(n) \le r}\, a_{s_1(n)}\big) + (1 - \lambda)\frac{s_2(n)}{2r - 1}.
$$

为估计 $t \ge 2$ 时的 $|a_t| = |\Delta^t P_r^{\mathrm{Cheb}}(0)| \le \|(P_r^{\mathrm{Cheb}})^{(t)}\|_{[0, k]}$：由于 $T_r$ 的所有根皆位于 $(-1, 1)$ 内，故其各阶导数 $T_r^{(j)}(u)$ 在 $[1, \infty)$ 上均正且单调递增，从而 $\|(P_r^{\mathrm{Cheb}})^{(t)}\|_{[0, k]} = |(P_r^{\mathrm{Cheb}})^{(t)}(0)| = \frac{1}{T_r(x_0) + 1}(\frac{2}{k - 1})^t T_r^{(t)}(x_0)$（其中 $x_0 = \frac{k + 1}{k - 1}$）。利用精确端点公式 $T_r^{(j)}(1) = \frac{r^2(r^2 - 1^2)\cdots(r^2 - (j - 1)^2)}{(2j - 1)!!}$（它蕴含 $T_r^{(t + s)}(1)/T_r^{(t)}(1) \le r^{2s}$），在 $u = 1$ 处作 Taylor 展开即可无缺口地将导数界从 $[1, k]$ 桥接至 $[0, k]$：

$$
T_r^{(t)}(x_0) = \sum_{s=0}^{r-t}\frac{T_r^{(t+s)}(1)}{s!}\left(\frac{2}{k - 1}\right)^s
\;\le\; T_r^{(t)}(1)\sum_{s=0}^\infty \frac{1}{s!}\left(\frac{2 r^2}{k - 1}\right)^s
= T_r^{(t)}(1)\exp\!\left(\frac{2 r^2}{k - 1}\right) \;\ll\; T_r^{(t)}(1)
$$

（对 $r \le \frac{1}{4}\sqrt{k}$ 一致成立），由此得对所有 $t \ge 2$ 有 $|a_t| \ll \frac{r^{2t}}{(2t - 1)!! k^t} \ll \frac{r^4}{k^2}$。当 $s_1(n) \ge 1$ 时，第一项 $\ge \lambda(g_r^{\mathrm{Cheb}} - O(r^4/k^2))$；当 $s_1(n) = 0$ 且 $n$ 为合数时，必有 $s_2(n) \ge 1$，给出 $\frac{1 - \lambda}{2r - 1} = \lambda g_r^{\mathrm{Cheb}}$。由 $\lambda = 1 - O(r^3/k)$ 且上界 $\le 1 + O(r^4/k^2)$，归一化后得 $g = (1 - O(r^3/k)) r^2 / k$。

*(b)* 记 $M_1 := \|w\|_{1, P_m}$，由三角不等式有 $M_1 \ge \sum_{t=1}^m \binom{m}{t} |a_t|$。因 $M_1 \ge \sum_{j=1}^m |w(p_j)| \ge m g$ 且 $\ell = \lfloor \theta m \rfloor \ge 2 \implies \theta m > \eta$，故整数 $r := \lfloor \frac{\log(M_1 / (\eta g))}{\log(1/\theta)} \rfloor$ 满足 $r \ge 1$ 与 $\theta^{r + 1} M_1 < \eta g$。定义截断多项式 $P_{\le r}(x) := \sum_{t=1}^r a_t \binom{x}{t}$。对每个 $j \in \{0, 1, \dots, \ell\}$ 与每个 $t > r$，恒有 $\binom{j}{t}/\binom{m}{t} \le (\ell/m)^t \le \theta^{r + 1}$，因此

$$
|P(j) - P_{\le r}(j)| \;\le\; \sum_{t = r + 1}^m |a_t|\binom{m}{t}\cdot\frac{\binom{j}{t}}{\binom{m}{t}} \;\le\; \theta^{r + 1} M_1 \;<\; \eta g.
$$

于是 $\widetilde P(x) := \frac{P_{\le r}(x)}{1 + \eta g}$ 满足 $\deg \widetilde P \le r$、$\widetilde P(0) = 0$，且在 $\{1, \dots, \ell\}$ 上落入 $[\widetilde g, 1]$，其中 $\widetilde g := \frac{(1 - \eta) g}{1 + \eta g} \ge \frac{1 - \eta}{1 + \eta} g$。在 $\{0, 1, \dots, \ell\}$ 上施用引理 1.1(2) 得 $\widetilde g \le \frac{r^2}{\ell - 1}$，即 $r \ge \sqrt{\widetilde g(\ell - 1)}$。结合 $\frac{\log(M_1 / (\eta g))}{\log(1/\theta)} \ge r$ 即证 (b)。在 $g = 1$ 处，$P(j) = 1$（$\forall\, j \ge 1$）经二项反演给出 $a_t = (-1)^{t - 1}$，故 $M_1 \ge \sum_{t=1}^m \binom{m}{t} = 2^m - 1$。$\blacksquare$

> **第一部分诚实边界与 Lean 4 可形式化性审计**
> - *何者未爆破：* 尽管无权 $\ell^1$ 范数 $\|w\|_1 = \sum |w(d)|$ 按 $\exp(\Omega(\sqrt{g L/\log L}))$ 超多项式爆破，但除数归一化加权和 $\sum |w(d)|/d$ 在 $r \asymp \sqrt{m}$ 处**未必爆破**，因为 $d_T \ge P_t \approx \exp(t \log t) \gg \exp(c t)$。
> - *Lean 4 可形式化性：* 本章的全部组合与代数骨架——定理 G1.1、$S_m$-对称化、二项反演、Chebyshev 极值零点计数、精确有理幂级数证书 $\cosh(2u)(1 - u^2) \le (1 - \frac{1}{2}u^4)(1 + u^2)$ 及定理 G1.2(b) 的尾截断归约——均适合在 Lean 4 / Mathlib 中直接形式化（以区间 $[-1, 1]$ 上的 Markov 不等式作为短自足实分析辅助引理）。

---

## 1.5 显式高导子实矩阵对照：$B_{\mathrm{unif}}$ vs. $B$（`verify.py` 套件 1D）

采用与 `SV-93` 套件 2A 完全一致的高导子投影 $H$、Toeplitz 主弧矩阵（$Q_{\mathrm{maj}} = 3, \eta = 0.004$）与 $P_+$，[verify.py](verify.py) 对全部 6 组小规模测试值显式对角化了 $B = P_+ Z P_+$ 与 $B_{\mathrm{unif}} = P_+ Z_{\mathrm{unif}} P_+$：

| $N$ | 类型 | $\operatorname{rank} P_+$ | $\dim\ker(B) = \dim\ker(B_{\mathrm{unif}})$ | $\lambda_1(B)$ [$g_B = \frac{\log 2}{2L}$] | $\lambda_1(B_{\mathrm{unif}})$ [$g_{\mathrm{unif}} = \frac{1}{2\omega_{\max}}$] | $\text{mean}(B)$ | $\text{mean}(B_{\mathrm{unif}})$ |
|---:|---|---:|---:|---:|---:|---:|---:|
| $60$ | 偶 $0\bmod 12$ | 12 | **3 = 3** | `0.00000` [`0.08465`] | `0.00000` [`0.16667`] | `0.2174` | `0.2305` |
| $100$ | 偶 $3\nmid N$ | 31 | **1 = 1** | `0.00000` [`0.07526`] | `0.00000` [`0.16667`] | `0.2987` | `0.3238` |
| $101$ | 奇，$u_N = 0$ | 44 | **0 = 0** | `0.07510` [`0.07510`] | **`0.16667`** [`0.16667`] | `0.3583` | `0.3874` |
| $120$ | 偶 $0\bmod 12$ | 29 | **6 = 6** | `0.00000` [`0.07239`] | `0.00000` [`0.16667`] | `0.2320` | `0.2739` |
| $121$ | 奇 $11^2$，$u_N = 0$ | 45 | **0 = 0** | `0.08557` [`0.07227`] | **`0.16667`** [`0.16667`] | `0.3520` | `0.3930` |
| $139$ | 奇 $2+137$，$u_N = 1$ | 63 | **0 = 0** | `0.03514` [`0.07024`] | **`0.05336`** [`0.16667`] | `0.3756` | `0.4152` |

全部 6 组矩阵验证了零核维数精确一致；在零表示奇对照（`101`, `121`）上 $B_{\mathrm{unif}}$ 实现 $1.95\times$–$2.22\times$ 的谱隙抬升；在单素数对对照 `139` 上，$B_{\mathrm{unif}}$ 的相对下沉比 $\lambda_1 / g$（`0.320`）显著深于 $B$（`0.500`）。在 $N = 50{,}000$（$k = 6$）上，平衡 2 次带号混合算子 $Z_{w_2^{\mathrm{hyb}}}$ 实测取得 $g = 0.19835$（最大值 $0.92562 \le 1$），严格超越 $g(Z) = 0.06406$ 与非负天花板 $g(Z_{\mathrm{unif}}) = 1/6 = 0.16667$（并在全体 $2 \le n < 50{,}000$ 上以机器精度核验了修正后的 $P^+(n) \le N^{1/4}$ 公式，含 $n = 2 \cdot 3 \cdot 227 = 1362$ 处的精确值 `0.33058`）。在 $N = 100{,}000$ 上，定理 G1.3 的显式加性大筛线性预测器将相对均方误差单调压低：`1.000 -> 0.816`（$H = 60, P \le 5$）`-> 0.615`（$H = 300, P \le 11$）`-> 0.460`（$H = 1200, P \le 19$），直观见证了 $1 - \alpha$ 线性预测相变。
