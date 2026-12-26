# Kuznetsov 迹公式、AR(2) 五对角旧形式 Gram 逆与 $7/13 \to 69/128 \to 6/11$ 推进

2026-12-26 · mars102574-max · [专题总览](README.md) · [零 $\mathrm{GL}_2$ 障碍与预分解 Core I](20261226-mars102574-max-零GL2障碍与预分解CoreI突破.md) · [复算脚本](verify.py)

> **口径隔离与诚实声明。** 本文严格区分三层解析输入，**绝不混用**：
> - **Tier I-A（已发表 $\mathrm{GL}_2$，零旧形式 Gram 矩阵）：** 仅用 Deshouillers–Iwaniec (1982, *Invent. Math.* 70) 定理 1–2、Deligne (1974) 与 Kim–Sarnak (2003, *JAMS* 16, App. 2) $\theta_{\mathrm{KS}} = 7/64$；将 `SV-89` 对角线由 $7/13$ 推至 **$69/128 = 0.5390625$**。
> - **Tier I-B（完整已发表同行评审 $\mathrm{GL}_2$）：** 在 Tier I-A 上加入 Iwaniec (2002, *Spectral Methods of Automorphic Forms*) 定理 9.3（纯 Maass 正向 Kuznetsov）、Blomer–Milićević (2015, *GAFA* 25, Lemma 9) / 本文显式 AR(2) 五对角旧形式 Gram 逆 $G_p^{-1}$ 与 Hecke 平方四次矩谱大筛；将对角线推至 **$6/11 \approx 0.545455$**（其中子方案 **Tier I-B0** 仅用 $I_{\mathrm{H4}}$ 即达 $6/11$ 且最终指数完全不含 $\theta_{\mathrm{KS}}$），权 8 模形式无条件 $C - B$ 双曲线推至 **$uv \le N^{12/11 - \varepsilon}$**（全域 $C$ 另需 $\zeta$-RH，口径与 [SV-89 M5](../20261226-429349613-双边Vaughan联合模倒数能量与权8模形式及ASDA零污染恒等式/20261226-429349613-权8模形式与极值因子对偶尾和.md) 相同），ASDA 低除数相关推至 **$\theta < 6/11$**。
> - **条件 Selberg / Ramanujan 猜想（$\theta = 0$）：** 严格隔离于第 5 节，不混入任何无条件定理。
>
> **整数二元哥德巴赫 $1+1$ 尚未证明，逐偶数 $w_- = 1 - \lambda \otimes \lambda$ 奇偶壁垒未打破。** 本文不证明 V9 的 $[J, R] = o(N)$，不控制 $[J, J]$ 的外部剩余块总和，也不给出 ASDA 真实双尾 $\widetilde T$ 的逐偶数正下界。

---

## 1. 共同四线性指数和的 Cauchy–Schwarz、互反与模 $mr$ Poisson 展开

延续 [SV-89 加权倒数能量章第 3 节](../20261226-429349613-双边Vaughan联合模倒数能量与权8模形式及ASDA零污染恒等式/20261226-429349613-加权倒数能量与六区精确边界.md) 的统一设定，研究共同四线性指数和
$$
B = \sum_{\substack{q \sim V,\ j \sim H_0,\ z \sim D,\ m \sim M \\ (zm, q) = 1}} c_q \nu_j \alpha_z \beta_m \, e_q(A j \overline{zm}),
$$
其中 $U = D M = N^u$，$V = N^v$，$h = u + v - 1 \ge 0$，$1 \le H_0 \le \lambda N^h$（光滑紧支撑权取 $\lambda = N^\sigma$，权 8 模形式 M2 按 $\lambda = 2^j \ge 1$ 分级，并自带 $\lambda^{-3}$ Fourier 衰减），非零整数 $A$ 满足
$$
(A, q) = 1,\qquad (A, zm) = 1,\qquad \frac{|A| H_0}{U V} \ll \lambda,
$$
四列系数 $c_q, \nu_j, \alpha_z, \beta_m$ 为任意具约数界（$\ll_\varepsilon N^\varepsilon$）的复序列。注：在 `SV-89` 的三处下游应用——双边 Vaughan V2（$A = N' = N/r_0$，$(A, ab) = 1$）、权 8 模形式 M3（$A = Z' = N/[c_1, c_2]$，$(A, X' Y') = 1$）与 ASDA §5（$A = N_*/2$，$(A, zq) = 1$）中，互素条件 $(A, zm) = (A, q) = 1$ 均精确成立。记 $d = \log_N D$，$m_0 = \log_N M = u - d$。

### 1.1 外层 Cauchy–Schwarz 与对角项

选取非负光滑权 $W_1, W_2 \in C_c^\infty((1/2, 5/2))$ 满足在 $[1, 2]$ 上 $W_1 \equiv W_2 \equiv 1$。对 $(m, q)$ 施加 Cauchy–Schwarz 不等式，**放宽 $(m, A) = 1$ 限制**（令 $m$ 跑遍全体正整数，但保留 $(z_1 z_2, A) = 1$ 与 $(z_1 z_2 m, q) = 1$）并丢弃 $|\beta_m c_q|^2 \lesssim 1$，得
$$
|B|^2 \lesssim M V \cdot (\mathcal D + \mathcal O),
$$
其中：
- **对角项 $\mathcal D$**（$j_1 z_2 = j_2 z_1$）：固定 $(j_1, z_2)$ 后 $(j_2, z_1)$ 至多 $\tau(j_1 z_2) \lesssim 1$ 种，故 $M V \cdot \mathcal D \lesssim H_0 U M V^2$。除以 $(U V)^2$ 后指数为 $h - d$，于是在一切 $d > h$ 下严格获幂次节省。
- **非对角项 $\mathcal O$**（$j_1 z_2 \ne j_2 z_1$）：记 $g = (z_1, z_2)$，令 $z_i = g t_i$（$(t_1, t_2) = 1$），并置
  $$
  r := g t_1 t_2 = [z_1, z_2] \asymp R_g := \frac{D^2}{g},
  \qquad
  C := j_1 t_2 - j_2 t_1 \ne 0 \quad (1 \le |C| \le C_g := \frac{4 H_0 D}{g}).
  $$
  因 $(z_1 z_2, A) = 1$，立得 **$(A, r) = 1$**；且 $(z_1 z_2 m, q) = 1 \iff (m r, q) = 1$。

### 1.2 精确 Bézout 互反、模 $m r$ Poisson 与无损 $k = 0$ 界

因为 $(q, m r) = 1$，精确 Bézout 互反律给出
$$
e_q(A C \overline{m r}) = e_{m r}(-A C \bar q) \, e\!\left(\frac{A C}{q m r}\right),
\qquad
\left|\frac{A C}{q m r}\right| \ll \frac{|A| H_0}{U V} \ll \lambda,
$$
其中最大公因子 $g$ 在分数 $A C / (q m r)$ 的分子分母中恒等消去。对 $q \bmod m r$ 施用 Poisson 求和：
$$
\sum_{(q, m r) = 1} W_2\!\left(\frac{q}{V}\right) e\!\left(\frac{A C}{q m r}\right) e_{m r}(-A C \bar q)
= \frac{V}{m r} \sum_{k \in \mathbb Z} \Phi\!\left(\frac{k V}{m r}; \frac{A C}{V m r}\right) S(-A C, k; m r),
$$
其中
$$
\Phi(y; \xi) := \int_{\mathbb R} W_2(x) e\!\left(\frac{\xi}{x} - y x\right) dx.
$$
分部积分给出 $|\Phi(y; \xi)| \ll_J (1 + |y| / \max(1, |\xi|))^{-J}$。由此对偶频率可截断于
$$
|k| \le K_g := \frac{M R_g}{V} \lambda N^\varepsilon,
$$
截断尾项贡献 $O_J(N^{-J})$。

**零频项 $k = 0$ 的无损估计（即使放宽 $(m, A) = 1$）：**
当 $k = 0$ 时，$S(-A C, 0; m r) = c_{m r}(-A C)$ 为 Ramanujan 和。由于 $(A, r) = 1$，逐素数比较即得
$$
|c_{m r}(-A C)| \le (A C, m r) \le (A C, m)(C, r).
$$
因为 $A C \ne 0$ 是单个非零整数，对 $m \sim M$ 求和有精确不等式（**零 $(A, C)$ 损失**！）
$$
\sum_{m \sim M} \frac{(A C, m)}{m}
\le \sum_{\substack{e \mid A C \\ e \le 2 M}} e \sum_{\substack{m \sim M \\ e \mid m}} \frac{1}{m}
\le 2 \tau(|A C|) \ll_\varepsilon N^\varepsilon.
$$
再按 [SV-89 §3.2](../20261226-429349613-双边Vaughan联合模倒数能量与权8模形式及ASDA零污染恒等式/20261226-429349613-加权倒数能量与六区精确边界.md) 逐项用 $\frac{(C, r)}{r} \le \frac{(C, g)}{g}\frac{(j_1, t_1)}{t_1}\frac{(j_2, t_2)}{t_2}$ 求和，得
$$
M V \cdot \mathcal O_0 \lesssim M V^2 H_0^2 \ll (U V)^2 N^{-\delta}
\qquad (\forall\, d > h, \text{ 因 } H_0 < D \le U).
$$

---

## 2. 模群 $\Gamma_0(r)$ 上的四项核心解析引理

对非零频 $k \ne 0$，固定二进尺度 $g \sim G$、$|C| \sim C_0 \le C_g$、$|k| \sim K_0 \le K_g$、固定 $(t_1, t_2) \sim D/g$（$(t_1, t_2) = 1$，从而水平 $r = g t_1 t_2 \sim R_g$ 固定），以及四种符号组合 $(\operatorname{sgn}(C), \operatorname{sgn}(k)) \in \{\pm\}^2$。记
$$
X_0 := \frac{4\pi \sqrt{|A| C_0 K_0}}{M R_g} \asymp \lambda \left(\frac{H_0}{H_*} \cdot \frac{C_0}{C_g} \cdot \frac{K_0}{K_g}\right)^{1/2},
\qquad H_* := \lambda N^h.
$$
引入对数和差坐标（用于下文精确追踪 $\lambda$ 代价）
$$
w_+ := \frac{1}{2} \log\!\left(\frac{c k}{C_0 K_0}\right),
\qquad
w_- := \frac{1}{2} \log\!\left(\frac{c K_0}{C_0 k}\right),
\qquad
x := \frac{4\pi \sqrt{|A| c k}}{m r} \asymp X_0.
$$
则 $m / M = \frac{4\pi\sqrt{|A| C_0 K_0}}{M R_g x} e^{w_+}$ 仅依赖 $w_+$ 与 $\log(x / X_0)$（对两者导数均为 $O(1)$），而 $\frac{k V}{m r}$ 与 $\frac{A c}{V m r}$ 均正比于 $e^{\mp w_-} \cdot (x / X_0)$，因此光滑权 $W_1(m/M)\Phi(\frac{k V}{m r}; \frac{\pm A c}{V m r})$ 作为 $(w_+, w_-, \log(x/X_0))$ 的函数：
- 对 $w_+$ 的任意阶导数为 $O_\nu(1)$；
- 对 $w_-$ 的每阶导数至多损失 $O(\lambda)$（因 $|y|, |\xi| \ll \lambda$）。

于是对 $(w_+, w_-)$ 作二维 Fourier 分离后，分离积分的 $L^1$ 范数平凡界为 $O(\lambda)$（若在 $w_-$ 上进一步采用一维 Plancherel 不等式，则仅损失 $O(\lambda^{1/2})$）。固定一对 Fourier 频率参数后，非零频单层和化归为
$$
\mathcal T(g, t_1, t_2; C_0, K_0)
= V \sum_{c \sim C_0} a_c \sum_{k \sim K_0} b_k \sum_{m \ge 1} \frac{S(\mp A c, \pm k; m r)}{m r} \phi\!\left(\frac{4\pi \sqrt{|A| c k}}{m r}\right),
$$
其中 $a_c = \sum_{j_1 t_2 - j_2 t_1 = \pm c} \nu_{j_1} \overline{\nu_{j_2}}$（附带模长为 $1$ 的 Mellin 相位），$|b_k| \lesssim 1$，光滑函数 $\phi$ 支撑在 $[X_0/4, 4 X_0]$ 上且满足 $\phi^{(\nu)}(x) \ll_\nu (\max(1, \lambda)/X_0)^\nu$。**关键优势在于：** 由于前一步已放宽 $(m, A) = 1$ 且无需 $(m, r) = 1$，内层分母 $m r$ 精确跑遍水平 $r$ 的**全体**正倍数——这正是同余子群 $\Gamma_0(r)$（平凡伴随特征）在尖点对 $(\infty, \infty)$ 处 Kuznetsov 迹公式的完整几何侧（Deshouillers–Iwaniec 1982, 定理 1；Iwaniec 2002, 定理 9.4 与 9.8）。

**Fourier 系数与 Hecke 归一化约定（全程统一）：** 对水平 $r_1$ 的 $L^2(\Gamma_0(r_1) \backslash \mathbb H)$ 单位化 Hecke–Maass 新形式 $f \in \mathcal B^*(r_1)$，展式为
$$
f(z) = \sqrt{y} \sum_{n \ne 0} \nu_f(n) K_{i t_f}(2\pi |n| y) e(n x),
$$
其中 Hecke 算子 $(T_n u)(z) = n^{-1/2} \sum_{a d = n} \sum_{b \bmod d} u((a z + b)/d)$ 给出精确关系 **$\nu_f(n) = \nu_f(1) \lambda_f(n)$**（对一切 $n \ge 1$，无 $\sqrt{n}$ 因子！且由非平方自由平凡伴随特征的 Atkin–Lehner–Li 理论，$\nu_f(1) \ne 0$）。对任意 $e \mid (r / r_1)$，旧形式 $f_e(z) := f(e z)$ 的 Fourier 系数为 $\nu_{f_e}(m) = \sqrt{e}\,\nu_f(m/e)\mathbf 1_{e \mid m}$，其在 $\Gamma_0(r)$ 上的范数平方为 $\|f_e\|_{\Gamma_0(r)}^2 = [\Gamma_0(r_1) : \Gamma_0(r)]$, 其中 $[\Gamma_0(r_1) : \Gamma_0(r)] = L \prod_{p \mid L,\, p \nmid r_1}(1 + p^{-1}) \ge L$（$L := r / r_1$，含 $r_1 = 1$ 情形，因 $-I \in \Gamma_0(N)$）。在 Kuznetsov 迹公式与 DI82 定理 2 中，除以 $\cosh(\pi t_f)$ 的谱权一致满足 $|\nu_f(1)|^2 / \cosh(\pi t_f) \asymp r_1^{-1 + o(1)}$。

### 2.1 引理 2.1（任意非平方自由水平上旧形式与 Eisenstein 级数的精确 Hecke 因子分解）

**引理 2.1。** *设 $r \ge 1$ 为任意正整数（不要求平方自由），$r_1 \mid r$，$f \in \mathcal B^*(r_1)$ 为水平 $r_1$ 的 Hecke–Maass（或全纯）新形式，$u(z) = \sum_{e \mid (r / r_1)} \alpha_e f(e z)$ 为其旧形式类 $\mathcal V_f(r)$ 中的任意元素。对一切满足 $(A, r) = 1$ 的正整数 $A$ 及一切 $c \ge 1$，恒有*
$$
\nu_u(A c) = \sum_{\delta \mid (A, c)} \mu(\delta) \, \lambda_f(A / \delta) \, \nu_u(c / \delta).
$$
*对水平 $r$、谱参数 $1/2 + i t$ 的连续谱空间 $\mathcal E(r, 1/2 + i t)$，因为 $(A, r) = 1$ 保证 $T_A$ 为自伴算子，故存在酉变换将尖点基 $\{E_{\mathfrak a}\}$ 化为 $T_A$ 本征基，每个本征 Eisenstein 级数满足同一恒等式且特征值满足 $|\lambda_E(A / \delta)| \le \tau(A / \delta)$。*

**证明。** 因 $(A, r) = 1$，每个 $p \mid A$ 既不整除 $r_1$ 也不整除任何 $e \mid (r / r_1)$。对 $p^a \parallel A, p^b \parallel m$（$p \nmid r_1$），将好素数 Hecke 乘性关系 $\lambda_f(p^a) \nu_f(p^b) = \sum_{j = 0}^{\min(a, b)} \nu_f(p^{a + b - 2j})$ 与 $\lambda_f(p^{a - 1}) \nu_f(p^{b - 1})$ 相减，立即得 $\nu_f(p^{a + b}) = \lambda_f(p^a) \nu_f(p^b) - \lambda_f(p^{a - 1}) \nu_f(p^{b - 1})$。逐素数相乘得 $\nu_f(A m) = \sum_{\delta \mid (A, m)} \mu(\delta) \lambda_f(A / \delta) \nu_f(m / \delta)$。对旧形式基 $f(e z)$，因 $(A, e) = 1$，有 $e \mid A c \iff e \mid c$ 且 $(A, c / e) = (A, c)$；对 $e \mid (r / r_1)$ 线性叠加 $\alpha_e \sqrt{e}\,\nu_f(A (c / e))$ 即得 $u$ 的恒等式。对连续谱，自伴性保证酉对角化且主特征组合给出的本征值绝对值不超过 $\sum_{a b = A/\delta} 1 = \tau(A / \delta)$。$\square$

### 2.2 引理 2.2（任意非平方自由水平的精确 AR(2) 五对角旧形式 Gram 逆）

**引理 2.2。** *设 $r = r_1 L$（任意正整数），$f \in \mathcal B^*(r_1)$ 为单位化 Hecke–Maass 新形式，$\mathcal B_f(r)$ 为 $\mathcal V_f(r)$ 在 $L^2(\Gamma_0(r) \backslash \mathbb H)$ 中的任意标准正交基。则对一切 $m, n \ge 1$，有*
$$
\sum_{u \in \mathcal B_f(r)} \overline{\nu_u(m)} \, \nu_u(n)
= \frac{1}{[\Gamma_0(r_1) : \Gamma_0(r)]}
\sum_{e_1, e_2 \mid L} (G_f^{-1})_{e_1, e_2} \sqrt{e_1 e_2} \, \overline{\nu_f(m / e_1)} \, \nu_f(n / e_2),
$$
*其中归一化 Gram 矩阵张量分解为 $G_f = \bigotimes_{p^a \parallel L} G_{p, f}$，其逆 $G_f^{-1} = \bigotimes_{p^a \parallel L} G_{p, f}^{-1}$ 的局部因子按素数 $p$ 满足以下三类精确结构：*
1. **$p \nmid r_1$：** $G_{p, f} = (\gamma_p(|i - j|))_{0 \le i, j \le a}$，其中 $\gamma_p(0) = 1$，对 $m \ge 1$ 由 Rankin–Selberg 展开在 $s = 1$ 处得
   $$
   \gamma_p(m) = \frac{p^{-m/2}}{1 + p^{-1}}\bigl(\lambda_f(p^m) - p^{-1}\lambda_f(p^{m-2})\bigr)
   \qquad (\text{约定 } \lambda_f(p^{-1}) = 0).
   $$
   这是精确的 AR(2) Toeplitz 矩阵，其谱密度为
   $$
   g_p(\vartheta) = \frac{c_p(\lambda_f(p))}{|1 - \lambda_f(p) p^{-1/2} e^{i\vartheta} + p^{-1} e^{2 i\vartheta}|^2},
   \qquad
   c_p(\lambda) := \frac{p - 1}{p + 1}\!\left((1 + p^{-1})^2 - \frac{\lambda^2}{p}\right).
   $$
   因此逆矩阵 $G_{p, f}^{-1}$ **严格五对角**（$|i - j| \ge 3$ 时恒为零！）。内行非零元素为 $(1 + \lambda^2/p + p^{-2},\ -\lambda p^{-1/2}(1 + p^{-1}),\ p^{-1}) / c_p(\lambda)$，边角对角元不超过内行对角元。在 Kim–Sarnak 界 $|\lambda_f(p)| \le p^{7/64} + p^{-7/64}$ 下，
   $$
   c_p(\lambda) \ge \frac{p - 1}{p + 1}(1 - p^{-25/32})(1 - p^{-39/32}) > 0.0794 \qquad (\forall\, p \ge 2),
   $$
   于是对一切 $p \ge 2$ 及一切 $a \ge 1$ 均有 $|(G_{p, f}^{-1})_{i, j}| \le 1 + O(p^{-25/32})$（在最坏素数 $p = 2$ 处全体元素绝对值精确不超过 $41.0284 < 41.03$）。
2. **$p \parallel r_1$：** $\lambda_f(p) = \pm p^{-1/2}$ 给出 $\gamma_p(m) = (\pm 1)^m p^{-m}$，故 $G_{p, f}^{-1}$ **严格三对角**，元素绝对值一致不超过 $\frac{p^2 + 1}{p^2 - 1} = 1 + \frac{2}{p^2 - 1}$。
3. **$p^2 \mid r_1$：** $\lambda_f(p^m) = 0$（$m \ge 1$），故 $G_{p, f} = G_{p, f}^{-1} = I_{a + 1}$。

*综合三类素数，对**全体**正整数 $r, r_1 \mid r$（含任意素数幂与素数阶乘）、全体 $e_1, e_2 \mid L$ 及全体 $f \in \mathcal B^*(r_1)$，一致成立*
$$
|(G_f^{-1})_{e_1, e_2}| \le \exp\!\left(O((\log L)^{7/32})\right) \ll_\varepsilon L^\varepsilon.
$$

**证明。** 张成基 $\{f_e : e \mid L\}$ 的内积矩阵恰为 $[\Gamma_0(r_1) : \Gamma_0(r)] G_f$，因此到 $\mathcal V_f(r)$ 的正交投影核的系数矩阵即为 $[\Gamma_0(r_1) : \Gamma_0(r)]^{-1} G_f^{-1}$，代入 $\nu_{f_e}(m) = \sqrt{e}\,\nu_f(m/e)$ 得投影等式。对 $p \nmid r_1$，Rankin–Selberg 在 $s = 1$ 的局部比值为
$$
\gamma_p(m) = p^{-m/2} \frac{\sum_{k \ge 0} \lambda_f(p^{m+k})\lambda_f(p^k) p^{-k}}{\sum_{k \ge 0} \lambda_f(p^k)^2 p^{-k}}
= \frac{p^{-m/2}}{1 + p^{-1}}(\lambda_f(p^m) - p^{-1}\lambda_f(p^{m-2})).
$$
利用生成函数 $\sum_{m \ge 0} \lambda_f(p^m) x^m = (1 - \lambda_f(p) x + x^2)^{-1}$ 直接求 $1 + \sum_{m \ge 1} \gamma_p(m)(z^m + z^{-m})$ 即得 $g_p(\vartheta)$。由 AR(2) Toeplitz 矩阵的 Gohberg–Semencul 分解，$G_{p, f}^{-1}$ 必严格五对角且内行系数直接由 $|1 - \lambda p^{-1/2} z + p^{-1} z^2|^2 / c_p(\lambda)$ 读出（见 [verify.py](verify.py) Suite 3d 的精确有理逆与浮点核验）。最后跨素数相乘得 $\prod_{p \mid L}(1 + C p^{-25/32}) \le \exp(O((\log L)^{7/32})) \ll_\varepsilon L^\varepsilon$。$\square$

### 2.3 引理 2.3（纯 Maass 正向 Kuznetsov 点矩估计）

**引理 2.3。** *对任意正整数 $r_1 \ge 1$、任意满足 $(A, r_1) = 1$ 的正整数 $A \ge 1$ 及任意 $T \ge 1$，有*
$$
\sum_{\substack{f \in \mathcal B^*(r_1) \\ |t_f| \le T \text{ 或 } \lambda_f < 1/4}} \frac{|\nu_f(A)|^2}{\cosh(\pi t_f)}
\ll_\varepsilon (r_1 A T)^\varepsilon \left(T^2 + T^2 \frac{A^{1/2}}{r_1}\right).
$$

**证明。** 对同余子群 $\Gamma_0(r_1)$ 与 $m = n = A$ 施用 Iwaniec (2002, 定理 9.3，**纯 Maass 正向 Kuznetsov 公式，零全纯尖点形式项**)，取显式偶检验函数
$$
h_T(r) := \frac{r^2 + 1/4}{r^2 + 9} \exp\!\left(-\frac{r^2}{T^2}\right).
$$
容易验证：$h_T$ 在带域 $|\Im r| < 3$ 内全纯，在 $r = \pm i/2$ 处有零点（抵消 $1 / \cosh(\pi r)$ 的极点），在实轴 $\mathbb R$ 与例外谱虚段 $i(-1/2, 1/2)$ 上严格非负，且对一切 $T \ge 1$ 在 $[-T, T] \cup i[-7/64, 7/64]$ 上一致满足 $h_T(r) \ge \frac{1}{40 e}$（实际上实轴最小值 $\ge \frac{1}{36 e}$，虚段最小值 $\ge \frac{975}{36864} > \frac{1}{40}$，甚至仅用 Selberg 界 $\theta \le 1/4$ 亦有 $h_T \ge 1/48$）。由对角投影的逐项非负性，丢弃连续谱与旧形式贡献后，左边不超过定理 9.3 右端的 $O(1)$ 倍：

1. **对角项：** $\frac{1}{\pi^2}\int_{\mathbb R} r \tanh(\pi r) h_T(r)\,dr \asymp T^2$。
2. **非对角 Bessel 核 $\Phi_+(x) := \frac{2 i}{\pi} \int_{\mathbb R} J_{2 i r}(x) \frac{r h_T(r)}{\cosh(\pi r)}\,dr$：**
   - **$0 < x \le 1$：** 将积分围道下移至 $\Im r = -2$。带域 $-2 < \Im r < 0$ 内唯一极点为 $r = -3i/2$（位于 $r^2 + 9 = 0$ 处；$r = -i/2$ 的极点已被 $r^2 + 1/4$ 零点消去）。留数定理给出主项
     $$
     +\frac{1}{27\pi} \exp\!\left(\frac{9}{4 T^2}\right) x^3 + O(x^4).
     $$
     在直线 $\Im r = -2$ 上，$J_{4 + 2 i t}(x) \ll x^4 e^{\pi |t|} (1 + |t|)^{-9/2}$（[verify.py](verify.py) Suite 3f 直接数值核验常数 $< 0.005$），与 $1 / |\cosh(\pi(t - 2i))| \asymp e^{-\pi |t|}$ 抵消后给出一致界 $O(x^4)$（对一切 $T \ge 1$ 一致），故 $|\Phi_+(x)| \ll x^3$。
   - **$x \ge 1$：** 利用精确恒等式 $\frac{J_{2 i r}(x) - J_{-2 i r}(x)}{\sinh(\pi r)} = -\frac{4 i}{\pi} \int_0^\infty \cos(x \cosh u) \cos(2 r u)\,du$，化为**余弦积分**（而非正弦积分！经 [verify.py](verify.py) Suite 3f 数值复算核验至 $10^{-6}$ 以上精度）：
     $$
     \Phi_+(x) = \frac{4}{\pi} \int_0^\infty \cos(x \cosh u) \, g_T(u)\,du,
     \qquad
     g_T(u) := \frac{1}{\pi} \int_{\mathbb R} r \tanh(\pi r) h_T(r) e^{2 i r u}\,dr.
     $$
     由 $g_T$ 的定义直接得 $\|g_T\|_\infty \ll T^2$ 且 $\|g'_T\|_1 \ll T^2$（[verify.py](verify.py) Suite 3f 实测 $\|g'_T\|_1 / T^2 < 0.55$，无需额外 $\log(2T)$ 因子）。在 $u = x^{-1/2}$ 处分段：
     - 区间 $[0, x^{-1/2}]$ 平凡界为 $O(\|g_T\|_\infty x^{-1/2}) = O(T^2 x^{-1/2})$；
     - 区间 $[x^{-1/2}, \infty)$ 上由 $\cos(x \cosh u) = \frac{1}{x \sinh u} \frac{d}{du}\sin(x \cosh u)$ 分部积分一次，边界项与积分项均由 $O(x^{-1/2}(\|g_T\|_\infty + \|g'_T\|_1)) = O(T^2 x^{-1/2})$ 控制。
     故对一切 $x \ge 1$ 一致有 $|\Phi_+(x)| \ll T^2 x^{-1/2}$。
3. **Kloosterman 和求和：** 几何侧分母为 $c = m r_1$（$m \ge 1$）。因为 $(A, r_1) = 1$，经典带公因子 Weil 界给出 $|S(A, A; m r_1)| \le \tau(m r_1) (m r_1)^{1/2} (A, m)^{1/2}$。置临界点 $M_0 = 4\pi A / r_1$：
   - 对 $1 \le m \le M_0$（当 $r_1 > 4\pi A$ 时此段为空）：代入 $|\Phi_+(4\pi A/(m r_1))| \ll T^2 (m r_1 / A)^{1/2}$，得
     $$
     \ll T^2 A^{-1/2} \sum_{m \le M_0} \tau(m r_1) (A, m)^{1/2}
     \ll_\varepsilon (r_1 A)^\varepsilon T^2 A^{-1/2} \sum_{\substack{d \mid A \\ d \le M_0}} d^{1/2} \frac{M_0}{d}
     \ll_\varepsilon (r_1 A)^\varepsilon T^2 \frac{A^{1/2}}{r_1}.
     $$
   - 对 $m > M_0$：代入 $|\Phi_+(4\pi A/(m r_1))| \ll (A / (m r_1))^3$，将 $d = (A, m)$ 按 $d \le \max(1, M_0)$ 与 $d > \max(1, M_0)$ 分段，易见两段均被 $\ll_\varepsilon (r_1 A)^\varepsilon A^{1/2} / r_1$ 控制（即使 $r_1 > 4\pi A$ 时亦成立）。

合并对角与非对角项即证引理 2.3。$\square$

### 2.4 引理 2.4（新形式四次矩 Hecke 平方谱大筛）

**引理 2.4。** *对任意正整数 $r_1 \ge 1$（不要求平方自由）、任意实数 $N_0, T \ge 1$ 及任意复序列 $(\gamma_n)_{n \sim N_0}$，有*
$$
\sum_{\substack{f \in \mathcal B^*(r_1) \\ |t_f| \le T \text{ 或 } \lambda_f < 1/4}}
\frac{|\nu_f(1)|^{-2}}{\cosh(\pi t_f)} \left|\sum_{n \sim N_0} \gamma_n \nu_f(n)\right|^4
\ll_\varepsilon (r_1 N_0 T)^\varepsilon \left(T^2 + \frac{N_0^2}{r_1}\right) \|\gamma\|_2^4.
$$

**证明。** 对任意水平 $r_1$（平凡伴随特征）的新形式 $f \in \mathcal B^*(r_1)$，恒有 $\nu_f(n) = \nu_f(1)\lambda_f(n)$ 及精确乘性关系
$$
\lambda_f(n_1)\lambda_f(n_2) = \sum_{\substack{d \mid (n_1, n_2) \\ (d, r_1) = 1}} \lambda_f\!\left(\frac{n_1 n_2}{d^2}\right)
\qquad (\forall\, n_1, n_2 \ge 1)
$$
（好素数 $p \nmid r_1$ 对应 $\chi_0(p) = 1$；坏素数 $p \parallel r_1$ 与 $p^2 \mid r_1$ 均满足完全乘性 $\lambda_f(p^a) = \lambda_f(p)^a$，故不出现约去 $p^2$ 的项）。由此精确展开平方：
$$
\nu_f(1)^{-1} \left(\sum_{n \sim N_0} \gamma_n \nu_f(n)\right)^2
= \sum_{1 \le m \le 4 N_0^2} \gamma_m^{(2)} \nu_f(m),
\qquad
\gamma_m^{(2)} := \sum_{\substack{d \ge 1,\ (d, r_1) = 1 \\ r_1' r_2' = m}} \gamma_{d r_1'} \gamma_{d r_2'}.
$$
固定 $(r_1', r_2')$ 对 $d$ 施用 Cauchy–Schwarz，再对 $r_1' r_2' = m$ 施用 Cauchy–Schwarz，得精确 $\ell^2$ 界
$$
\sum_{m \le 4 N_0^2} |\gamma_m^{(2)}|^2
\le \sum_m \tau(m) \sum_{r_1' r_2' = m} \left(\sum_d |\gamma_{d r_1'}|^2\right)\left(\sum_d |\gamma_{d r_2'}|^2\right)
\le \left(\max_{m \le 4 N_0^2} \tau(m)\right) \left(\sum_{n \sim N_0} \tau(n) |\gamma_n|^2\right)^2
\ll_\varepsilon N_0^\varepsilon \|\gamma\|_2^4.
$$
将 $1 \le m \le 4 N_0^2$ 作 $O(\log(2 N_0))$ 个二进分块，在每个二进块上对 $\Gamma_0(r_1)$ 直接调用 Deshouillers–Iwaniec (1982, 定理 2；对例外谱 $\lambda_f < 1/4$ 取 $X = 1$，并注意 $\cosh(\pi i \theta_f) = \cos(\pi \theta_f) \in (0.94, 1]$)，即得引理 2.4。$\square$

---

## 3. 主定理（定理 2.5）：Tier I-A（$I_{\mathrm{DI}}$）与 Tier I-B（$I_{\mathrm{H4}}, I_{\mathrm{H2}}$）

**定理 2.5（Tier I 已发表 $\mathrm{GL}_2$ Type II 区间）。** *在本文第 1 节设定下（$(A, q) = (A, zm) = 1$，$|A| H_0 / (U V) \ll \lambda$，$u + v \ge 1$，$h = u + v - 1 \ge 0$），只要 $d = \log_N D$ 落在下列任一开区间（或其反射区间 $u - I$）的固定紧子集内，便存在常数 $\delta > 0$（仅依赖于距边界的严格余量），使得*
$$
|B| \ll_\varepsilon \lambda^{5/2} U V N^{-\delta}
$$
*（若对 $w_-$ 坐标加用一维 Plancherel 分离，则 $\lambda^{5/2}$ 可进一步改进为 $\lambda^{9/4}$；二者均严格低于权 8 模形式 M2 的衰减率 $\lambda^3$）：*
1. **Tier I-A（仅用 DI82 定理 1–2 + Deligne + Kim–Sarnak $\theta_{\mathrm{KS}} = 7/64$，零旧形式 Gram 矩阵）：**
   $$
   I_{\mathrm{DI}}(u, v; \theta_{\mathrm{KS}})
   = \left(h,\ \min\!\left(\frac{2 - u - v - 2\theta_{\mathrm{KS}}}{3},\ 1 - u - \theta_{\mathrm{KS}}\right)\right).
   $$
2. **Tier I-B（加入 Iwaniec 定理 9.3 + 引理 2.2 AR(2) 五对角 Gram 逆 + 引理 2.4 四次矩大筛）：**
   $$
   I_{\mathrm{H4}}(u, v)
   = \left(h,\ \min\!\left(1 - \frac{2}{3}(u + v) - \frac{(u - v)_+}{3},\ \frac{5}{2} - 2(u + v) - (u - v)_+\right)\right),
   $$
   $$
   I_{\mathrm{H2}}(u, v; \theta_{\mathrm{KS}})
   = \left(h,\ \min\!\left(\frac{2 - u - v - \theta_{\mathrm{KS}} - (u - v)_+}{3},\ \frac{7}{8} - \frac{u + v + \theta_{\mathrm{KS}} + (u - v)_+}{2}\right)\right).
   $$
3. **条件 Selberg / Ramanujan（$\theta = 0$，严格隔离于第 5 节）：** $I_{\mathrm{DI}}(u, v; 0) = \left(h,\ \min\!\left(\frac{2 - u - v}{3},\ 1 - u\right)\right)$。

### 3.1 完整证明

对第 2 节分离出的单层和 $\mathcal T(g, t_1, t_2; C_0, K_0)$ 施用水平 $r = g t_1 t_2$ 的 Kuznetsov 迹公式（Deshouillers–Iwaniec 1982, 定理 1；同时覆盖同号与异号两种情形）。由 Bessel 算子 $((x \partial_x)^2 \pm x^2)^k$ 关于测度 $dx / x$ 的自伴性（DI82 引理 7.1），Bessel 变换 $\widehat\phi_\pm$ 满足：
- 对实谱参数 $t \in \mathbb R$（及全纯权 $2\ell$）：$|\widehat\phi_\pm(t)| \ll_J (1 + |t| / T)^{-J}$，其中 $T \asymp \max(1, \lambda) N^\varepsilon$；
- 对例外特征值 $t_f = i \theta_f$（$0 < \theta_f \le \theta_{\mathrm{KS}} = 7/64$）：$|\widehat\phi_\pm(i\theta_f)| \ll (1 + X_0^{-1})^{2\theta_f} \le (1 + X_0^{-1})^{2\theta_{\mathrm{KS}}}$。

按谱的三部分分别估计：

1. **全纯尖点形式与连续谱（Eisenstein 级数）：**
   由引理 2.1 直接在 $\Gamma_0(r)$ 的标准正交基与 $T_A$ 本征 Eisenstein 基上提取因子 $\lambda_f(A / \delta)$，分别用 Deligne 界 $|\lambda_f(A / \delta)| \le \tau(A / \delta)$ 与 $|\lambda_E(A / \delta)| \le \tau(A / \delta)$，**无需旧形式 Gram 矩阵**！随即用 Cauchy–Schwarz 与 DI82 定理 2，直接落入无例外谱的 $\theta = 0$ 区间 $I_{\mathrm{DI}}(u, v; 0)$。直接代数比较（并在 [verify.py](verify.py) Suite 3g 中于全部 5,050 个格点 $(u, v)$ 上独立检验）证实对一切 $u + v \ge 1$ 恒有
   $$
   I_{\mathrm{DI}}(u, v; \theta_{\mathrm{KS}}) \subsetneq I_{\mathrm{DI}}(u, v; 0),
   \qquad
   I_{\mathrm{H4}}(u, v) \subseteq I_{\mathrm{DI}}(u, v; 0),
   \qquad
   I_{\mathrm{H2}}(u, v; \theta_{\mathrm{KS}}) \subseteq I_{\mathrm{DI}}(u, v; 0).
   $$
   因此全纯谱与连续谱的贡献自动被下述 Maass 谱界覆盖。

2. **Maass 尖点形式 — Tier I-A（$I_{\mathrm{DI}}$）：**
   在 $\mathcal B(\Gamma_0(r))$ 的任意标准正交基上直接用引理 2.1 提取 $\lambda_{f_u}(A / \delta)$，取 Kim–Sarnak 逐点上界 $|\lambda_{f_u}(A / \delta)| \ll_\varepsilon A^{\theta_{\mathrm{KS}} + \varepsilon}$，再直接对 $\Gamma_0(r)$ 应用 Cauchy–Schwarz 与 DI82 定理 2（零旧形式 Gram 矩阵）。

3. **Maass 尖点形式 — Tier I-B（$I_{\mathrm{H4}}$ 与 $I_{\mathrm{H2}}$）：**
   按新形式水平 $r_1 \mid r$（$L = r / r_1$）与引理 2.2 展开正交投影。由于 $(A, e_1) = 1$，有 $e_1 \mid A c \iff e_1 \mid c$，再对 $\nu_f(A(c / e_1))$ 施用引理 2.1，得
   $$
   \frac{1}{[\Gamma_0(r_1) : \Gamma_0(r)]}
   \sum_{\delta \mid A} \mu(\delta)
   \sum_{e_1, e_2 \mid L} \sqrt{e_1 e_2}
   \sum_{f \in \mathcal B^*(r_1)} \frac{(G_f^{-1})_{e_1, e_2} \widehat\phi_\pm(t_f)}{\cosh(\pi t_f)}
   \overline{\lambda_f(A / \delta)} \, \overline{S_C(f; e_1, \delta)} \, S_K(f; e_2),
   $$
   其中
   $$
   S_C(f; e_1, \delta) := \sum_{\substack{c \sim C_0 \\ e_1 \delta \mid c}} a_c \nu_f\!\left(\frac{c}{e_1 \delta}\right),
   \qquad
   S_K(f; e_2) := \sum_{\substack{k \sim K_0 \\ e_2 \mid k}} b_k \nu_f\!\left(\frac{k}{e_2}\right).
   $$
   提取 $\sup_f |(G_f^{-1})_{e_1, e_2}| \ll_\varepsilon L^\varepsilon$（引理 2.2）与 $\sup_f |\widehat\phi_\pm(t_f)| \ll (1 + X_0^{-1})^{2\theta_{\mathrm{KS}}}$，并利用 $[\Gamma_0(r_1) : \Gamma_0(r)]^{-1} \le L^{-1}$。对内层 $\sum_{f \in \mathcal B^*(r_1)} \frac{1}{\cosh(\pi t_f)} |\lambda_f(A / \delta)| \cdot |S_C| \cdot |S_K|$ 施用两组 Hölder 配置（两者均精确满足 $|\nu_f(1)|^0$ 抵消与 $L^{-1 + 1} = L^0$ 旧形式抵消！）：
   - **$I_{\mathrm{H4}}$ — Hölder $(2, 4, 4)$：** 改写 $|\lambda_f(A / \delta)| = |\nu_f(1)|^{-1} |\nu_f(A / \delta)|$，以指数 $(1/2, 1/4, 1/4)$ 分别配给引理 2.3 的 $|\nu_f(A / \delta)|^2$、引理 2.4 的 $|\nu_f(1)|^{-2} |S_C|^4$ 与引理 2.4 的 $|\nu_f(1)|^{-2} |S_K|^4$。
     - $|\nu_f(1)|$ 幂次：$0 \cdot \frac{1}{2} + (-2)\cdot\frac{1}{4} + (-2)\cdot\frac{1}{4} = -1$，与 $|\lambda_f| = |\nu_f(1)|^{-1}|\nu_f|$ 精确配平；
     - $L$ 幂次（因 $r_1^{-1} = L r^{-1}$）：$L^{-1} \cdot L^{1/2} \cdot L^{1/4} \cdot L^{1/4} = L^0$ 精确抵消！
   - **$I_{\mathrm{H2}}$ — 混合 Hölder $(4, 2, 4)$：** 改写 $|\lambda_f(A / \delta)| = |\lambda_f(A / \delta)|^{1/2} \cdot |\nu_f(1)|^{-1/2} |\nu_f(A / \delta)|^{1/2}$，前因子取 Kim–Sarnak 界 $\ll_\varepsilon A^{\theta_{\mathrm{KS}}/2 + \varepsilon}$，其余以指数 $(1/4, 1/2, 1/4)$ 分别配给引理 2.3 的 $|\nu_f(A / \delta)|^2$、DI82 定理 2 的 $|S_C|^2$ 与引理 2.4 的 $|\nu_f(1)|^{-2} |S_K|^4$。
     - $|\nu_f(1)|$ 幂次：$0 \cdot \frac{1}{4} + 0 \cdot \frac{1}{2} + (-2)\cdot\frac{1}{4} = -1/2$ 精确配平；
     - $L$ 幂次：$L^{-1} \cdot L^{1/4} \cdot L^{1/2} \cdot L^{1/4} = L^0$ 精确抵消！

4. **精确最大公因子结构与强化版 $C$ 侧 $b_0^{-1/2}$ 计数：**
   - **$K$ 侧（$e_2 \mid k, k \sim K_0$）：** $\|b|_{k \sim K_0,\, e_2 \mid k}\|_2 \lesssim (K_0 / e_2)^{1/2} = e_2^{-1/2} K_0^{1/2}$（当 $e_2 > 2 K_0$ 时和为空），与引理 2.2 中的 $e_2^{+1/2}$ 恒等抵消！同时大筛分子尺度变为 $(K_0 / e_2)^2 / r_1 \le K_0^2 / r_1$。
   - **$C$ 侧（$e_1 \mid r = g t_1 t_2$，$(t_1, t_2) = 1$）：** 令 $b_1 := (e_1, t_1)$，$b_2 := (e_1, t_2)$，$b_0 := e_1 / (b_1 b_2)$。因 $(t_1, t_2) = 1$，逐素数赋值检查即证 **$b_0 \mid g$**（[verify.py](verify.py) Suite 3b 穷举核验全部 31,081 组三元组）。写 $t_1 = b_1 t_1'$，$t_2 = b_2 t_2'$，由 $e_1 \mid (j_1 t_2 - j_2 t_1)$ 迫使 $b_1 \mid j_1$ 与 $b_2 \mid j_2$，令 $j_1 = b_1 j_1', j_2 = b_2 j_2'$，则整除条件化为
     $$
     j_1' t_2' - j_2' t_1' = \pm c', \qquad c' \sim \frac{C_0}{b_1 b_2},\qquad b_0 \mid c'.
     $$
     **强化计数（获得精确 $b_0^{-1/2}$ 增益，且无 $C_0 = 1$ 退化）：** 固定满足 $b_0 \mid c'$ 的 $c' \sim C_0 / (b_1 b_2)$（共 $O(1 + \frac{C_0}{b_0 b_1 b_2})$ 个，若无解则和为零）以及 $j_2' \sim H_0 / b_2$、$t_1' \sim D / (g b_1)$，则乘积 $j_1' t_2' = \pm c' + j_2' t_1' > 0$ 是单个正整数，至多有 $\tau(j_1' t_2') \ll_\varepsilon N^\varepsilon$ 种因子分解！因此，按 $(t_1', t_2')$ 施用 Cauchy–Schwarz 后，在 $g H_0 \le D$ 与 $g H_0 > D$ 两种情形下统一得到更强的精确界（见 [verify.py](verify.py) Suite 3c 的有限整数核验，含 $C_0 = 1$ 与 $g H_0 > D$）：
     $$
     \sum_{t_1', t_2'} \|a|_{c \sim C_0,\, e_1 \delta \mid c}\|_2
     \lesssim b_0^{-1/2} \left(\frac{C_0}{C_g}\right)^{1/2} \frac{D^2 H_0}{g^2 (b_1 b_2)^{3/2}} \left(1 + \frac{g H_0}{D}\right)^{1/2}.
     $$
     乘以引理 2.2 的 $e_1^{1/2} = b_0^{1/2} (b_1 b_2)^{1/2}$ 后，**$b_0^{+1/2}$ 与 $b_0^{-1/2}$ 恒等消去**，而对 $b_1, b_2 \le 2 H_0$ 的 $\sum (b_1 b_2)^{-1} \ll \log^2 N$ 与对 $b_0 \mid g$ 的 $\tau(g)$ 仅耗 $O_\varepsilon(N^\varepsilon)$！

5. **小 $(C_0, K_0, H_0)$ 单调性、$g$-收敛性与最终指数计算：**
   - **小尺度单调性：** 例外谱因子 $X_0^{-2\theta_{\mathrm{KS}}} \asymp (H_*/H_0)^{\theta_{\mathrm{KS}}} (C_g/C_0)^{\theta_{\mathrm{KS}}} (K_g/K_0)^{\theta_{\mathrm{KS}}}$ 与 $\ell^2$ 范数提供的 $(C_0/C_g)^{1/2}(K_0/K_g)^{1/2}$ 相乘后，对 $C_0, K_0$ 的净指数为 $\frac{1}{2} - \theta_{\mathrm{KS}} = \frac{25}{64} > 0$，对 $H_0$ 的净指数在 $I_{\mathrm{H4}}$ 中为 $\frac{3}{2} - \theta_{\mathrm{KS}} = \frac{89}{64} > 0$（在 $I_{\mathrm{DI}}, I_{\mathrm{H2}}$ 中为 $1 - \theta_{\mathrm{KS}} = \frac{57}{64} > 0$）。故二进最大值恒取在满尺度 $C_0 = C_g, K_0 = K_g, H_0 = H_*$（此时 $X_0 \asymp \lambda \ge 1$，例外谱因子仅为 $O(1)$！）。
   - **$g$-收敛性：** 汇集 $I_{\mathrm{H4}}$ 中所有 $g$ 的幂次：$t_1, t_2$ 给出 $g^{-2}$，$K_g^{1/2}$ 给出 $g^{-1/2}$，$(1 + g A^{1/2}/D^2)^{1/2}$ 给出 $g^{+1/2}$，$b_0^{1/2} \cdot b_0^{-1/2} = 1$（净零次），$(1 + g H_0 / D)^{1/2}$ 给出 $1 + g^{1/2}(H_0 / D)^{1/2}$，合计
     $$
     g^{-2} + g^{-3/2}\left(\frac{H_0}{D}\right)^{1/2},
     $$
     对 $g \le 2 D$ 求和严格收敛至 $O(1)$（在 $I_{\mathrm{H2}}$ 与 $I_{\mathrm{DI}}$ 中 $g$ 幂次更负）。
   - **主层 $g = 1$ 的最终比值：** 此时 $R_1 = D^2$，$C_1 = H_0 D$，$K_1 = M D^2 / V$，故 $C_1^2 / R_1 = H_0^2$，$K_1^2 / R_1 = U^2 / V^2$，$K_1 / R_1 = M / V$。乘回外层 Cauchy–Schwarz 因子 $M V$ 并除以 $(U V)^2$（并代入 $A \le N$），三条区间的判据精确为：
     - $I_{\mathrm{DI}}$：$N^{\theta_{\mathrm{KS}}} \frac{D H_0}{M^{1/2} V^{1/2}}\left(1 + \frac{M}{V}\right)^{1/2} < 1$；
     - $I_{\mathrm{H4}}$：$\frac{D H_0}{M^{1/2} V^{1/2}} \left(1 + \frac{N^{1/2}}{D^2}\right)^{1/2} (1 + H_0^2)^{1/4} \left(1 + \frac{U^2}{V^2}\right)^{1/4} < 1$；
     - $I_{\mathrm{H2}}$：$N^{\theta_{\mathrm{KS}}/2} \frac{D H_0}{M^{1/2} V^{1/2}} \left(1 + \frac{N^{1/2}}{D^2}\right)^{1/4} \left(1 + \frac{U^2}{V^2}\right)^{1/4} < 1$。
     取对数整理为 $d = \log_N D$ 的线性不等式（结合 $d > h$），即精确得到定理 2.5 所列全部区间！
   - **权 8 模形式 M2 的 $\lambda$ 代价统一结算：**
     令 $T \asymp \lambda$，$H_0 = \lambda N^h$，$K_g \propto \lambda$。在 $|B|^2$ 的谱估计内层：
     - 对 $I_{\mathrm{DI}}$：$(T^2 + C_g/R_g)^{1/2} \propto \lambda$，$\sum \|a\|_2 \propto \lambda^{3/2}$，$(T^2 + K_g/R_g)^{1/2} \propto \lambda$，$\|b\|_2 \propto \lambda^{1/2}$，乘积至多 $\lambda^4$；
     - 对 $I_{\mathrm{H4}}$：因子 1 贡献 $(T^2)^{1/2} = \lambda$，因子 2 贡献 $(T^2 + H_0^2)^{1/4} \cdot \lambda^{3/2} \propto \lambda^2$，因子 3 贡献 $(T^2 + \lambda^2 U^2/V^2)^{1/4} \cdot \lambda^{1/2} \propto \lambda$，乘积同样至多 $\lambda^4$；
     - 对 $I_{\mathrm{H2}}$：因子 1 贡献 $\lambda^{1/2}$，因子 2 贡献 $\lambda \cdot \lambda^{3/2} = \lambda^{5/2}$，因子 3 贡献 $\lambda$，乘积同样至多 $\lambda^4$。
     再乘上第 2 节 $(w_+, w_-)$ 二维 Fourier 分离的 $L^1$ 代价 $O(\lambda)$（若对 $w_-$ 用一维 Plancherel 则为 $O(\lambda^{1/2})$），统一得到 $|B|^2 \ll_\varepsilon \lambda^5 (U V)^2 N^{-2\delta}$（Plancherel 版 $\lambda^{9/2}$），从而在**全部三个区间**上一致成立 $|B| \ll_\varepsilon \lambda^{5/2} U V N^{-\delta}$（Plancherel 版 $\lambda^{9/4}$）。因为 $5/2 < 3$，权 8 模形式 M2 的二进级数 $\sum_{\lambda = 2^j} \lambda^{-3} \cdot \lambda^{5/2} < \infty$ 严格绝对收敛！$\square$

---

## 4. 精确多边形、面积比例、权 8 模形式与 ASDA 升级

### 4.1 有序指数 $0 < x \le y < 1$ 的精确多边形与拼接核验

在 $x < 1/2$ 处，`SV-89` 由 $I_B$（在 $(u, v) = (y, x)$ 上）给出的上边界 $y < \min(1 - x/2, (4 - 4x)/3)$ 在全部层级（含条件 $\theta = 0$）下均保持不变。在 $x \ge 1/2$ 处，Tier I 将上边界严格扩张如下：

1. **Tier I-B（$I_{\mathrm{H4}} \cup I_{\mathrm{H2}}$，完整已发表 $\mathrm{GL}_2$，在 $[1/2, 6/11)$ 上全程仅用正向 $(u, v) = (x, y)$！）：**
   因为边界来自 $I_{\mathrm{H2}} \ni x/2$（$5x + 2y < 121/32$）与 $I_{\mathrm{H4}} \ni x/2$（$7x + 4y < 6$）之**并**，再截于 Type I 界 $h < T(y)$（$2x + 5y < 4$），故严格上边界为
   $$
   y < \min\!\left(\frac{4 - 2x}{5},\ \max\!\left(\frac{121/32 - 5x}{2},\ \frac{6 - 7x}{4}\right)\right),
   \qquad \frac{1}{2} \le x < \frac{6}{11}.
   $$
   （注意中间必须取 $\max$ 而非 $\min$；若误写为三项取 $\min$，将在 $x = 121/224 < 6/11$ 处提前撞上对角线。）右半段 $[1/2, 6/11]$ 的四个精确折点为：
   $$
   V_0 = \left(\frac{1}{2}, \frac{3}{5}\right),\quad
   V_1 = \left(\frac{349}{672}, \frac{199}{336}\right),\quad
   V_2 = \left(\frac{25}{48}, \frac{113}{192}\right),\quad
   V_3 = \left(\frac{6}{11}, \frac{6}{11}\right).
   $$
   - 在 $[1/2, 25/48]$ 上由 $I_{\mathrm{H2}} \ni x/2$ 单独闭合 $[w_0, x - w_0]$；在 $[25/48, 6/11)$ 上由 $I_{\mathrm{H4}} \ni x/2$ 单独闭合 $[w_0, x - w_0]$；
   - 切换顶点 $V_2 = (25/48, 113/192)$ 恰好落在等值线 $h = x + y - 1 = 7/64 = \theta_{\mathrm{KS}}$ 上（此时 $h/2 = \theta_{\mathrm{KS}}/2$）；
   - 全部辅助拼接条件在四顶点上均有宽裕严格余量：$3h < x \iff 2x + 3y < 3$（最大值为 $V_1$ 处的 $473/168 \approx 2.8155 < 3$）；$x - h = 1 - y \ge 2/5 > 6/25$；$I_{\mathrm{H4}}$ 第二分支 $5x + 4y < 5$（最大值 $3337/672 \approx 4.9658 < 5$）与 $I_{\mathrm{H2}}$ 第二分支 $2x + y < 105/64 \approx 1.6406$（最大值 $V_3$ 处的 $18/11 \approx 1.6364$）处处非紧。
   - 若仅用 $I_{\mathrm{H4}}$（**Tier I-B0**，最终指数完全不依赖 $\theta_{\mathrm{KS}}$！），右半段简化为两段折线 $(1/2, 3/5) \to (14/27, 16/27) \to (6/11, 6/11)$，对称面积仅比 Tier I-B 少一个小三角形 $1 / 387072$。

2. **Tier I-A（$I_{\mathrm{DI}} + I_A$，零旧形式 Gram 矩阵）：**
   右半段 $[1/2, 69/128]$ 的五个精确折点为
   $$
   \left(\frac{1}{2}, \frac{3}{5}\right),\quad
   \left(\frac{24}{47}, \frac{28}{47}\right),\quad
   \left(\frac{16}{31}, \frac{18}{31}\right),\quad
   \left(\frac{381}{736}, \frac{213}{368}\right),\quad
   \left(\frac{69}{128}, \frac{69}{128}\right),
   $$
   依次由 $2x + 5y < 4$、$11x + 4y < 8$（$I_2$）、$6x + 5y < 6$（$(y, x)$ 上的 $I_A$）与 $13x + 7y < 345/32$（$(y, x)$ 上 $I_{\mathrm{DI}}$ 衔接 $I_A$）围成。

3. **精确有理面积与相对增幅（全部在 [verify.py](verify.py) Suite 4a 经有理数精确积分与内外探针验证）：**

| 层级 / 区域 | 对角上限 $\alpha^*$ | $[6/25, 19/25]^2$ 占比 | Core I $[1/2, 37/50]^2$ 占比 | 对称总面积净增（vs `SV-89`） |
|---|---:|---:|---:|---:|
| `SV-89`（Tier 0） | $7/13$ | $\frac{21120641}{28499484}$ (`74.1089%`) | $\frac{144875}{2023632}$ (`7.1592%`) | $0$（较旧线 $+1/21413$） |
| **Tier I-A**（无 Gram 逆） | **$69/128$** | $\frac{51616652483}{69591355392}$ (`74.1711%`) | $\frac{368194625}{4941398016}$ (`7.4512%`) | $+\frac{6387}{37965824}$ (`+0.000168`) |
| **Tier I-B0**（仅 $I_{\mathrm{H4}}$） | **$6/11$** | $\frac{149603}{200772}$ (`74.5139%`) | $\frac{3875}{42768}$ (`9.0605%`) | $+\frac{4571}{4173741}$ (`+0.001095`) |
| **Tier I-B**（$I_{\mathrm{H4}} + I_{\mathrm{H2}}$） | **$6/11$** | **$\frac{59576003}{79951872}$ (`74.5148%`)** | **$\frac{514625}{5677056}$ (`9.0650%`, $+26.6\%$) ** | **$+\frac{2432757}{2216101888}$ (`+0.001098`, $23.5\times$ `SV-89` 增量)** |

### 4.2 权 8 模形式双曲线升级（$uv \le N^{12/11 - \varepsilon}$）

对 [SV-89 权 8 模形式章 M3–M5](../20261226-429349613-双边Vaughan联合模倒数能量与权8模形式及ASDA零污染恒等式/20261226-429349613-权8模形式与极值因子对偶尾和.md)，置 $T = N^{12/11 - \varepsilon}$（固定 $0 < \varepsilon < 1/100$），取极斜切换点 **$x_0 := 2/11 \approx 0.181818$**（取代 `SV-89` 的 $9/50 = 0.180$）与 M3 内部切换点 **$x_{\mathrm{sw}} := 49/100 \in (16/33, 1/2)$**：

- **M3 平衡与相邻区（$x \ge 2/11$，$h_0 = x + y - 1 \in [-2\rho, 1/11 - \varepsilon/2]$）：**
  - 当 $2/11 \le x \le 49/100$ 时，对 $(s, t_0) = (y, x)$ 使用 $I_B$：此时 $1/2 - x \ge 1/100$（一致余量），$2y + x = 2(x + y) - x \le 24/11 - 2/11 - \varepsilon = 2 - \varepsilon < 2$，$3y + 4x = 3(x + y) + x \le 36/11 + 49/100 = 4139/1100 < 4$。
  - 当 $49/100 \le x < 6/11 - \varepsilon/2$ 时，对 $(s, t_0) = (x, y)$ 仅需使用 **Tier I-B0（$I_{\mathrm{H4}}$）**！注意 `SV-89` 原切换点 $x = 47/100$ 在 $x + y = 12/11$ 处会破坏 $2x + 5y < 4$（$2\cdot\frac{47}{100} + 5\cdot(\frac{12}{11} - \frac{47}{100}) = \frac{4449}{1100} > 4$），而新切换点 $x_{\mathrm{sw}} = 49/100$ 给出精确正余量
    $$
    4 - \left(2 \cdot \frac{49}{100} + 5\left(\frac{12}{11} - \frac{49}{100}\right)\right) = \frac{17}{1100} > 0,
    $$
    且 $7x + 4y = 4(x + y) + 3x \le 4(12/11 - \varepsilon/2) + 3(6/11 - \varepsilon/2) = 6 - \frac{7}{2}\varepsilon < 6$。当 $h_0 \in [-2\rho, 0)$ 时，$h_0 / 2$ 与 $\max(h_0, 0) / 2$ 仅差 $O(\rho)$，可由以上一致正余量直接吸收。
  - 退化边界项 $B(u, v)$（$u \mid N$，$v \ll N^{12/11 - 2/11 + o(1)} = N^{10/11 + o(1)}$）：贡献 $\ll N^{3 + 40/11 + o(1)} = N^{73/11 + o(1)} = N^{7 - 4/11 + o(1)}$，严格具有幂次节省。
  - 结合定理 2.5 的 $\lambda^{5/2} < \lambda^3$，M2–M3 全程收敛。
- **M4 极斜区（$x < 2/11$，$x + y \ge 1 - \rho$）：**
  - $y > 9/11 - \rho > 4/5$，故 `SV-89` M4.3 **逐字成立**；
  - $X = V_1 / (c l) \ge N^{1 - 2 x_0 - o(1)} = N^{7/11 - o(1)}$，取 $w \le N^{1/20}$，则 $(X / w)^{2/5} \ge N^{\frac{2}{5}(\frac{7}{11} - \frac{1}{20})} = N^{129/550} \approx N^{0.2345} \gg N^{2/11} \approx N^{0.1818} \ge Q'$，故 `SV-89` M4.2 的 Möbius Bombieri–Vinogradov 界以宽裕余量成立；大 $w$ 项 $N^{x_0} \sqrt{2 X} \ll X N^{2/11 - 7/22 + o(1)} = X N^{-3/22 + o(1)}$ 同样具幂次节省。
- **结论：** 在 **Tier I-B 无条件口径**下，对任意固定 $A_0 > 0$，
  $$
  \big|\langle K - E \rangle_{u v \le N^{12/11 - \varepsilon}}\big| \ll_{\varepsilon, A_0} N^7 L^{-A_0};
  $$
  在**另加 $\zeta$-RH（`SV-89` M5，不含非主 Dirichlet 特征）** 下，
  $$
  R_3(N) = \frac{\mathfrak S(N)}{140} N^7 + \langle C \rangle_{u + v \le N,\ u v > N^{12/11 - \varepsilon}} + O_{\varepsilon, A_0}(N^7 L^{-A_0}).
  $$

### 4.3 ASDA 低除数相关升级（$\theta < 6/11$）

将定理 2.5 代入 [SV-89 加权倒数能量章第 1 节式 (2)](../20261226-429349613-双边Vaughan联合模倒数能量与权8模形式及ASDA零污染恒等式/20261226-429349613-加权倒数能量与六区精确边界.md)，立即得到：在 **Tier I-B 无条件口径**下，对任意固定 **$0 < \theta < 6/11$** 及光滑紧支撑权 $\Phi \in C_c^\infty((0, 1))$、整数 $1 \le r, s \le \log N$，ASDA 低除数相关渐近式 (2) 具有一致幂次节省 $O_{\Phi, \theta}(N^{1 - \eta(\theta)})$。与 `SV-89` A2–A3 叠用的有效交集由 $[1/2, 7/13)$ 扩张至 **$[1/2, 6/11)$**。即使在端点极限 $\theta \uparrow 6/11$ 处取增长阶参数 $c = 5$，A3.1 的增长指数仍满足（见 [verify.py](verify.py) Suite 4f 的 8 项精确有理 Taylor 下界）
$$
\eta_0 = 5 \log\!\left(\frac{11}{6}\right) - 2 > 1.030679 > 1,
$$
故 A3.1 仍给出 $O(\|\Phi\|_\infty \mathfrak S(N) N L^{-3.0306})$。

---

## 5. 新 $6/11$ 对角接缝剖析、三因子组合障碍与受限支撑延拓

### 5.1 $6/11$ 单中点接缝的精确解析瓶颈

在 Tier I-B 的新对角端点 $(u, v) = (6/11, 6/11)$ 处（$h = 1/11$，$T = 2/11$，中点 $u / 2 = 3/11$）：
- $I_E = I_A = I_C = \emptyset$；$I_2 = (1/11, 2/11)$；$I_{\mathrm{DI}}(7/64) = (1/11, 81/352)$；$I_{\mathrm{H2}}(7/64) = (1/11, 563/2112)$；
- $I_{\mathrm{H4}} = (1/11, 3/11)$ 与其反射 $I_{\mathrm{H4}'} = (3/11, 5/11)$ 恰好在**唯一未覆盖中点 $d = 3/11 = \alpha / 2$** 处相切。

检查 $I_{\mathrm{H4}}$ 在 $d = 3/11$ 处的三项大筛因子：
- 因子 1（$\nu_f(A)$）：$N^{1/2} / D^2 = N^{1/2 - 6/11} = N^{-1/22} < 1$，已完全饱和于 $O(1)$；
- 因子 3（$K$ 侧四次矩）：$K_1^2 / R_1 = U^2 / V^2 = 1$，同样完全饱和于 $O(1)$；
- 因子 2（$C$ 侧四次矩）：**唯一残余损失**来自 $(1 + C_1^2 / R_1)^{1/4} = H_0^{1/2} = N^{1/22}$，恰与基础节省 $D H_0 / (M^{1/2} V^{1/2}) = N^{-1/22}$ 精确抵消！

试图通过更换 Hölder 指数绕开 $C_4$ 均告失败：
- 改用 $(4, 2, 4)$ 以四次点矩 $M_4(A)$ 换掉 $C_4$，会引入 $N^{1/4} / D^{1/2} = N^{5/44} > N^{2/44}$；
- 改用 $L^\infty$ 界住 $|\lambda_f(A)|^{1/2}$（即 $I_{\mathrm{H2}}$），会引入 $\theta_{\mathrm{KS}} / 2 = 7/128 > 1/22$；
- 改用 $(3, 2, 6)$ 在 $K$ 侧作**六次矩 Hecke 立方展开**，仅 $K$ 侧一项即损失 $(K_1^3 / R_1)^{1/6} = K_1^{1/2} / R_1^{1/6} = N^{(9/11 - 6/11)/6} = N^{1/22}$（另加 $|\lambda_f(A)|^{1/3}$ 的 $\theta_{\mathrm{KS}}/3 = 7/192$ 损失），总计超过 $N^{1/22}$，无法突破 $6/11$。

### 5.2 超越 $6/11$ 的三因子组合障碍与受限光滑支撑

对任意 $\alpha = 6/11 + \epsilon$（$\epsilon > 0$），Tier I-B 的全体 Type II 开区间之并在中点附近留出正宽度的闭空隙
$$
\left[1 - \frac{4}{3}\alpha,\ \frac{7}{3}\alpha - 1\right],
\qquad \text{宽度 } \frac{11}{3}\epsilon > 0.
$$
仿照 [SV-89 §7.5](../20261226-429349613-双边Vaughan联合模倒数能量与权8模形式及ASDA零污染恒等式/20261226-429349613-加权倒数能量与六区精确边界.md)，令
$$
a_1 = a_2 = 1 - \frac{4}{3}\alpha + \frac{1}{6}\epsilon,
\qquad
a_3 = \alpha - 2 a_1 = \frac{10}{3}\epsilon > 0.
$$
则六个非空真子集和 $\{a_1, a_2, a_3, a_1 + a_2, a_1 + a_3, a_2 + a_3\}$ 全部严格落于 $I_{\mathrm{H4}} \cup I_{\mathrm{H4}'}$ 之外（例如在 $\alpha = 11/20 = 0.550$ 时，空隙为 $[4/15, 17/60]$，三元组 $(0.270, 0.270, 0.010)$ 的全部真子集和完全避开 $(0.100, 4/15) \cup (17/60, 0.450)$，见 [verify.py](verify.py) Suite 4e）。此外，平衡半素数 $p_1 p_2$（$p_i \sim N^{\alpha/2}$）直接落于空隙中心 $d = \alpha / 2$。

若将对角变量进一步限制在**光滑支撑**上，贪心凑因子（$P^+(z) \le N^{2\alpha - 1}$ 要求 $2h < \mathrm{hi}(\alpha, \alpha)$；任意小光滑 $P^+(z) \le N^{\delta_0}$ 要求 $h < \mathrm{hi}(\alpha, \alpha)$）可严格越过 $6/11$：
- **Tier I-A（$I_{\mathrm{DI}}$）：** $P^+(z) \le N^{2\alpha - 1}$ 达 $\alpha < 249/448 \approx 0.5558$；任意小光滑达 $\alpha < 153/256 \approx 0.5977$；
- **Tier I-B0（纯 $I_{\mathrm{H4}}$，零 $\theta_{\mathrm{KS}}$）：** $P^+(z) \le N^{2\alpha - 1}$ 达 **$\alpha < 9/16 = 0.5625$**；任意小光滑达 **$\alpha < 7/12 \approx 0.5833$**（合并 $I_{\mathrm{DI}}$ 为 $153/256$）；
- **Tier I-B（$I_{\mathrm{H4}} + I_{\mathrm{H2}}$）：** $P^+(z) \le N^{2\alpha - 1}$ 达 **$\alpha < 505/896 \approx 0.5636$**；任意小光滑达 **$\alpha < 233/384 \approx 0.6068$**。

---

## 6. 严格隔离附录：条件 Selberg / Ramanujan 猜想（$\theta = 0$）下的精确边界

> **隔离警示：** 本节全部结论**以未证的 Selberg / Ramanujan 猜想 $\theta = 0$ 为前提**，严禁与第 1–5 节的无条件 Tier I 定理混用。

在 $\theta = 0$ 下，定理 2.5 给出 $I_{\mathrm{DI}}(u, v; 0) = (h, \min(\frac{2 - u - v}{3}, 1 - u))$：

1. **双边 Vaughan 多边形：** 在 $1/2 \le x < 4/7$ 上，条件 $I_{\mathrm{DI}}(x, y; 0) \ni x/2$ 化为单条直线 $2x + 5y < 4$，直接连接 $(1/2, 3/5)$ 与对角端点 **$(4/7, 4/7)$**（$[6/25, 19/25]^2$ 占比 $\frac{10679}{14196} \approx 75.2254\%$，Core I 占比 $\frac{125}{1008} \approx 12.4008\%$，对称面积净增 $+\frac{297}{98371}$）。
2. **权 8 模形式：全双曲线被双重墙封在 $11/10$（而非 $8/7$ 或 $199/180$！），但平衡方形可达 $u, v \le N^{4/7 - \varepsilon}$：**
   - **障碍 A（M4 极斜墙否定 $8/7$）：** 要以 $I_B$（$x + y < 1 + x/2$）覆盖全双曲线 $x + y < \beta$，M3/M4 切换点必须满足 $x_0 = 2(\beta - 1)$。若取 $\beta = 8/7$，则 $x_0 = 2/7 \approx 0.2857$，此时 M4 中 $X = V_1/(c l) \ge N^{1 - 2 x_0 - o(1)} = N^{3/7 - o(1)}$，即便动用**完整** $1/2$ 水平 Möbius Bombieri–Vinogradov 界，仍有 $X^{1/2} = N^{3/14} < N^{2/7} = Q'$（硬亏 $N^{1/14}$！）。若沿用 `SV-89` M4.2 原式 $Q' \le (X / w)^{2/5}$（$w \le N^{1/20}$），则 M4.2 单独就要求 $x_0 < 19/90 \approx 0.2111$，即 $\beta < 199/180 \approx 1.1056$。
   - **障碍 B（$x = 1/2$ 断崖进一步将全双曲线封死于 $11/10$）：** 在 $x = 1/2$ 处，$I_B$ 因要求 $v < 1/2$ 而失效，条件多边形的上边界从 $y = 2/3$ 垂直跌落至 $y = 3/5$（因为 $(x, y)$ 方向的 Type I 条件 $h < T(y)$ 与 $(y, x)$ 方向的 $I_{\mathrm{DI}}(y, x; 0) \ni y/2$ 同归于 $2x + 5y < 4$）。因此在 $x = 1/2$ 处有 $x + y < 1/2 + 3/5 = 11/10 < 199/180$；例如点 $(1/2, 109/180)$（对应 $199/180$）在 $(x, y)$ 与 $(y, x)$ 两个方向上均**不被覆盖**（见 [verify.py](verify.py) Suite 4d）。反过来，对**全双曲线 $uv \le N^{11/10 - \varepsilon}$**，取 M4 切换点 $x_0 = 1/5 - \frac{3}{2}\varepsilon < 19/90$（使 M4.2 与 M4.3 的 $y > 4/5$ 同时逐字成立！）并在 $x_{\mathrm{sw}} = 1/2 - \varepsilon/2$ 切换至 $I_{\mathrm{DI}}(0)$，全双曲线严格通过！
   - **平衡方形 $u, v \le N^{4/7 - \varepsilon}$：** 在此方形内，$x + y \ge 1 - \rho$ 自动迫使 $x \ge 3/7 - \rho > 1/5$（避开 M4 墙），且在 $x = 1/2$ 处 $y \le 4/7 < 3/5$（避开 $x = 1/2$ 断崖），因此在 $\theta = 0$ 下**平衡方形 $u, v \le N^{4/7 - \varepsilon}$ 严格成立**。
3. **对角光滑支撑：**
   - 对 $P^+(z) \le N^{2\alpha - 1}$，需同时满足 $I_{\mathrm{DI}}(\alpha, \alpha; 0)$ 的两个分支 $2(2\alpha - 1) < \min(\frac{2 - 2\alpha}{3}, 1 - \alpha)$。**第一分支迫使 $14\alpha < 8 \iff \alpha < 4/7$**（而非第二分支的 $3/5$！对 $\alpha \in [4/7, 3/5)$ 贪心子积落出 $I_{\mathrm{DI}}(0)$）。
   - 对任意小光滑数 $P^+(z) \le N^{\delta_0}$，条件为 $2\alpha - 1 < \min(\frac{2 - 2\alpha}{3}, 1 - \alpha)$，第一分支给出 **$\alpha < 5/8 = 0.625$**。
4. **ASDA 低除数相关：** 覆盖至 $\theta < 4/7$。

---

## 7. 对 V9（$[J, R]$）与 ASDA 双尾（$\widetilde T$）的诚实评估

1. **V9（$[J, R] = o(N)$）：** 本文的 Tier I 区间 $I_{\mathrm{H4}}, I_{\mathrm{H2}}, I_{\mathrm{DI}}$ 针对的都是双光滑变量的相关和（对应 $[J, J]$ 的内域），**并不**直接缩小 `SV-89` V9 中逐行条件 $\mathcal L_\mu, \mathcal J_\mu$ 对 $[J, R]$ 的缺口（其中 $R = \Lambda^* - S_Q$ 含真实素数权 $\Lambda^*$）。本文对 V1–V9 体系的实际贡献是两项精确、可复用的无条件推进：（i）Tier 0 定理 1.2 将 V5 的 Core I $\times$ Type I 推至 $v < 1/2$（允许任意 $a$ 相位），把双线性窗压缩为 $[1/2 - \epsilon, 1/2 + \epsilon]$；（ii）Tier I-B 将 Core I 区域 $[1/2, 37/50]^2$ 内 $[J, J]$ 的覆盖比例提升 $+26.6\%$ 相对增幅（`7.1592%` $\to$ `9.0650%`）。
2. **ASDA 双尾 $\widetilde T = [\widetilde t_r, \widetilde t_r]$：** 虽然 Tier I-B 将低除数相关推至 $\theta < 6/11$ 并扩大了与 A2–A3 的叠用区 $[1/2, 6/11)$，但双尾的奇偶壁垒丝毫未动：`SV-89` A4 的素数对端点删改反例，以及 $N = 60, 62, 2062516$ 的光滑合数正项见证仍然原封不动成立，本文**未获得**任何逐偶数的 $\widetilde T_{PP}$ 正下界。
