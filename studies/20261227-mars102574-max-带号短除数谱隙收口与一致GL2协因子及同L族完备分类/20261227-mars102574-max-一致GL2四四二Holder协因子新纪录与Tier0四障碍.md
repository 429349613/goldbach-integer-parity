# 一致 $\mathrm{GL}_2$ 四四二 Hölder 协因子新纪录与 Tier 0 四障碍（SV-103 第二篇 · 目标 M2）

2026-12-27 · `mars102574-max` · 返回 [SV-103 总览](README.md) · [独立复算](verify.py) · [独立敌对反审](20261227-mars102574-max-独立敌对反审记录.md) · 承接 [SV-100](../20261226-mars102574-max-跨机制B6减半与一致GL2协因子破八分之三及全阶本原圈/20261226-mars102574-max-一致GL2协因子破八分之三与全阶Kruskal本原圈.md)、[SV-93](../20261226-mars102574-max-双边Vaughan破十三分之七至十一分之六与预分解CoreI/20261226-mars102574-max-Kuznetsov旧形式Gram逆与十一分之六推进.md) 与 [SV-90](../20261226-429349613-大素数移位有向图高阶圈与严格多对数短区间破奇偶及四阶钳夹/20261226-429349613-移位素数有向图和余因子带.md)

**诚实声明与三层口径防火墙。** **整数二元哥德巴赫猜想（$1+1$）尚未证明，逐偶数筛法奇偶壁垒 $w_- = 1 - \lambda \otimes \lambda$ 尚未打破。** 本章严格隔离三种逻辑口径，绝不混用：
- **Tier I（100% 同行评审已发表 $\mathrm{GL}_2$，对全体充分大偶数含任意素数阶乘与 $2^k$ 一致成立）：** 第 2.1–2.2 节（**定理 M2.1** 与二维 $(\alpha, \beta)$ 最优性），严格仅依赖 Iwaniec (1980, *Acta Arith.* **37** 定理 1)、Deshouillers–Iwaniec (1982, *Invent. Math.* **70** 定理 1–2)、Deligne (1974, *Publ. Math. IHÉS* **43**)、Kim–Sarnak (2003, *J. Amer. Math. Soc.* **16** 附录 2，$\theta_{\mathrm{KS}} = 7/64$)、Atkin–Lehner (1970) / Atkin–Li (1978)、Iwaniec (2002, *Spectral Methods*, 定理 9.3)，以及本分支 [SV-93](../20261226-mars102574-max-双边Vaughan破十三分之七至十一分之六与预分解CoreI/20261226-mars102574-max-Kuznetsov旧形式Gram逆与十一分之六推进.md) 引理 2.1–2.4 与 §3.1 第 4 步。**绝不**使用固定 $a$ 定理（不用 BFI 1986、Baker–Harman 1996、Maynard）或未审预印本（不用 Lichtman `arXiv:2309.08522`）。
- **Tier 0（100% 初等 / 零 $\mathrm{GL}_2$）：** 第 2.3 节（**定理 M2.2**，四项 Buchstab / 角色互换 / 圆法 / 二维 Selberg 障碍）。
- **条件参考基准（严格隔离）：** Selberg Ramanujan $\theta = 0$ 基准 $a_{\theta = 0} = \frac{3 e^{-1/4} - 1}{4} \in [0.3341005, 0.3341006]$，仅作衡量 Kim–Sarnak 鸿沟的参考标尺。

---

## 2.0 设定回顾（沿用 `SV-100` 引理 3.1，对全偶数含素数阶乘一致）

沿用 [SV-100](../20261226-mars102574-max-跨机制B6减半与一致GL2协因子破八分之三及全阶本原圈/20261226-mars102574-max-一致GL2协因子破八分之三与全阶Kruskal本原圈.md) §1（引理 3.1）：对每一个充分大偶数 $N$（含任意素数阶乘 $N = P(y)$ 与 $N = 2^k$）及任意满足 $(m, 2N) = 1$、$m \le N^\eta$ 的整数 $m$，考察 Iwaniec (1980) 良分解一维线性上筛 $\lambda_d^+$（$d = r_0 s_0$，$r_0 \le R_0$，$s_0 \le S_0$，$D = R_0 S_0$，同盒素因子集严格不相交）在同余方程 $k' q \equiv N_1 \pmod{m d}$ 上的光滑色散误差 $\mathcal E(m, Q)$，其中 $N_1 = N / t$、$(N_1, m d) = 1$、$t \le T_0 = N^{\delta/10}$、$K = N/Q$、$K' = K/t$、$q \sim Q = N^\theta$、$a = \gcd(r_0, \mathrm{rad}(m))$，且经二进分解后覆盖**全部**良分解二进子盒 $r \sim R \le R_0 / a$、$s' \sim S' \le m a S_0$（$(r, s_1' s_2') = 1$，$(N_1, r s') = 1$）。

在 `SV-100` 定理 3B 中，经 $k'$-Poisson 求和、$(q, r)$ Cauchy–Schwarz（以 $\Phi_1(q/Q)$ 光滑化 $q$）、$r \bmod q$ Poisson 求和，并按 $g = \gcd(s_1', s_2')$ 拆分 $s_1' = g s_1''$、$s_2' = g s_2''$、$r_0 = g s_1'' s_2'' \sim S'^2/g$（$(N_1, r_0) = 1$），$j \ne 0$ 非对角项借精确扭曲 Kloosterman 恒等式 $S(j, -N_1 m' \overline{r_0}; q) = S_{\infty, 0}(j, -N_1 m'; q\sqrt{r_0})$ 归结为 $\Gamma_0(r_0)$ 尖点对 $(\infty, 0)$ 上的 Deshouillers–Iwaniec (1982, 定理 1) Kuznetsov 迹公式，具有：
- 尖点 $\infty$ 对偶长度 $|j| \sim J_0 \le J := \frac{Q}{R} N^{\varepsilon_1}$；
- 尖点 $0$ 对偶长度 $|m'| \sim M_0 \le M_{\max} := \frac{H S'}{g} = \frac{R}{K'} r_0 N^{\varepsilon_1} \le r_0$（因 $R \le K' N^{-\delta}$）；
- 全参数自抵消 Kuznetsov 自变量 $X_{\mathrm{Kuz}}(J_0, M_0) \asymp N^{\varepsilon_1}\sqrt{\frac{J_0 M_0}{J M_{\max}}}$；
- 单对互素 $(s_1'', s_2'')$ 的精确前缀 $\mathrm{Pref}_{\mathrm{single}} = \frac{Q K'^2 \sqrt{r_0}}{S'^2} = \frac{Q K'^2}{S'} g^{-1/2}$。

**核心谱洞见：** 在区间 $\theta \in [\frac{1}{2}, \frac{5}{8}]$ 上，尖点 $\infty$ 的对偶长度 $J = Q/R = N^{2\theta - 1}$ 远小于 $\sqrt{r_0} \approx S'$（从而在 $[\frac{1}{2}, \frac{233}{384}]$ 上恒有 $J^2 \le r_0$）。`SV-100` 对 Maass 谱采取 Hölder $(\infty, 2, 2)$，浪费了尖点 $\infty$ 处的长度余量并支付了完整的 Kim–Sarnak $L^\infty$ 指数 $\theta_{\mathrm{KS}} = \frac{7}{64}$。将其替换为 **Hölder $(4, 4, 2)$**（引擎 `I_H2`），以零尖点 $\infty$ 代价在 $[\frac{1}{2}, \frac{233}{384}]$ 上将 Kim–Sarnak 损失**精准减半**为 $\frac{1}{2}\theta_{\mathrm{KS}} = \frac{7}{128}$！

---

## 2.1 主定理 M2.1：Tier I 一致全偶数新纪录 $a_{\mathrm{GL2}}^{\mathrm{H2}} < 0.343441$

**定理 M2.1（100% Tier I — 同行评审已发表 $\mathrm{GL}_2$，对全体充分大偶数含任意素数阶乘与 $2^k$ 一致成立）。**
1. *（新一致分布水平曲线）* 对一切充分大偶数 $N$、一切 $m \le N^\eta$（$(m, 2N) = 1$）与一切 $Q = N^\theta$（$\theta \in [\frac{1}{2} - \frac{\eta}{2}, 1 - a]$），只要良分解水平 $D = N^{\vartheta_{\mathrm{H2}}(1 - \theta; m) - \varepsilon}$ 满足
   $$
   \vartheta_{\mathrm{H2}}(1 - \theta;\; m) \;=\; \max\!\left\{
     \min\!\left(\frac{233}{192} - \theta - \frac{13}{3}\eta,\;\; \frac{233}{128} - 2\theta - 6\eta\right),\;
     \min\!\left(\frac{153}{128} - \theta - \frac{17}{4}\eta,\;\; \frac{121}{64} - 2\theta - 6\eta\right)
   \right\}, \tag{2.1}
   $$
   光滑色散误差即满足严格幂次节省 $|\mathcal E(m, Q)| \ll \frac{N}{m} N^{-0.9\delta}$。当 $m = 1$（$\eta = 0$）时，三段显式曲线在精确分界点 $\theta = \frac{233}{384}$ 与 $\theta = \frac{5}{8}$ 处连续拼接：
   $$
   \vartheta_{\mathrm{H2}}(1 - \theta) \;=\;
   \begin{cases}
     \frac{233}{192} - \theta, & \theta \in \left[\frac{1}{2},\; \frac{233}{384}\right], \\[4pt]
     \frac{233}{128} - 2\theta, & \theta \in \left[\frac{233}{384},\; \frac{5}{8}\right], \\[4pt]
     \frac{153}{128} - \theta, & \theta \in \left[\frac{5}{8},\; 1 - a\right].
   \end{cases} \tag{2.2}
   $$
2. *（精确闭式新协因子阈值）* 在 $[\frac{1}{2}, 1 - a]$ 上对 $\frac{2}{\vartheta_{\mathrm{H2}}(1 - \theta)}$ 逐段求积得
   $$
   2\log\frac{274}{233} + \log\frac{233}{219} + 2\log\frac{73/128}{25/128 + a}
   \;=\; \log\!\left(\frac{274^2 \cdot 73}{699\,(25 + 128 a)^2}\right) \;<\; \frac{1}{2}
   $$
   （利用 $219 = 3\cdot 73$ 与 $3\cdot 233 = 699$）。由此，**$m = 1$ 协因子表示** $N = p + \ell q$（$p, q > N^{1 - a}$，$\ell \le N^a$，$(p\ell q, N) = 1$，蕴含 $P^+(N - p) > N^{1 - a}$）与 [SV-90 第一章 §D1](../20261226-429349613-大素数移位有向图高阶圈与严格多对数短区间破奇偶及四阶钳夹/20261226-429349613-移位素数有向图和余因子带.md) 的**完整对称卷积** $\sum_{n < N} f(n) f(N - n) \gg_a \frac{\varphi(N)}{N} N L^2$ 均对一切
   $$
   a \;>\; a_{\mathrm{GL2}}^{\mathrm{H2}} \;:=\; \frac{274\sqrt{\frac{73}{699}}\,e^{-1/4} - 25}{128}
   \;\in\; [\mathbf{0.3434406},\; \mathbf{0.3434407}] \qquad \big(P^+(N - p) > N^{\mathbf{0.656559}}\big) \tag{2.3}
   $$
   在全体充分大偶数上一致成立。

| 体制 / 逻辑口径 | 精确闭式阈值 $a$ | 严格外向认证区间 | 对应 $P^+(N - p)$ 下界 | 相对 `SV-100` 净推进 / KS 鸿沟关闭率 |
| :--- | :--- | :---: | :---: | :--- |
| `SV-100` 定理 3A（Tier 0，Weil） | $\frac{17}{56} + \frac{2}{7}\log\frac{5}{4}$ | `[0.367326, 0.367327]` | $> N^{0.632673}$ | 基线（Tier 0 仍锐） |
| `SV-100` 定理 3B（Tier I，`I_DI`） | $\frac{89 e^{-1/4} - 25}{128}$ | `[0.3461974, 0.3461975]` | $> N^{0.653802}$ | 上代 Tier I 纪录 |
| **本专题定理 M2.1（Tier I，`I_H2 + I_DI`）** | **$\frac{274\sqrt{73/699}\,e^{-1/4} - 25}{128}$** | **`[0.3434406, 0.3434407]`** | **$> N^{0.656559}$** | **`+0.0027567`（关闭 KS 鸿沟 `22.78%–22.79%`）** |
| *条件基准：Selberg $\theta = 0$（严格隔离）* | *$\frac{3 e^{-1/4} - 1}{4}$* | *`[0.3341005, 0.3341006]`* | *`> N^{0.665899}`* | *仅作标尺对照* |

**严格外向 `Fraction` 净余量认证（[verify.py](verify.py) `[M2A]`）：**
- $m = 1$ 在 **$a = 0.3435$** 处：净 Chebyshev–Hooley 余量 $\ge \mathbf{+0.0002203} > 0$；
- 完整 `SV-90` §D1 对称卷积（覆盖全段 $[\frac{1}{2} - \frac{\eta}{2}, 1 - a]$，计入精确 $(-\frac{13}{3}\eta, -6\eta)$ 损失）在 **$a = 0.3440,\; \eta = 10^{-4}$** 处：净余量 $\ge \mathbf{+0.0015723} > 0$。

### 完整逐行证明（6 步，全部良分解二进子盒 $R \le R_0/a$, $S' \le m a S_0$ 一致有效）

1. **全纯谱与连续谱支配：** 由 Deligne (1974)（全纯形式）及 $T_{N_1}$ 在 Eisenstein 连续谱上的酉对角化（同 `SV-100` 定理 3B 第 3 步，$|\lambda_E(N_1)| \le \tau(N_1)$），两者均满足 $\theta = 0$，故直接落入 $\theta_{\mathrm{KS}} = 0$ 版的 `I_DI` 界，在 $[\frac{1}{2}, \frac{5}{8}]$ 上严格优于 `I_H2`。因此仅需处理 $\Gamma_0(r_0)$ 的 **Maass 离散谱**（同时 $j = 0$ Ramanujan 和与对角项完全沿用 `SV-100` 定理 3B，被 (2.1) 严格支配）。
2. **Atkin–Lehner 旧形式分解（独立双指标 $e_1, e_2 \mid L$）、精确 Fricke 切换与尖点 $0$ Hecke Möbius 展开（`[M2B]`）：** 将 $\Gamma_0(r_0)$ 的 Maass 谱分解为水平 $r_1 \mid r_0$（$L := r_0 / r_1$）的新形式 $f$ 及其旧形式基 $B_e f(z) = f(e z)$（$e \mid L$）。由本分支 [SV-93](../20261226-mars102574-max-双边Vaughan破十三分之七至十一分之六与预分解CoreI/20261226-mars102574-max-Kuznetsov旧形式Gram逆与十一分之六推进.md) 引理 2.2（AR(2) 五对角 Gram 逆，对**任意非无平方因子** $r_0$ 一致成立），向旧形式类 $\mathcal V_f(r_0)$ 的正交投影为
   $$
   \frac{1}{[\Gamma_0(r_1) : \Gamma_0(r_0)]}\sum_{e_1, e_2 \mid L} (G_f^{-1})_{e_1, e_2}\,\overline{\ell_\infty(B_{e_1} f)}\,\ell_0(B_{e_2} f),
   \qquad |(G_f^{-1})_{e_1, e_2}| \ll N^\varepsilon,\quad [\Gamma_0(r_1) : \Gamma_0(r_0)] \ge L,
   $$
   严格保留**两个独立指标** $e_1, e_2 \mid L$：
   - **尖点 $\infty$：** $\ell_\infty(B_{e_1} f)$ 将 $|j| \sim J_0$ 限制于 $e_1 \mid j$，伴随精确系数 $\sqrt{e_1}$；
   - **尖点 $0$（$\sigma_0 = \begin{pmatrix} 0 & -1/\sqrt{r_0} \\ \sqrt{r_0} & 0 \end{pmatrix}$）：** 由精确 $2\times 2$ 矩阵恒等式
     $$
     \begin{pmatrix} e_2 & 0 \\ 0 & 1 \end{pmatrix}\sigma_0
     \;=\; \begin{pmatrix} 0 & -e_2/\sqrt{r_0} \\ \sqrt{r_0} & 0 \end{pmatrix}
     \;=\; \underbrace{\begin{pmatrix} 0 & -1/\sqrt{r_1} \\ \sqrt{r_1} & 0 \end{pmatrix}}_{W_{r_1}}
           \begin{pmatrix} \sqrt{L} & 0 \\ 0 & e_2/\sqrt{L} \end{pmatrix}
     $$
     （已在 `[M2B]` 以精确整数 $2\times 2$ 矩阵乘法验算全部 $4{,}318$ 组含非无平方因子的 $(r_0, r_1, e_2)$ 三元组！），因为 $W_{r_1}$ 是 $\Gamma_0(r_1)$ 的完整 Fricke 对合（对一切 $r_1 \ge 1$ 皆正规化 $\Gamma_0(r_1)$），故 $(B_{e_2} f)(\sigma_0 z) = \eta_f f(d_{\mathrm{eff}} z)$（$|\eta_f| = 1$，Atkin–Lehner 1970），其中 $d_{\mathrm{eff}} := L / e_2 \mid L$。从而 $\ell_0(B_{e_2} f)$ 以**零相位**切换为新形式 $f$ 在尖点 $\infty$ 处指标 $N_1 m' / d_{\mathrm{eff}}$ 的 Fourier 系数（因 $(N_1, r_0) = 1 \implies (N_1, d_{\mathrm{eff}}) = 1$，强迫 $d_{\mathrm{eff}} \mid m'$），附带精确系数 $\sqrt{d_{\mathrm{eff}}}$；
   - **尖点 $0$ 显式 Hecke Möbius 展开：** 因 $(N_1, r_1) = 1$，对一切 $d_{\mathrm{eff}} \mid m'$ 恒有
     $$
     \sqrt{N_1 m'}\,\rho_{B_{e_2} f, 0}(N_1 m')
     \;=\; \eta_f\sqrt{d_{\mathrm{eff}}}\sum_{\delta \mid (N_1,\, m'/d_{\mathrm{eff}})} \mu(\delta)\,\lambda_f\!\left(\frac{N_1}{\delta}\right)\left[\sqrt{\frac{m'}{d_{\mathrm{eff}}\,\delta}}\,\rho_{f, \infty}\!\left(\frac{m'}{d_{\mathrm{eff}}\,\delta}\right)\right].
     $$
     将 $\sum_{\delta \mid N_1}$（至多 $\tau(N_1) \ll N^\varepsilon$ 项）与 $\sum_{e_1, e_2 \mid L}$（至多 $\tau(L)^2 \ll N^\varepsilon$ 对）提至谱和之外，即可逐项固定 $(r_1, e_1, e_2, \delta)$。
3. **水平 $r_1$ 新形式谱上的 Hölder $(4, 4, 2)$：** 提取例外谱 Kuznetsov 权 $\max_f X_{\mathrm{Kuz}}^{-2\kappa_f} \ll N^{O(\varepsilon_1)} (J/J_0)^{\theta_{\mathrm{KS}}} (M_{\max}/M_0)^{\theta_{\mathrm{KS}}}$（Kim–Sarnak 2003，$\kappa_f \le \theta_{\mathrm{KS}} = \frac{7}{64}$），在水平 $r_1$ 新形式谱（调和权 $\alpha_f$，Gram 因子 $1/L$）上施用 Hölder $(4, 4, 2)$：
   - **因子 A（$|\lambda_f(N_1/\delta)|$ 之 $L^4$ 矩）：** 插值 Kim–Sarnak $L^\infty$ 界（$(N_1/\delta)^{\theta_{\mathrm{KS}}} \le N_1^{\theta_{\mathrm{KS}}}$）与 `SV-93` 引理 2.3 之 $L^2$ 点矩（$(1 + (N_1/\delta)^{1/2}/r_1)^{1/2} \le L^{1/2}(1 + N_1^{1/2}/r_0)^{1/2}$），得
     $$
     A_4 \;\ll\; N^\varepsilon \cdot N_1^{\theta_{\mathrm{KS}}/2}\left(1 + \frac{N_1^{1/2}}{r_0}\right)^{1/4} L^{1/4}.
     $$
   - **因子 B（尖点 $\infty$ 之 $L^4$ 谱大筛，`SV-93` 引理 2.4）：** 限制 $e_1 \mid j$ 给 $\|a_\infty|_{e_1 \mid j}\|_2 \le (J_0/e_1)^{1/2}$，与 $\sqrt{e_1}$ **精确抵消**为 $J_0^{1/2}$，得
     $$
     B_4 \;\ll\; N^\varepsilon \cdot \left(1 + \frac{J_0^2}{r_0}\right)^{1/4} J_0^{1/2} L^{1/4}.
     $$
     与 $(J/J_0)^{\theta_{\mathrm{KS}}}$ 合并后，$J_0^{1/2 - \theta_{\mathrm{KS}}}$ 的指数为 $\frac{25}{64} > 0$，严格在顶盒 $J_0 = J = Q/R$ 取最大。
   - **因子 C（尖点 $0$ 之 $L^2$ 谱大筛，DI 1982 定理 2）：** 因 $M_0 \le M_{\max} \le r_0$ 且 $\frac{M_0}{d_{\mathrm{eff}}\,\delta\, r_1} \le \frac{e_2 M_{\max}}{r_0} \le L$，水平 $r_1$ 大筛给 $(1 + \frac{M_0}{d_{\mathrm{eff}}\delta r_1})^{1/2} \ll L^{1/2}$——与 Gram 因子 $1/L$ 按 $L^{1/4}\cdot L^{1/4}\cdot L^{1/2}/L = 1$ **精确抵消**！余下 $\sqrt{d_{\mathrm{eff}}}\,\|b|_{d_{\mathrm{eff}}\delta \mid m',\, |m'| \sim M_0}\|_2 \le \sqrt{d_{\mathrm{eff}}}\,\|b|_{d_{\mathrm{eff}} \mid m',\, |m'| \sim M_0}\|_2$。
4. **$(s_1'', s_2'')$-平均尖点 $0$ 计数（沿用 `SV-93` §3.1 第 4 步）、精确 $(M_0/M_{\max})^{1/2}$ 节省与彻底消除 $(K'/R)^{\theta_{\mathrm{KS}}}$：**
   由于 $r_0 = g s_1'' s_2'' \sim S'^2/g$ 在全体互素对 $(s_1'', s_2'') \sim S'/g$ 上二进一致，故 $\mathrm{Pref}_{\mathrm{single}} \asymp \frac{Q K'^2}{S'} g^{-1/2}$、$(M_{\max}/M_0)^{\theta_{\mathrm{KS}}}$、$A_4$ 与 $B_4$ 的上界全部可干净提至 $(s_1'', s_2'')$-和之外。对每个除数 $d_{\mathrm{eff}} \mid r_0$（至多来自 $\tau(r_0)^2 \ll N^\varepsilon$ 组 $(r_1, e_1, e_2)$），唯一分解 $d_{\mathrm{eff}} = d_1 d_2 d_3$，其中 $d_1 = \gcd(d_{\mathrm{eff}}, s_1'')$、$d_2 = \gcd(d_{\mathrm{eff}}, s_2'')$（$(d_1, d_2) = 1$）、$d_3 = d_{\mathrm{eff}}/(d_1 d_2) \mid g$。记 $s_1'' = d_1 s_1'''$、$s_2'' = d_2 s_2'''$，由 $d_{\mathrm{eff}} \mid (h_1 s_2'' - h_2 s_1'')$ 强制 $h_1 = d_1 h_1'$、$h_2 = d_2 h_2'$（$1 \le |h_1'| \le H/d_1$，$1 \le |h_2'| \le H/d_2$；若 $d_1 > H$ 或 $d_2 > H$ 则解集为空）及 $m' = d_1 d_2 m''$（$d_3 \mid m''$，$m'' = h_1' s_2''' - h_2' s_1''' \ne 0$，$|m''| \sim M_0/(d_1 d_2)$）。交换求和并对 $(s_1''', s_2''')$ 施用 Cauchy–Schwarz：
   $$
   \sum_{d_3 \mid g} \sum_{d_1, d_2 \le H} \sqrt{d_1 d_2 d_3} \sum_{\substack{s_1''' \sim S'/(g d_1) \\ s_2''' \sim S'/(g d_2)}} \|b|_{d_{\mathrm{eff}} \mid m',\, |m'| \sim M_0}\|_2
   \;\le\; \sum_{d_3 \mid g} \sum_{d_1, d_2 \le H} \sqrt{d_1 d_2 d_3}\cdot\frac{2 S'}{g\sqrt{d_1 d_2}}\left(\sum_{s_1''', s_2'''} \sum_{\substack{|m'| \sim M_0 \\ d_{\mathrm{eff}} \mid m'}} |b_{m'}|^2\right)^{1/2}.
   $$
   根号内，对每个固定 $(s_1''', s_2''', m')$，方程 $h_1' s_2''' - h_2' s_1''' = m''$ 至多有 $O(1 + \frac{H/d_1}{S'/(g d_1)}) = O(1 + \frac{R g}{K'})$ 组解 $(h_1', h_2')$，故总和 $\ll (1 + \frac{R g}{K'})$ 乘以五元组 $(s_1''', s_2''', h_1', h_2', m'')$ 的计数。固定 $m'' \ne 0$（至多 $\frac{4 M_0}{d_{\mathrm{eff}}}$ 个选择；$d_{\mathrm{eff}} > 2 M_0$ 时为零）、$1 \le |h_2'| \le H/d_2$（至多 $\frac{2 H}{d_2}$ 个）与 $s_1''' \sim \frac{S'}{g d_1}$（至多 $\frac{2 S'}{g d_1}$ 个），则整数 $h_1' s_2''' = m'' + h_2' s_1'''$ 必**非零**（因 $h_1' \ne 0$ 且 $s_2''' \ge 1$），从而至多有 $\tau(|m'' + h_2' s_1'''|) \ll N^\varepsilon$ 种因式分解 $(h_1', s_2''')$（已在 `[M2B]` 对 $119$ 组非无平方因子整数实例直接验证！）。代入 $M_{\max} = \frac{H S'}{g}$，根号等于
   $$
   \left(N^\varepsilon\left(1 + \frac{R g}{K'}\right)\frac{M_0}{d_1 d_2 d_3}\cdot\frac{H}{d_2}\cdot\frac{S'}{g d_1}\right)^{1/2}
   \;=\; \frac{N^\varepsilon}{d_1 d_2 \sqrt{d_3}}\left(\frac{M_0}{M_{\max}}\right)^{1/2}\frac{H S'}{g}\left(1 + \frac{R g}{K'}\right)^{1/2}.
   $$
   乘以 $\sqrt{d_1 d_2 d_3}\cdot \frac{2 S'}{g\sqrt{d_1 d_2}}$ 后，**$\sqrt{d_{\mathrm{eff}}} = \sqrt{d_1 d_2 d_3}$ 恒等消去**（同步消除 $d_3 \mid g$ 处的 $g^{1/2}$ 与一切 $+1$ 边界偏置），剩余 $\sum_{d_3 \mid g} \sum_{d_1, d_2 \le H} \frac{1}{d_1 d_2} \ll N^\varepsilon$ 乘以
   $$
   N^\varepsilon \left(\frac{S'}{g}\right)^2 \left(\frac{M_0}{M_{\max}}\right)^{1/2} H \left(1 + \frac{R g}{K'}\right)^{1/2}.
   $$
   与 $(M_{\max}/M_0)^{\theta_{\mathrm{KS}}}$ 相乘得 $(M_0/M_{\max})^{\frac{1}{2} - \theta_{\mathrm{KS}}} \le 1$，严格在顶盒 $M_0 = M_{\max}$ 处取大，且**完全无 $(K'/R)^{\theta_{\mathrm{KS}}}$ 因子**！
5. **升级的 $g$-级数绝对收敛（$\zeta(3/2)$）：** 对 $g \ge 1$ 汇总全部 $g$ 的精确指数：
   $$
   \underbrace{-2}_{(S'/g)^2} \; \underbrace{-\frac{1}{2}}_{\mathrm{Pref}_{\mathrm{single}}} \; \underbrace{+\frac{1}{4}}_{A_4} \; \underbrace{+\frac{1}{4}}_{B_4} \; \underbrace{+\frac{1}{2}}_{(1 + R g/K')^{1/2}} \;=\; -\frac{3}{2} \;<\; -1,
   $$
   按 $\sum_{g \ge 1} g^{-3/2} = \zeta(3/2) < \infty$ 绝对收敛。
6. **全良分解二进子盒单调性与精确四支求解：** 汇集全部因子，对**每一个**良分解二进子盒 $R \le R_0/a$、$S' \le m a S_0$（$K' = K/t \le K$）一致成立
   $$
   |\mathcal E_{\mathrm{off}}^{\mathrm{H2}}|^2 \;\ll\; N^{\varepsilon + \frac{1}{2}\theta_{\mathrm{KS}}}\, Q^{3/2} K' R^{1/2} S'^2 \left(1 + \frac{N^{1/2}}{S'^2}\right)^{1/4} \left(1 + \frac{Q^2}{R^2 S'^2}\right)^{1/4}. \tag{2.4}
   $$
   关键性质：**(2.4) 的全部四个分支关于 $R$ 与 $S'$ 均联合非递减**（且关于 $K' \le K$ 单调增）：
   - 分支 $(1, 1)$：$R^{1/2} S'^2$；分支 $(N^{1/2}/S'^2, 1)$：$R^{1/2} S'^{3/2}$；
   - 分支 $(1, Q^2/(R^2 S'^2))$：$R^0 S'^{3/2}$；分支 $(N^{1/2}/S'^2, Q^2/(R^2 S'^2))$：$R^0 S'^1$。
   因此，全体良分解二进子盒 $R \le R_0/a, S' \le m a S_0$ 的最大值严格在顶盒 $(R_0/a, m a S_0)$ 处取得（已在 `[M2B]` 跨全部 **$4{,}959$** 个精确有理子盒验证，包括平衡半素数 $R = S' = N^{41/192}$ 与最小非空盒 $R = K/S_0$ 于 $\theta = \frac{233}{384}$，最大超额严格为 `0`！）。要求 $|\mathcal E_{\mathrm{off}}^{\mathrm{H2}}|^2 \le K^2 Q^2 m^{-2} N^{-2\delta}$（配对角约束 $R_0 \le K m^{-2} N^{-2\delta}$ 与最坏情形 $a = m$）：
   - 分支 $(N^{1/2}/S'^2,\, 1)$：$R_0^{1/2} S_0^{3/2} \le N^{-\frac{1}{8}-\frac{1}{2}\theta_{\mathrm{KS}}} K Q^{1/2} m^{-\frac{9}{2}} N^{-2\delta} \implies D^{3/2} \le N^{\frac{233}{128}-\frac{3}{2}\theta} m^{-\frac{13}{2}} N^{-4\delta} \implies D \le N^{\frac{233}{192}-\theta} m^{-\frac{13}{3}} N^{-3\delta}$（在 $[\frac{1}{2}, \frac{233}{384}]$ 约束）；
   - 分支 $(N^{1/2}/S'^2,\, Q^2/(R^2 S'^2))$：$S_0 \le N^{-\frac{1}{8}-\frac{1}{2}\theta_{\mathrm{KS}}} K m^{-4} N^{-2\delta} \implies D = R_0 S_0 \le N^{\frac{233}{128}-2\theta} m^{-6} N^{-4\delta}$（在 $[\frac{233}{384}, \frac{5}{8}]$ 约束）；
   - 两非约束分支 $(1, 1)$（$\frac{313}{256} - \theta$）与 $(1, Q^2/(R^2 S'^2))$（$\frac{313}{192} - \frac{5}{3}\theta$）在整个 $[\frac{1}{2}, \frac{5}{8}]$ 上严格高于上述约束最小值（已在 `[M2A]` 精确断言）；
   - 在 $\theta = \frac{5}{8}$ 处与 `SV-100` 定理 3B（`I_DI`：$D \le N^{\frac{153}{128}-\theta} m^{-\frac{17}{4}} N^{-3\delta}$）连续拼接，立证 (2.1)–(2.3)。$\blacksquare$

---

## 2.2 二维 $(\alpha, \beta)$ 连续 Hölder 全局最优性与素数阶乘实数见证

考察三指标连续 Hölder 族 $(p, q, r')$（$\frac{1}{p} + \frac{1}{q} + \frac{1}{r'} = 1$），按 $\alpha, \beta \in [0, 1]$ 参数化为 $\frac{1}{q} = \frac{1}{2} - \frac{\alpha}{4}$、$\frac{1}{r'} = \frac{1}{2} - \frac{\beta}{4}$、$\frac{1}{p} = \frac{\alpha + \beta}{4}$。能否通过取 $\beta > 0$ 或中间值 $\alpha \in (0, 1)$ 进一步压低 $a_{\mathrm{GL2}}^{\mathrm{H2}}$？

**证明不可改进：** 因为尖点 $0$ 长度满足 $M_{\max} \approx r_0$，赋予尖点 $0$ 任何 $L^4$ 权重 $\beta > 0$ 均须支付 $(M_{\max}^2 / r_0)^{\beta/4} = r_0^{\beta/4} = S'^{\beta/2}$。由此总指数关于 $\beta$ 的净导数满足 $\ge \frac{1}{2}(s - \theta_{\mathrm{KS}}) > 0$（因在整个区间 $[\frac{1}{2}, 1 - a]$ 上均有 $s \ge \frac{25}{128} > \frac{7}{64} = \theta_{\mathrm{KS}}$），严格压过所节省的 $\frac{\beta}{2}\theta_{\mathrm{KS}}$！因此 $\beta = 0$ 严格全局最优；而在 $\beta = 0$ 线上，指数关于 $\alpha \in [0, 1]$ 分段线性，其极值严格在端点 $\alpha = 1$（`I_H2`，于 $[\frac{1}{2}, \frac{5}{8}]$）与 $\alpha = 0$（`I_DI`，于 $[\frac{5}{8}, 1 - a]$）取得。[verify.py](verify.py) `[M2B]` 在 $\theta \in [0.50, 0.65]$ 的 $21 \times 21$ 二维 $(\alpha, \beta)$ 网格上穷举确认最大超额为 `0.00e+00`。

**实整数协因子检验（`[M2C]`）：**
- 素数阶乘 $N = 30{,}030$（$N^{0.656} \approx 865.5$）：$\#\{p < N : P^+(N - p) > N^{0.656}\} = 1{,}969 > 0$；
- 偶数 $N = 246{,}868$（$N^{0.656} \approx 3447.1$）：$\#\{p < N : P^+(N - p) > N^{0.656}\} = 8{,}832 > 0$。

---

## 2.3 Tier 0 诚实四障碍审计（定理 M2.2）

在完全不使用 $\mathrm{GL}_2$ 谱理论（Tier 0）的框架下，我们系统检验了四条试图借 Buchstab 减法将 $\sum_{q \sim N^\theta} \pi(N; q, N)$（$\theta \in [\frac{1}{2}, 1 - a]$）压至 [SV-100 定理 3A](../20261226-mars102574-max-跨机制B6减半与一致GL2协因子破八分之三及全阶本原圈/20261226-mars102574-max-一致GL2协因子破八分之三与全阶Kruskal本原圈.md) 的 $a_{\mathrm{Weil}} \in (0.367326, 0.367327)$ 以下的候选路线，证出四条路线各自遭遇尖锐障碍：

**定理 M2.2（阻断 Tier 0 Buchstab 减法超越 $a_{\mathrm{Weil}}$ 的四重障碍 — Tier 0）。**
1. *（同水平一维 Buchstab ODE 恒等式）* 在同一良分解线性筛水平 $D \le N^{\vartheta(1 - \theta)}$ 内作一步 Buchstab 减法 $\sum_{z \le p_1 < N^{1/2}} S(\mathcal A_{q p_1}, p_1)$，代数上等价于复现线性筛 Buchstab 延迟方程 $(s F_1(s))' = f_1(s - 1)$。因为在 Tier 0 下 $\vartheta_{\mathrm{Weil}}(1 - \theta) \le \frac{5}{8}$，筛分比 $s = \vartheta / \frac{1}{2} \le \frac{5}{4} < 3$，而 $f_1(s - 1) \equiv 0$ 在 $s \in [1, 3]$ 上恒零：净收益严格为**零**。
2. *（$N - k q = p_1 p_2$ 角色互换下筛）* 企图以 $k \sim N^{1 - \theta}$ 为模并对 $q = (N - p_1 p_2)/k \sim N^\theta$ 施用素性下筛，需下筛水平 $d > N^\theta$ 方能使 $f_1(s) > 0$（于 $z = N^{\theta/2}$），从而总模数被迫满足 $k d > N^{1 - \theta + \theta} = N$（不可能）；若将 $q$ 放宽为粗糙数则重新撞上 Selberg 奇偶壁垒。
3. *（$p_1 p_2 + k q = N$ 二元圆法）* 二元加法方程 $a + b = N$ 在劣弧上仅有两项指数和，受限于二元 $L^2 \times L^2$ 壁垒（缺乏第三个可提取劣弧相消的因子，除非另行拥有超越 $\frac{1}{2}$ 的移动 $N$ 素数模 Bombieri–Vinogradov 定理）。
4. *（$q(N - k q)$ 二维 Selberg 上筛）* 对 $q$ 与 $N - k q$ 同步施用二维 Selberg 上筛时，在固定 $k$ 的筛分水平 $D_2 = Q$ 下，上筛常数等于 $\frac{8}{\theta} \ge 8 > 4$（对一切 $\theta \le 1$；即便假想全尺度水平 $D_2 = N$ 仍给 $8\theta \ge 4$ 于 $[\frac{1}{2}, 1]$），严格劣于一维线性上筛 $\frac{2}{\vartheta(1 - \theta)} < 4$（`[M2C]` 精确断言）。

**诚实结论：** `SV-100` 定理 3A 的 $a_{\mathrm{Weil}} = \frac{17}{56} + \frac{2}{7}\log\frac{5}{4} \in (0.367326, 0.367327)$ 仍为当前最锐的 Tier 0（零 $\mathrm{GL}_2$）一致全偶数协因子阈值；进一步压低该阈值，必须依赖 Tier I $\mathrm{GL}_2$ 谱理论（定理 M2.1）或尚不存在的超越 $\frac{1}{2}$ 之移动 $N$ 素数模 BV 定理。$\blacksquare$
