# 一致 $\mathrm{GL}_2$ 协因子带破八分之三与全阶 Kruskal 本原圈统一跃升

署名 `mars102574-max`。2026-12-26。`SV-98`（承接 [SV-95 二维 Buchstab 曲率归约与协因子及三阶圈跃升](../../studies/20261226-mars102574-max-大筛色散猛降B6常数与二维Buchstab曲率及八分之三协因子/20261226-mars102574-max-二维Buchstab曲率归约与协因子及三阶圈跃升.md) 与 [SV-90 移位素数有向图和余因子带](../../studies/20261226-429349613-大素数移位有向图高阶圈与严格多对数短区间破奇偶及四阶钳夹/20261226-429349613-移位素数有向图和余因子带.md)）。

**范围与诚实声明（三层假设防火墙）。** **整数二元哥德巴赫 $1+1$ 尚未证明，逐偶数筛法奇偶壁垒 $w_- = 1 - \lambda \otimes \lambda$（及半程单侧带号权 $\nu_{-, N^{1/2}}$）尚未打破。** 本章严格隔离三种解析口径，绝不混用：
- **Tier 0（100% 无条件 / 零 $\mathrm{GL}_2$ / 零 RH，对全体充分大偶数含任意素数阶乘一致成立）：** 第 1 节**引理 3.1、定理 3A**（仅用 Iwaniec 1980 良分解线性筛与 Weil Kloosterman 和界），以及第 2 节全部结果**引理 4.1–4.3、定理 4A–4B**（对一切偶数 $N \ge 10$ 一致）。
- **Tier I（100% 已发表同行评审 $\mathrm{GL}_2$，对全体充分大移动偶数 $a = N$ 含素数阶乘一致成立）：** 第 1 节**定理 3B**，严格仅使用已发表同行评审且对移动 $a = N$ 一致的定理——Iwaniec (1980, *Acta Arith.* 37 定理 1)、Deshouillers–Iwaniec (1982, *Invent. Math.* 70 定理 1 与定理 2)、Deligne (1974, *Publ. Math. IHÉS* 43) 与 Kim–Sarnak (2003, *J. Amer. Math. Soc.* 16 附录 2，$\theta_{\mathrm{KS}} = 7/64$)。**绝不**使用任何固定 $a$ 定理（BFI 1986、Baker–Harman 1996、Maynard 第一、二篇）或未审预印本（Lichtman `arXiv:2309.08522`）。
- **Tier II / 条件参考（严格隔离）：** 仅在定理 3B 末尾附记 Selberg Ramanujan 猜想 $\theta = 0$ 下的参考阈值 $a_{\theta = 0} = \frac{3 e^{-1/4} - 1}{4} \in (0.334100, 0.334101)$（对照 Fouvry 1984）。

本章全部精确外向舍入常数、有限模验证、扭曲 Kloosterman 恒等式、Kruskal 划分穷举与实整数核验均由 [verify.py](verify.py) 第 4–5 节离线认证通过。

---

## 1　目标 I3：对全体偶数（含素数阶乘）一致突破 $a = \frac{3}{8}$ 协因子带

承接 [SV-95 定理 3A-I](../../studies/20261226-mars102574-max-大筛色散猛降B6常数与二维Buchstab曲率及八分之三协因子/20261226-mars102574-max-二维Buchstab曲率归约与协因子及三阶圈跃升.md) 的 $a > \frac{3}{8} = 0.375$，我们在对**每一个**充分大偶数 $N$（含任意素数阶乘 $N = P(y)$ 与 $2$ 的幂 $N = 2^k$）**一致有效**的前提下，将协因子带严格压低至 $\frac{3}{8}$ 以下，并且同时覆盖：
- **（i）$m = 1$ 非对称协因子带：** $N = p + \ell q$，其中 $p, q$ 为素数，$p, q > N^{1 - a}$，$\ell \le N^a$，$(p\ell q, N) = 1$（蕴含 $P^+(N - p) > N^{1 - a}$ 对全偶数一致）；
- **（ii）`SV-90` 第一章 §D1 完整对称卷积：** 沿用 [SV-90 第一章](../../studies/20261226-429349613-大素数移位有向图高阶圈与严格多对数短区间破奇偶及四阶钳夹/20261226-429349613-移位素数有向图和余因子带.md) 记号 $\rho := \varphi(N)/N$，对称协因子函数 $f$ 满足卷积 $\sum_{n < N} f(n) f(N - n) \gg_a \rho N L^2$（对应 $\sum_{m \le N^\eta,\ (m, 2N) = 1} \frac{1}{m}$ 加权下 $m p + \ell q = N$、$p, q > N^{1 - a}$、$\ell \le N^a$ 的主项质量）。

### 1.1　引理 3.1（短盒 $K = N/Q$ 非二进优控、$z_{\mathrm{FL}}$-拆分基本引理与保 $\lambda_d^+$ 完整的 $a$-拆分）

**引理 3.1（100% Tier 0，对一切偶数含素数阶乘与非无平方因子 $m$ 一致）。** 固定充分大偶数 $N$，任取整数 $m \le N^\eta$ 且 $(m, 2N) = 1$（允许非无平方因子 $m$），将中段素数 $q \in [N^{1/2 - \eta/2}, N^{1 - a}]$ 划分为 $O(\varepsilon^{-1} L)$ 个短区间 $q \in [Q, (1 + \varepsilon) Q]$。定义**真实余因子尺度**

$$
K \;:=\; \frac{N}{Q}
$$

（注意在 $N - m p = k q$ 中，即便对 $m > 1$，$k$ 的真实范围依然是完整的 $1 \le k < N/q \le K$，绝不可随 $m$ 缩窄尺度）。设 $\lambda_d^+$ 为 Iwaniec (1980, *Acta Arith.* 37 定理 1) 水平 $D$、筛限 $z_0 = D^{1/2}$ 的良分解一维线性上筛权，支在满足 $(d, 2N) = 1$ 的无平方因子整数上（**包含素因子 $\ell \mid m$**！），按不相交二进盒分解为 $d = r_0 s_0$（$r_0 \sim R_0$，$s_0 \sim S_0$，$R_0 S_0 \le D$，且 $r_0$ 的全部素因子集合与 $s_0$ 的全部素因子集合严格不相交，从而对任意两个同盒元素 $s_{0,1}, s_{0,2}$ 自动有 $(r_0, s_{0,1} s_{0,2}) = 1$）。则：

1. **捕获全部 $1 \le k < N/q$ 的短盒非二进光滑优控：** 固定非负光滑函数 $\Phi_2 \in C_c^\infty([-\varepsilon, 1 + \varepsilon])$ 优控 $\mathbf{1}_{[0, 1]}$ 且满足 $\widehat\Phi_2(0) = 1 + O(\varepsilon)$，并取 $\Phi_1 \in C_c^\infty([1 - \varepsilon, 1 + 2\varepsilon])$ 优控 $\mathbf{1}_{[1, 1 + \varepsilon]}$（定理 3A 中保留 $\mathbf{1}_{q \in \mathbb P}$；定理 3B 中在 Cauchy–Schwarz 后以 $\Phi_1(q/Q)$ 光滑化 $q$）。因为对一切使 $N - kq \ne 0$ 的整数 $k$ 恒有非负性 $\sum_{d \mid (N - kq)/m} \lambda_d^+ \ge 0$，将 $1 \le k < N/q$ 放大至全体整数 $k \in \mathbb Z$ 并赋权 $\Phi_2(k/K)$ 仅增大上界；而 $k = 0$ 及 $0 < (N - kq)/m < z_0$ 至多贡献 $O(Q) = o(N/(m L^2))$（因 $z_0 = D^{1/2} < N^{0.35} \ll Q$）。从而**同时捕获全部 $1 \le k < N/q$（含子区 $1 \le k < N^a$）**，且无任何 $2$ 倍放大损失。
2. **$z_{\mathrm{FL}}$-拆分基本引理与无分歧 $t$-约除：** 置 $z_{\mathrm{FL}} := \exp(L^{1/2})$ 及 $T_0 := N^{\eta_0}$，其中 $\eta_0 := \delta / 10$（$\delta > 0$ 为定理 3A–3B 的幂次节省指数）。在 $z_{\mathrm{FL}}$ 处拆分 $2N$ 的素因子：
   - 对 $\ell \mid 2N$ 且 $\ell < z_{\mathrm{FL}}$（记 $P_N(z_{\mathrm{FL}}) := \prod_{\ell \mid 2N,\ \ell < z_{\mathrm{FL}}} \ell$），施用水平 $T_0$ 的基本引理上筛（筛选比 $u_0 = \frac{\log T_0}{\log z_{\mathrm{FL}}} = \eta_0 L^{1/2} \to \infty$）：
     $$
     \mathbf{1}_{(k, P_N(z_{\mathrm{FL}})) = 1} \;\le\; \sum_{\substack{t \mid (k, P_N(z_{\mathrm{FL}})) \\ t \le T_0}} \lambda_t^{\mathrm{FL}, +}, \qquad \sum_{t \le T_0} \frac{\lambda_t^{\mathrm{FL}, +}}{t} = \big(1 + O(e^{-\eta_0 L^{1/2}})\big)\prod_{\substack{\ell \mid 2N \\ \ell < z_{\mathrm{FL}}}} \left(1 - \frac{1}{\ell}\right). \tag{3.1}
     $$
   - 对 $\ell \mid 2N$ 且 $\ell \ge z_{\mathrm{FL}}$，直接舍弃条件 $\ell \nmid k$：因为 $N$ 至多含有 $L / \log z_{\mathrm{FL}} = L^{1/2}$ 个此类大素因子，故 $\prod_{\ell \mid 2N,\ \ell \ge z_{\mathrm{FL}}} (1 - \frac{1}{\ell})^{-1} = 1 + O(L^{1/2} e^{-L^{1/2}}) = 1 + o(1)$ 对**一切**偶数 $N$ 一致成立。
   令 $k = t k'$（对应尺度 $K' := K/t = N/(t Q)$）。由于 $t \mid N$ 且 $(t, md) = 1$，同余式 $md \mid (N - t k' q)$ 干净约除 $t$，化为**100% 无分歧同余方程**
   $$
   k' q \;\equiv\; N_1 \pmod{m d}, \qquad N_1 := \frac{N}{t} \in \mathbb Z, \qquad \mathbf{(N_1, m d) = 1} \tag{3.2}
   $$
   （对 $N = 2^k$、任意素数阶乘以及含任意大素因子的偶数 $N$ 均一致无分歧）。
3. **保 $\lambda_d^+$ 完整的 $a$-拆分与精确 $\frac{1}{m}$ 主项相消：** 对 $\lambda_d^+$ 的每个不相交二进盒分量 $d = r_0 s_0$，按 $a := \gcd(r_0, \operatorname{rad}(m)) \le m$ 拆分求和（至多 $\tau(m) \ll N^\varepsilon$ 种取值），并令
   $$
   r := \frac{r_0}{a} \sim R := \frac{R_0}{a}, \qquad s' := m a s_0 \sim S' := m a S_0.
   $$
   则 $r s' = m r_0 s_0 = m d$，**不改动 $\lambda_d^+$ 本身**即严格保持 $(r, m) = 1$、$(r, s_1' s_2') = 1$（对同盒一切 $s_1', s_2'$ 成立）与 $(N_1, r s') = 1$。对 (3.2) 中光滑的 $k'$-和施用 Poisson 求和，零频主项为
   $$
   \mathcal M(m, Q) \;=\; \left(\sum_{\substack{q \in [Q, (1+\varepsilon)Q] \\ q \in \mathbb P}} 1\right)\cdot \frac{(1 + O(\varepsilon)) K}{m}\cdot \left(\sum_{t \le T_0} \frac{\lambda_t^{\mathrm{FL}, +}}{t}\right)\cdot \left(\sum_{\substack{d \le D \\ (d, 2N) = 1}} \frac{\lambda_d^+}{d}\right).
   $$
   因 $\lambda_d^+$ 筛除全部 $\ell < z_0$ 且 $\ell \nmid 2N$ 的素数（**包括 $\ell \mid m$**：在 $kq \equiv N \pmod m$ 条件下，$(N - kq)/m$ 模 $\ell$ 的精确整除密度恰为 $1/\ell$，无论 $m$ 是否无平方因子！），删去 $\ell \mid 2N$ 仅使 $\prod_{w \le \ell < z,\ \ell \nmid 2N}(1 - 1/\ell)^{-1}$ 变小，故 Iwaniec 线性筛公理 $(\Omega_2(1))$ 在素数阶乘上以绝对常数一致成立，且两个欧拉乘积**以零 $\frac{m}{\varphi(m)}$ 损失精确相消**：
   $$
   \frac{1}{m}\prod_{\substack{\ell \mid 2N \\ \ell < z_{\mathrm{FL}}}} \left(1 - \frac{1}{\ell}\right) \prod_{\substack{\ell < z_0 \\ \ell \nmid 2N}} \left(1 - \frac{1}{\ell}\right) \;=\; \frac{1 + o(1)}{m} \prod_{\ell < z_0} \left(1 - \frac{1}{\ell}\right) \prod_{\substack{\ell \mid 2N \\ \ell \ge z_0}} \left(1 - \frac{1}{\ell}\right) \;\le\; \frac{e^{-\gamma} + o(1)}{m\,\log z_0}.
   $$
   于是 $\mathcal M(m, Q) \le \frac{2 + O(\varepsilon)}{\vartheta(Q)\,m}\frac{N}{L}\cdot(\text{$q \in [Q, (1+\varepsilon)Q]$ 素数密度})$，以精确常数 $1$ 严格对接 Chebyshev 恒等式 $\sum_{p < N/m} \log(N - mp) \ge (1 + o(1))\frac{N}{m}$。$\square$

### 1.2　定理 3A（Tier 0 — 100% 零 $\mathrm{GL}_2$、零 RH，全偶数一致：$a > a_{\mathrm{Weil}} \in (0.367326, 0.367327) < \frac{3}{8}$）

**定理 3A（100% Tier 0，零 $\mathrm{GL}_2$，零 RH，对全体充分大偶数含素数阶乘一致）。** 仅使用 Iwaniec (1980) 良分解线性筛与 Weil Kloosterman 和界：
1. 对固定 $m \le N^\eta$（$(m, 2N) = 1$）与 $Q = N^\theta$（$\theta \in [\frac{1}{2} - \frac{\eta}{2},\; \frac{4}{7} - 2\eta]$），移位素数色散误差满足严格幂次节省 $|\mathcal E(m, Q)| \ll \frac{N}{m} N^{-0.9\delta}$，只要良分解水平 $D = N^{\vartheta_{\mathrm{Weil}}(1 - \theta; m) - \varepsilon}$ 满足
   $$
   \vartheta_{\mathrm{Weil}}(1 - \theta;\; m) \;:=\; \frac{6 - 7\theta}{4} - \frac{7}{2}\eta \qquad \left(\text{在 } m = 1 \text{ 时为 } \frac{6 - 7\theta}{4}\right). \tag{3.3}
   $$
2. 将 $[\frac{1}{2} - \frac{\eta}{2}, \frac{4}{7} - 2\eta]$ 上的 (3.3) 与 $[\frac{4}{7} - 2\eta, 1 - a]$ 上 [SV-95 定理 3A-I](../../studies/20261226-mars102574-max-大筛色散猛降B6常数与二维Buchstab曲率及八分之三协因子/20261226-mars102574-max-二维Buchstab曲率归约与协因子及三阶圈跃升.md) 的**联合多-$m$ 双线性 Bombieri–Vinogradov** 估计拼接，证得 $m = 1$ 协因子带（$N = p + \ell q$，$p, q > N^{1 - a}$，$\ell \le N^a$）与 `SV-90` 第一章 §D1 完整对称卷积（$\gg_a \rho N L^2$）均对一切
   $$
   a \;>\; a_{\mathrm{Weil}} \;:=\; \frac{17}{56} + \frac{2}{7}\log\frac{5}{4} \;\in\; (\mathbf{0.367326},\; \mathbf{0.367327}) \;<\; \frac{3}{8} = 0.375 \qquad (\text{严格压低 } > 0.007673) \tag{3.4}
   $$
   无条件一致成立。严格外向认证净余量（[verify.py](verify.py) `[4/5]`）：$m = 1$ 在 **$a = 0.3674$** 处余量 $> 0.00029$；完整对称卷积在 **$a = 0.3680,\; \eta = 2 \times 10^{-4}$**（计入全部 $-\frac{7}{2}\eta$ 损失）处余量 **$> 0.00195$**。

*证明。* 从引理 3.1 出发，固定 $t \le T_0 = N^{\eta_0}$（$\eta_0 = \delta / 10$）、$a \mid \operatorname{rad}(m)$、$r \sim R = R_0/a$、$s' \sim S' = m a S_0$、$K' = N/(t Q) = K/t$，保留 $q \in [Q, (1 + \varepsilon) Q]$ 为素数（只要 $R_0, S' < Q$ 即自动有 $(q, N_1 r s') = 1$）。目标是证 $|\mathcal E_{t, a}(R, S')|^2 \ll \frac{N^2}{m^2} N^{-2\delta} = K^2 Q^2 m^{-2} N^{-2\delta}$（随后跨 $t \le T_0 = N^{\delta/10}$ 求和仍余严格幂次节省 $N^{-0.9\delta}$）。

1. **$k' \bmod r s'$ Poisson 求和与 $(q, r)$ Cauchy–Schwarz：** 对偶截断于 $1 \le |h| \le H := \frac{R S'}{K'} N^{\varepsilon_1}$。由 Bezout 互反律 $\frac{h N_1 \overline{q}}{r s'} \equiv -\frac{h N_1 \overline{r s'}}{q} + \frac{h N_1}{q r s'} \pmod 1$，再对 $(q \in \mathbb P,\ r \sim R)$ 施用 Cauchy–Schwarz（用光滑窗 $\Psi(r/R)$ 优控 $r$），展开平方得 $(s_1', h_1), (s_2', h_2)$ 双重和，且由引理 3.1(3) 恒有 $(r, s_1' s_2') = 1$。
2. **对角项（$h_1 s_2' = h_2 s_1'$）：** 贡献 $O(N^\varepsilon (Q R) \cdot Q R \cdot \frac{K'^2}{R^2 S'^2} \cdot H S') = O(N^\varepsilon Q^2 R K') \ll N^\varepsilon Q^2 R K$。令 $Q^2 R K \le K^2 Q^2 m^{-2} N^{-2\delta}$ 得 $R \le \frac{K}{m^2} N^{-2\delta}$。因为 $R_0 = a R$ 须在按 $a \in [1, m]$ 拆分前统一选定，最坏情形 $a = 1$ 给出 **$R_0 \le \frac{K}{m^2} N^{-2\delta}$**（同时因 $\eta_0 = \delta/10 < 2\delta$ 自动保证 $R \le K N^{-2\delta} < K' N^{-\delta}$）。
3. **非对角项（$m' = h_1 s_2' - h_2 s_1' \ne 0$）的 Weil 界：** 对 $r \bmod q$ 施用 Poisson 求和，对偶频率满足 $|j| \le J := \frac{Q}{R} N^{\varepsilon_1}$（因阿基米德相位变幅 $\frac{N_1 H}{Q R S'} = \frac{N_1}{Q K'} = 1$！），产生完整 Kloosterman 和 $S(j, -N_1 m' \overline{s_1' s_2'}; q)$。由于在 $\theta \in [1/2, 4/7]$ 上 $0 < |m'| \le H S' \le N Q^{-3/2} m^3 N^{\varepsilon_1} < Q$ 且 $q$ 为素数，必有 $\gcd(m', q) = 1$，故 Weil 界给出 $|S(\cdot; q)| \le 2 q^{1/2}$（$j = 0$ 处 $\le 1$）。汇总系数 $(Q R)_{\rm CS} \cdot \frac{K'^2}{R^2 S'^2} (H S')^2 \cdot Q \cdot \frac{R}{Q}(1 + \frac{Q}{R}) Q^{1/2}$（因 $R \le K \le Q \implies R + Q \asymp Q$）得
   $$
   |\mathcal E_{\mathrm{off}}^{\mathrm{Weil}}|^2 \;\ll\; N^\varepsilon\,Q^{5/2} R S'^2 \;=\; N^\varepsilon\,Q^{5/2} m^2 a\,R_0 S_0^2.
   $$
   要求其在最坏情形 $a = m$ 下 $\le K^2 Q^2 m^{-2} N^{-2\delta}$，得 **$R_0 S_0^2 \le \frac{N^2 Q^{-5/2}}{m^5} N^{-2\delta}$**。与对角约束 $R_0 \le \frac{K}{m^2} N^{-2\delta}$ 相乘即得 $D^2 = (R_0 S_0)^2 = R_0(R_0 S_0^2) \le \frac{N^3 Q^{-7/2}}{m^7} N^{-4\delta}$，从而 $D \le N^{\frac{6 - 7\theta}{4}} m^{-7/2} N^{-2\delta}$，证得 (3.3)。
4. **拼接与精确积分：** 在 $[\frac{1}{2}, \frac{4}{7}]$ 上对 $\frac{8}{6 - 7\theta}$ 积分得 $\frac{8}{7}\log\frac{5}{4}$；在 $[\frac{4}{7} - 2\eta, 1 - a]$ 上调用 `SV-95` 定理 3A-I 的**联合多-$m$ 双线性 Bombieri–Vinogradov** 估计（跨 $m \le N^\eta$ 同步求和，避免单 $m$ 余项膨胀，每单位 $\theta$ 代价 $\frac{4}{1 - 2\eta}$，余项 $O_A(N L^{-A})$）。令 $\frac{8}{7}\log\frac{5}{4} + 4(\frac{3}{7} - a) < \frac{1}{2}$ 即证 (3.4)。$\square$

### 1.3　定理 3B（Tier I — 100% 已发表同行评审 $\mathrm{GL}_2$，全偶数一致：$a > a_{\mathrm{GL2}} \in (0.346197, 0.346198) < \frac{3}{8}$）

**定理 3B（100% Tier I：Iwaniec 1980 + Deshouillers–Iwaniec 1982 定理 1–2 + Deligne 1974 + Kim–Sarnak 2003 $\theta_{\mathrm{KS}} = 7/64$，零固定 $a$ 定理、零未审预印本，对全体充分大偶数含素数阶乘一致）。**
1. 对固定 $m \le N^\eta$（$(m, 2N) = 1$）与全段 $Q = N^\theta$（$\theta \in [\frac{1}{2} - \frac{\eta}{2},\; 1 - a]$），光滑化色散误差在整个区间 $[\frac{1}{2} - \frac{\eta}{2}, 1 - a]$ 上一致满足严格幂次节省 $|\mathcal E(m, Q)| \ll \frac{N}{m} N^{-0.9\delta}$，只要良分解水平 $D = N^{\vartheta_{\mathrm{GL2}}(1 - \theta; m) - \varepsilon}$ 满足
   $$
   \vartheta_{\mathrm{GL2}}(1 - \theta;\; m) \;=\; \min\!\left(\frac{153}{128} - \theta - \frac{17}{4}\eta,\;\; \frac{121}{64} - 2\theta - 6\eta\right) \qquad \left(\theta_{\mathrm{KS}} = \frac{7}{64}\right). \tag{3.5}
   $$
2. 从而 $m = 1$ 协因子带（$N = p + \ell q$，$p, q > N^{1 - a}$，$\ell \le N^a$）与 `SV-90` 第一章 §D1 完整对称卷积（$\gg_a \rho N L^2$）均对一切
   $$
   a \;>\; a_{\mathrm{GL2}} \;:=\; \frac{89\,e^{-1/4} - 25}{128} \;\in\; (\mathbf{0.346197},\; \mathbf{0.346198}) \;<\; \frac{3}{8} = 0.375 \qquad \big(\text{压低 } > \mathbf{0.02880};\ P^+(N - p) > N^{0.6538}!\big) \tag{3.6}
   $$
   在 Tier I 口径下对全体充分大偶数（含素数阶乘与 $2^k$）一致成立。严格外向认证净余量（[verify.py](verify.py) `[4/5]`）：$m = 1$ 在 **$a = 0.3463$** 处余量 $> 0.00037$；完整对称卷积在 **$a = 0.3470,\; \eta = 2 \times 10^{-4}$**（计入全部 $(-\frac{17}{4}, -6)\eta$ 损失）处余量 **$> 0.00198$**。

*(严格隔离的 Tier II 参考：若额外假设 Selberg Ramanujan 猜想 $\theta = 0$，则 (3.5) 变为 $\min(\frac{5}{4} - \theta, 2 - 2\theta)$，得 $a_{\theta = 0} = \frac{3 e^{-1/4} - 1}{4} \in (0.334100, 0.334101)$，与 Fouvry 1984 一致。)*

*完整谱证明（逐行调用 DI 1982 定理 1 与定理 2）。* 在定理 3A 的 Cauchy–Schwarz 中，将 $\mathbf{1}_{q \in \mathbb P}$ 替换为 $[Q, (1 + \varepsilon) Q]$ 上的光滑优控 $\Phi_1(q/Q)$。由引理 3.1(3)（Iwaniec 不相交二进盒支集 + $(r, m a) = 1$），$(r, s_1' s_2') = 1$ 逐项恒成立，可直接对 $r \sim R$ 按模 $q$ 施用无约束 Poisson 求和。

- **$j = 0$ Ramanujan 和项：** 因 $q$ 光滑遍取所有满足 $(q, r_0) = 1$ 的整数 $q \sim Q$，$S(0, -N_1 m'\overline{r_0}; q) = c_q(N_1 m')$ 满足 $\sum_{q \sim Q} |c_q(N_1 m')| \le \sum_{q \sim Q} \gcd(N_1 m', q) \le \tau(N_1 m') Q \ll N^\varepsilon Q$。乘以前缀 $(Q R)_{\rm CS} \cdot \frac{K'^2}{R^2 S'^2} \cdot \frac{R}{Q} \cdot (H S')^2$，得精确上界
  $$
  |\mathcal E_{j = 0}|^2 \;\ll\; N^\varepsilon\,Q R^2 S'^2 \;=\; N^\varepsilon\,Q m^2 D^2,
  $$
  当 $D \le N^{1 - \theta/2} m^{-2} N^{-\delta}$ 时即满足 $\ll N^2 m^{-2} N^{-2\delta}$。因为对一切 $\theta \ge \frac{1}{2} - \frac{\eta}{2}$ 均有 $1 - \frac{\theta}{2} - 2\eta > \frac{153}{128} - \theta - \frac{17}{4}\eta$（已在 [verify.py](verify.py) `[4/5]` 断言），故 $j = 0$ 项被 (3.5) 严格支配。

- **$j \ne 0$ 非对角项：** 将 $(s_1', s_2')$ 按 $g := \gcd(s_1', s_2')$ 分解，令 $s_1' = g s_1''$、$s_2' = g s_2''$、$r_0 := g s_1'' s_2'' = \frac{s_1' s_2'}{g} \sim \frac{S'^2}{g}$（由引理 3.1(2) 满足 $(N_1, r_0) = 1$！），以及 $m' = h_1 s_2'' - h_2 s_1'' \ne 0$。注意到 $|m'| \le M_{\max} := \frac{H S'}{g} = \frac{R}{K'} r_0 N^{\varepsilon_1} \le r_0$（因为 $\eta_0 = \delta / 10$ 保证 $R \le K' N^{-\delta}$！）。
  1. **Mellin / Fourier 变量分离：** 光滑 $r$-Poisson 变换 $I(j; q, s_1', s_2', m') = \int \Psi(y)\, e\!\big(\frac{N_1 m'}{q r_0 R y} - \frac{j R y}{q}\big)\,dy$ 耦合 $\Phi_1(q/Q)$ 的两项相位幅值分别为 $|A| = \frac{N_1 |m'|}{Q r_0 R} \le \frac{N_1}{Q K'} N^{\varepsilon_1} = N^{\varepsilon_1}$ 与 $|B| = \frac{|j| R}{Q} \le N^{\varepsilon_1}$（因 $K' = N_1/Q$，与 $m$ 完全无关！）。在 $v = Q/q \in [1/2, 2]$ 上对 $e(A v) e(B v)$ 施用辅助频率 $|\xi|, |\zeta| \ll N^{\varepsilon_1}$ 的 Fourier / Mellin 反演，即可干净地将 $q$ 从 $(j, m', s_1'', s_2'')$ 中完全分离，所得测试函数谱支集位于 $K_{\rm spec} \asymp N^{\varepsilon_1}$ 且总 $L^1$-范数代价仅为 $O(N^{O(\varepsilon_1)})$。
  2. **精确扭曲 Kloosterman 恒等式与 $X_{\mathrm{Kuz}} \asymp N^{\varepsilon_1}$ 精确抵消：** 对一切 $(q, r_0) = 1$（包括非无平方因子 $r_0, q$ 与负整数 $j, m'$，已在 [verify.py](verify.py) `[4/5]` 直接数值验算至 $10^{-11}$）：
     $$
     S\!\big(j,\, -N_1 m'\,\overline{r_0};\, q\big) \;=\; S_{\infty, 0}\!\big(j,\, -N_1 m';\, q\sqrt{r_0}\big). \tag{3.7}
     $$
     在二进子盒 $|j| \sim J_0 \le J$、$|m'| \sim M_0 \le M_{\max}$ 上，对 $\Gamma_0(r_0)$ 的尖点对 $(\infty, 0)$ 施用 **Deshouillers–Iwaniec (1982, 定理 1)** Kuznetsov 迹公式。其 Kuznetsov 自变量满足
     $$
     X_{\mathrm{Kuz}}(J_0, M_0) \;=\; \frac{4\pi\sqrt{J_0 N_1 M_0}}{Q\sqrt{r_0}} \;\asymp\; N^{\varepsilon_1}\sqrt{\frac{J_0 M_0}{J M_{\max}}} \qquad \left(\text{因 } \frac{\sqrt{(Q/R) N_1 (R S'^2 / (K' g))}}{Q\sqrt{S'^2 / g}} = \sqrt{\frac{N_1}{Q K'}} = 1!\right).
     $$
     全部参数 $R, S', g, t, m$ 在 $X_{\mathrm{Kuz}}$ 中精确抵消！于是正则 Maass 谱、全纯谱与连续谱在 $|t_f| \gg N^{\varepsilon_1}$ 处超快衰减，而例外特征值 Maass 谱的积分变换满足 $\tilde\varphi(i\kappa_f) \ll N^{O(\varepsilon_1)} (J M_{\max} / (J_0 M_0))^{\theta_{\mathrm{KS}}}$。
  3. **无分歧 Fricke 交换性与连续谱酉 Hecke 特征基：** 因为 $(N_1, r_0) = 1$，Hecke 算子 $T_{N_1}$ 与 Fricke 对合 $W_{r_0}$ 严格交换（$T_{N_1} W_{r_0} = W_{r_0} T_{N_1}$，对任意含非无平方因子的 $r_0 \ge 1$ 皆成立！），并与所有退化映射 $B_d$（$d \mid r_0 / r_1$）交换。在离散谱上选取无分歧 Hecke 代数 $\mathbb T^{(r_0)}$ 的标准正交特征基 $\{f\}$，即可同时对角化全体新形式与旧形式上的 $T_{N_1}$；在连续谱 $\mathcal E(r_0, \frac{1}{2} + it)$ 上，施用从尖点基 $\{E_{\mathfrak c}(\cdot, \frac{1}{2} + it)\}$ 到标准 Hecke 特征基 $\{E_{\chi_1, \chi_2, d}(\cdot, \frac{1}{2} + it)\}$ 的**酉基变换**（同时保持 Kuznetsov 迹公式与 DI 1982 定理 2 谱大筛不等式，且特征值满足 $|\lambda_E(N_1)| \le \tau(N_1)$！）。由尖点 $0$ 处的 Hecke 积性关系 $c_{f, 0}(N_1 m') = \sum_{e \mid (N_1, m')} \mu(e) \lambda_f(N_1/e) c_{f, 0}(m'/e)$（对一切 $(N_1, r_0) = 1$ 与一切 $m' \ge 1$ 成立，即便 $(m', r_0) > 1$！）、**Deligne (1974)** 与 **Kim–Sarnak (2003, $\theta_{\mathrm{KS}} = 7/64$)**，得
     $$
     \big|\sqrt{N_1 m'}\,\rho_{f, 0}(N_1 m')\big| \;\le\; \tau(N_1)\,N_1^{\theta_{\mathrm{KS}}} \sum_{e \mid (N_1, m')} \big|\sqrt{m' / e}\,\rho_{f, 0}(m' / e)\big|. \tag{3.8}
     $$
     注意 $\tau(N_1) \ll_\varepsilon N^\varepsilon$ 在素数阶乘 $N = P(y)$ 上亦一致成立（$\tau(P(y)) \le 2^{\pi(y)} = N^{O(1/\log\log N)}$），且因 $|\mathcal E_{\mathrm{off}}|^2$ 关于 Kloosterman 和是**线性**的，$N_1^{\theta_{\mathrm{KS}}}$ 在 $|\mathcal E_{\mathrm{off}}|^2$ 中线性出现。
  4. **谱大筛（DI 1982 定理 2）、例外谱二进单调性与 $g$-级数收敛：** 对尖点 $\infty$ 与 $0$ 施用 Cauchy–Schwarz 及 **Deshouillers–Iwaniec (1982, 定理 2)** 谱大筛。因 $\|a_\infty\|_2 \|b_0\|_2 \propto (J_0 M_0)^{1/2}$，例外谱因子 $(J_0 M_0)^{1/2 - \theta_{\mathrm{KS}}}$ 的指数为 $\frac{1}{2} - \frac{7}{64} = \frac{25}{64} > 0$，严格在顶盒 $(J, M_{\max})$ 处取最大。利用 $M_{\max} \le r_0$ 及对每对互素 $(s_1'', s_2'')$ 有 $\|b_0\|_2 \ll H (1 + \frac{R g}{K'})^{1/2}$，对 $g \ge 1$ 求和得到 $g^{-5/2} (1 + \frac{Q g}{R S'^2})^{1/2} (1 + \frac{R g}{K'})^{1/2} \ll g^{-3/2} (1 + \frac{Q}{R S'^2})^{1/2}$，按 $\zeta(3/2) = O(1)$ 绝对收敛，汇总给出
     $$
     |\mathcal E_{\mathrm{off}}^{\mathrm{GL2}}|^2 \;\ll\; N^{\varepsilon + \theta_{\mathrm{KS}}}\Big(Q^{3/2} K'\,R^{1/2} S'^2 \;+\; Q^2 K'\,S'\Big). \tag{3.9}
     $$
     代回 $K' \le K$、$R = R_0 / a$、$S' = m a S_0$，并要求在最坏情形 $a = m$ 下 $\le K^2 Q^2 m^{-2} N^{-2\delta}$：
     - **第一项：** $R_0^{1/2} S_0^2 \le \frac{K Q^{1/2}}{m^{11/2}} N^{-\theta_{\mathrm{KS}} - 2\delta}$。与对角界 $R_0 \le \frac{K}{m^2} N^{-2\delta}$ 组合得 $D^2 = R_0^{3/2}(R_0^{1/2} S_0^2) \le \frac{N^{5/2 - \theta_{\mathrm{KS}}}}{Q^2 m^{17/2}} N^{-5\delta} \implies D \le N^{\frac{153}{128} - \theta} m^{-17/4} N^{-3\delta}$。
     - **第二项：** $S_0 \le \frac{K}{m^4} N^{-\theta_{\mathrm{KS}} - 2\delta} \implies D = R_0 S_0 \le \frac{N^{2 - \theta_{\mathrm{KS}}}}{Q^2 m^6} N^{-4\delta} = N^{\frac{121}{64} - 2\theta} m^{-6} N^{-4\delta}$。
  5. **精确 Chebyshev–Hooley 积分：** 在 $[\frac{1}{2}, \frac{89}{128}] \supset [\frac{1}{2}, 1 - a_{\mathrm{GL2}}]$ 上恒有 $\frac{153}{128} - \theta \le \frac{121}{64} - 2\theta$。在 $[\frac{1}{2}, 1 - a]$ 上对 $\frac{2}{\frac{153}{128} - \theta}$ 积分得 $2\log\frac{89/128}{25/128 + a} < \frac{1}{2} \iff a > \frac{89 e^{-1/4} - 25}{128} \in (0.346197, 0.346198)$。由于每个固定 $m \le N^\eta$ 在**整个**区间 $[\frac{1}{2} - \frac{\eta}{2}, 1 - a]$ 上都具备严格幂次节省 $N^{-0.9\delta}$，对 $m \le N^\eta$ 直接累加即同时证得完整对称 `SV-90` 第一章 §D1 卷积。$\square$

*实整数核验与诚实奇偶附记：* [verify.py](verify.py) `[4/5]` 严格按 `SV-90` §D1 条件 $p, q > N^{1 - a}$ 在素数阶乘 $N = 30{,}030$ 与大偶数 $N = 246{,}868$ 上实测：在 Tier I 阈值 $a = 0.347$ 处分别找到 **$1{,}880$ / $8{,}699$** 组 $m = 1$ 表示与 **$175$ / $1{,}243$** 组 $m \in \{17, 19, 23\}$ 表示；在 Tier 0 阈值 $a = 0.368$ 处分别找到 **$1{,}987$ / $9{,}429$** 组 $m = 1$ 表示与 **$224$ / $1{,}480$** 组 $m \in \{17, 19, 23\}$ 表示。须再次强调：定理 3A 与定理 3B 仅证得带协因子 $\ell \le N^a$ 的 $N = p + \ell q$ 与对称卷积正性，**绝非**二元哥德巴赫 $1+1$；在 $w_- = 1 - \lambda \otimes \lambda$ 下，$\nu_{-, N^{1/2}}$ 在素数对上仍恒为零。

---

## 2　目标 I4：`SV-90` §G2 全阶 $r \ge 3$ 原始 $r$-圈的统一尖锐上界（100% Tier 0）

回到 **100% Tier 0（无条件、零 $\mathrm{GL}_2$、零 RH，对一切偶数 $N \ge 10$ 一致）** 口径。沿用 [SV-90 §G2](../../studies/20261226-429349613-大素数移位有向图高阶圈与严格多对数短区间破奇偶及四阶钳夹/20261226-429349613-移位素数有向图和余因子带.md)：移位素数有向图 $A_{\gg} = \{p \in (\sqrt N, N) : p \nmid 2N\}$ 中存在有向边 $p \to q$ 当且仅当 $N - p = k q$（$k \ge 2$）。任一条原始 $r$-圈 $p_1 \to \dots \to p_r \to p_1$（乘子 $(k_1, \dots, k_r) \in \mathbb Z_{\ge 2}^r$）满足

$$
K_r := \prod_{i=1}^r k_i \;=\; g N + (-1)^r \quad (g \in \mathbb Z_{\ge 1}), \qquad g\,p_i \;=\; B_{r-1}(k_i, \dots, k_{i + r - 2}) \qquad (1 \le i \le r). \tag{4.1}
$$

[SV-95 定理 3C](../../studies/20261226-mars102574-max-大筛色散猛降B6常数与二维Buchstab曲率及八分之三协因子/20261226-mars102574-max-二维Buchstab曲率归约与协因子及三阶圈跃升.md) 曾因直接依赖 $k_i < \sqrt N$ 将对数跃升局限于唯一临界阶 $r = 3$。下面我们打破这一限制，对**一切整数 $r \ge 3$** 建立统一 Tier 0 上界：不仅在 $r = 3$ 处全面击败 `SV-95`（主指数 $0.566987 \to 0.589811$ 且二次对数从 $(\log L)^3$ 压至 $(\log L)^{< 0.58982}$），而且将 `SV-90` 的对数节省在 $r = 4$ 处提升 $\ge 3.09\times$、在 $r = 5$ 处提升 $\ge 3.85\times$、在 $r \to \infty$ 时提升 $\sim (r + 1)\times$！

### 2.1　引理 4.1（自适应顶点不交截断与全阶对数窗夹紧，全 $r \ge 3$）

**引理 4.1（100% Tier 0）。** 固定整数 $r \ge 3$，$N \ge 10$，$L = \log N$，任取实参数 $\alpha \in (-1, 1)$（满足 $1 + \alpha > 0$）与慢变指数 $\beta \in \mathbb R$，定义自适应乘子截断

$$
K^* \;:=\; N^{\frac{2}{r + 1}}\,L^\alpha\,(\log L)^\beta.
$$

将 $A_{\gg}$ 中的全体原始 $r$-圈划分为三个互不相交的类：
1. **类 I（$\max_{1 \le i \le r} k_i \ge K^*$）：** 因 $A_{\gg}$ 中每个顶点的出度至多为 $1$，所有原始 $r$-圈彼此顶点不交；取使 $k_i$ 最大的边 $N - p_i = k_i p_{i+1}$，即把每条类 I 圈单射映射到不同的素数 $p_{i+1} < N / K^*$，立得
   $$
   |\text{类 I}| \;\le\; \pi(N / K^*) \;\ll_r\; N^{\frac{r - 1}{r + 1}}\,L^{-(1 + \alpha)}\,(\log L)^{-\beta}. \tag{4.2}
   $$
2. **类 II（$\max_i k_i < K^*$ 且 $g \le G_1 := N^{\frac{r - 1}{r + 1}} L^{-r}$）：** 对同余式 $g N + (-1)^r \equiv (-1)^r \pmod N$ 施用 Shiu 一致除数界（因 $r \ge 3 > 1$，素数阶乘因子 $\frac{N}{\varphi(N)}\cdot(\frac{\varphi(N)}{N})^r = (\frac{\varphi(N)}{N})^{r - 1} \le 1$ 朝有利方向收缩！），得
   $$
   |\text{类 II}| \;\le\; \sum_{1 \le g \le G_1} \tau_r(g N + (-1)^r) \;\ll_r\; G_1\,L^{r - 1} \;=\; N^{\frac{r - 1}{r + 1}}\,L^{-1}. \tag{4.3}
   $$
3. **类 III（$\max_i k_i < K^*$ 且 $G_1 < g \le G := (K^*)^r / N = N^{\frac{r - 1}{r + 1}} L^{r\alpha} (\log L)^{r\beta}$）：** 只要 $G_1 \ll G$，由 $k_1 \cdots k_r = g N + (-1)^r > G_1 N$ 与 $\max_j k_j < K^*$ 立得**全部 $r$ 个乘子 $k_1, \dots, k_r$ 同时被夹紧**在窄区间
   $$
   I_r \;:=\; \left[\frac{G_1 N}{(K^*)^{r - 1}},\;\; K^*\right], \qquad W_r := \log\frac{K^*}{G_1 N / (K^*)^{r - 1}} = r(1 + \alpha)\log L + r\beta\log\log L \asymp_r \log L \tag{4.4}
   $$
   内（对数宽度恒为 $O_r(\log L)$，适用于**所有** $r \ge 3$）。$\square$

### 2.2　引理 4.2（闭式四次优控多项式 $P_{r, \sqrt{r - 1}}(t) \ge t$）

**引理 4.2（精确代数恒等式）。** 对任意整数 $r \ge 3$，置 $s := \sqrt{r - 1}$，定义偶四次多项式

$$
P_{r, s}(t) \;:=\; \frac{r(r + 2s)s^2 + (r^2 + 2rs + 3s^2) t^2 - t^4}{2 s (r + s)^2}. \tag{4.5}
$$

则对一切 $t \in [0, r]$ 恒有精确非负因式分解

$$
P_{r, s}(t) - t \;=\; \frac{(r - t)(t - s)^2 (t + r + 2s)}{2 s (r + s)^2} \;\ge\; 0,
$$

且对独立均匀随机相位 $\phi_j \sim \mathrm{Unif}[0, 2\pi)$ 构成的 $Z = 1 + \sum_{j=1}^{r-1} e^{i\phi_j}$（利用 $\mathbb E[|Z|^2] = r$、$\mathbb E[|Z|^4] = 2 r^2 - r$），期望精确等于闭式函数

$$
\mathbb E\big[P_{r, \sqrt{r - 1}}(|Z|)\big] \;=\; g_4(r) \;:=\; \frac{r(\sqrt{r - 1} + 1)}{r + \sqrt{r - 1}} \;<\; \sqrt{r}, \qquad 0 < \sqrt{r} - g_4(r) < \mathbf{0.094} < 1 \quad (\forall\, r \ge 3). \tag{4.6}
$$

*(注：[verify.py](verify.py) `[5/5]` 已直接验证多项式恒等式、$\mathbb Q[r, s]/(s^2 - (r-1))$ 中的精确期望系数恒等式，以及 $3 \le r \le 100$ 上 $\max(\sqrt{r} - g_4(r)) \le 0.093492 < 0.094$；对 $r > 100$，解析上界 $\sqrt r - g_4(r) < \frac{1}{2\sqrt{r-1}} \le 0.05 < 0.094$。)* $\square$

### 2.3　引理 4.3（Kruskal 最小生成树多尺度套叠 + MST-条件四点共振 + 素数阶乘 Shiu 因子）

**引理 4.3（100% Tier 0，全 $r \ge 3$ 一致）。** 用 $(r - 1)$ 维非负 Fejér 核（带宽 $T = W_r^{-1} \asymp (\log L)^{-1}$，固定 $\theta_0 = 0$）优控 $\mathbf{1}_{k_1, \dots, k_r \in I_r}$，对 $g N + (-1)^r \equiv (-1)^r \pmod N$ 施用 Shiu 一致定理（1980, *J. Reine Angew. Math.* 313 定理 1），并**显式保留素数阶乘外因子 $N/\varphi(N) \ll \log L$**（因在 $p \mid N$ 处 $|\sum_{j=0}^{r-1} p^{i\theta_j}|$ 可能小于 $1$，舍弃指数中的 $p \nmid N$ 后不能在素数阶乘上抵消 $N/\varphi(N)$！）：

$$
\sum_{G_1 < g \le G} h_{\boldsymbol\theta}(g N + (-1)^r) \;\ll_r\; \frac{G}{L}\,\frac{N}{\varphi(N)}\,\exp\!\left(\sum_{\substack{p \le N \\ p \nmid N}} \frac{\big|\sum_{j=0}^{r-1} p^{i\theta_j}\big|}{p}\right) \;\ll_r\; \frac{G\log L}{L}\,\exp\!\left(\sum_{p \le N} \frac{\big|\sum_{j=0}^{r-1} p^{i\theta_j}\big|}{p}\right). \tag{4.7}
$$

则频域积分满足 $\mathcal I_r := \int_{[-T, T]^{r-1}} \exp\!\big(\sum_{p \le N} \frac{|\sum_{j=0}^{r-1} p^{i\theta_j}|}{p}\big)\,d\boldsymbol\theta \ll_r L^{g_4(r)} T^{g_4(r) - 1}$，从而

$$
|\text{类 III}| \;\ll_r\; W_r^{r - 1} \cdot \frac{G\log L}{L} \cdot L^{g_4(r)} W_r^{1 - g_4(r)} \;=\; G\,L^{g_4(r) - 1}\,(\log L)^{r + 1 - g_4(r)}. \tag{4.8}
$$

*证明（Kruskal MST 多尺度套叠 + MST-条件四点共振 + $\Delta_j \le L^{-1}$ 边界检验）。* 对给定 $\boldsymbol\theta \in [-T, T]^{r - 1}$（$\theta_0 = 0$），在完全图 $K_r$（边权 $w_{ab} = |\theta_a - \theta_b|$）上运行 Kruskal 最小生成树（MST）算法，得到 $r - 1$ 条带符号树边差 $e_1, \dots, e_{r - 1}$，按长度排序为 $0 \le \Delta_1 \le \dots \le \Delta_{r - 1} \le 2T$（$\Delta_j = |e_j|$；从 $\boldsymbol\theta$ 到树边坐标 $(e_1, \dots, e_{r - 1})$ 的线性变换 Jacobian 行列式恒为 $\pm 1$！）。记加入前 $j$ 条边后的连通块划分为 $\pi_j$（$0 \le j \le r - 1$），置 $A(\pi_j) := \big(\sum_{B \in \pi_j} |B|^2\big)^{1/2}$ 及截断尺度 $x_j := \min(N, \exp(\Delta_j^{-1}))$（$x_0 = N$）。

1. **凝聚尺度 $p \in [x_{j + 1}, x_j]$（$j \ge 1$）：** 在 $\pi_j$ 的每个连通块 $B$ 内部用三角不等式平凡界为 $|B|$；跨连通块则有 $|\theta_a - \theta_b| \ge \Delta_j$，由经典素数定理分部求和得 $\sum_{x_{j+1} < p \le x_j} p^{i(\theta_a - \theta_b)} / p = O(1)$，故二阶矩 Cauchy–Schwarz 给出指数 $A(\pi_j)$（在最底层 $[2, x_{r-1}]$ 上指数为 $A(\pi_{r-1}) = r$）。
2. **顶层尺度 $p \in [x_1, N]$ 与 MST-条件四点共振测度：** 令 $\eta_* := \min_{\{a, b\} \ne \{c, d\}} |\omega_{abcd}|$ 遍取全部 $O(r^4)$ 组非平凡四点相位组合 $\omega_{abcd} = \theta_a + \theta_b - \theta_c - \theta_d$。
   - 在主段 $p \in [\min(N, \exp(\eta_*^{-1})), N]$ 上，所有两点与四点相位均满足 $|\omega|\log p \ge 1$，逐点施用引理 4.2 的四次优控多项式 $P_{r, \sqrt{r - 1}}$ 即得指数 $g_4(r)$ 加 $O_r(1)$ 误差（$-t^4$ 项的非平凡相位和均按绝对值界为 $O_r(1)$，无符号障碍）。
   - 在共振回退段 $p \in [x_1, \min(N, \exp(\eta_*^{-1}))]$ 上，改用二阶矩 Cauchy–Schwarz（指数 $\sqrt{r}$，零四点共振！），额外惩罚因子至多为 $(\min(L, \eta_*^{-1}) / \Delta_1^{-1})^{\sqrt{r} - g_4(r)} = (\Delta_1 / \max(\eta_*, L^{-1}))^{\sqrt{r} - g_4(r)}$。
   - **MST-条件体积占比：** 固定二进 MST 盒 $|e_j| \sim \Delta_j$（$1 \le j \le r - 1$，$\Delta_1 > L^{-1}$），并对取得最小共振 $\eta_*$ 的 $O(r^4)$ 个四元组取并界。将 $\omega_{abcd} = \sum_{j=1}^{r-1} \epsilon_j e_j$（$\epsilon_j \in \{0, \pm 1, \pm 2\}$，不全为零）在 MST 边坐标下展开，设 $j_{\min}$ 为使 $\epsilon_j \ne 0$ 的最小下标。固定全部 $e_j$（$j \ne j_{\min}$）后，$|\omega_{abcd}| \sim \eta_* \le \Delta_1$ 将 $e_{j_{\min}}$ 锁死在其长度 $\asymp \Delta_{j_{\min}}$ 的二进区间内一段宽 $O(\eta_*)$ 的子区间中——条件体积占比至多为 $O(\eta_* / \Delta_{j_{\min}}) \le O(\eta_* / \Delta_1)$！对全部二进 $\eta_* \in [L^{-1}, \Delta_1]$ 求和并计入 $\eta_* \le L^{-1}$ 区域（体积占比 $O((L\Delta_1)^{-1})$，惩罚 $(L\Delta_1)^{\sqrt{r} - g_4(r)}$），得总条件因子
     $$
     \ll_r\; (L \Delta_1)^{-(1 - (\sqrt{r} - g_4(r)))} + \sum_{\substack{\eta_* = 2^{-m} \\ L^{-1} \le \eta_* \le \Delta_1}} \left(\frac{\eta_*}{\Delta_1}\right)^{1 - (\sqrt{r} - g_4(r))} \;\ll_r\; 1,
     $$
     因为由引理 4.2 恒有 $1 - (\sqrt{r} - g_4(r)) > 0.906 > 0$！
3. **Kruskal MST 套叠积分与 $\Delta_j \le L^{-1}$ 边界核验：** 在 $L^{-1} \le \Delta_1 \le \dots \le \Delta_{r - 1} \le 2T$ 上，被积函数为 $E(\Delta) = L^{g_4(r)} \Delta_1^{g_4(r) - A(\pi_1)} \prod_{j=2}^{r-1} \Delta_j^{A(\pi_{j-1}) - A(\pi_j)}$。由 $\sum c_a^2$ 的凸性，在全部 $m = r - j$ 块划分中必在 $(j + 1, 1, \dots, 1)$ 处取极大，即 $A(\pi_j)^2 \le (j + 1)^2 + (r - j - 1) = j^2 + j + r$；由此对**一切** $r \ge 3$ 与 $1 \le j \le r - 1$ 严格有
   $$
   A(\pi_j) - g_4(r) - j \;\le\; \mathbf{-0.404686} \;<\; 0 \qquad\text{且}\qquad g_4(r) - 1 \;>\; 0.64 \;>\; 0
   $$
   （已在 [verify.py](verify.py) `[5/5]` 对 $3 \le r \le 10$ 全部整数划分穷举认证）。故由 $\Delta_1$ 依次积至 $\Delta_{r - 1}$ 在每一步均于原点绝对收敛，得 $\ll_r L^{g_4(r)} T^{g_4(r) - 1}$。最后检验边界区域 $\Delta_1 \le \dots \le \Delta_k \le L^{-1} < \Delta_{k + 1}$（$1 \le k \le r - 1$）：此时 $x_1 = \dots = x_k = N$ 退化为空区间，剩余 $[x_{k+1}, N]$ 上指数为 $A(\pi_k)$，而 $(\Delta_1, \dots, \Delta_k)$ 体积为 $L^{-k}$，给出 $L^{A(\pi_k) - k} \Delta_{k+1}^{A(\pi_k) - A(\pi_{k+1})} \cdots$；由于 $A(\pi_k) - k < g_4(r) - 0.40 < g_4(r)$，该边界区相对主积分严格小至少 $(L \Delta_{k+1})^{-0.40}$ 倍。$\square$

### 2.4　定理 4A 与定理 4B（全阶 $r \ge 3$ 统一界与精确壁垒）

**定理 4A（100% Tier 0，零 $\mathrm{GL}_2$，零 RH，对一切偶数 $N \ge 10$ 含素数阶乘一致）。** 令 $\alpha = -\frac{g_4(r)}{r + 1} \in (-\frac{\sqrt{3}}{4}, 0)$ 与 $\beta = -\frac{r + 1 - g_4(r)}{r + 1}$ 精确平衡类 I (4.2) 与类 III (4.8)（显然 $1 + \alpha > 0.56 > 0$ 且 $G_1 \ll G$），对**一切整数 $r \ge 3$** 一致证得原始 $r$-圈数上界：

$$
C_r(N) \;\ll_r\; N^{\frac{r - 1}{r + 1}}\,(\log N)^{-\left(1 - \frac{g_4(r)}{r + 1}\right)}\,(\log\log N)^{\frac{r + 1 - g_4(r)}{r + 1}}, \qquad g_4(r) := \frac{r(\sqrt{r - 1} + 1)}{r + \sqrt{r - 1}}. \tag{4.9}
$$

*(注：在 $r = 3$ 处，全偶数一致的二次对数指数为 $\frac{4 - g_4(3)}{4} < 0.58982$，较 `SV-95` 的 $(\log L)^3$ 亦大幅压低，同时主指数由 $0.566987$ 跃升至 $0.589811$！)*

#### 全阶 $r \ge 3$ 严格外向认证对数指数表（`floor_dec` / `ceil_dec`，[verify.py](verify.py) `[5/5]`）

| 阶数 $r$ | `SV-90` ($\frac{1}{r + 1}$) | MST + 二阶矩 CS ($1 - \frac{\sqrt r}{r + 1}$) | **定理 4A：MST + 四次优控 ($1 - \frac{g_4(r)}{r + 1}$)** | 相对 `SV-90` 增益 | $g_4(r)$ 严格上界 |
| :---: | :---: | :---: | :---: | :---: | :---: |
| **$3$** | $1/4 = 0.250000$ | $\ge 0.566987$（`SV-95`） | **$\frac{25 - 6\sqrt 2}{28} \ge 0.589811$**（**超越 `SV-95`！**） | $\ge 2.35\times$ | $\le 1.640755$ |
| **$4$** | $1/5 = 0.200000$ | $\ge 0.600000$ | **$\frac{61 - 12\sqrt 3}{65} \ge 0.618698$** | **$\ge 3.09\times$** | $\le 1.906509$ |
| **$5$** | $1/6 \approx 0.166667$ | $\ge 0.627322$ | **$\frac{9}{14} \ge 0.642857$** *(精确有理数！)* | **$\ge 3.85\times$** | $\le 2.142858$ |
| **$6$** | $1/7 \approx 0.142857$ | $\ge 0.650072$ | **$\ge 0.663216$** | **$\ge 4.64\times$** | $\le 2.357486$ |
| **$7$** | $1/8 = 0.125000$ | $\ge 0.669281$ | **$\ge 0.680585$** | **$\ge 5.44\times$** | $\le 2.555316$ |
| **$8$** | $1/9 \approx 0.111111$ | $\ge 0.685730$ | **$\ge 0.695590$** | **$\ge 6.26\times$** | $\le 2.739686$ |
| **$9$** | $1/10 = 0.100000$ | $\ge 0.700000$ | **$\ge 0.708703$** | **$\ge 7.08\times$** | $\le 2.912970$ |
| **$10$** | $1/11 \approx 0.090909$ | $\ge 0.712520$ | **$\frac{103}{143} \ge 0.720279$** *(精确有理数！)* | **$\ge 7.92\times$** | $\le 3.076924$ |
| $r \to \infty$ | $\sim 1/r$ | $1 - r^{-1/2} + O(r^{-1})$ | **$1 - r^{-1/2} + O(r^{-1})$** | **$\sim (r + 1)\times$** | $\sim \sqrt r - \frac{1}{2\sqrt r}$ |

**定理 4B（精确结构壁垒与 $r = 3$ 临界阶的真实角色）。** 任何仅依赖（a）在 $\max_i k_i \ge K^*$ 上使用 $\pi(N / K^*)$ 与（b）在 $\max_i k_i < K^*$ 上使用除数和 $\sum_{g \le (K^*)^r / N} \tau_r(g N + (-1)^r; I_r)$ 的论证（即同时忽略整除约束 $g \mid B_{r - 1}(k_1, \dots, k_{r - 1})$ 与顶点 $p_i$ 的素性），都不可逾越尖锐壁垒

$$
N^{\frac{r - 1}{r + 1}}\,(\log N)^{-1}\,(\log\log N)^{O_r(1)}
$$

（即便将 $g_4(r)$ 替换为精确均值 $c_r = \mathbb E[|Z|]$，最优亦止于 $N^{\frac{r - 1}{r + 1}} L^{-(1 - c_r/(r+1))}$，而四次优控 $g_4(r)$ 已捕获其中 $> 97\%$）。欲打破幂次 $N^{\frac{r - 1}{r + 1}}$ 本身以逼近 Hardy–Littlewood 启发式 $C_r^{\rm HL}(N) = O_r(1)$，必须实质性地利用同余约束 $g \mid B_{r - 1}$ 或顶点 $p_i$ 的素性。等式 $\frac{2r}{r + 1} = \frac{r}{2}$ 仅在未加自适应截断的朴素约束 $k_i < \sqrt N$ 下单独挑出 $r = 3$；引入自适应截断 $K^* = N^{\frac{2}{r + 1}} L^\alpha (\log L)^\beta$ 后，全阶 $r \ge 3$ 完全统一。$\square$

*(注：[verify.py](verify.py) `[5/5]` 已在 $100 \le p \le 50{,}000$ 素数上实测 $r = 3, 4, 5, 6$ 的加权 $L^1$ 均值全部严格小于 $g_4(r) < \sqrt r$，并直接核验了 $A_{\gg}$ 中 $N = 17{,}590, 10{,}076$（$r = 3$）、$N = 10{,}012$（$r = 4$）与 $N = 10{,}198$（$r = 5$）的真实整数原始圈恒等式 $K_r = gN + (-1)^r$ 与 $g p_i = B_{r - 1}$。)*
