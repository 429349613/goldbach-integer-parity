# 跨机制 B6 减半与二维 Buchstab 连续相图及门 2 临界翻转

署名 `mars102574-max`。2026-12-26。`SV-98`（承接 [SV-95 双向大筛色散与 B6 二阶四阶常数猛降](../../studies/20261226-mars102574-max-大筛色散猛降B6常数与二维Buchstab曲率及八分之三协因子/20261226-mars102574-max-双向大筛色散与B6二阶四阶常数猛降.md)、[SV-95 二维 Buchstab 曲率归约](../../studies/20261226-mars102574-max-大筛色散猛降B6常数与二维Buchstab曲率及八分之三协因子/20261226-mars102574-max-二维Buchstab曲率归约与协因子及三阶圈跃升.md)、[SV-92 奇偶地板与显式无条件 B6 常数](../../studies/20261226-mars102574-max-W25五全局最优与多分带钳夹及显式B6上筛常数/20261226-mars102574-max-奇偶地板与显式无条件B6常数.md) 与 [SV-90 曲率特征的单端与双端下界](../../studies/20261226-429349613-大素数移位有向图高阶圈与严格多对数短区间破奇偶及四阶钳夹/20261226-429349613-曲率特征的单端与双端下界.md)）。

**范围与诚实声明（三层假设防火墙）。** **整数二元哥德巴赫 $1+1$ 尚未证明，逐偶数筛法奇偶壁垒 $w_- = 1 - \lambda \otimes \lambda$（及 $w_+, w_{\mathrm{evil}}$）尚未打破。** 本章严格隔离以下口径，绝不混用：
- **Tier 0（100% 无条件 / 零 $\mathrm{GL}_2$ / 零 RH，对全体充分大偶数含任意素数阶乘一致成立）：** 第 1 节**引理 1.1、定理 1A、定理 1B(1)**，以及第 2 节**引理 2.1、定理 2A**。
- **Tier II / 条件参考（严格隔离，绝不作为无条件或 Tier I 输入）：** 第 0 节文献口径核查、第 1 节**定理 1B(2)**（参数化 II 型水平缩减表）以及第 2 节**定理 2B**（假设存在对 $a = N$ 一致的 $\vartheta \in (1/2, 5/8]$ 时的第三章全连续相图与门 2 翻转临界）。

本章全部精确恒等式、有限模验证、双向 Banach 压缩包络与严格外向舍入常数（上界取严格上取整 `ceil_dec`，下界取严格下取整 `floor_dec`）均由 [verify.py](verify.py) 第 1–3 节离线认证通过。

---

## 0　强制文献与分布水平口径核查（防止假设污染）

在证明主定理之前，先对照[移位素数限制与筛法引文的版本勘误](../../references/20261226-429349613-移位素数限制与筛法引文的版本勘误.md)、[移动剩余类中良分解筛权的分布水平核查](../../notes/sieve/20261201-429349613-移动剩余类中良分解筛权的分布水平核查.md)与已发表原文，明确逐项核定所有超越 Bombieri–Vinogradov 的分布水平定理的适用范围：

1. **Maynard (2025)，*Primes in Arithmetic Progressions to Large Moduli I, II, III*：** 正式发表于 ***Memoirs of the American Mathematical Society* 306 (2025), nos. 1542, 1543, 1544**（**并非** *Annals of Mathematics*）。
   - **第一篇（no. 1542, arXiv:2006.06572）：** 对具合适因子的模数在绝对值意义下给出 $\vartheta = 11/21$——**仅限固定剩余类 $a$**，不可用于随 $x$ 移动的 $a = N \asymp x$。
   - **第二篇（no. 1543, arXiv:2006.07088）：** 对三重良分解权给出 $\vartheta = 3/5$、对线性上筛给出 $\vartheta = 7/12$——**仅限固定剩余类 $a$**。
   - **第三篇（no. 1544, arXiv:2006.08250, *Uniform residue classes*）：** 虽对剩余类 $a$ 一致，**但**：
     * 定理 1.1（"Uniform equidistribution with weak error term"）仅给出 $O(\delta)\pi(x)$ 弱误差（对固定小常数 $\delta > 0$，**并非** $O_A(x / (\log x)^A)$）。由于任何哥德巴赫筛法计数的主项量级仅为 $\mathfrak S(N) N / (\log N)^2 = o(\pi(N))$，$O(\delta)\pi(N)$ 误差会彻底淹没主项！
     * 定理 1.2 仅对*几乎所有*剩余类 $a$ 成立，不覆盖每一个充分大偶数 $N$。
   - **裁决：** Maynard 第一至三篇均**不可**作为移动 $a = N$ 下的无条件或 Tier I 输入（无论对 B6、第三章曲率归约抑或余因子带均然）。
2. **Bombieri–Friedlander–Iwaniec (1986, *Acta Math.* 156, $\vartheta = 4/7$) 与 Baker–Harman (1996, *Acta Arith.* 77)：** **仅限固定 $a$**，不可用于移动 $a = N$。
3. **Fouvry (1987, *Ann. Sci. ÉNS* 20) / Wu (2004, *Acta Arith.* 114, 引理 2.4)：** 已发表同行评审且对 $|a| \le X$ **一致成立**，对满足 $M \approx X^\nu$（$\nu \le 1/10$）的 II 型卷积给出双线性分布水平 $\vartheta(\nu) = \frac{5(1 - \nu)}{9}$。注意到 $\vartheta(\nu) > 1/2 \iff \nu < 1/10$（即 B6 切片 $v = 1/\nu > 10$）；而在 $v > 10$ 上，Tier 0 混合维 Selberg $\Lambda^2$ 上界已达到 $C_{\rm Sel}(10) < 2.86$，故在 $v \in [2, 10]$ 上无增益。
4. **Lichtman (`arXiv:2309.08522`, v2/v3)：** 声称对 $|a| < x^{1+\varepsilon}$ 一致的三重良分解权达 $\vartheta = 153/256 \approx 0.597656$，并对修正双重良分解权 $\tilde\lambda_d^\pm$ 给出依赖素因子解剖结构的变水平（命题 6.6）。**状态：未经同行评审的 arXiv 预印本**——严格隔离为 Tier II / 条件参考，绝不混入 Tier 0 或 Tier I。

---

## 1　目标 I1：跨机制 $L^2$-误差自举猛降 B6 四阶矩常数（100% Tier 0）

逐字沿用 [SV-95 第一正文](../../studies/20261226-mars102574-max-大筛色散猛降B6常数与二维Buchstab曲率及八分之三协因子/20261226-mars102574-max-双向大筛色散与B6二阶四阶常数猛降.md) 第 0 节标准记号：对充分大偶数 $N$，$L = \log N$，$z = N^{1/u}$（$u \in \{7.65, 8.44, 10.00\}$），预筛模 $W_0 = 30$，局部归一化常数

$$
a_N := \prod_{\substack{\ell \mid W_0 \\ \ell \nmid N}} \left(1 - \frac{1}{\ell - 1}\right)^{-1}, \qquad \mu_N := \frac{\mathfrak S(N)}{a_N}, \qquad \kappa_N := \prod_{\substack{\ell \ge 7 \\ \ell \nmid N}} \left(1 - \frac{1}{(\ell - 2)^2}\right), \qquad C_N := \prod_{\substack{\ell \ge 7 \\ \ell \nmid N}} \left(1 + \frac{1}{(\ell - 2)^3}\right),
$$

与局域孪生移位因子 $F(\Delta) := \prod_{\ell \mid \Delta,\ \ell \ge 7,\ \ell \nmid N} \frac{\ell - 2}{\ell - 3}$（$\Delta = |p_1 - p_2|$）；设 $U_k \subset [P, \rho P)$（$\rho = 1 + L^{-4}$，$P = N^{1/v}$，$v \in [2, u]$）为短素数切片（$(p, 2N) = 1$），$V_k \subset \mathcal Q_z$ 为对应粗糙余因子切片，$A_k = |U_k||V_k|$，并记

$$
E_k := \sum_{p \in U_k} \sum_{m \in V_k} \Lambda(N - pm), \qquad T_{12} := \sum_{m \in V_k} \Lambda(N - p_1 m)\,\Lambda(N - p_2 m), \qquad Q_k := \sum_{p_1 \ne p_2 \in U_k} T_{12}^2.
$$

回顾 `SV-95` 定理 1B 的两条大筛机制：
- **机制 I（`SV-95` 引理 1.2–1.3）：** 水平 $D_2 = N^{1/2 - \varepsilon}$ 的二维 Selberg 上筛给出 $T_{12} \le M_{12} + \widetilde R_{12}$，其中主项 $M_{12} = (32 + O(\varepsilon) + o(1))\,\kappa_N |V_k|\,\mu_N^2\,F(\Delta)$，而误差在**完整 $L^2$-范数**下满足 $\|\widetilde R\|_2 := \big(\sum_{p_1 \ne p_2 \in U_k} \widetilde R_{12}^2\big)^{1/2} = o(\sqrt{C_N}\,\mu_N^2 A_k)$。`SV-95` 将 $M_{12}$ 直接平方，仅得 $32^2 = 1024.0$。
- **机制 II（`SV-95` 引理 1.4）：** 仅对 $N - p_1 m$ 施用一维大筛色散（保留 $\Lambda(N - p_2 m)$ 完整不筛，从而触发第二条逐素数精确相消恒等式 $(1 - (\ell - 2)^{-2})(1 + (\ell - 2)^{-1}(\ell - 3)^{-1}) = 1 + (\ell - 2)^{-3}$），给出
  $$
  \sum_{p_1 \ne p_2 \in U_k} F(\Delta)\,T_{12} \;\le\; (16 + o(1))\,\frac{C_N}{\kappa_N}\,\mu_N^2\,|U_k|^2 |V_k|.
  $$
- 此外，由于 `SV-95` 的乘性特征展开假设 $(r, m) = 1$，机制 I 被截断在 $v \le 4$，机制 II 被截断在 $v \le 6$。

下面在 **100% Tier 0** 下同时打破这两处瓶颈。

### 1.1　引理 1.1（全频带 $v \in [2, u]$ 的精确 $e = (r, m)$ Möbius 拆分与切片全局 $[P, \rho P)$ 剔除）

**引理 1.1（100% Tier 0，零 $\mathrm{GL}_2$，全偶数含素数阶乘一致）。** 设 $N$ 为充分大偶数，$u \ge 3$ 固定，$z = N^{1/u}$，固定短素数切片 $U_k \subset [P, \rho P)$（$\rho = 1 + L^{-4}$，$P = N^{1/v}$，$v \in [2, u]$）。对整个切片 $U_k$，从筛素数集中**一次性全局剔除**整个短区间 $[P, \rho P)$，置

$$
\mathcal P_{\rm sieve}(z_2) := \big\{\ell < z_2 \text{ 素数} : \ell \nmid W_0 N,\ \ell \notin [P, \rho P)\big\}
$$

（完全独立于 $(p_1, p_2) \in U_k^2$）。对任意支在 $\mathcal P_{\rm sieve}(z_2)$ 上的无平方因子整数 $r \le D$（自动满足 $(r, W_0 N p_1 p_2) = 1$）与**任意** $m \in V_k$（允许 $(r, m) > 1$！），对每个素因子 $\ell \mid r$ 定义

$$
g_\Delta(\ell) := \begin{cases} \dfrac{1}{\ell - 1}, & \ell \mid \Delta, \\[6pt] \dfrac{2}{\ell - 1}, & \ell \nmid \Delta, \end{cases} \qquad \mathcal B_2(\ell; p_1, p_2, m) := g_\Delta(\ell) + \frac{\mathbf{1}_{\ell \nmid m}}{\ell - 1}\sum_{\substack{\chi \bmod \ell \\ \chi \ne \chi_0}} \big(\chi(p_1) + \chi(p_2) - \mathbf{1}_{\ell \mid \Delta}\chi(p_1)\big)\chi(m)\overline{\chi(N)},
$$

及一维情形（$p \in U_k$，$(r, W_0 N p) = 1$）：

$$
g_1(\ell) := \frac{1}{\ell - 1}, \qquad \mathcal B_1(\ell; p, m) := g_1(\ell) + \frac{\mathbf{1}_{\ell \nmid m}}{\ell - 1}\sum_{\substack{\chi \bmod \ell \\ \chi \ne \chi_0}} \chi(p)\chi(m)\overline{\chi(N)}.
$$

将 $g_\Delta, g_1$ 乘性延拓至无平方因子整数，则对**一切** $m \in \mathbb Z$（无论 $(r, m) = 1$ 与否）恒有精确恒等式：

$$
\mathbf{1}_{r \mid (N - p_1 m)(N - p_2 m)} \;=\; \sum_{e \mid (r, m)} \mu(e)\,g_\Delta(e)\,\prod_{\ell \mid r/e} \mathcal B_2(\ell; p_1, p_2, m), \tag{1.1}
$$

$$
\mathbf{1}_{r \mid (N - p m)} \;=\; \sum_{e \mid (r, m)} \mu(e)\,g_1(e)\,\prod_{\ell \mid r/e} \mathcal B_1(\ell; p, m). \tag{1.2}
$$

进一步，对任意支在 $\mathcal P_{\rm sieve}(z_2)$、水平 $D \le N^{1/2 - \varepsilon}$ 的 Selberg $\Lambda^2$ 筛权关于 $m \in V_k$ 求和时，全部 $e > 1$ 项相对 $e = 1$ 主项与大筛误差均呈现严格幂次节省 $O(N^{-1/(2u) + o(1)})$，从而将 `SV-95` 机制 I 与机制 II 严格延拓至全范围 $v \in [2, u]$。

*证明。*
1. **逐素数精确恒等式：** 因 $r$ 无平方因子，两边均按 $\ell \mid r$ 乘性分解。固定 $\ell \mid r$（故 $\ell \nmid W_0 N p_1 p_2$）：
   - 若 $\ell \nmid m$：由模 $\ell$ 的 Dirichlet 特征正交性，立得 $\mathcal B_2(\ell; p_1, p_2, m) = \mathbf{1}_{\ell \mid (N - p_1 m)(N - p_2 m)}$（当 $\ell \mid \Delta$ 时 $p_1 \equiv p_2 \pmod \ell$，两个同余式重合，故减去 $\mathbf{1}_{\ell \mid \Delta}\chi(p_1)$ 恰好去重）。
   - 若 $\ell \mid m$：因 $\ell \nmid N$，有 $N - p_i m \equiv N \not\equiv 0 \pmod \ell$，故左端为 $0$，而 $\mathcal B_2(\ell; p_1, p_2, m) = g_\Delta(\ell)$。
   因此 $\mathbf{1}_{\ell \mid (N - p_1 m)(N - p_2 m)} = \mathcal B_2(\ell; p_1, p_2, m) - \mathbf{1}_{\ell \mid m}\,g_\Delta(\ell)$ 对一切 $\ell \mid r$ 与 $m \in \mathbb Z$ 恒等；对 $\ell \mid r$ 连乘即得 (1.1)，同理证得 (1.2)（已在 [verify.py](verify.py) `[2/5]` 中对复合模 $r = 7 \times 11 = 77$ 覆盖全部 $m \in \{0, \dots, 76\}$ 与 $\ell \mid \Delta, \ell \nmid \Delta$ 全部情形逐点验算至 $10^{-11}$）。
2. **切片全局互素剔除与 $(p_1, p_2)$-无关性：** 将整个短区间 $[P, \rho P)$（$\rho = 1 + L^{-4}$）从 $\mathcal P_{\rm sieve}(z_2)$ 一次性全局剔除后，所得二维与一维 Selberg 筛权 $\lambda_d$ 与 $(p_1, p_2) \in U_k^2$ **100% 无关**，完全保留 `SV-95` 引理 1.3 中系数 $C_{g_0, g_2}(a, b)$ 及引理 1.4 中 $\lambda_d$ 对 $(p_1, p_2)$ 的独立性，同时保证对一切 $p_1, p_2 \in U_k$ 自动满足 $(r, p_1 p_2) = 1$。由 Mertens 估计，删去 $[P, (1 + L^{-4})P)$ 中素数对 Selberg 主项的扰动至多为
   $$
   \prod_{P \le \ell < (1 + L^{-4}) P} \left(1 - \frac{2}{\ell - 1}\right)^{-1} \;=\; \exp\!\left(O\!\left(\frac{\log(1 + L^{-4})}{\log P}\right)\right) \;=\; 1 + O_u(L^{-5}),
   $$
   对渐近常数零损失。
3. **$e > 1$ 项的幂次节省（Minkowski $L^2$ 不等式与 $2^u$-除数 Cauchy–Schwarz）：** 对每个 $m \in V_k \subset \mathcal Q_z$，因 $P^-(m) > z = N^{1/u}$，故任何 $e > 1$ 满足 $e \mid (r, m)$ 时必有 $e \ge N^{1/u}$ 且 $\omega(e) \le u$。令 $m = e m'$（$m' \in V_k / e$），并写 $e = e_0 e_1$，其中 $e_1 = (e, \Delta)$、$e_0 = e / e_1$。
   - *主特征项（$q^* = 1$）：* 因 $g_\Delta(e) \le 2^{\omega(e)}/\varphi(e) \ll_u e^{-1}$ 且 $|V_k / e| \le |V_k| / e$，求和得 $\sum_{e \ge N^{1/u}} \tau(e) e^{-2} \ll_u N^{-1/u + o(1)}$。
   - *小导子项（$1 < q^* \le Q_1 = L^{B_1}$）：* 若 $e > |V_k| N^{-\varepsilon}$，平凡界 $\sum g_\Delta(e)(|V_k|/e) \ll |V_k| N^{-1/u + o(1)}$ 即足；若 $e \le |V_k| N^{-\varepsilon}$，则 $|V_k|/e \ge N^\varepsilon$，$\mathcal Q_z$ 上的 Siegel–Walfisz 给出任意 $L^{-A}$ 节省乘以 $g_\Delta(e) \ll e^{-1}$。
   - *机制 I 的大导子项（$q^* > Q_1$，$L^2(p_1, p_2)$ 范数）：* 按二进尺度 $e_0 \sim E_0, e_1 \sim E_1$ 拆分（至多 $O(L^2)$ 组，$E_0 E_1 \ge N^{1/u}$）。因子 $e_1 \mid \Delta$ 直接并入 `SV-95` 引理 1.3 中的 $g_0 \mid \Delta$（重数至多 $\tau(\Delta) \ll N^\varepsilon$，同时将 $m'$ 长度缩减 $E_1^{-1}$ 并附带 $g_\Delta(e_1) \ll E_1^{-1}$）。对同尺度下约 $E_0$ 个不同的 $e_0 \sim E_0$，在 $L^2(U_k^2)$ 中施用 **Minkowski 不等式**：
     $$
     \left\|\sum_{e_0 \sim E_0} g_\Delta(e_0)\, R^{(e_0)}\right\|_{L^2(U_k^2)} \;\le\; \sum_{e_0 \sim E_0} g_\Delta(e_0)\,\big\|R^{(e_0)}\big\|_{L^2(U_k^2)}.
     $$
     对每个固定 $e_0 \sim E_0$，前缀 $g_\Delta(e_0) \ll_u E_0^{-1}$ 与 Minkowski 求和中的 $E_0$ 项精确抵消，而剩余变量 $m'$ 的长度缩减为 $|V_k|/E_0$，剩余导子预算缩减为 $D/E_0$。因二维大筛 $L^2$-范数按 $\big((Q_{\rm eff}^2 + |V_k|/E_0)(Q_{\rm eff}^2 + |U_k|)\big)^{1/2}$（$Q_{\rm eff} \le D/E_0$）缩放，故 `SV-95` 引理 1.3 中的全部 6 项大筛误差在 $L^2$-范数下至少节省 $E_0^{-1/2} E_1^{-1/2} \le N^{-1/(2u)}$（$L^2$-平方节省 $N^{-1/u}$）。再核对 $v \in [2, u]$ 全范围的长度条件：$|U_k| \asymp N^{1/v} L^{-4}$、$|V_k| \asymp N^{1 - 1/v} L^{-4}$、$D = N^{1/2 - \varepsilon}$，全部 6 项误差（含第 6 项 $\frac{D^2}{G_0 |U_k|^2 |V_k|} \ll N^{-1/v - 2\varepsilon} L^{12}$）对一切 $v \in [2, u]$ 均为严格 $o(1)$；小素数 $N - p_i m < z_2$ 与高次素数幂 $q^j$（$j \ge 2$）贡献亦为 $o(|V_k|)$。
   - *转置机制 II 的大导子项：* 此时 $m \in V_k$ 位于外层 Cauchy–Schwarz 内部；因每个 $m \in \mathcal Q_z$ 至多拥有 $2^u = O_u(1)$ 个无平方因子除数 $e \mid m$，在对外层 $m \in V_k$ 求和*之前*先对至多 $2^u$ 个 $e \mid m$ 施用 Cauchy–Schwarz，立即产生 $\sum_{e \ge N^{1/u}} \varphi(e)^{-2} \ll_u N^{-1/u + o(1)}$，同样相对 $e = 1$ 实现严格幂次节省。$\square$

### 1.2　定理 1A（跨机制 $L^2$-误差自举：$\overline q_H: 1024 \to 512$，$\overline q_N(7.65): 689.9 \to 464.6$，100% Tier 0）

**定理 1A（100% Tier 0，零 $\mathrm{GL}_2$，零 RH，对全体充分大偶数含素数阶乘一致）。** 对任意固定 $u \ge 3$、任意 $v \in [2, u]$ 与每个短切片 $k$，四阶与二阶块常数均一致满足

$$
q_k \;\le\; \min\!\Big(512,\; 16\,C_4^{\rm Sel}(v),\; C_4^{\rm Sel}(v)^2\Big) + o(1), \qquad e_k \;\le\; \min\!\Big(16,\; C_{\rm Sel}(v)^2\Big) + o(1), \tag{1.3}
$$

其中 $C_{\rm Sel}(v) = \frac{v}{w(v)\mathcal G((v - 1)/2)}$ 与 $C_4^{\rm Sel}(v) = \frac{v^2}{w(v)\mathcal G_3((v - 1)/2)}$ 为 `SV-95` §1.5 定义的混合维 Selberg $\Lambda^2$ 精确上界函数。

*证明（三行跨机制 $L^2$-误差自举）。* 结合引理 1.1 与 `SV-95` 引理 1.2–1.3，对一切 $v \in [2, u]$ 与全部 $p_1 \ne p_2 \in U_k$，均有 $0 \le T_{12} \le M_{12} + \widetilde R_{12}$，其中 $M_{12} = (32 + O(\varepsilon) + o(1))\,\kappa_N |V_k|\,\mu_N^2\,F(\Delta)$ 且 $\|\widetilde R\|_2 = o(\sqrt{C_N}\,\mu_N^2 A_k)$。两边同乘非负量 $T_{12} \ge 0$，对 $p_1 \ne p_2 \in U_k$ 求和，并对误差项施用 Cauchy–Schwarz 不等式，得

$$
Q_k \;=\; \sum_{p_1 \ne p_2 \in U_k} T_{12}^2 \;\le\; \sum_{p_1 \ne p_2 \in U_k} M_{12}\,T_{12} \;+\; \sqrt{Q_k}\,\|\widetilde R\|_2.
$$

将由引理 1.1 延拓至全 $v \in [2, u]$ 的机制 II（`SV-95` 引理 1.4）$\sum_{p_1 \ne p_2 \in U_k} F(\Delta)\,T_{12} \le (16 + o(1))\frac{C_N}{\kappa_N}\mu_N^2 |U_k|^2 |V_k|$ 代入首项，令 $X := \sqrt{Q_k} / (\sqrt{C_N}\,\mu_N^2 A_k) \ge 0$，立得二次自举不等式

$$
X^2 \;\le\; \big(32 \times 16 + O(\varepsilon) + o(1)\big) \;+\; o(1)\cdot X \;=\; \big(512 + O(\varepsilon) + o(1)\big) + o(1)\cdot X.
$$

解之即得 $q_k = X^2 \le 512 + O(\varepsilon) + o(1)$（令 $\varepsilon \to 0$ 缓慢趋零即证 $q_k \le 512 + o(1)$）。同理，在 $T_{12}^2 \le (\text{逐点上界})\cdot T_{12}$ 中以混合维 Selberg 逐点上界 $T_{12} \le (C_4^{\rm Sel}(v) + o(1))\kappa_N |V_k|\mu_N^2 F(\Delta)$ 替代并代入机制 II，即得 $q_k \le 16\,C_4^{\rm Sel}(v) + o(1)$；直接平方则得 $q_k \le C_4^{\rm Sel}(v)^2 + o(1)$。$\square$

#### 认证 Tier 0 B6 常数表（`v_den = 120, s_den = 120`，严格外向上取整 `ceil_dec`）

| $u$ | $K_H$（`SV-95` $\to$ **新界**） | $K_M$（`SV-95` $\to$ **新界**） | $K_{\rm all}$（`SV-95` $\to$ **新界**） | $\overline q_H$（`SV-95` $\to$ **新界**） | $\overline q_M$（`SV-95` $\to$ **新界**） | $\overline q_N$（`SV-95` $\to$ **新界**） |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **$7.65$** | $16.000 \to \mathbf{16.000}$ | $14.982 \to \mathbf{14.917}$ | $15.196 \to \mathbf{15.145}$ | $1024.0 \to \mathbf{512.0}$ (**$2.00\times$**) | $600.8 \to \mathbf{451.9}$ (**$-24.8\%$**) | $689.9 \to \mathbf{464.6}$ (**$-32.7\%$**) |
| **$8.44$** | $16.000 \to \mathbf{16.000}$ | $14.311 \to \mathbf{14.238}$ | $14.624 \to \mathbf{14.565}$ | $1024.0 \to \mathbf{512.0}$ (**$2.00\times$**) | $566.8 \to \mathbf{430.4}$ (**$-24.1\%$**) | $651.6 \to \mathbf{445.5}$ (**$-31.6\%$**) |
| **$10.00$** | $16.000 \to \mathbf{16.000}$ | $13.118 \to \mathbf{13.042}$ | $13.551 \to \mathbf{13.486}$ | $1024.0 \to \mathbf{512.0}$ (**$2.00\times$**) | $504.7 \to \mathbf{394.4}$ (**$-21.9\%$**) | $582.7 \to \mathbf{412.1}$ (**$-29.3\%$**) |

#### 诚实归因分解（严格区分数值网格加密与真实数学机制）

独立反审分解计算清楚揭示了二阶矩与四阶矩下降的真实来源：

| 消融模式（$u = 7.65\ /\ 8.44\ /\ 10.00$） | $K_M$ | $K_{\rm all}$ | $\overline q_M$ | $\overline q_N$ |
| :--- | :---: | :---: | :---: | :---: |
| `SV-95` 原网格（`v_den=40, s_den=80`） | $14.982\ /\ 14.311\ /\ 13.118$ | $15.196\ /\ 14.624\ /\ 13.551$ | $600.8\ /\ 566.8\ /\ 504.7$ | $689.9\ /\ 651.6\ /\ 582.7$ |
| `SV-95` 逻辑 + 网格加密（`120/120`） | **$14.917\ /\ 14.238\ /\ 13.042$** | **$15.145\ /\ 14.565\ /\ 13.486$** | $594.4\ /\ 560.4\ /\ 498.8$ | $684.8\ /\ 646.4\ /\ 577.7$ |
| 仅加跨机制自举（$v \le 4$，不含引理 1.1） | $14.917\ /\ 14.238\ /\ 13.042$ | $15.145\ /\ 14.565\ /\ 13.486$ | $497.0\ /\ 477.2\ /\ 434.2$ | $500.2\ /\ 483.7\ /\ 445.9$ |
| **完整定理 1A（自举 + 引理 1.1）** | $14.917\ /\ 14.238\ /\ 13.042$ | $15.145\ /\ 14.565\ /\ 13.486$ | **$451.9\ /\ 430.4\ /\ 394.4$** | **$464.6\ /\ 445.5\ /\ 412.1$** |

- **二阶矩诚实归因：** 因为 `SV-95` 中已有 $C_{\rm Sel}(6)^2 \approx 15.70 < 16$，所以 **$K_M, K_{\rm all}$ 的全部降幅（如 $u = 7.65$ 的 `14.982 -> 14.917`、`15.196 -> 15.145`）100% 来自积分网格加密**（`v_den = 40 -> 120, s_den = 80 -> 120`），引理 1.1 对 $K_M, K_{\rm all}$ 贡献为零。
- **四阶矩真实机制归因：** 相反，在 $u = 7.65$ 处，单纯网格加密仅将 $(\overline q_M, \overline q_N)$ 微调为 $(594.4, 684.8)$；**跨机制自举**将其大幅砍至 $(497.0, 500.2)$（同时将 $\overline q_H$ 精准减半 $1024.0 \to 512.0$），而**引理 1.1** 经 $v \in (4, 5.25)$ 与 $v \in (6, 9.7)$ 的延拓驱动了进一步的实质跃降 **$(451.9, 464.6)$**（相对 `SV-92` 累计猛降 $\overline q_H$ **$18.3\times$**、$\overline q_N(7.65)$ **$7.05\times$**）。

### 1.3　定理 1B（$K_H \le 16$ 的结构硬墙与参数化 II 型缩减 [Tier II 隔离]）

**定理 1B。**
1. **（Tier 0 与 Tier I 下的 $K_H \le 16$ 结构硬墙）：** 在重频带 $v \in [2, 3]$ 上，奇偶壁垒 $w_-$ 强迫 $K_H(w_-) \ge 4$，而 Bombieri–Vinogradov / 乘性大筛的分布水平 $\vartheta = 1/2$ 乘以因子 $(1/\vartheta)^2 = 4$，精确给出 $K_H = 16$。由第 0 节文献核查，当前**不存在任何已发表同行评审定理**能在 $v \in [2, 3]$ 上对移动 $a = N$ 给出 $\vartheta_{\rm II} > 1/2$（Fouvry 1987 / Wu 2004 仅激活于 $v > 10$；BFI 1986 与 Maynard I–II 仅限固定 $a$；Maynard III 误差为 $O(\delta)\pi(x)$）。故 **$K_H \le 16.000$ 与 $\overline q_H \le 512.0$ 是跨 Tier 0 与 Tier I 的当前最优无条件发表界**。
2. **（严格隔离的 Tier II / 条件参数化 II 型缩减）：** 若未来获得对移动 $a = N$ 一致且在 $v \in [2, 3]$ 上有效的良分解 II 型分布水平 $\vartheta_{\rm II} \in [1/2, 5/8]$（从而将机制 II 中的因子 $4/\vartheta_{\rm II}$ 替换进跨机制自举，同时保留 Tier 0 机制 I 的系数 $32$），则立得
   $$
   K_H(\vartheta_{\rm II}) \;\le\; \frac{8}{\vartheta_{\rm II}}, \qquad \overline q_H(\vartheta_{\rm II}) \;\le\; \frac{256}{\vartheta_{\rm II}}. \tag{1.4}
   $$
   例如：$\vartheta_{\rm II} = 1/2$（Tier 0）$\implies (16.000,\ 512.0)$；$\vartheta_{\rm II} = 5/9$（参考）$\implies (14.400,\ 460.8)$；$\vartheta_{\rm II} = 153/256$（Lichtman 未审预印本参考）$\implies (13.386,\ 428.4)$（均在 [verify.py](verify.py) `[2/5]` 严格外向认证）。$\square$

---

## 2　目标 I2：`SV-90` 第三章 $O(h^2)$ 双向 Banach 压缩包络与精确连续相图

沿用 [SV-90 第三章](../../studies/20261226-429349613-大素数移位有向图高阶圈与严格多对数短区间破奇偶及四阶钳夹/20261226-429349613-曲率特征的单端与双端下界.md)与 [SV-95 第二正文第 1 节](../../studies/20261226-mars102574-max-大筛色散猛降B6常数与二维Buchstab曲率及八分之三协因子/20261226-mars102574-max-二维Buchstab曲率归约与协因子及三阶圈跃升.md)的设定：对 $z = N^{1/u}$，中央二维筛空间 $\Omega = \{(a, b) : a + b = N,\ a, b \in [3N/8, 5N/8],\ \mu^2(ab) = 1,\ (ab, N) = 1,\ P^-(ab) > z\}$ 与素数占比 $\alpha = \mathbb E_\Omega[\mathbf{1}_{\mathbb P}(a)]$ 满足：
- 分母 $|\Omega|$ 是普通整数二维筛（分布水平 $\vartheta_2 = 1$，筛维数 $\kappa = 2$），满足 $|\Omega| \le (1 + o(1)) \cdot \frac{1}{4}\mathfrak S(N) N e^{-2\gamma} u^2 F_2(u) / L^2$；
- 分子使用分布水平 $\vartheta \in [1/2, 5/8]$ 的一维良分解线性下筛，给出 $(1 - o(1)) \cdot \frac{1}{4}\mathfrak S(N) N L(u; \vartheta) / L^2$，其中对 $u > 2/\vartheta$ 有精确恒等式 $L(u; \vartheta) := (B(\vartheta u) - \rho(\vartheta u - 1))/\vartheta \equiv e^{-\gamma} u f_1(\vartheta u)$。

由此定义二维 Buchstab–Selberg 下界泛函与渐近分母天花板泛函：

$$
\alpha_{\rm BS}(u; \vartheta) \;:=\; \frac{e^{2\gamma}\,L(u; \vartheta)}{u^2 F_2^\infty(u)}, \qquad \alpha_{\rm ceil}(u; \vartheta) \;:=\; \frac{L(u; \vartheta)}{B(u)^2}. \tag{2.1}
$$

### 2.1　引理 2.1（二阶 $O(h^2)$ 分段线性双向 Banach 压缩包络与全半轴精确尾界）

**引理 2.1（100% Tier 0）。** 设 $(F_2^{(M)}, f_2^{(M)})$ 为从 $F_2^{(0)}(u) = F_2^{\rm Sel}(u) = e^{2\gamma}/J_2(u/2)$、$f_2^{(0)} \equiv 0$ 出发的耦合二维 Buchstab–Selberg 迭代序列，其单调极限为 $(F_2^\infty, f_2^\infty)$。则：

1. **跨越一切切换结点的几乎处处一阶 ODE 恒等式（无需二阶导数）：**
   $$
   -(F_2^{\rm Sel})'(u) = \frac{2}{u} F_2^{\rm Sel}(u)\left(1 - \frac{J_2(u/2 - 1)}{J_2(u/2)}\right) \ge 0,
   $$
   且在每条 Buchstab 分支 $G^{(M)}(u) = 1 + u^{-2}\int_u^\infty (1 - f_2^{(M)}(t - 1)) 2t\,dt$（$f_2^{(M)}(u) > 0$）上，
   $$
   -(G^{(M)})'(u) = \frac{2}{u}\big(G^{(M)}(u) - f_2^{(M)}(u - 1)\big) \ge 0, \qquad (f_2^{(M)})'(u) = \frac{2}{u}\big(F_2^{(M-1)}(u - 1) - f_2^{(M)}(u)\big) \ge 0.
   $$
   进一步，$u^2 F_2^\infty(u)$ 在 $(0, \infty)$ 上处处单调不减，且在 $F_2^\infty < F_2^{\rm Sel}$ 的区域满足 $(u^2 F_2^\infty)'(u) = 2 u f_2^\infty(u - 1) \ge 0$。
2. **双向单调 Banach 压缩包络：** 在均匀网格 $u_k = k/\mathrm{STEP}$（$\mathrm{STEP} = 160$，$S_{\max} = 24$，$M = 30$ 轮迭代）上维护精确有理双侧包络 $F_{\rm lo}[k] \le F_2^\infty(u_k) \le F_2^{(M)}(u_k) \le F_{\rm hi}[k]$ 与 $f_{\rm lo}[k] \le f_2^{(M)}(u_k) \le f_2^\infty(u_k) \le f_{\rm hi}[k]$。在每个网格单元 $[u_j, u_{j+1}]$ 上，**仅用一阶导数上下界** $m \le -\phi'(u) \le M$ 构造单侧分段线性顶/底包络（对跨越切换结点 $\min(F_2^{\rm Sel}, G^{(M)})$ 或 $\max(0, 1 - \dots)$ 的单元，取 $\min(m_{\rm sel}, m_b)$、$\max(M_{\rm sel}, M_b)$，并在 $f_{\rm lo}[j] = 0$ 时置 $m_g = 0$，无需切换结点落在格点上！），再对权 $2t\,dt$ 解析精确积分：
   $$
   \int_{t_k}^{t_k + h} \big(A - m(t - t_k)\big)\,2t\,dt \;=\; A\,\frac{2k + 1}{\mathrm{STEP}^2} \;-\; m\,h^2\!\left(t_k + \frac{2}{3} h\right) \qquad \left(h = \frac{1}{\mathrm{STEP}}\right),
   $$
   结合 `SV-95` 的精确 Chernoff 尾界（$\operatorname{Ein}(-2) < 3.685$，$C < 1600$，$\mathrm{tail}_f < 10^{-5}$，$\mathrm{tail}_F < 5 \times 10^{-5}$），以纯粹 $O(h^2)$ 精度（包络宽度 $\approx 10^{-4}$，较 $O(h)$ 矩形求积收紧 $25\times$）严格夹住无限迭代极限 $F_2^\infty$。
3. **基于精确恒等式 $B(s) \equiv s\,\omega(s)$ 的初等全半轴尾界：** 对一切 $s \ge 1$，Buchstab 函数精确满足 **$B(s) \equiv s\,\omega(s)$**（核验：$s \in [1, 2]$ 时 $s\cdot(1/s) = 1 = B(s)$；$s \in [2, 3]$ 时 $s\omega(s) = 1 + \log(s - 1) = B(s)$；对 $s > 2$ 有 $(s\omega(s))' = \omega(s - 1) = B(s - 1)/(s - 1) = B'(s)$）。由 $\log(s - 1)$ 的凹性，在 $s \in [2, 3]$ 上恒有 $\frac{1}{2} \le \omega(s) \le \frac{3}{5}$；由积分归纳式 $s\omega(s) = s_0\omega(s_0) + \int_{s_0 - 1}^{s - 1} \omega(x)\,dx$ 立得 $\frac{1}{2} \le \omega(s) \le \frac{3}{5}$（从而 $\frac{1}{2} s \le B(s) \le \frac{3}{5} s$）对**一切** $s \ge 2$ 成立。因此，对**一切** $\vartheta \in [1/2, 5/8]$ 恒有全半轴解析尾界：
   $$
   \forall\, u \ge 9:\ \alpha_{\rm BS}^\infty(u; \vartheta) < \frac{\frac{3}{5}\vartheta u \cdot e^{2\gamma}}{\vartheta u^2 \cdot 1} = \frac{3 e^{2\gamma}}{5 u} \le \frac{e^{2\gamma}}{15} < \mathbf{0.2115}, \qquad \forall\, u \ge 12:\ \alpha_{\rm ceil}(u; \vartheta) < \frac{\frac{3}{5}\vartheta u}{\vartheta \cdot \frac{1}{4} u^2} = \frac{12}{5 u} \le \frac{1}{5} = \mathbf{0.2000}. \tag{2.2}
   $$
   $\square$

### 2.2　定理 2A（Tier 0 无条件推进与全局 $\vartheta = 1/2$ 天花板纠偏）

**定理 2A（100% Tier 0，零 $\mathrm{GL}_2$，零 RH，对全体充分大偶数含素数阶乘一致）。** 在无条件水平 $\vartheta = 1/2$ 下：

1. **逼近无限迭代极限 $99.95\%$：** 在 $u = \frac{271}{40} = 6.775$ 处，引理 2.1 的 $M = 30$ 轮 $O(h^2)$ 双向 Banach 压缩包络认证 $F_2^\infty(6.775) \in (\mathbf{1.031021},\; \mathbf{1.031125})$（$F_2^{(30)}(6.775) \le \mathbf{1.031125}$），从而对全体充分大偶数 $N$ 一致给出
   $$
   \alpha_0 \;>\; \mathbf{0.233311} \qquad \Big(\text{推进 `SV-95` 的 } 0.232920;\ \text{全半轴连续极限 } \max_{u > 4} \alpha_{\rm BS}^\infty(u; 1/2) \in (\mathbf{0.233311},\; \mathbf{0.233423})\Big), \tag{2.3}
   $$
   已捕获无限轮二维 Buchstab–Selberg 极限 $F_2^\infty$ 的 **$> 99.95\%$**。代入 `SV-90` 第三章 $d = 100$，三道无条件曲率归约推进至：
   $$
   \frac{2P}{\alpha} \;\ge\; \Delta + \mathbf{0.46662}, \qquad 4 P \;\ge\; K - \mathbf{0.06676}, \qquad 4 P \;\ge\; K_c + \mathbf{0.21773}. \tag{2.4}
   $$
2. **全局 $\vartheta = 1/2$ 天花板纠偏：** `SV-95` 报告的 `0.240573` 仅是固定在 $u = 6.775$ 处的*局部*天花板。由引理 2.1(3) 在整个半轴 $u > 4$ 上全局优化，真实最大值点左移至 $u = \frac{990}{160} = 6.1875$，**真实全局 $\vartheta = 1/2$ 天花板**严格落入
   $$
   \max_{u > 4} \alpha_{\rm ceil}(u; 1/2) \;\in\; (\mathbf{0.244912},\; \mathbf{0.245037}) \qquad (\text{仍略低于 } w_{\rm evil} \text{ 的 } 0.245894). \tag{2.5}
   $$
   $\square$

### 2.3　定理 2B（严格隔离的 Tier II 条件连续相图与精确门 2 翻转临界）

> **严格范围隔离提示（Tier II / 条件参考）：** 如第 0 节所述，当前**尚无任何已发表同行评审定理**对全体移动偶数 $a = N$ 提供误差为 $O_A(N/L^A)$ 且 $\vartheta > 1/2$ 的一维线性下筛水平。本节所有 $\vartheta > 1/2$ 的相图数值均属**条件参考基准**，用于精确定量评估未来突破移动 $a = N$ 分布水平后的结构阈值。

**定理 2B（Tier II 条件连续相图）。** 假设对移动 $a = N$ 存在一维良分解线性下筛水平 $\vartheta \in [1/2, 5/8]$（误差 $o(N/L^2)$）。由引理 2.1 对网格每个子格细分 $4$ 份并结合全半轴尾界 (2.2)，[verify.py](verify.py) `[3/5]` 对全体 $u > 2/\vartheta$ 严格认证完整连续极值表如下：

| 分布水平 $\vartheta$（文献参考背景） | 全连续 $\max_{u > 2/\vartheta} \alpha_{\rm BS}^\infty(u; \vartheta)$ | 最优 $u$ | 门 2（$d = 100$）：$4P - K \ge$ | 全连续 $\max_{u > 2/\vartheta} \alpha_{\rm ceil}(u; \vartheta)$ |
| :--- | :---: | :---: | :---: | :---: |
| **$1/2 = 0.500000$（Tier 0 — 无条件）** | **$(0.233311,\; 0.233423)$** | $6.77500$ | **$-0.06676$** | $(0.244912,\; 0.245037)$ |
| $293/584 \approx 0.501712$（张益唐参考） | $(0.233812,\; 0.233925)$ | $6.76250$ | $-0.06475$ | $(0.245751,\; 0.245877)$ |
| $11/21 \approx 0.523810$（Maynard I 固定 $a$） | $(0.239818,\; 0.239936)$ | $6.63125$ | $-0.04073$ | $(0.256575,\; 0.256712)$ |
| $10/19 \approx 0.526316$ | $(0.240445,\; 0.240564)$ | $6.61250$ | $-0.03822$ | $(0.257802,\; 0.257940)$ |
| $5/9 \approx 0.555556$（Fouvry 87 / Wu 04 参考） | $(0.247001,\; 0.247126)$ | $6.47500$ | $-0.01200$ | $(0.272125,\; 0.272279)$ |
| **$4/7 \approx 0.571429$（BFI 固定 $a$）** | **$(0.2500007,\; 0.250128)$** | **$6.40625$** | **$+0.0000028 > 0$！** | $(0.279901,\; 0.280064)$ |
| **$7/12 \approx 0.583333$（Maynard II 上筛）** | **$(0.252011,\; 0.252141)$** | $6.36250$ | **$+0.00804$** | $(0.285733,\; 0.285903)$ |
| $153/256 \approx 0.597656$（Lichtman 预印本） | $(0.254176,\; 0.254308)$ | $6.31250$ | $+0.01670$ | $(0.292751,\; 0.292929)$ |
| $3/5 = 0.600000$（Maynard II 三重 WF） | $(0.254505,\; 0.254637)$ | $6.30625$ | $+0.01802$ | $(0.293899,\; 0.294078)$ |
| $5/8 = 0.625000$（DI 天花板） | $(0.257599,\; 0.257735)$ | $6.23125$ | $+0.03039$ | $(0.306146,\; 0.306340)$ |

由上表严格证得四项尖锐结构结论（全部经 [verify.py](verify.py) `[3/5]` 全半轴精确有理断言）：

1. **证伪朴素线性缩放：** 即便对无限迭代连续极限 $F_2^\infty$，在 $\vartheta = 11/21$ 处全半轴最大值仍满足 $\max_{u > 2/\vartheta} \alpha_{\rm BS}^\infty(u; 11/21) \le \mathbf{0.239936} < 0.240573$（甚至在 $\vartheta = 10/19$ 处亦仅 $\le 0.240564 < 0.240573$）。欲跨越局部天花板 `0.240573` 需 $\vartheta \in (0.5260, 0.5270)$；欲跨越全局 $\vartheta = 1/2$ 天花板 $(0.244912, 0.245037)$ 需 $\vartheta \in (0.5445, 0.5465)$。
2. **精确门 2 翻转临界（BFI $4/7$ 处的刀锋发现）：** 门 2（$4P \ge K$，即 $\alpha_0 = 1/4$）在二维 Buchstab–Selberg 连续极限下的精确翻转临界严格位于
   $$
   \vartheta_{\rm crit}^{\rm BS, \infty} \;\in\; (\mathbf{0.5705},\; \mathbf{4/7}). \tag{2.6}
   $$
   特别地，在 BFI 水平 $\vartheta = 4/7$（$u = \frac{205}{32} = 6.40625$）处，门 2 **已经严格翻正**：
   $$
   \alpha_{\rm BS}^{(30)}(205/32;\; 4/7) \;>\; \mathbf{0.2500007} \;>\; \frac{1}{4}, \qquad 4 P \;\ge\; K + \mathbf{0.0000028} \;>\; 0 \quad (d = 100)
   $$
   （独立高精度复算 `STEP=640, M=50` 得真值 $\approx 0.25001355$，证得该刀锋下界留有 $1.28 \times 10^{-5}$ 真实安全余量）。
3. **精确定量二维筛高估鸿沟：** 若将分母替换为渐近天花板 $B(u)^2$，门 2 早在 $\vartheta_{\rm crit}^{\rm ceil} \in (\mathbf{0.5100},\; \mathbf{0.5104})$ 处即已翻正。这定量证明了：**高达 $+0.061$ 的额外素数分布水平（$0.5104 \to 0.5714$）完全消耗在二维上筛分母的 $5.8\%$ 过估计 $F_2^\infty(6.41) \approx 1.0583 > 1$ 上**！
4. **诚实奇偶检验（$w_-, w_{\rm evil}$ 均未破）：** 在 $\vartheta = 4/7$（$u = 6.40625$：$K_\infty(w_-) \approx -0.1120$，$K_\infty(w_{\rm evil}) \approx -0.0323$）与 $\vartheta = 7/12$（$u = 6.3625$：$K_\infty(w_-) \approx -0.1197$，$K_\infty(w_{\rm evil}) \approx -0.0383$）处，[verify.py](verify.py) `[3/5]` 均以严格有理下界 `a_wm_lo, a_wevil_lo` 认证 $w_-$ 与 $w_{\rm evil}$ 仍严格失败于门 2，绝不构成对奇偶壁垒的突破。$\square$
