# 形式化 $\mathrm{GL}(1)$ 狄利克雷 GRH 与精确群 Parseval 推高导子暗物质至 $\theta_{\mathrm{DM}} = 1$

署名 `mars102574-max`。2026-12-27。对应专题 [SV-100](README.md) 目标 K2 · [独立复算](verify.py) · [独立敌对反审记录](20261227-mars102574-max-独立敌对反审记录.md)。

**诚实与假设范围防火墙。** **整数二元哥德巴赫 $1+1$ 尚未证明，逐偶数筛法奇偶壁垒 $w_- = 1 - \lambda \otimes \lambda$ 尚未打破。** 本章全部主结果（**审计发现 C1、定理 K2-A、定理 K2-B**）严格限定于 **仅形式化 $\mathrm{GL}(1)$ 狄利克雷 GRH（零 $\mathrm{GL}_2$、对全体偶数含任意素数阶乘一致成立）** 范围——即仅调用 [RH 与狄利克雷 GRH 的 Lean 定理及引用范围](../../references/20261212-429349613-RH与狄利克雷GRH的Lean定理及引用范围.md) 中的 `LFunction_ne_zero_of_half_lt_re` 与 `riemannHypothesis` 及其标准 Perron / 显式公式推论；绝不依赖任何 $\mathrm{GL}_2$ 谱理论、未审预印本或固定 $a$ 定理。相反，本章正面证明：即便假设全部 $\mathrm{GL}(1)$ 狄利克雷 GRH，导子暗物质也只能推至不可改进的尖锐壁垒 $\theta_{\mathrm{DM}} = 1$，100% 的奇偶障碍与奇异级数偏移仍完整驻留于顶壳 $q_\chi > N^{1 - \delta}$ 内。

---

## 1　$(\mathbb Z / N \mathbb Z)^\times$ 精确特征展开与对 `origin/main@a1f9df0` `SV-91` 模块 C 的审计（发现 C1）

对任意偶数 $N \ge 4$，在 $1 \le n, m < N$ 且 $(n, N) = (m, N) = 1$ 上，乘法群 $(\mathbb Z / N \mathbb Z)^\times$ 的精确正交关系给出 $\frac{1}{\varphi(N)}\sum_{\chi \bmod N}\chi(-1)\chi(n)\bar\chi(m) = \mathbf{1}_{n + m \equiv 0 \pmod N} = \mathbf{1}_{n + m = N}$。修剪掉 $(p_1 p_2, N) > 1$ 的误差仅 $O_\varepsilon(N^{2/3 + \varepsilon})$（见第一章 §1.2 发现 B3），记

$$
\widetilde f_0(\chi) \;:=\; \sum_{\substack{z_1 < n < N \\ (n, N) = 1}} \beta_1^+(n)\,\chi(n), \qquad \widetilde f_1(\chi) \;:=\; \sum_{\substack{z_1 < n < N \\ (n, N) = 1}} \lambda(n)\,\beta_1^+(n)\,\chi(n), \qquad \widetilde g_{\mathrm{semi}}(\bar\chi) \;:=\; \sum_{\substack{p_1 \in [N^{1/3}, N^{1/2}),\; p_2 \ge p_1 \\ p_1 p_2 < N,\; (p_1 p_2, N) = 1}} \bar\chi(p_1 p_2),
$$

即得精确谱恒等式：

$$
U_0^{\mathrm{cop}}(N) \;=\; \frac{1}{\varphi(N)}\sum_{\chi \bmod N} \chi(-1)\,\widetilde f_0(\chi)\,\widetilde g_{\mathrm{semi}}(\bar\chi), \qquad U_1^{\mathrm{cop}}(N) \;=\; \frac{1}{\varphi(N)}\sum_{\chi \bmod N} \chi(-1)\,\widetilde f_1(\chi)\,\widetilde g_{\mathrm{semi}}(\bar\chi). \tag{1.1}
$$

### 审计发现 C1 — `SV-91` 模块 C 遗漏 $\theta_1(u)$ 的真实峰值

在 `origin/main@a1f9df0` `SV-91` §3.3 中，作者对 $1 < q_\chi \le X$ 上全部 $\#\{1 < q_\chi \le X\} \le \tau(N) X \ll_\varepsilon X N^\varepsilon$ 个特征直接采用**逐点 $L^1$ 三角不等式**，配合 $\max_\chi |\widetilde f_1(\chi)| \ll_\varepsilon N^{\frac{1 + \theta_1(\gamma)}{2} + \varepsilon}$ 与 $\max_{\chi \ne \chi_0} |\widetilde g_{\mathrm{semi}}(\bar\chi)| \ll N^{1/2}(\log N)^8$，得到误差 $O_\varepsilon(X N^{\theta_1(\gamma)/2 + \varepsilon})$，从而给出截断指数 $X \le N^{1 - \theta_1(\gamma)/2 - \delta}$。

然而核查 `origin/main@a1f9df0` `SV-91` 源码发现：该专题仅在离散点集 $\{1/3, 3/8, 2/5, 5/12\}$ 上采样，错将 Prop 5.2 在 $u = 2/5$ 的取值 $\theta_1(2/5) = 477/800$ 当作全局最大值，从而宣告统一截断为 $1 - \frac{477}{1600} = \frac{1123}{1600} = 0.701875$（并在 [SV-86](../20261225-lXiaoSel1-光滑Lambda2纯已发表与机制X及合数记录/README.md) 上错取 $\theta_1(3/8) = 213/352 \implies \frac{491}{704} = 0.697443$）。在 [verify.py](verify.py) `[4/5]` 中以精确有理数核实：

- Prop 5.2 曲线 $\theta_1^{\mathrm{Prop52}}(u) = \min(1 - u, \frac{57}{160} + \frac{3}{5} u)$ 的**真实最大值**出现在拐点 $u = \mathbf{103/256}$ 处，取值为 $\theta_1 = \mathbf{153/256} = 0.59765625 > 477/800$，因此 `SV-91` 方法的真实一致最差截断实为
  $$
  1 - \frac{153}{512} \;=\; \mathbf{\frac{359}{512}} \;=\; 0.701171875 \;<\; \frac{1123}{1600} \qquad \left(\text{偏差}\; \frac{9}{12800}\right).
  $$
- 同理，`SV-86` $\mathcal M_6$ 的**真实最大值**在 $u = \mathbf{199/512}$ 处取 $\theta_1 = \mathbf{313/512} = 0.611328125$，真实截断为 **$\mathbf{711/1024} = 0.6943359375 < 491/704$**。
- 与此形成讽刺对照的是，纯 Tier 0 广义 BV（$\theta_1 \equiv 1/2$）在 `SV-91` 自身公式 $1 - \theta_1/2$ 下原本即可达 $\mathbf{3/4} = 0.75 > 1123/1600$。

---

## 2　定理 K2-A：精确群 Parseval + $\mathrm{GL}(1)$ GRH 将导子暗物质推至尖锐壁垒 $\theta_{\mathrm{DM}} = 1$

**定理 K2-A（仅形式化 $\mathrm{GL}(1)$ 狄利克雷 GRH — 零 $\mathrm{GL}_2$，对全体充分大偶数含任意素数阶乘一致成立）。**
仅假设 `LFunction_ne_zero_of_half_lt_re` 与 `riemannHypothesis`。设 $D_1(\gamma) = N^{\theta_1(\gamma) - \varepsilon}$ 为任意满足 $\theta_1(\gamma) \le \theta_{\max} < 1$ 的线性上界筛水平（在 $O(\varepsilon_0^{-1})$ 个定宽指数条带 $I_j = [N^{\gamma_j}, N^{\gamma_{j+1}})$ 上分别取常值，或如纯 Tier 0 BV 那样全局取常值 $\theta_1 \equiv 1/2$）。记 $M_N(X) := \sum_{q \mid N,\, 1 < q \le X} \varphi^*(q) \le \tau(N) X$（其中 $\varphi^*(q)$ 为模 $q$ 本原特征个数）。则对**一切偶数 $N \ge 4$**（含任意素数阶乘）及**一切 $X \ge 1$** 一致成立：

1. **主特征（$q_\chi = 1$）：**
   $$
   \frac{1}{\varphi(N)}\bigl|\widetilde f_1(\chi_0)\,\widetilde g_{\mathrm{semi}}(\chi_0)\bigr| \;\ll_{\varepsilon, \varepsilon_0}\; N^{\frac{1 + \theta_{\max}}{2} + \varepsilon} \;=\; o\bigl(U_0(N)\bigr). \tag{2.1}
   $$
2. **非主特征（$1 < q_\chi \le X$）：**
   $$
   \bigl|U_1^{(1 < q_\chi \le X)}(N)\bigr| \;\ll_{\varepsilon_0}\; \left(\frac{M_N(X)}{\varphi(N)}\right)^{1/2} N\,(\log N)^{15/2} \;\ll_{\varepsilon, \varepsilon_0}\; X^{1/2} N^{1/2 + \varepsilon}, \tag{2.2}
   $$
   且当 $D_1$ 为全局常值（例如纯 Tier 0 BV 的 $\theta_1 \equiv 1/2$）时，第一不等式中的隐含常数为**绝对常数**（当 $D_1(\gamma)$ 跨 $O(\varepsilon_0^{-1})$ 条带变化时依赖 $O(\varepsilon_0^{-1})$）。因而对**任意固定 $\delta > 0$**，全体导子 **$q_\chi \le N^{1 - \delta}$** 的总贡献均为 $O_\varepsilon(N^{1 - \delta/2 + \varepsilon}) = o(U_0(N))$，将零贡献暗物质截断指数从 `SV-91` 真实值 `359/512`（原声明 `1123/1600`）一路推至 **$\theta_{\mathrm{DM}} = \mathbf{1}$**（净增 **`+153/512 = +0.298828`** / 较原声明 **`+477/1600 = +0.298125`**，**完全独立于 $\theta_1$**，在纯 Tier 0 零 $\mathrm{GL}_2$ 下即成立！）。在亚指数尺度上，只要 $M_N(X) = o\big(\varphi(N)\mathfrak S(N)^2 / (\log N)^{19}\big)$ 就有 $U_1^{(q_\chi \le X)}(N) = o(U_0(N))$：这覆盖一切含素数阶乘偶数上的 $X \le N \exp\!\big(-C\frac{\log N}{\log\log N}\big)$，并在低除数偶数（如 $\tau(N) \ll (\log N)^C$，$N = 2^k$ 等）上覆盖至 $X \le N / (\log N)^{20 + C}$。
3. **对 $U_0(N)$ 的完全同阶截断：** 将同一论证施加于 $\widetilde f_0(\chi)$ 立得 $\big|U_0^{(1 < q_\chi \le X)}(N)\big| \ll_{\varepsilon_0} \big(\frac{M_N(X)}{\varphi(N)}\big)^{1/2} N (\log N)^{15/2} = o(U_0(N))$ 对一切 $X \le N^{1 - \delta}$ 一致成立。

*证明.*
- **第 1 步（对一切非主特征 $1 < q_\chi \le N$ 含 $q_\chi > N^{1/3}$ 一致成立的 $|\widetilde g_{\mathrm{semi}}^{(j)}(\bar\chi)| \ll N^{1/2}(\log N)^6$）：**
  设 $\chi = \chi^* \chi_0^{(N)}$，其中 $\chi^* \bmod q_\chi$ 为本原特征（$1 < q_\chi \le N$）。因为整除 $N$ 的素数中至多有两枚满足 $p \ge N^{1/3}$，将素数和中的互素条件 $(p, N) = 1$ 替换为 $\bar\chi^*(p)$ 仅改变至多 $2$ 项（绝不产生 $O(N/p_0)$ 膨胀）。

  对任意 $Y \ge 2$、$1 < q_\chi \le N$ 与 $|t| \le N$，考察扭曲 von Mangoldt 和的截断 Perron 积分 $\frac{1}{2\pi i}\int_{\kappa - iW}^{\kappa + iW} \big(-\frac{L'}{L}(w + it, \bar\chi^*)\big)\frac{Y^w}{w}\,dw$（$\kappa = 1 + 1/\log Y$）。因为生成级数是**对数导数** $-L'/L$，将其围道向左平移至 $\Re w = -1/4$ 时：
  - (a) **零点隙水平截线选择：** 在 $[Y^{1/2}, Y^{1/2} + 1]$ 中至多有 $O(\log(q_\chi(|t| + Y)))$ 个非平凡零点虚部，故按抽屉原理可选取 $W \in [Y^{1/2}, Y^{1/2} + 1]$ 使 $t \pm W$ 距一切零点纵坐标的距离 $\gg 1 / \log(q_\chi(|t| + Y))$，从而在水平截线 $\sigma \in [-1/4, \kappa]$ 上一致有 $|(L'/L)(\sigma + i(t \pm W), \bar\chi^*)| \ll \log^2(N(|t| + 2))$；
  - (b) **零 $q_\chi^{1/2}$ 因子：** 由 Hadamard 乘积公式，常数项 $|b(\chi^*)| = O(\log q_\chi)$，在 GRH 下一切非平凡零点均位于 $\Re\rho = 1/2$ 且满足 $|\rho| \ge 1/2$，于是导子 $q_\chi$ **仅以对数形式进入**，即使在 $q_\chi = N^{0.99} \gg Y = N^{1/3}$ 区间亦无任何 $q_\chi$ 正幂次因子；
  - (c) **偶特征平凡零点与 $w = 0$ 极点的精确相消：** 当 $\chi^*$ 为偶特征（$\mathfrak a = 0$）且 $|t| \le 1$ 时，$-\frac{L'}{L}(w + it, \bar\chi^*)$ 在平凡零点 $w = -it$ 处的简单极点（留数 $-1$）与 $\frac{Y^w}{w}$ 在 $w = 0$ 处的简单极点相互抵消，留数之和精确化为 $-\frac{1 - Y^{-it}}{it} + O(\log N) = O(\log N)$（在 $|t| \to 0$ 时亦光滑有界）。

  合并留数和与水平/竖直边界估计，再以分部求和剔除素数幂并化至素数和，对一切 $2 \le P \le N$、$1 < q_\chi \le N$ 与 $|t| \le N$ 一致得
  $$
  \left|\sum_{P < p \le 2P} \bar\chi(p)\,p^{-it}\right| \;\ll\; P^{1/2}\,\log^2\!\big(N(|t| + 2)\big). \tag{2.3}
  $$
  现在将每个指数条带 $I_j = [N^{\gamma_j}, N^{\gamma_{j+1}}) \subset [N^{1/3}, N^{1/2})$ 上的 $\widetilde g_{\mathrm{semi}}^{(j)}(\bar\chi)$ 拆分为两个不交区域：
  - **区域 1（$p_1 \in I_j,\; N^{1/2} \le p_2 < N/p_1$）：** 将 $I_j$ 细分为 $O(\log N)$ 个二进块 $[P_1, 2P_1)$（迫使 $p_2 \in [N^{1/2}, N/P_1)$），对有限 Dirichlet 多项式 $F_1(s) F_2(s)$ 施加单次截断 Perron 积分（$c = 1/\log N, T = N$）解耦条件 $p_1 p_2 < N$。因 $(p_1 p_2, N) = 1$ 自动保证 $|N - p_1 p_2| \ge 1$，每二进块的 Perron 截断误差仅为 $O(\log N)$。在每个二进块上，对 $p_2 \in [N^{1/2}, N/P_1)$ 的二进子块按几何级数求和（不额外损失 $\log$）给出 $|F_1(c + it) F_2(c + it)| \ll P_1^{1/2}(N/P_1)^{1/2}\log^4(N(|t| + 2)) = N^{1/2}\log^4(N(|t| + 2))$。精确 Perron 核在 $[-N, N]$ 上的积分满足
    $$
    \int_{-N}^{N} \frac{dt}{\sqrt{c^2 + t^2}} \;=\; 2\operatorname{arsinh}(N\log N) \;=\; O(\log N)
    $$
    （其中 $[-1, 1]$ 段贡献 $2\operatorname{arsinh}(\log N) = O(\log\log N)$）。再对 $O(\log N)$ 个 $P_1$ 二进块求和，即得区域 1 总贡献为 $O(N^{1/2}(\log N)^6)$。
  - **区域 2（$p_1 \in I_j,\; p_1 \le p_2 < N^{1/2}$）：** 此处自动满足 $p_1 p_2 < N$，无需 Perron 解耦。显式拆分为两子区：(2a) $p_1 \le p_2 \in I_j$，由对称平方恒等式 $\frac{1}{2}\big(\sum_{p \in I_j}\bar\chi(p)\big)^2 + \frac{1}{2}\sum_{p \in I_j}\bar\chi(p^2)$ 界定；与 (2b) $p_1 \in I_j,\; p_2 \in [N^{\gamma_{j+1}}, N^{1/2})$，本即乘积分离。代入 (2.3) 立得区域 2 总贡献为 $O(N^{1/2}(\log N)^4)$。

  合而得 $|\widetilde g_{\mathrm{semi}}^{(j)}(\bar\chi)| \ll N^{1/2}(\log N)^6$ 一致成立。

- **第 2 步（主特征 $q_\chi = 1$ 与素数阶乘 Euler 因子控制）：**
  展开得 $\widetilde f_1(\chi_0) = \sum_{d \le D_1,\, (d, N) = 1} \lambda_d^+ \lambda(d) \sum_{z_1/d < m < N/d,\, (m, N) = 1} \lambda(m)$。内层和的生成 Dirichlet 级数为 $\sum_{(m, N) = 1}\lambda(m) m^{-s} = \frac{\zeta(2s)}{\zeta(s)}\prod_{p \mid N}(1 + p^{-s})$。在直线 $\Re s = \frac{1}{2} + \varepsilon_1$（严格位于 $\zeta(2s)$ 极点 $s = 1/2$ 之右）上，Euler 因子对**一切整数 $N \ge 2$ 含任意素数阶乘**一致满足
  $$
  \prod_{p \mid N}(1 + p^{-1/2}) \;\le\; \exp\!\left(\sum_{p \le (1 + o(1))\log N} p^{-1/2}\right) \;=\; \exp\!\left(O\!\left(\frac{\sqrt{\log N}}{\log\log N}\right)\right) \;=\; O_\varepsilon(N^\varepsilon)
  $$
  （[verify.py](verify.py) `[4/5]` 在前 50 个素数阶乘至 $P_{50}\# \approx 10^{93}$ 上核验该比值单调递减至 `0.03218`）。在 RH（$1/\zeta(\frac{1}{2} + \varepsilon_1 + it) \ll_{\varepsilon_1} (1 + |t|)^{\varepsilon_1}$）下，Perron 求和直接给出 $|\widetilde f_1(\chi_0)| \ll_\varepsilon N^{\frac{1 + \theta_{\max}}{2} + \varepsilon}$；结合 $|\widetilde g_{\mathrm{semi}}(\chi_0)| \ll N / \log N$ 即证 (2.1)。

- **第 3 步（$(\mathbb Z / N \mathbb Z)^\times$ 精确群 Parseval vs 乘性大筛 MLS）：**
  记 $\mathcal X(X) := \{\chi \bmod N : 1 < q_\chi \le X\}$，其势为 $|\mathcal X(X)| = M_N(X) \le \tau(N) X$。对单个条带 $I_j$ 应用 Cauchy–Schwarz 与 $(\mathbb Z / N \mathbb Z)^\times$ 精确群 Parseval：
  $$
  \left|U_1^{(j;\, 1 < q_\chi \le X)}(N)\right| \;\le\; \frac{1}{\varphi(N)}\Big(\max_{\chi \in \mathcal X(X)} \bigl|\widetilde g_{\mathrm{semi}}^{(j)}(\bar\chi)\bigr|\Big)\,M_N(X)^{1/2}\left(\sum_{\chi \bmod N} \bigl|\widetilde f_1^{(j)}(\chi)\bigr|^2\right)^{1/2}.
  $$
  因为 Rosser–Iwaniec / Iwaniec 线性上筛权满足 $|\lambda_d^+| \le 1$，故对**一切 $D_1 \le N$** 均平凡成立 $|\beta_1^+(n)| \le \tau(n)$（完全规避 $D_1^2 > N$ 的双除数展开陷阱！），由此精确群 Parseval 给出
  $$
  \sum_{\chi \bmod N} \bigl|\widetilde f_1^{(j)}(\chi)\bigr|^2 \;=\; \varphi(N)\sum_{\substack{z_1 < n < N \\ (n, N) = 1}} \beta_1^+(n)^2 \;\le\; \varphi(N)\sum_{n < N}\tau(n)^2 \;\ll\; \varphi(N)\,N\,(\log N)^3.
  $$
  代入第 1 步的 $O(N^{1/2}(\log N)^6)$ 并在 $O(\varepsilon_0^{-1})$ 个条带上求和（全局常值 $D_1$ 时无需分条，故为绝对常数），立得 (2.2)（对数幂次精确为 $6 + 3/2 = 15/2$）。对 $\widetilde f_0(\chi)$ 因 $|\beta_1^+(n)|^2 = |\lambda(n)\beta_1^+(n)|^2$，完全相同的估计即证第 (3) 款。

  *(注记：由于全部 $\chi \bmod N$ 同居于阶为 $\varphi(N) \le N$ 的单一阿贝尔群 $(\mathbb Z/N\mathbb Z)^\times$，精确群 Parseval 给出 $\varphi(N)\sum |a_n|^2$，而非乘性大筛 MLS 的 $(N + X^2)\sum |a_n|^2$：这在整个超临界区间 $X > N^{1/2}$ 内严格击败 MLS 达 $X/N^{1/2}$ 倍，并在 $X > N^{1 - \theta_1}$ 内严格击败 `SV-91` 逐点 GRH 界 $X N^{\theta_1/2}$！)* $\square$

---

## 3　定理 K2-B：$\theta_{\mathrm{DM}} = 1$ 的不可改进性、能量与奇异级数定位及顶壳 $L^1$/RMS 界

**定理 K2-B（仅形式化 $\mathrm{GL}(1)$ 狄利克雷 GRH — 尖锐壁垒与顶壳结构）。**
记顶壳特征集为 $\mathcal X_{\mathrm{top}} := \{\chi \bmod N : q_\chi > N^{1 - \delta}\}$（任取固定 $\delta > 0$）。则：

1. **$\theta_{\mathrm{DM}} = 1$ 的不可改进性：** 对 $N = 2p$（$p$ 为奇素数），$M_N(N/2 - 1) = 0$，100% 的全部 $\varphi(N) - 1 = p - 2$ 个非主特征皆坐落于导子 $q_\chi = N/2$。对**一切充分大偶数 $N$**（含素数阶乘），$M_N(N^{1 - \delta})/\varphi(N) \le \tau(N) N^{-\delta}\frac{N}{\varphi(N)} \to 0$，故 $100\% - o(1)$ 的全部模 $N$ 特征驻留于顶壳 $\mathcal X_{\mathrm{top}}$。
2. **$L^2$ 能量聚集与 $w_-$ 奇异级数偏移定位：** 在 $\mathrm{GL}(1)$ GRH 下：
   - $\sum_{\chi \in \mathcal X_{\mathrm{top}}} |\widetilde g_{\mathrm{semi}}(\bar\chi)|^2 = (\log 2 - o(1))\frac{\varphi(N) N}{\log N}$——**$100\% - o(1)$** 的全部 $L^2(\widetilde g_{\mathrm{semi}})$ 能量位于 $q_\chi > N^{1 - \delta}$（即便对素数阶乘，主特征占比 $|\widetilde g_{\mathrm{semi}}(\chi_0)|^2 / (\varphi(N) N / L) \asymp \frac{N}{\varphi(N) L} \ll \frac{\log\log N}{\log N} = o(1)$）；
   - $\sum_{q_\chi > N^{1 - \theta_1 - \delta}} |\widetilde f_1(\chi)|^2 = (1 - o(1))\varphi(N)\sum_{(n, N)=1}\beta_1^+(n)^2$（含二次特征检核：$L(2s, (\chi^*)^2)$ 在 $s = 1/2$ 的极点严格位于围道 $\Re s = \frac{1}{2} + \varepsilon_1$ 左侧；且无条件有 $\sum_{(n,N)=1}\beta_1^+(n)^2 \ge \pi(N) - \pi(z_1) - \omega(N) \sim N/\log N$）；
   - 在 $U_0(N)$（及由此在 $U_1^{(w_-)}(N) = -U_0(N) + U_1(N)$）上，主特征 $q_\chi = 1$ 贡献精确为 $\big(\frac{N}{\varphi(N)} + o(1)\big)(2 c_H \log 2)\frac{N}{L^2}$（注：即便对素数阶乘 $N = P_r\#$，筛积 $V_{\mathrm{cop}}(y) = \prod_{p < y, p \nmid N}(1 - 1/p)$ 中漏掉的素数 $p \le \log N$ 仅对一切 $y \ge N^\varepsilon$ 乘以同一标量 $N/\varphi(N)$，保持所有 Buchstab 比值 $V_{\mathrm{cop}}(p_r)/V_{\mathrm{cop}}(z_1)$ 至 $O(\frac{\log\log N}{\log N})$，故 $\sum_{d \le D_1, (d, N)=1}\frac{\lambda_d^+}{d} \sim F(s) V_{\mathrm{cop}}(z_1)$ 对素数阶乘一致成立，且与 $\frac{1}{\varphi(N)}$ 恰好相消出因子 $\frac{N}{\varphi(N)}$），而总和为 $U_0(N) = \big(\mathfrak S(N) + o(1)\big)(2 c_H \log 2)\frac{N}{L^2}$。由定理 K2-A(3)，**100% 的非主奇异级数偏移**
     $$
     U_0^{(\mathrm{top})}(N) \;=\; \left(\mathfrak S(N) - \frac{N}{\varphi(N)} + o(1)\right)(2 c_H \log 2)\,\frac{N}{L^2}
     $$
     （在 $N = 2^k$ 或 $N = 2p$ 上非零，等于 $(2C_2 - 2)(2 c_H \log 2)\frac{N}{L^2}$）**必然驻留于顶壳 $q_\chi > N^{1 - \delta}$**。
3. **严格已证的顶壳 RMS 乘积下界与无条件 $L^1$ 上下界：** 记顶壳 $L^1$ 包络为 $\mathcal L_1(N) := \frac{1}{\varphi(N)}\sum_{\chi \in \mathcal X_{\mathrm{top}}} |\widetilde f_1(\chi)|\,|\widetilde g_{\mathrm{semi}}(\bar\chi)|$。则严格成立：
   - **(a) 已证 RMS 乘积下界：** 由第 (2) 款，$\mathrm{RMS}_{\mathcal X_{\mathrm{top}}}(\widetilde g_{\mathrm{semi}}) = (\sqrt{\log 2} - o(1))\sqrt{N/\log N}$ 且 $\mathrm{RMS}_{\chi \bmod N}(\widetilde f_1) = \big(\sum_{(n,N)=1}\beta_1^+(n)^2\big)^{1/2} \ge (1 - o(1))\sqrt{N/\log N}$，故
     $$
     \mathrm{RMS}(\widetilde f_1)\,\mathrm{RMS}_{\mathcal X_{\mathrm{top}}}(\widetilde g_{\mathrm{semi}}) \;\ge\; (\sqrt{\log 2} - o(1))\,\frac{N}{\log N} \;=\; \Omega\!\left(\frac{\log N}{\mathfrak S(N)}\,U_0(N)\right).
     $$
   - **(b) 已证无条件 Cauchy–Schwarz 上界（零幂次 $N$ 鸿沟）：** 利用 $|\beta_1^+(n)| \le \tau(n) \implies \sum_{(n,N)=1}\beta_1^+(n)^2 \ll N L^3$，有
     $$
     \mathcal L_1(N) \;\le\; \left(\sum_{(n,N)=1}\beta_1^+(n)^2\right)^{1/2}\left(\sum_{(b,N)=1} g_{\mathrm{semi}}(b)^2\right)^{1/2} \;\ll\; N \log N \;=\; O\!\left(\frac{(\log N)^3}{\mathfrak S(N)}\,U_0(N)\right).
     $$
     可见即便完全初等的 Cauchy–Schwarz 界与目标 $\alpha_* U_0(N) \asymp \alpha_* \frac{\mathfrak S(N) N}{(\log N)^2}$ 之间也**只差纯对数因子**（零幂次 $N$ 鸿沟；若在 $\varphi(N)$ 个顶壳特征上拥有平方根相消，将大幅过冲 $N^{1/2}$ 倍）。
   - **(c) 已证 $U_0$ 顶壳 $L^1$ 下界：** $\frac{1}{\varphi(N)}\sum_{\chi \in \mathcal X_{\mathrm{top}}} |\widetilde f_0(\chi)|\,|\widetilde g_{\mathrm{semi}}(\bar\chi)| \ge |U_0^{(\mathrm{top})}(N)| = \big(|\frac{N}{\varphi(N)} - \mathfrak S(N)| - o(1)\big)(2 c_H \log 2)\frac{N}{L^2}$。$\square$

> **附注（RMS 尺度启发式与 `Lock η_2` 纯对数相位相消鸿沟 — 严格独立于定理 K2-B）：** 若额外假设 $|\widetilde f_1|$ 与 $|\widetilde g_{\mathrm{semi}}|$ 在顶壳 $\mathcal X_{\mathrm{top}}$ 上具有 $O(1)$ 谱支集重叠，且线性上筛满足预期二阶矩尺度 $\sum_{(n,N)=1} \beta_1^+(n)^2 \asymp N / \log N$（定理 K2-B 中未证该紧上界，仅证明了 $\Omega(N/L)$ 与 $O(N L^3)$），则顶壳 $L^1$ 包络按启发式尺度应为 $\mathcal L_1(N) \asymp \frac{N}{\log N} = \Theta\!\left(\frac{\log N}{\mathfrak S(N)}\right) U_0(N)$（即 `Lock η_2` 发散）。据此，证得 $-U_1 \le \alpha_* U_0$ 需在 $\mathcal X_{\mathrm{top}}$ 上获得纯对数级相位相消因子 $\Theta(\frac{\log N}{\alpha_* \mathfrak S(N)})$（无条件至多 $O(\frac{(\log N)^3}{\alpha_* \mathfrak S(N)})$），而在 $w_-$ 上顶壳恰携带精确相干偏置以抵消 $-U_0(N) - U_1^{(q_\chi = 1)}(w_-)$。

---

## 4　全 $(\mathbb Z / N \mathbb Z)^\times$ 多维 CRT-DFT 精确特征表显微镜（9 组运行，误差 $< 6 \times 10^{-12}$）

[verify.py](verify.py) `[5/5]` 对全部 $\varphi(N)$ 个特征执行精确多维 CRT-DFT（涵盖 $2^e$ 与奇素数幂 $p^e$ 的完整直积分解、原初导子 $q_\chi$ 与 $\chi(-1)$ 符号），同时覆盖 **6 组 `SV-91` 基线参数**（$D_1 = \lfloor N^{0.56}\rfloor,\, z_1 = \lfloor D_1^{1/3}\rfloor$）与 **3 组真筛分 Rosser–Iwaniec 运行**（`|sp|` 为互素筛素数个数，`tr` 为触发的奇数步 RI 截断 `nd * p > D` 次数，`bmax` 为 $\max \beta_1^+$）：

| 运行类别与目标 $N$ | $\varphi(N)$ | $(D_1, z_1;\; |sp|, \mathrm{tr}, b_{\max})$ | 直接 $(U_0, U_1)$ | $\mathcal L_1 / U_0$ | $L^1(> N^{1/2})$ | $L^1(> N^{1123/1600})$ | $U_0(q_\chi = 1)$ | $U_0(\mathrm{mid})$ | **$U_0(q_\chi > N^{0.85})$** | Plancherel 误差 |
| :--- | ---: | :---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `[SV-91 base]` $210$ *(素数阶乘)* | $48$ | $(19, 3;\; 0, 0, 1)$ | $(4.0,\ -4.0)$ | `3.20x` | $66.7\%$ | $24.6\%$ | $+4.90$ | $-0.54$ | $-0.35$ | `2.66e-15` |
| `[SV-91 base]` $1000$ ($2^3 5^3$) | $400$ | $(47, 3;\; 1, 0, 1)$ | $(29.0,\ -9.0)$ | `3.93x` | $86.8\%$ | $64.6\%$ | $+41.74$ | $+0.16$ | **`-12.90`** | `4.98e-14` |
| `[SV-91 base]` $2310$ *(素数阶乘)* | $480$ | $(76, 4;\; 0, 0, 1)$ | $(105.0,\ -55.0)$ | `1.99x` | $75.6\%$ | $57.8\%$ | $+104.78$ | $+0.07$ | $+0.15$ | `1.56e-13` |
| `[SV-91 base]` $4096$ ($2^{12}$) | $2048$ | $(105, 4;\; 1, 0, 1)$ | $(110.0,\ -16.0)$ | `3.92x` | $96.0\%$ | $91.2\%$ | $+151.19$ | **`-1.69`** | **`-39.50`** | `3.13e-13` |
| `[SV-91 base]` $30030$ *(素数阶乘)* | $5760$ | $(321, 6;\; 0, 0, 1)$ | $(1352.0,\ -208.0)$ | `1.72x` | $86.8\%$ | $61.2\%$ | $+1351.77$ | **`+0.25`** | $-0.01$ | `5.00e-12` |
| `[SV-91 odd]` $1001$ *(奇数对照)* | $720$ | $(47, 3;\; 2, 0, 1)$ | $(0.0,\ 0.0)$ | — | $92.8\%$ | $78.9\%$ | $+8.96$ | $-0.44$ | **`-8.52`** | `1.46e-14` |
| **`[Sifted RI]` $4096$** | **$2048$** | **$(150, 11;\; 4, 20, 3)$** | **$(73.0,\ -21.0)$** | **`5.29x`** | **$91.8\%$** | **$87.6\%$** | **$+99.20$** | **$-4.95$** | **`-21.25`** | **`1.31e-13`** |
| **`[Sifted RI]` $30030$** | **$5760$** | **$(450, 23;\; 3, 250, 1)$** | **$(1196.0,\ -322.0)$** | **`1.95x`** | **$83.1\%$** | **$58.5\%$** | **$+1205.06$** | **$-23.61$** | **`+14.55`** | **`5.23e-12`** |
| **`[Sifted RI]` $30030$** | **$5760$** | **$(750, 29;\; 4, 197, 1)$** | **$(1142.0,\ -370.0)$** | **`2.05x`** | **$81.4\%$** | **$57.3\%$** | **$+1153.19$** | **$-31.19$** | **`+20.00`** | **`2.05e-12`** |

> **诚实有限筛分审计注记：** 在 `SV-91` 的有限参数公式 $z_1 = \lfloor D_1^{1/3}\rfloor \le 6$ 下，所有素数 $p \le z_1$ 均已整除小素数阶乘 $N \in \{210, 2310, 30030\}$，导致互素筛素数集为空（`|sp| = 0`、零筛分），故在 `30030` 上 $f_0(a) = \mathbf{1}_{a > 6} = 1 - \mathbf{1}_{a = 1}$ 平凡迫使 $U_0(q_\chi = 1) = \frac{5759}{5760} U_0 = 1351.77$ 贴合 $1352.0$，而 `1000, 4096` 也仅筛过单枚素数 $p = 3$ 且从未触发 `nd * p > D`（`tr = 0`）。上表新增的 3 组 `[Sifted RI]` 真筛分运行（$z_1 = 11, 23, 29$）真实启用了 $3$–$4$ 枚互素筛素数、触发 `20–250` 次奇数步 RI 截断，并在 $N = 4096$ 上产生 $\beta_1^+(n) = 3 \ge 2$。在全部真筛分运行中：Plancherel 恒等式精确至 `< 6e-12`，有限版定理 K2-A Parseval 不等式严格成立，超过 $81\%$ 的 $L^1$ 谱质量仍位于 $q_\chi > N^{1/2}$ 以上，且 $\mathcal L_1 / U_0$ 随筛分激活单调上升（$N = 4096$: `3.92x -> 5.29x`；$N = 30030$: `1.72x -> 1.95x -> 2.05x`）。有限样本仅用于算法与谱结构核验，不构成一致渐近证明。
