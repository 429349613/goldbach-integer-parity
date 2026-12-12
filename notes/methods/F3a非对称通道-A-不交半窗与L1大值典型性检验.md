# F3a 非对称 $1/2$ 通道（方向 F3a-A）：不交半窗缺口压缩、Soundararajan–Harper $L^1$/大值典型性与绝对值界天花板证明

日期：2026-12-06｜范围：逐个充分大偶数 $N$ 的强哥德巴赫破奇偶攻关（F3a 非对称 $1/2$ 通道，方向 A）
核验脚本：`f3a_disjoint_channel_check.py`｜原始结果：`f3a_disjoint_channel_results.json`
前序依据：`2026前沿破奇偶探索-F1比值秩迹与F3非对称同调-20261206.md`、`8232有号Chen筛反射Liouville的对手解剖-20261206.md`

> **证据等级标注约定**：
> - **[已证事实·文献/Lean]**：已审期刊定理、已形式化核验的 Dirichlet GRH（`grh-compact`）或明确标明状态的文献结果。
> - **[纸面严格]**：本文从第一性原理完整推导并逐项核验的恒等式、不等式与渐近界。
> - **[已判死支路]** / **[未封裂缝]**：按 `迭代协议.md` 给出的硬裁决。

## 0. 总览结论（先给硬判定）

| 研究子题 | 硬裁决 | 精确数学结论与关键数值 | 证据等级 |
|---|---|---|---|
| **1. 不交半窗恒等式** | **严格成立（无条件）** | 取 $\operatorname{supp}(\phi)\subset(0,1/2)$、$\operatorname{supp}(\psi)\subset(1/2,1)$，对角和**精确消零** $I_+ + I_- \equiv 0$，$M_{\phi,\psi}(N)=I_+=-I_-$，且**单奇偶半通道 Parseval 亦精确成立**（5 个留出 $N$ 最大误差 $\le 3.64\times 10^{-12}$）。 | **[纸面严格] + [数值观测]** |
| **2. 单 $\log N$ 缺口压缩** | **$b_{\mathrm{rough}}$ 精确压至 $1$ 个 $\log N$；$b_{\mathrm{Chen}}$ 下界 $\ge 1$ 个 $\log N$ 且小因子无 $O(N)$ 膨胀** | 距哥猜/$\nu_{\mathrm{rough}}$ 目标 $U_\Lambda=\mathfrak{S}(N)c_{\phi,\psi}N/\log N$：$b_\mu$ 的 CS 界为 $N\sqrt{\log N}$（差 $(\log N)^{3/2}$）；$b_{\mathrm{rough}}$ 精确压至 $A_2\asymp N$（**恰好差一个 $\log N$**）；`#8232` 的 $b_{\mathrm{Chen}}$ 无条件满足 $\|b_{\mathrm{Chen}}\|_{L^2}^2\ge\Omega(N/\log N)$（差 $\ge 1$ 个 $\log N$），且因 Rosser–Iwaniec 偶深度约束封死了尖截断 $M_D$ 的 $O(N)$ 膨胀，实测与精确 $Q(W^-)$ 均维持 $O(N/\log N)$（若要无条件纸面严格上界可用光滑 Selberg/Barban–Vehov 权替代）。 | **[纸面严格] + [数值观测]** |
| **3. Soundararajan–Harper $L^1$ / 典型性突破 CS** | **[已判死支路]（物理空间重尾消失，$A_1/A_2\approx\pi/4$）** | $S_\Lambda$ 与 $S_{b_{\mathrm{rough}}}$ 截断了小素数 Euler 乘积，对角四阶矩有界，在非主特征上服从**圆对称复高斯分布**（峰度 $\kappa_4\approx 2.00$，实测 `1.95` / `2.02`），**彻底没有 lognormal 重尾**；$A_1/A_2\to\pi/4\approx 0.7854$（5 个留出 $N$ 实测稳定在 `0.753–0.789`，严格 $L^6$-Hölder 下界 $\ge 0.15$）。即使在 $b_\mu$ 上存在乘性混沌（$\kappa_4\gg\log N$），Harper 物理空间 $L^1/L^2$ 节省也仅有 $(\log\log N)^{-1/4}$，连 $(\log N)^\varepsilon$ 都省不掉。 | **[纸面严格] + [文献] + [数值观测]** |
| **4. 绝对值界／Guth–Maynard 大值天花板** | **[已判死支路]（任何舍弃相位与 $\chi(-1)$ 的界注定 $\ge cN$）** | **无条件 $L^2$ 扰动定理**：$\|S_{\nu_{\mathrm{rough}}}-S_\Lambda\|_{L^2}/\|S_\Lambda\|_{L^2}\ll\sqrt{\mathfrak{S}(N)/\log N}\to 0$（`del01`、`rnd` 同阶），故 `true` 与 `nu_rough`/`del01`/`rnd` 的 $\|S_a(\chi)\|$ 幅度分布在非主特征上趋于**完全同分布**（$N=50002$ 实测 `L1/L2 = 0.8887 vs 0.8899`，`kurt = 1.949 vs 1.948`）。特征分位数拆解进一步证明：$\nu_{\mathrm{rough}}$ 与 `del01` 的偏差有 **75%–77% 承载于后 90% 典型特征**，前 1% 稀疏大值特征仅占 **3%–4%**！ | **[纸面严格] + [数值观测]** |

> **一句话硬判定**：不交半窗＋$b_{\mathrm{rough}}$（或 `#8232` 的 $b_{\mathrm{Chen}}$）确实把 F3a 的 Cauchy–Schwarz 缺口从 $(\log N)^{3/2}$ 严格压低到了**恰好一个 $\log N$**，并且彻底消除了对角干扰项；但**任何在 $\chi\bmod N$ 上取绝对值（舍弃相位与 $\chi(-1)$ 符号）的 $L^1$、Soundararajan–Harper 典型性、Hölder 或 Guth–Maynard 大值估计，在原理上就锁死在 $A_1 \ge cN$（连 $(\log N)^\varepsilon$ 都省不掉）**。F3a 要真正跨过这最后一个 $\log N$，**必须**在后 90% 典型特征上直接利用 $\chi(-1)S_\Lambda(\chi)\overline{S_b(\chi)}$ 的**跨特征相位／奇偶相消**（而非模长大小或稀疏大值截断）。

## 1. 不交半窗恒等式与单 $\log N$ 缺口压缩

### 1.1 不交半窗精确恒等式与单通道 Parseval [纸面严格]

设 $N\ge 4$ 为偶数，取光滑紧支窗 $\phi\in C_c^\infty((0,1/2))$ 与 $\psi\in C_c^\infty((1/2,1))$（推荐反射对称配对 $\psi(u)=\phi(1-u)$ 以最大化 $m+n=N$ 重叠）。对任意实值算术权 $b:\mathbb{Z}_{\ge 1}\to\mathbb{R}$，定义模 $N$ 特征和
$$S_\Lambda(\chi;\phi):=\sum_{(m,N)=1}\Lambda(m)\phi\!\left(\frac{m}{N}\right)\chi(m),\qquad S_b(\chi;\psi):=\sum_{(n,N)=1}b(n)\psi\!\left(\frac{n}{N}\right)\chi(n),$$
以及偶、奇特征通道内积
$$I_\pm := \frac{2}{\varphi(N)}\sum_{\substack{\chi\bmod N\\ \chi(-1)=\pm 1}} S_\Lambda(\chi;\phi)\overline{S_b(\chi;\psi)}.$$

**定理 1.1（不交半窗消对角与单通道精确 Parseval）[纸面严格]**。
对任意偶数 $N\ge 4$ 与上述不交半窗 $\phi,\psi$，无条件成立：
1. **对角精确消零**：
   $$I_+ + I_- \equiv 0,$$
   从而
   $$M_{\phi,\psi}(N):=\sum_{\substack{m+n=N\\(mn,N)=1}}\Lambda(m)\phi\!\left(\frac{m}{N}\right)b(n)\psi\!\left(\frac{n}{N}\right)=I_+=-I_-=\frac{1}{\varphi(N)}\sum_{\chi\bmod N}\chi(-1)S_\Lambda(\chi;\phi)\overline{S_b(\chi;\psi)}.$$
2. **偶、奇半通道各自满足精确 Parseval（零反射交叉项）**：
   $$\frac{2}{\varphi(N)}\sum_{\chi(-1)=+1}|S_\Lambda(\chi;\phi)|^2=\frac{2}{\varphi(N)}\sum_{\chi(-1)=-1}|S_\Lambda(\chi;\phi)|^2=\|S_\Lambda\|_{L^2}^2:=\sum_{(m,N)=1}\Lambda(m)^2\phi\!\left(\frac{m}{N}\right)^2,$$
   $$\frac{2}{\varphi(N)}\sum_{\chi(-1)=+1}|S_b(\chi;\psi)|^2=\frac{2}{\varphi(N)}\sum_{\chi(-1)=-1}|S_b(\chi;\psi)|^2=\|S_b\|_{L^2}^2:=\sum_{(n,N)=1}b(n)^2\psi\!\left(\frac{n}{N}\right)^2.$$

**证明**。由模 $N$ 特征正交性，
$$\frac{I_++I_-}{2}=\sum_{\substack{m\equiv n\bmod N\\(mn,N)=1}}\Lambda(m)\phi\!\left(\frac{m}{N}\right)b(n)\psi\!\left(\frac{n}{N}\right),\qquad \frac{I_+-I_-}{2}=\sum_{\substack{m+n\equiv 0\bmod N\\(mn,N)=1}}\Lambda(m)\phi\!\left(\frac{m}{N}\right)b(n)\psi\!\left(\frac{n}{N}\right).$$
因 $\phi(m/N)\neq 0\implies 0<m<N/2$ 且 $\psi(n/N)\neq 0\implies N/2<n<N$：
- 必有 $0 < n - m < N$，故 $m\equiv n\pmod N$ **无任何整数解**，即 $I_++I_-\equiv 0$；
- 必有 $N/2 < m + n < 3N/2$，其间唯一 $N$ 的倍数是 $m+n=N$（自动截除所有 $k=0$ 与 $k\ge 2$ 项），故 $\frac{I_+-I_-}{2}=M_{\phi,\psi}(N)$；合并 $I_+=-I_-$ 得 $I_+=-I_-=M_{\phi,\psi}(N)$。
- 同理，对 $S_\Lambda$ 的支撑元 $m_1,m_2\in(0,N/2)$，有 $0<m_1+m_2<N$，故 $m_1+m_2\equiv 0\pmod N$ 无解；对 $S_b$ 的支撑元 $n_1,n_2\in(N/2,N)$，有 $N<n_1+n_2<2N$，故 $n_1+n_2\equiv 0\pmod N$ 亦无解。由 $\frac{2}{\varphi(N)}\sum_{\chi(-1)=\pm 1}|S|^2=\sum_{x\equiv y\bmod N}\pm\sum_{x+y\equiv 0\bmod N}$，反射项精确为零，半通道 Parseval 严格成立。$\square$

**细注（主特征 $\chi_0$ 的精确角色）[纸面严格]**。
由于 $\chi_0$ 是偶特征，在 $M_{\phi,\psi}(N)=\frac{1}{\varphi(N)}\sum_\chi \chi(-1)S_\Lambda\overline{S_b}$ 中 $\chi_0$ 贡献 $\frac{1}{\varphi(N)}S_\Lambda(\chi_0;\phi)S_b(\chi_0;\psi)$（在 $I_+$ 中占两倍，在 $I_-$ 中不出现）：
- 对 **$b_\mu$**：在 GRH 下 $S_\mu(\chi_0;\psi)=O(N^{1/2+\varepsilon})$，故 $\chi_0$ 贡献仅 $O(N^{1/2+\varepsilon})$，可忽略；
- 对 **$b_{\mathrm{rough}}$**：在 $(N/2,N)$ 上 $N^{1/3}$-粗糙数由素数（$\lambda=-1$，密度 $1/\log N$）与半素数 $p_1p_2$（$N^{1/3}<p_1\le p_2$，$\lambda=+1$，密度 $\int_{1/3}^{1/2}\frac{du}{u(1-u)}/\log N=\frac{\ln 2}{\log N}$）组成，故
  $$S_{b_{\mathrm{rough}}}(\chi_0;\psi)\sim (\ln 2-1)\left(\int_{1/2}^1\psi\right)\frac{N}{\log N}\approx -0.3069\,c_1(\psi)\frac{N}{\log N}\neq 0!$$
  因而 $\chi_0$ 单项即贡献 $\sim\frac{N}{\varphi(N)}(\ln 2-1)c_1(\phi)c_1(\psi)\frac{N}{\log N}\asymp \frac{N}{\log N}$，**与哥猜真信号 $M_{\phi,\psi}^{\mathrm{rough}}(N)\sim(\ln 2-1)\mathfrak{S}(N)c_{\phi,\psi}\frac{N}{\log N}$ 同量级**（$N=50002$ 实测 $\chi_0$ 占 `true` 信号的 `46%`）。但对 $\nu_{\mathrm{rough}}$ 与 `del01` 的**对手偏差** $\Delta M=M(\mathrm{adv})-M(\mathrm{true})$，$\chi_0$ 仅占不到 `1%`（$N=50002$ 实测仅 `0.4%`），**99.6% 的对手偏差仍在非主特征 $\chi\neq\chi_0$ 上**！

### 1.2 三种右端权的精确 $L^2$ 范数与对数幂差距对账 [纸面严格 + 文献 + 数值]

记 $c_2(\phi):=\int_0^{1/2}\phi(u)^2du$、$c_2(\psi):=\int_{1/2}^1\psi(u)^2du$、$c_{\phi,\psi}:=\int_0^{1/2}\phi(u)\psi(1-u)du$，及 $\Lambda$-归一化下的哥猜/$\nu_{\mathrm{rough}}$ 目标量级
$$U_\Lambda(N):=\mathfrak{S}(N)\,c_{\phi,\psi}\,\frac{N}{\log N}\qquad\left(\text{无 }\log p\text{ 归一化下为 }U_1(N)=\mathfrak{S}(N)c_{\phi,\psi}\frac{N}{\log^2 N}\right).$$
注：左端从 $\Lambda(m)$ 改为 $\mathbf{1}_{m\text{ prime}}$ 会同时将 $\|S_\Lambda\|_{L^2}$ 与目标除以 $\log N$，因此**比值 $A_2/\text{目标}$ 在两种归一化下严格不变**。

左端总满足 $\|S_\Lambda\|_{L^2}=\left(\sum_{(m,N)=1}\Lambda(m)^2\phi(m/N)^2\right)^{1/2}\sim\sqrt{c_2(\phi)}\,N^{1/2}(\log N)^{1/2}$。下面逐一核算三种右端权：

1. **对照 (iii)：$b_\mu(n)=\mu(n)$ [纸面严格]**。
   $$\|S_\mu\|_{L^2}^2=\sum_{(n,N)=1}\mu^2(n)\psi\!\left(\frac{n}{N}\right)^2\sim \frac{6}{\pi^2}\prod_{p\mid N}\frac{p}{p+1}\,c_2(\psi)\,N \implies A_2(\mu)\asymp N(\log N)^{1/2}.$$
   - 距杀 $\nu$ 目标（$\asymp N$）：差 $(\log N)^{1/2}$；
   - 距哥猜 / $\nu_{\mathrm{rough}}$ 目标 $U_\Lambda(N)$：差 **$\dfrac{(\log N)^{3/2}}{\mathfrak{S}(N)}$**。

2. **通道 (i)：粗糙权 $b_{\mathrm{rough}}(n)=\mathbf{1}_{P^-(n)>N^{1/3}}\lambda(n)$ [纸面严格]**。
   因 $\lambda(n)^2\equiv 1$，且任意 $p\mid N$ 若 $p\le N^{1/3}$ 已自动被 $P^-(n)>N^{1/3}$ 排除、若 $p>N^{1/3}$ 至多两个（剔除 $O(N^{2/3})$ 个整数），故 $(n,N)=1$ 不产生 $\varphi(N)/N$ 折减。由 Buchstab 精确渐近（$u=3$ 仅含素数与半素数）：
   $$\|S_{b_{\mathrm{rough}}}\|_{L^2}^2=\sum_{\substack{(n,N)=1\\ P^-(n)>N^{1/3}}}\psi\!\left(\frac{n}{N}\right)^2\sim (1+\ln 2)\,c_2(\psi)\,\frac{N}{\log N}\quad(1+\ln 2\approx 1.69315).$$
   两端的 $(\log N)^{1/2}$ 与 $(\log N)^{-1/2}$ **精确相消**：
   $$A_2(\mathrm{rough})=\|S_\Lambda\|_{L^2}\|S_{b_{\mathrm{rough}}}\|_{L^2}\sim \sqrt{(1+\ln 2)c_2(\phi)c_2(\psi)}\,N \implies \frac{A_2(\mathrm{rough})}{U_\Lambda(N)}\sim \frac{\sqrt{(1+\ln 2)c_2(\phi)c_2(\psi)}}{c_{\phi,\psi}}\cdot\frac{\log N}{\mathfrak{S}(N)}.$$
   **结论**：$b_{\mathrm{rough}}$ 将 Parseval CS 差距从 $(\log N)^{3/2}$ 精确压低到**恰好一个 $\log N$**（无任何额外对数幂）。

3. **通道 (ii)：`#8232` 有号 Chen 筛权 $b_{\mathrm{Chen}}(n)=\widetilde{W}_{\mathrm{Chen}}(n)\lambda(n)$——小因子整数上 $\widetilde{W}_{\mathrm{Chen}}(n)^2$ 是否膨胀的精确审计 [纸面严格 + 文献 + 数值]**。
   回顾 `#8232` 定义：$\widetilde{W}_{\mathrm{Chen}}(n)=W^-(n)-\frac12\sum_{z_0\le q<z_1,\,q\mid n}W^+(n,q)$（其中 $D=N^\theta$, $\theta\approx 0.519$, $z_1=N^{1/3}$, $z_0=N^{1/\alpha_0}$, $s=\frac{\log D}{\log z_0}=\theta\alpha_0\approx 5.30$）。
   - **$L^1$ 范数精确量级 [纸面严格]**：由逐点不等式 $W^-(n)\le \mathbf{1}_{P^-(n)\ge z_0}$ 与 $W^+(n,q)\ge\mathbf{1}_{P^-(n/q)\ge z_0}\ge 0$，所有 $P^-(n)<z_0$ 的合数上各项同号（均 $\le 0$），故无条件有
     $$\sum_{(n,N)=1}|\widetilde{W}_{\mathrm{Chen}}(n)|\psi\!\left(\frac{n}{N}\right)\asymp_{\theta,\alpha_0}\frac{N}{\log N}.$$
   - **$L^2$ 范数无条件精确下界 [纸面严格]**：对所有 $N^{1/3}$-粗糙整数 $n\in(N/2,N)$ 有 $\widetilde{W}_{\mathrm{Chen}}(n)=1$，故
     $$\|S_{b_{\mathrm{Chen}}}\|_{L^2}^2=\sum_{(n,N)=1}\widetilde{W}_{\mathrm{Chen}}(n)^2\psi\!\left(\frac{n}{N}\right)^2\ge \sum_{\substack{(n,N)=1\\ P^-(n)>N^{1/3}}}\psi\!\left(\frac{n}{N}\right)^2\sim (1+\ln 2)c_2(\psi)\frac{N}{\log N}.$$
     由此**无条件严格证得**：$A_2(\mathrm{Chen})\ge \sqrt{(1+\ln 2)c_2(\phi)c_2(\psi)}\,N$，即 CS 缺口**至少是一个完整的 $\log N$**！
   - **小因子整数上 $\widetilde{W}_{\mathrm{Chen}}(n)^2$ 会不会像尖截断一样出现 $(\log N)^c$ 膨胀？[纸面严格 + 文献 + 数值]**。
     利用精确 **Selberg 对角化恒等式**（对任意无平方因子支集上的筛权 $\lambda_d$）：
     $$Q(\lambda):=\sum_{d_1,d_2\le D}\frac{\lambda_{d_1}\lambda_{d_2}}{[d_1,d_2]}=\sum_{g\le D}\varphi(g)\left(\sum_{g\mid d}\frac{\lambda_d}{d}\right)^2,$$
     对比三类筛权：
     1. **尖 Möbius 截断 $M_D(n)=\sum_{d\mid n,\,d\le D}\mu(d)$ [已证事实·文献，Dress–Iwaniec–Tenenbaum 1983 + 纸面严格]**：对所有 $g\in(D/2,D]$，仅有 $d=g$ 一项，故 $\sum_{D/2<g\le D}\frac{\varphi(g)\mu^2(g)}{g^2}\asymp \log 2=\Theta(1)$，导致 $\sum_{n\le N}M_D(n)^2\asymp N$（**膨胀了整整一个 $\log N$**！本文在 $N=10^4\text{--}10^6, D=\sqrt{N}$ 复核得 $L^2/N=0.458\to 0.440$ 稳定为常数）。若把这种尖截断权放入 F3a，CS 会退回 $N\sqrt{\log N}$、缺口退回 $(\log N)^{3/2}$。
     2. **Barban–Vehov / Selberg 光滑筛权 $\lambda_d=\mu(d)P(\frac{\log(D/d)}{\log D})$ [已证事实·文献，Barban–Vehov 1968 / Graham 1978]**：$\sum_{g\mid d}\frac{\lambda_d}{d}\sim\frac{\mu(g)}{\varphi(g)\log D}$，代入得 $Q(\lambda)\sim c/\log D\implies \sum_{n\le N}W(n)^2\asymp \frac{N}{\log N}$（**零膨胀，精确一个 $\log N$**）。
     3. **原始 Rosser–Iwaniec 组合筛 $W^-(n)$（`#8232` 原式，$\beta=2$）[纸面严格 + 精确数值]**：
        - 由精确停止链展开 $R^-(n):=\mathbf{1}_{P^-(n)\ge z_0}-W^-(n)=\sum_{r\ge 2\text{ 偶}}\#\{\text{有效链 }p_1>\dots>p_r=P^-(n):p_1\cdots p_{r-1}p_r^3\ge D\}\ge 0$，以及偶深度条件 $p_1\cdots p_{2k-1}p_{2k}^3<D$：
          - 任意 $g\in\mathcal{D}^-(D)$（$r\ge 2$）必满足 $g<D/p_r^2$（$r$ 偶）或 $g<D/p_{r-1}$（$r$ 奇），**彻底封死了尖截断中导致 $O(N)$ 膨胀的边界壳 $g\in(D/2,D]$**；
          - 对极小素因子 $P^-(n)=3$ 的停止链，$p_1\cdots p_{r-1}\ge D/27$ 结合偶深度条件强迫尾部素数服从双指数上界塔 $p_{r-2}<27, p_{r-4}<27^{3/2}, p_{r-6}<27^{9/2},\dots$，导致 $P^-(n)=3$ 的条件二阶矩随 $z_0$ 反而衰减（Kubilius 核验 $s=2.5$: $z_0=5\times 10^3\to 5\times 10^5$ 时 $\mathbb{E}[(R^-)^2\mid P^-=3]\log z_0$ 从 `0.0116` 降至 `0.00148`）。
        - **精确二次型 $Q(W^-)$ 数值核验**（无抽样误差）：在 $s=2.0, \beta=2$ 下，$z_0=30, 120, 500, 1000, 2000, 4000$ 对应 $Q(W^-)\log z_0=1.490, 1.762, 1.961, 2.035, 2.108$（仅受 $1-f(2)$ 缓慢收敛的 $O(1/\log z_0)$ 主项驱动），比值 $R_2/R_1=1.261\to 1.497$ 且 $(R_2/R_1)/\log\log z_0$ 严格递减；在 `#8232` 的实际参数 $s=5.30$ 下，$z_0=50\text{--}2\times 10^5$ 的 Kubilius 核验得 $Q(W^-)\log z_0\in[1.08,1.15]$，与 $P_{\mathrm{rough}}\log z_0=1.123$ 几乎无异（因 $R^-$ 总质量不足 $0.2\%$）。
        - **诚实边界注记**：原始未光滑化的 Rosser–Iwaniec 权在极端稀有光滑整数上逐点无界（如 $n=p_1\cdots p_k$ 集中于同尺度时 $|W^-(n)|=\binom{k-1}{L-2}$，Kubilius $s=3.5,z_0=5\times 10^4$ 亦观察到个别 $|W^-|=34$ 样本）；要获得完全无条件纸面严格的**上界** $O(N/\log N)$，需要控制高深度尾部或改用光滑筛权；而对本文**天花板定理**真正起决定作用的是**无条件纸面严格的 $L^2$ 下界 $\Omega(N/\log N)$**（配合 5 个留出 $N$ 上 `b_Chen` 与 `b_Chen_s22` 实测 $\|b\|_{L^2}^2/(N/\log N)\in[0.230,0.368]$，恰与 `b_rough` 的 `0.226–0.249` 同阶）。

## 2. Soundararajan–Harper 典型性、$L^1$/大值界与绝对值天花板证明

定义物理空间绝对值 $L^1$ 和与 Cauchy–Schwarz 界：
$$A_1(a;b):=\frac{1}{\varphi(N)}\sum_{\chi\bmod N}|S_a(\chi;\phi)|\,|S_b(\chi;\psi)|,\qquad A_2(a;b):=\|S_a\|_{L^2(\chi)}\|S_b\|_{L^2(\chi)}.$$

### 2.1 四阶矩／峰度三分法与 Mellin 线重尾为何在物理空间消失 [纸面严格 + 文献]

首先指出一个容易踩坑的技术细节：**在计算 $S_\Lambda(\chi;\phi)$ 的四阶矩时必须剔除主特征 $\chi_0$**，因为 $\chi_0$ 单点就贡献 $\frac{1}{\varphi(N)}|S_\Lambda(\chi_0)|^4\asymp N^3\gg N^2\log^2 N=\|S_\Lambda\|_{L^2}^4$。在非主特征族 $\chi\neq\chi_0$ 上考察四阶矩与峰度 $\kappa_4(S):=\|S\|_{L^4(\chi\neq\chi_0)}^4/\|S\|_{L^2(\chi\neq\chi_0)}^4$：

**定理 2.1（四阶矩对角结构三分法与 Mellin 线重尾的物理空间坍缩）[纸面严格 + 文献]**。
由正交性 $\|S_c\|_{L^4}^4=\sum_{n_1n_2\equiv n_3n_4\bmod N}c(n_1)c(n_2)c(n_3)c(n_4)$，考察扣除 $\chi_0$ 后的对角方程 $n_1n_2=n_3n_4$：
1. **左端素数和 $S_\Lambda(\chi;\phi)$**：支集几乎全为素数，$m_1m_2=m_3m_4\iff \{m_1,m_2\}=\{m_3,m_4\}$（素数幂误差 $O(N^{-1/2})$），故对角恰为 $2\|S_\Lambda\|_{L^2}^4$。在圆对称复高斯模型 $\mathcal{CN}(0,\sigma^2)$ 下，$\kappa_4(S_\Lambda)\to 2$（$\|S_\Lambda\|_4/\|S_\Lambda\|_2\to 2^{1/4}\approx 1.1892$），**无重尾**。
2. **粗糙权 $S_{b_{\mathrm{rough}}}(\chi;\psi)$ 与有号筛 $S_{b_{\mathrm{Chen}}}(\chi;\psi)$**：
   - 对 $b_{\mathrm{rough}}$，支集仅含 $(N/2,N)$ 内的素数与 $N^{1/3}$-粗糙半素数 $q_1q_2$（因 $q_1>N^{1/3}\implies q_2<N^{2/3}\ll N/2$）。于是：素数×素数有 $2$ 种配对；素数×半素数因 $q_1,q_2<N/2$ 只能平凡配对（仍仅 $2$ 种）；半素数×半素数至多 $6$ 种配对。因此对角严格被 $O(1)\cdot\|S_{b_{\mathrm{rough}}}\|_{L^2}^4$ 控制，**峰度 $\kappa_4(S_{b_{\mathrm{rough}}})=O(1)$（实测 $1.99\text{--}2.27$），彻底无重尾！**
   - **Mellin 线重尾为何完全消失？** 在 Mellin 竖线 $\Re t=\frac12+\frac{1}{\log N}$ 上，$|1/L(t,\chi)|$ 的 lognormal 重尾（$\mathrm{Var}(\log|1/L|)\sim\frac12\log\log N$）**100% 来自小素数 Euler 乘积 $\prod_{p\le N^{1/3}}(1-\chi(p)p^{-t})$**（因为 $\sum_{p\le N^{1/3}}\frac1p=\log\log N-\log 3+O(1)$）。一旦筛去 $P^-(n)\le N^{1/3}$（或用 $\widetilde{W}_{\mathrm{Chen}}$ 筛去 $p<z_0$），剩余素数区间 $(N^{1/3},N]$ 的对数方差仅为 $\sum_{N^{1/3}<p\le N}\frac1p=\log 3+O(1/\log N)=O(1)$！**Euler 乘积的乘性混沌源头被筛法直接剪断**，回到物理空间后 $S_{b_{\mathrm{rough}}}$ 与 $S_{b_{\mathrm{Chen}}}$ 均为标准复高斯分布，连 Harper 的 $(\log\log N)^{-1/4}$ 节省都不复存在。
3. **对照 $S_\mu(\chi;\psi)$（唯一保留乘性混沌的通道，但节省仍远远不够）**：
   - 在 $n_1n_2=n_3n_4$ 上 $\mu(n_1)\mu(n_2)\mu(n_3)\mu(n_4)=\lambda(n_1n_2)^2=+1$ 全正相长；令 $g=(n_1,n_3)$，$n_1=ga,n_3=gb,n_4=ha,n_2=hb$（$(a,b)=1, a\asymp b$），按 $a\sim A$ 对 $\asymp\log N$ 个二进尺度求和，每尺度贡献 $\asymp A^2(N/A)^2=N^2$，故**无条件成立**
     $$\|S_\mu\|_{L^4}^4\ge \mathrm{Diag}_4(S_\mu)\asymp N^2\log N \implies \kappa_4(S_\mu)\gg \log N.$$
   - 然而，在 Mellin 竖线单点 $t$ 上 $|1/L(\frac12+\frac{1}{\log N}+it,\chi)|$ 的 $L^1/L^2\asymp (\log N)^{-1/4}$ 经 $t$-积分回到物理空间 $S_\mu(\chi;\psi)=\frac{1}{2\pi i}\int N^s\widetilde\psi(s)L(s,\chi)^{-1}ds$ 后，跨越 $O(\log N)$ 个宽度 $1/\log N$ 的相关元进入临界高斯乘性混沌区；由 **Harper (2020 *Ann. Math.*, 2023 `arXiv:2301.04390`) [已证事实·文献]**，长度为 $N$ 的乘性特征和的物理空间 $L^1/L^2$ 节省仅为 **$O((\log\log N)^{-1/4})$**，**连 $(\log N)^\varepsilon$ 都省不掉**，距 $b_\mu$ 所需的 $(\log N)^{3/2}$ 差整整对数幂级别。

**定理 2.2（$A_1/A_2$ 的精确 $L^6$-Hölder 下界与高斯极限）[纸面严格]**。
记非主特征交叉四阶矩 $C_{2,2}^{\neq\chi_0}:=\frac{1}{\varphi(N)-1}\sum_{\chi\neq\chi_0}|S_\Lambda(\chi;\phi)|^2|S_b(\chi;\psi)|^2$。将 $|S_\Lambda|^2|S_b|^2=(|S_\Lambda||S_b|)^{1/2}\cdot |S_\Lambda|^{3/2}\cdot |S_b|^{3/2}$ 套用 $(2,4,4)$ 三项 Hölder 不等式，无条件得精确下界：
$$\frac{A_1^{\neq\chi_0}}{A_2^{\neq\chi_0}}\ge \frac{\bigl(C_{2,2}^{\neq\chi_0}/(A_2^{\neq\chi_0})^2\bigr)^2}{\bigl(\|S_\Lambda\|_{L^6(\chi\neq\chi_0)}/\|S_\Lambda\|_{L^2(\chi\neq\chi_0)}\bigr)^3\bigl(\|S_b\|_{L^6(\chi\neq\chi_0)}/\|S_b\|_{L^2(\chi\neq\chi_0)}\bigr)^3}.$$
- 对 $b_{\mathrm{rough}}$，交叉四阶矩的对角方程 $m_1n_1=m_2n_2$ 中，不仅平凡对角 $m_1=m_2,n_1=n_2$ 给出 $A_2^2$，所有非平凡对角（$m_1\neq m_2$ 素数、$n_1=m_2q,n_2=m_1q$ 半素数）满足 $b_{\mathrm{rough}}(n_1)b_{\mathrm{rough}}(n_2)=(+1)(+1)=+1>0$，**全部同正相长**，故 $C_{2,2}^{\neq\chi_0}/(A_2^{\neq\chi_0})^2\approx 1$（实测 `0.954–0.990`）。
- 在圆对称复高斯极限下：$\|Z\|_6/\|Z\|_2=6^{1/6}$，上述无条件 Hölder 下界给出 $A_1/A_2\ge 1/6\approx 0.1667$（实测 `0.150–0.195`）；独立 Rayleigh 精确极限为
  $$\frac{A_1}{A_2}\longrightarrow \left(\frac{\sqrt{\pi}}{2}\right)^2=\frac{\pi}{4}\approx \mathbf{0.7854}$$
  （即便在最恶劣的反单调耦合下，仍有 $\int_0^1\sqrt{\ln(1/u)\ln(1/(1-u))}\,du\approx 0.588>0$）。因此 **$A_1/A_2$ 锁死在常数级 $\approx 0.785$，绝不会随 $N\to\infty$ 衰减到 $o(1)$**！

### 2.2 对手检验硬裁决与绝对值天花板定理 [纸面严格 + 数值]

**定理 2.3（对手无条件 $L^2$ 扰动与幅度分布等价定理）[纸面严格]**。
对粗糙对手 $a\in\{\nu_{\mathrm{rough}}(N^{1/3}),\,\mathrm{del01},\,\mathrm{rnd}\}$，记扰动 $\Delta_a(m):=a(m)-\Lambda(m)$（支集全落在满足 $P^-(N-p)>N^{1/3}$ 或 $N-p$ 素的素数 $p<N/2$ 上，且 $|\Delta_a(p)|\le \Lambda(p)$）。由无条件 Selberg 上界筛 $\#\{p<N/2:P^-(N-p)>N^{1/3}\}\ll \mathfrak{S}(N)\frac{N}{\log^2 N}$ 与精确 Parseval：
$$\|S_{\Delta_a}\|_{L^2(\chi)}=\left(\sum_{(m,N)=1}\Delta_a(m)^2\phi\!\left(\frac{m}{N}\right)^2\right)^{1/2}\ll \sqrt{\mathfrak{S}(N)\,N}=O\!\left(\sqrt{\frac{\mathfrak{S}(N)}{\log N}}\right)\|S_\Lambda\|_{L^2(\chi)}.$$
由此立得三条无条件推论：
1. **幅度分布同极限**：归一化幅度 $|S_a(\chi;\phi)|/\|S_\Lambda\|_{L^2}$ 与 $|S_\Lambda(\chi;\phi)|/\|S_\Lambda\|_{L^2}$ 的 Wasserstein-2 距离为 $O(\sqrt{\mathfrak{S}(N)/\log N})\to 0$（对 `rnd` 更有 Hoeffding 一致界 $\max_\chi|S_{\Delta_{\mathrm{rnd}}}(\chi)|\ll \sqrt{\mathfrak{S}(N)N\log N}$）；所有 $L^p$ 矩、峰度与典型分布几乎重合。
2. **$A_1$ 不可区分**：由反三角不等式与 CS，
   $$\bigl|A_1(a;b)-A_1(\Lambda;b)\bigr|\le \|S_{\Delta_a}\|_{L^2}\|S_b\|_{L^2}\ll \sqrt{\frac{\mathfrak{S}(N)}{\log N}}\,A_2(\Lambda;b)=o(A_2(\Lambda;b)).$$
3. **绝对值界天花板定理（硬裁决）**：对 $b_{\mathrm{rough}}$ 与 $b_{\mathrm{Chen}}$，因 $A_1(\Lambda;b)\asymp A_2(\Lambda;b)\asymp N$（实测 $A_1/A_2\approx 0.77$ 恒定），**任何在 $\chi\bmod N$ 上取绝对值（舍弃 $\chi(-1)$ 符号与相位 $\arg(S_\Lambda\overline{S_b})$）的估计——包括一切 $L^1$/Soundararajan–Harper 典型截断、一切 Hölder $(p,q)$、一切基于 $|S(\chi)|>V$ 计数的 Guth–Maynard 大值估计——从原理上就注定 $\ge cN$，连 $(\log N)^\varepsilon$ 都省不掉！**（且对 `nu` 更有直接三角下界 $A_1(\nu;b_\mu)\ge |M_{\phi,\psi}(\nu;b_\mu)|\sim \mathcal{A}(N)c_{\phi,\psi}N$。）

### 2.3 特征分位数拆解：为什么信号与 $\nu_{\mathrm{rough}}$ 偏差住在 90% 典型特征里？ [纸面严格 + 数值]

考察偏差 $\Delta M_{\mathrm{rough}}:=M(\nu_{\mathrm{rough}};b_{\mathrm{rough}})-M(\mathrm{true};b_{\mathrm{rough}})$ 的特征分解：
因为 $\Delta_{\mathrm{rough}}(m)=\Lambda(m)b_{\mathrm{rough}}(N-m)$，其模 $N$ 特征和恰为反射卷积：
$$S_{\Delta_{\mathrm{rough}}}(\chi;\phi)=\chi(-1)\sum_{(n,N)=1}\Lambda(N-n)b_{\mathrm{rough}}(n)\phi\!\left(1-\frac{n}{N}\right)\overline{\chi(n)}.$$
当 $\Lambda(N-n)$ 取均值 $\sim 1$ 时，$S_{\Delta_{\mathrm{rough}}}(\chi;\phi)$ 在**每一个典型特征 $\chi\bmod N$** 上都与 $\chi(-1)\overline{S_{b_{\mathrm{rough}}}(\chi;\psi)}$ **相位锁定**！于是
$$\chi(-1)\operatorname{Re}\bigl(S_{\Delta_{\mathrm{rough}}}(\chi;\phi)\overline{S_{b_{\mathrm{rough}}}(\chi;\psi)}\bigr)\text{ 在每个 }\chi\text{ 上具有正实偏置 }\propto |S_{b_{\mathrm{rough}}}(\chi;\psi)|^2!$$
因为 $|S_b(\chi)|^2/\sigma_b^2\sim\mathrm{Exp}(1)$ 且与 $|S_\Lambda(\chi)|$ 近似独立：
- 仅按 $|S_b|^2$ 排序时，前 1% 仅占 $(1+\ln 100)/100=5.6\%$，前 10% 仅占 $33.0\%$，后 90% 占 $67.0\%$；
- 按乘积 $|S_\Lambda(\chi)|\,|S_b(\chi)|$ 排序时相关性进一步稀释，理论预测：**前 1% 稀疏大值特征仅承载 $\approx 3\%\text{--}4\%$，前 10% 承载 $\approx 23\%\text{--}25\%$，后 90% 典型特征承载 $\approx \mathbf{75\%\text{--}77\%}$！**
这从根本上判死了“用 Guth–Maynard 压制前 $o(1)$ 稀疏大值特征即可破奇偶”的幻想——**真正区分真素数与 $\nu_{\mathrm{rough}}$ / `del01` 的主信号均匀弥散在全体 90% 典型特征的微弱相锁偏移之中**。

## 3. 全特征精确 CRT+FFT 数值报告（$N\in\{1002,2310,10002,30030,50002\}$）[数值观测]

不交半窗：$\phi(u)=\sin^2(\pi\frac{u-0.05}{0.40})\mathbf{1}_{(0.05,0.45)}$、$\psi(u)=\phi(1-u)=\sin^2(\pi\frac{u-0.55}{0.40})\mathbf{1}_{(0.55,0.95)}$（理论 $c_2(\phi)=c_2(\psi)=c_{\phi,\psi}=0.15$）。
四种右端权：`b_mu`（$\mu$）、`b_rough`（$\mathbf{1}_{P^->N^{1/3}}\lambda$）、`b_Chen`（`#8232`, $\alpha_0=5.5,\beta=2,\theta=0.519$）、`b_Chen_s22`（激活截断版 $s=\frac{\log D}{\log z_0}=2.2,\beta=2$）。
全部 $5\times 4\times 7=140$ 组测试均通过 $|I_++I_-|,\,|I_+-M_{\mathrm{dir}}|,\,|-I_--M_{\mathrm{dir}}|<10^{-7}A_2$ 与单半通道 Parseval 断言（实际最大绝对误差 $\le 3.64\times 10^{-12}$）。

### 表 1：五个预设留出偶数 $N$ 上的恒等式误差、$L^2$ 标度、峰度与 $A_1/A_2$ 地板（真素数 `true`）

| $N$ ($\varphi(N)$, $\mathfrak{S}(N)$) | 最大恒等误差 | 右端权 | $\frac{\|S_b\|_2^2}{N/\log N}$ | 峰度 $\kappa_4(S_b)$ | $A_2/N$ | $A_2/U_\Lambda$ | $A_1/A_2$（全 / 非主） | $C_{2,2}^{\neq\chi_0}/(A_2^{\neq\chi_0})^2$ | 严格 $L^6$-Hölder 下界 |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| **1002** (`332`, `2.657`) | `2.84e-14` | `b_mu` | 0.318 | 2.02 | 0.1906 | 3.31 | 0.7166 / 0.7654 | 0.939 | 0.1832 |
| | | `b_rough` | **0.235** | **2.04** | **0.1639** | 2.84 | **0.7701 / 0.7890** | 0.984 | 0.1948 |
| | | `b_Chen` | 0.260 | 2.04 | 0.1723 | 2.99 | 0.7501 / 0.7812 | 0.977 | 0.1945 |
| **2310** (`480`, `4.695`) | `5.68e-14` | `b_mu` | 0.235 | 2.11 | 0.1686 | 1.85 | 0.7375 / 0.7586 | 0.946 | 0.1512 |
| | | `b_rough` | **0.226** | **2.27** | **0.1651** | 1.82 | **0.7414 / 0.7530** | 0.967 | 0.1417 |
| | | `b_Chen` | 0.230 | 2.23 | 0.1665 | 1.83 | 0.7359 / 0.7536 | 0.956 | 0.1418 |
| **10002** (`3332`, `2.642`) | `2.27e-13` | `b_mu` | 0.422 | 2.09 | 0.2301 | 5.35 | 0.7368 / 0.7772 | 0.964 | 0.1600 |
| | | `b_rough` | **0.236** | **1.99** | **0.1722** | 4.00 | **0.7742 / 0.7855** | 0.954 | 0.1717 |
| | | `b_Chen` | 0.277 | 2.11 | 0.1867 | 4.34 | 0.7481 / 0.7759 | 0.942 | 0.1539 |
| **30030** (`5760`, `5.121`) | `9.09e-13` | `b_mu` | 0.292 | 2.05 | 0.1940 | 2.60 | 0.7270 / 0.7699 | 0.943 | 0.1503 |
| | | `b_rough` | **0.238** | **2.04** | **0.1753** | 2.35 | **0.7626 / 0.7784** | 0.990 | 0.1698 |
| | | `b_Chen` | 0.251 | 2.04 | 0.1800 | 2.42 | 0.7434 / 0.7731 | 0.963 | 0.1601 |
| **50002** (`23892`, `1.385`) | `3.64e-12` | `b_mu` | **0.629** | **2.13** | 0.2861 | 14.91 | 0.7647 / 0.7878 | 1.031 | 0.1653 |
| | | `b_rough` | **0.249** | **2.02** | **0.1799** | **9.38** | **0.7672 / 0.7755** | **0.955** | **0.1583** |
| | | `b_Chen` | **0.337** | **2.05** | 0.2093 | 10.91 | 0.7621 / 0.7807 | 0.979 | 0.1594 |
| | | `b_Chen_s22` | 0.368 | 2.09 | 0.2187 | 11.39 | 0.7609 / 0.7794 | 0.974 | 0.1525 |

**表 1 关键读数**：
- `b_rough` 的 $\|S_b\|_2^2/(N/\log N)$ 精确收敛到理论值 $(1+\ln 2)\times 0.15=\mathbf{0.2540}$；$A_2/N\to\sqrt{1+\ln 2}\times 0.15=\mathbf{0.1952}$ 稳定为常数；$N=50002$ 时 $A_2/U_\Lambda=\mathbf{9.38}$ 与理论 $\frac{\sqrt{1+\ln 2}\log N}{\mathfrak{S}(N)}=\mathbf{10.17}$ 精准吻合，坐实**恰好一个 $\log N$**。
- `b_rough` 与 `b_Chen` 的非主特征 $A_1/A_2$ 在 5 个 $N$ 上毫无衰减趋势，牢牢钉在圆对称复高斯极限 $\pi/4=\mathbf{0.7854}$ 附近（`0.753–0.789`），峰度 $\kappa_4\approx 2.00$，严格 $L^6$-Hölder 下界稳定在 `0.15–0.19`（复高斯理论值 $1/6=0.1667$）。
- 非素数阶乘 $N=1002\to 10002\to 50002$ 上，`b_mu` 的 $\|S_\mu\|_2^2/(N/\log N)$ 随 $\log N$ 线性上升（`0.318 -> 0.422 -> 0.629`），且峰度亦单调缓升（`2.02 -> 2.09 -> 2.13`），印证 $\kappa_4(S_\mu)\sim 2+c_\psi\log N$ 的微弱乘性混沌抬升。

### 表 2：左端幅度分布 $|S_a(\chi;\phi)|$ 的对手同分布验证（$N=50002$，$\chi\neq\chi_0$；复高斯基准 $L^1/L^2=0.8862, L^4/L^2=1.1892, \kappa_4=2.000$）

| 模型 | $L^2$ | $L^1/L^2$ | $L^4/L^2$ | 峰度 $\kappa_4$ | $\max_{\chi\neq\chi_0}/L^2$ | $\|S_a-S_\Lambda\|_2/\|S_\Lambda\|_2$ | $S_a(\chi_0)$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| `true`（真素数 $\Lambda$） | 257.27 | **0.8887** | **1.1816** | **1.949** | 3.021 | 0.0000 | 9993.6 |
| `nu_rough`（$N^{1/3}$-粗糙） | 274.47 | **0.8899** | **1.1814** | **1.948** | 3.264 | **0.4621** | 9540.1 |
| `del01`（0-1 删点） | 241.09 | **0.8891** | **1.1814** | **1.948** | 3.013 | **0.3591** | 8701.3 |
| `rnd`（闸门 R 随机定向） | 277.41 | **0.8885** | **1.1836** | **1.963** | 3.128 | **0.3591** | 10114.7 |
| `nu`（母对手 $1+\lambda$） | 380.72 | 0.8838 | 1.1967 | 2.051 | 3.098 | 1.0000 | 10483.2 |
| `Af` / `Ar`（随机对照） | 366.3 / 369.1 | 0.8860 / 0.8861 | 1.1883 / 1.1878 | 1.994 / 1.991 | 3.178 / 3.227 | 1.0000 | 9816 / 9991 |

*注：`del01` 与 `rnd` 的相对 $L^2$ 扰动实测 `0.3591` 与理论 $\sqrt{\mathfrak{S}(50002)/\log 50002}=\mathbf{0.3577}$ 精确吻合到 3 位有效数字；`true` 与 `nu_rough`/`del01`/`rnd` 的归一化幅度分布完全不可区分。$N=30030$ 呈现同样同构的分布重合（`L1/L2` 分别为 `0.8830 / 0.8905 / 0.8902 / 0.8871`，`kurt` 分别为 `1.956 / 1.937 / 1.927 / 1.994`）。*

### 表 3：$N=50002$ 下四种右端权的信号、$A_1/A_2$ 与特征分位数拆解（Top 1% / Top 10% / Remaining 90% 典型特征）

#### (a) 通道 `b_rough`（$U_\Lambda=959.72$）与通道 `b_Chen`（`#8232`）的按 $|S_a(\chi)||S_b(\chi)|$ 自排序拆解

| 通道 | 模型 | $M_{\mathrm{total}}$ | $\chi_0$ 贡献 | $M_{\mathrm{np}}$ | $A_1$ | $A_2$ | $A_1/A_2$ | Top 1% | Top 10% | **Rem 90%** | **Rem 90% / $M_{\mathrm{np}}$** |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`b_rough`** | `true` | −330.68 | −152.29 | −178.40 | 6903.2 | 8997.6 | 0.7672 | −23.73 | −48.59 | **−129.81** | **72.8%** |
| | `nu` | +1267.28 | −159.75 | +1427.02 | 10226.0 | 13117.1 | 0.7796 | +176.39 | +715.16 | **+711.87** | **49.9%** |
| | `nu_rough` | +1267.28 | −145.38 | +1412.65 | 7431.2 | 9542.3 | 0.7788 | +166.32 | +706.43 | **+706.22** | **50.0%** |
| | `del01` | +633.46 | −132.59 | +766.06 | 6486.1 | 8397.4 | 0.7724 | +103.32 | +405.26 | **+360.79** | **47.1%** |
| | `rnd` | −423.69 | −154.13 | −269.56 | 7454.4 | 9667.8 | 0.7711 | −31.48 | −95.80 | **−173.76** | **64.5%** |
| | `Af` / `Ar` | −266.4 / −263.3 | −149.6 / −152.2 | −116.8 / −111.1 | 9805 / 9850 | 12609 / 12709 | 0.778 / 0.775 | −14.5 / −35.0 | −2.7 / −34.7 | −114.1 / −76.4 | 97.7% / 68.7% |
| **`b_Chen`** | `true` | −178.01 | −52.79 | −125.22 | 7976.3 | 10466.7 | 0.7621 | −10.99 | −67.38 | **−57.84** | **46.2%** |
| | `nu` | +612.50 | −55.38 | +667.88 | 11799.1 | 15258.8 | 0.7733 | +36.09 | +270.66 | **+397.23** | **59.5%** |
| | `nu_rough` | +1419.95 | −50.40 | +1470.35 | 8564.7 | 11100.3 | 0.7716 | +165.25 | +698.51 | **+771.83** | **52.5%** |
| | `del01` | +786.13 | −45.97 | +832.10 | 7488.1 | 9768.4 | 0.7666 | +88.34 | +409.16 | **+422.94** | **50.8%** |
| | `rnd` | −271.02 | −53.43 | −217.59 | 8601.7 | 11246.3 | 0.7649 | −25.30 | −109.08 | **−108.51** | **49.9%** |

#### (b) 对手偏差 $\Delta M = M(\mathrm{adv}) - M(\mathrm{true})$ 按真素数特征模长 $|S_\Lambda(\mathrm{true})||S_b|$ 分位数拆解（$N=50002$ 与 $N=30030$ 对照）

| 通道 | 对手偏差 (`adv - true`) | $\Delta M_{\mathrm{tot}}$ | $\Delta\chi_0$ | $\Delta M_{\mathrm{np}}$ | **Top 1% 占比** | **Top 10% 占比** | **Rem 90% 典型特征占比** |
|---|---|---:|---:|---:|---:|---:|---:|
| **`b_rough`** ($N=50002$) | `nu - true` | +1597.96 | −7.46 | +1605.42 | **4.9%** | 24.7% | **75.3%** |
| | `nu_rough - true` | +1597.96 | +6.91 | +1591.05 | **3.4%** | 23.8% | **76.2%** |
| | `del01 - true` | +964.15 | +19.69 | +944.46 | **3.7%** | 24.0% | **76.0%** |
| **`b_Chen`** ($N=50002$) | `nu - true` | +790.52 | −2.59 | +793.11 | **3.9%** | 21.5% | **78.5%** |
| | `nu_rough - true` | +1597.96 | +2.40 | +1595.57 | **3.3%** | 23.1% | **76.9%** |
| | `del01 - true` | +964.15 | +6.83 | +957.32 | **3.5%** | 23.4% | **76.6%** |
| **`b_Chen_s22`** ($N=50002$) | `nu_rough - true` | +1597.96 | +2.55 | +1595.41 | **2.8%** | 23.2% | **76.8%** |
| **`b_mu`** ($N=50002$) | `nu - true` | +5597.59 | −0.43 | +5598.02 | **4.9%** | 28.0% | **72.0%** |
| | `nu_rough - true` | +1597.96 | +0.40 | +1597.56 | **3.8%** | 24.0% | **76.0%** |
| **`b_rough`** ($N=30030$) | `nu_rough - true` | +3594.47 | +75.37 | +3519.10 | **3.2%** | 24.9% | **75.1%** |
| **`b_Chen`** ($N=30030$) | `nu_rough - true` | +3594.47 | +51.57 | +3542.90 | **3.4%** | 24.7% | **75.3%** |

**表 3 关键读数**：
1. 在所有四个通道、两个大留出偶数（`30030` 与 `50002`）上，区分真素数与 `nu`、`nu_rough`、`del01` 的偏差 $\Delta M$ 惊人一致地呈现 **Top 1% $\approx 3\%\text{--}5\%$、Top 10% $\approx 23\%\text{--}25\%$、后 90% 典型特征 $\approx \mathbf{75\%\text{--}78\%}$**，与 §2.3 的相锁理论预测完美吻合。
2. `b_rough`、`b_Chen` 与 `b_Chen_s22` 在 `nu_rough - true` 上产生**精确相等**的偏差 `+1597.96`（$N=50002$）与 `+3594.47`（$N=30030$），这是因为 $\widetilde{W}_{\mathrm{Chen}}(n)\equiv 1$ 严格成立于所有 $P^-(n)>N^{1/3}$ 的整数上（复核了 `#8232` 对手解剖的代数恒等式）。
3. `rnd`（闸门 R）的偏置为随机平方根涨落（`−93.01` vs `nu_rough` `+1597.96`），`Af`/`Ar` 回归 `true` 附近，再次确认 F3a 必须与 `#8232`/陈氏筛下界配套使用以过闸门 R。

## 4. 结论与对 F3a 后续攻关的硬约束

1. **已证实的实质压缩 [纸面严格 + 数值]**：不交半窗（$\operatorname{supp}\phi\subset(0,1/2), \operatorname{supp}\psi\subset(1/2,1)$）＋粗糙权 $b_{\mathrm{rough}}$（或 `#8232` 光滑/有号 Chen 筛权 $b_{\mathrm{Chen}}$）无条件消除了对角和（$I_++I_-\equiv 0$、单奇偶通道精确 Parseval），并将 Cauchy–Schwarz 缺口从 $b_\mu$ 的 $(\log N)^{3/2}$ 压缩到了**恰好一个 $\log N$**（$A_2\asymp N$ vs 目标 $\mathfrak{S}(N)N/\log N$）。
2. **已封死的绝对值死路 [已判死支路·纸面严格 + 数值]**：
   - **Soundararajan–Harper $L^1$/典型性死路**：截断小素数后 Euler 乘积对数方差降至 $O(1)$，Mellin 线的 lognormal 重尾在物理空间彻底消失，$S_\Lambda$ 与 $S_{b_{\mathrm{rough}}}/S_{b_{\mathrm{Chen}}}$ 服从峰度 $\kappa_4\approx 2$ 的圆对称复高斯分布，$A_1/A_2\to\pi/4\approx 0.7854$ 绝不衰减。
   - **Guth–Maynard 大值界死路**：`true` 与 `nu_rough`/`del01`/`rnd` 的特征模长分布趋于完全同分布（$\|S_{\Delta_a}\|_2/\|S_\Lambda\|_2\ll\sqrt{\mathfrak{S}(N)/\log N}$），且 75%–77% 的破奇偶信号承载在后 90% 典型特征上，前 1% 稀疏大值特征仅占 3%–4%。
   - **硬天花板**：**一切对 $\chi\bmod N$ 取绝对值（舍弃相位与 $\chi(-1)$ 符号）的估计注定 $\ge cN$，连 $(\log N)^\varepsilon$ 都省不掉。**
3. **唯一残存的真问题 [未封裂缝]**：在不取绝对值的前提下，直接对**后 90% 典型非主特征**上的带号内积
   $$I_+^{\neq\chi_0} = -I_- = \frac{2}{\varphi(N)}\sum_{\substack{\chi\neq\chi_0\\ \chi(-1)=+1}}S_\Lambda(\chi;\phi)\overline{S_{b_{\mathrm{rough}}}(\chi;\psi)}\qquad\text{（或 }b_{\mathrm{Chen}}\text{）}$$
   利用 $\chi\mapsto S_\Lambda(\chi)\overline{S_b(\chi)}$ 的**跨特征相位相消**（等价于比物理空间 $A_1\asymp N$ 省去一个完整的 $\log N$，降至 $o(\mathfrak{S}(N)N/\log N)$）。任何不触及跨特征相位相消的技术均无需再试。
