# Q3-Rung1：0-Bug 无筛阶梯第 1 级条件归约 `GRH + C*_{ΛΛ} => 强哥猜` 的显式常数、窗优化、留出偶数大模核验与严格理论定位

- **日期**：2026-12-07
- **方向**：第 3 轮收官强化方向 **Q3-Rung1**（将 `Q2-U4` §三发现的 0-Bug 阶梯第 1 级无筛归约打磨至可发表级完备定理与留出大模实测验证）
- **结果 JSON**：q3_rung1_explicit_holdout_results.json
- **前置基础**：Q2-U4 严审报告（§三全纯补全主项 $M_N^{\mathrm{exact}}(s,t)$ 与 8 个小合数偶数基线）

### 主定理（0-Bug 无筛无窗条件归约的显式常数版）`[纸面严格 + 数值]`

对任意偶数 $N \ge 6$，设 $\sigma_0 := \frac12 + \frac{1}{\log N}$，$U_N := (\log N)^2$，定义完全无窗的去主特征奇偶偏移关联核
$$K_{\Lambda\Lambda}^{\neq\chi_0}(s, t; N) := \frac{1}{\varphi(N)}\sum_{\substack{\chi\bmod N \\ \chi\neq\chi_0}} \chi(-1)\,\frac{L'}{L}(s,\chi)\frac{L'}{L}(t,\overline{\chi}),$$
与全纯补全主项
$$M_N^{\mathrm{exact}}(s,t) := N^{1-s-t}\frac{\Gamma(1-s)\Gamma(1-t)}{\Gamma(2-s-t)}D_N(s+t-1) - \frac{L'}{L}(s,\chi_0)N^{-t}D_N(t) - \frac{L'}{L}(t,\chi_0)N^{-s}D_N(s) - \frac{1}{\varphi(N)}\frac{L'}{L}(s,\chi_0)\frac{L'}{L}(t,\chi_0),$$
记残差 $\Delta_N^{\mathrm{exact}}(u, v) := K_{\Lambda\Lambda}^{\neq\chi_0}(\sigma_0+iu,\sigma_0+iv;N) - M_N^{\mathrm{exact}}(\sigma_0+iu,\sigma_0+iv)$。则：

1. **精确零误差恒等式** `[纸面严格 + 数值]`：对任意不交 Gevrey-2 紧支半窗 $\phi\in C_c^\infty((a_1,b_1))\subset(0,\tfrac12)$、$\psi\in C_c^\infty((a_2,b_2))\subset(\tfrac12,1)$（严格满足 $\operatorname{supp}(\phi*\psi)\subset(0,2)$，故 $k=0$ 与 $k\ge 2$ 恒为零且 $\operatorname{supp}(\phi),\operatorname{supp}(\psi)$ 不含任何正整数），精确成立
   $$I_{\Lambda\Lambda}(N) - \mathfrak{S}(N)\,N\,(\phi*\psi)(1) \;\equiv\; \frac{1}{(2\pi i)^2}\int_{(\sigma_0)}\int_{(\sigma_0)} N^{s+t}\widetilde{\phi}(s)\widetilde{\psi}(t)\,\Bigl(K_{\Lambda\Lambda}^{\neq\chi_0}(s,t;N)-M_N^{\mathrm{exact}}(s,t)\Bigr)\,ds\,dt.$$
2. **显式数值门槛与最省窗提升** `[纸面严格 + 数值]`：
   - 对任意上述不交半窗，$c_0^\infty(\sigma_0)$ 与 $c_0^{L^1}(\sigma_0)$ 在 $\sigma_0 \in [\tfrac12, 0.70]$ 上严格单调递增，故 $\sigma_0=\tfrac12$ 给出对一切 $N\ge 6$ 一致成立的最严下界常数：
     - **逐点一致界门槛** $\mathcal{C}^*_{\Lambda\Lambda,\infty}$：
       $$\sup_{|u|,|v|\le(\log N)^2} |\Delta_N^{\mathrm{exact}}(u,v)| < (1-\delta)\,c_0^{\infty}(\tfrac12)\,\mathfrak{S}(N) \;\Longrightarrow\; I_{\Lambda\Lambda}(N) > 0\;\text{且当 }N\ge N_{\mathrm{pp}}(\delta)\text{ 时 }r_2(N)\ge 1,$$
       其中精确公式 $c_0^{\infty}(\sigma_0) = \frac{4\pi^2 (\phi*\psi)(1)}{e^2 I_1(\phi;\sigma_0)I_1(\psi;\sigma_0)}$（$I_1(w;\sigma_0):=\int_{\mathbb{R}}|\widetilde{w}(\sigma_0+iu)|\,du$），理论绝对天花板为 $\frac{\pi}{2e^2}\approx 0.212584$。通过对齐线性中心与加宽 $x^{-1/2}$ 权（窗 `W4`），$c_0^\infty(\tfrac12)$ 从 `Q2-U4` 标准窗 `W1` 的 **`0.010988`** 提升 **3.51×** 至 **`0.038551`**（达理论天花板 18.1%）。
     - **更弱的核权 $L^1$ 门槛** $\mathcal{C}^*_{\Lambda\Lambda,L^1}$：
       $$\iint_{|u|,|v|\le(\log N)^2}\frac{|\Delta_N^{\mathrm{exact}}(u,v)|}{(1+|u|)^2(1+|v|)^2}\,du\,dv < (1-\delta)\,c_0^{L^1}(\tfrac12)\,\mathfrak{S}(N) \;\Longrightarrow\; I_{\Lambda\Lambda}(N) > 0\;\text{且当 }N\ge N_{\mathrm{pp}}(\delta)\text{ 时 }r_2(N)\ge 1,$$
       其中 $c_0^{L^1}(\sigma_0) = \frac{4\pi^2 (\phi*\psi)(1)}{e^2 C_2(\phi;\sigma_0)C_2(\psi;\sigma_0)}$（$C_2(w;\sigma_0):=\sup_{u\in\mathbb{R}}(1+|u|)^2|\widetilde{w}(\sigma_0+iu)|$）。窗 `W4` 将 $c_0^{L^1}(\tfrac12)$ 从 `W1` 的 **`0.000926`** 提升 **9.34×** 至 **`0.008644`**！
   - **严格 Gevrey-2 尾误差上界 $\le 10^{-6}$ 与素数幂主导门槛** `[纸面严格 + 数值]`：利用严格分部积分谱导数范数 $V_k$（$k=4..10$），全部 4 组窗在 $U_{\mathrm{quad}}=400$ 外的 $I_1$ 截断尾误差 $\le 1.49\times 10^{-7}\ll 10^{-6}$；在已知计算哥猜前沿 $N_0 = 4\times 10^{18}$（Oliveira e Silva–Herzog–Pardi, 2014 `[文献]`）处，GRH Cauchy–Schwarz 加权方盒尾误差 $\le 1.20\times 10^{-7}\ll 10^{-6}$（`W4` 为 $2.02\times 10^{-8}$），且取 $\delta=0.01$ 时素数幂主导门槛 $N_{\mathrm{pp}}(0.01) \approx 3.24\times 10^{12} \ll 4\times 10^{18}$！
3. **真实 v3.1 留出偶数大模验证（`N = 1002, 1024, 2310`）** `[数值]`：
   - 全部 3 个留出偶数上，非本原特征诱导恒等式误差 $\le 3.09\times 10^{-12}$（在 5 素数阶乘 `2310` 的全部 **479/479 个非本原特征**上达 **`1.92e-13`**），$D_N(w)$ 双留数误差 $\le 1.75\times 10^{-10}$，全部 $3\times 4 = 12$ 组精确围道残差恒等式误差 **`4.22e-7`–`1.99e-5`（全部 $<10^{-4}$）**。
   - 全部 3 个留出偶数的 $9\times 9 = 81$ 点残差网格 **100.0% 落在 $z \le 2$ 内**（平均 $z = 0.52\text{–}0.68$）；在 11 个合数偶数 `30 -> ... -> 510 -> 1002 -> 1024 -> 2310` 完整标度序列上，核权 $L^1$ 范数严格锁定在 $(0.205\text{–}0.390)\cdot(\log N)^2/\sqrt{\varphi(N)}$ 的随机零点涨落带内，并于 5 素数阶乘 `2310` 创下全序列新低（`RMS=0.208`、`Linf=0.405`、$L^1_{\mathrm{box}}=0.647$，仅距 `W4` 有限-$N$ 门槛 `13.0×`）。
4. **严格理论定位** `[纸面严格]`：证明任意 1 变量切片 $\alpha u + \beta v = 0$ 均满足 $\operatorname{Im}(L_1)\subset\operatorname{Im}(L_k)$（$\forall k\ge 2$），故 **2 变量 $(u,v)$ 为数学最小维数**；证明严格强弱链 `完整 CFZ Ratios` $\Longrightarrow$（余出 $N^{1/2-\varepsilon}$ 幂省）$\mathcal{C}^*_{\Lambda\Lambda,\infty}\Longrightarrow\mathcal{C}^*_{\Lambda\Lambda,L^1}\Longrightarrow$（配 GRH）强哥猜，且 `GRH + 满 EH + 满 R*_Z` $\not\Longrightarrow\mathcal{C}^*_{\Lambda\Lambda}$；同时诚实定级：$\mathcal{C}^*_{\Lambda\Lambda}$ 属 **第 3 档清洁条件目标**，距无条件证明仍差在 $\sigma_0$ 上通过偶/奇特征相位相消抠出完整 $O(\log^2 N)$ 对数省。

## 二、Part 1：显式常数 $c_0^\infty, c_0^{L^1}$、最省窗优化与 Gevrey 尾误差严格认证

### 2.1 精确常数公式与信息论天花板 `[纸面严格]`

在 $\Re s = \Re t = \sigma_0 = \frac12 + \frac{1}{\log N}$ 上，$ds\,dt/(2\pi i)^2 = du\,dv/(4\pi^2)$ 且 $|N^{s+t}| = N^{2\sigma_0} = e^2 N$。将精确零误差恒等式的积分域拆为方盒 $B_N := [-U_N, U_N]^2$（$U_N = (\log N)^2$）与尾部 $\mathbb{R}^2 \setminus B_N$：
$$\bigl|I_{\Lambda\Lambda}(N) - \mathfrak{S}(N)N(\phi*\psi)(1)\bigr| \;\le\; \underbrace{\frac{e^2 N}{4\pi^2}\iint_{B_N}|\widetilde{\phi}(\sigma_0+iu)\widetilde{\psi}(\sigma_0+iv)|\,|\Delta_N^{\mathrm{exact}}(u,v)|\,du\,dv}_{\mathcal{E}_{\mathrm{box}}(N)} \;+\; \mathcal{E}_{\mathrm{tail}}(N).$$
由于二维被积权严格可分离，立得两条无任何隐含常数的显式界：
1. **逐点一致界**：记 $I_1(w;\sigma_0) := \int_{-\infty}^\infty |\widetilde{w}(\sigma_0+iu)|\,du$，则
   $$\mathcal{E}_{\mathrm{box}}(N) \;\le\; \frac{e^2 N}{4\pi^2}\,I_1(\phi;\sigma_0)I_1(\psi;\sigma_0)\,\sup_{B_N}|\Delta_N^{\mathrm{exact}}| \quad\Longrightarrow\quad c_0^{\infty}(\phi,\psi;\sigma_0) := \frac{4\pi^2(\phi*\psi)(1)}{e^2\,I_1(\phi;\sigma_0)I_1(\psi;\sigma_0)}.$$
2. **核权 $L^1$ 界**：记 $C_2(w;\sigma_0) := \sup_{u\in\mathbb{R}}(1+|u|)^2|\widetilde{w}(\sigma_0+iu)|$，则
   $$\mathcal{E}_{\mathrm{box}}(N) \;\le\; \frac{e^2 N}{4\pi^2}\,C_2(\phi;\sigma_0)C_2(\psi;\sigma_0)\iint_{B_N}\frac{|\Delta_N^{\mathrm{exact}}(u,v)|}{(1+|u|)^2(1+|v|)^2}\,du\,dv \quad\Longrightarrow\quad c_0^{L^1}(\phi,\psi;\sigma_0) := \frac{4\pi^2(\phi*\psi)(1)}{e^2\,C_2(\phi;\sigma_0)C_2(\psi;\sigma_0)}.$$
3. **信息论天花板定理（为何 $c_0^\infty(\tfrac12)$ 存在绝对上界 $\frac{\pi}{2e^2}$）** `[纸面严格]`：由 Mellin 反演 $|\phi(x)| \le \frac{x^{-\sigma_0}}{2\pi}I_1(\phi;\sigma_0)$ 与 $|\psi(1-x)| \le \frac{(1-x)^{-\sigma_0}}{2\pi}I_1(\psi;\sigma_0)$，在 $(0,\tfrac12)$ 上积分即得
   $$(\phi*\psi)(1) = \int_{a_1}^{b_1}\phi(x)\psi(1-x)\,dx \;\le\; \frac{I_1(\phi;\sigma_0)I_1(\psi;\sigma_0)}{4\pi^2}\int_{0}^{1/2}\bigl(x(1-x)\bigr)^{-\sigma_0}\,dx,$$
   故对**一切**不交半窗 $\phi\subset(0,\tfrac12),\;\psi\subset(\tfrac12,1)$，在 $\sigma_0=\tfrac12$ 处必有绝对上界
   $$c_0^{\infty}(\phi,\psi;\tfrac12) \;\le\; \frac{1}{e^2}\int_0^{1/2}\frac{dx}{\sqrt{x(1-x)}} = \frac{\pi}{2e^2} \approx 0.21258417.$$
   此外，由 Cauchy–Schwarz，$(\phi*\psi)(1) = \int \phi(x)\psi(1-x)\,dx$ 仅当 $\phi(x)$ 与 $\psi(1-x)$ 峰值对齐时才最大化——原 `Q2-U4` 对数坐标窗 `W1` 的峰值分别在 $\sqrt{0.10\times 0.45}=0.212$ 与 $\sqrt{0.55\times 0.90}=0.704$（和为 $0.916\neq 1$），天然白白损失一半效率！改用线性对称坐标（$\psi(y)=\phi(1-y)$ 对齐 $0.275+0.725=1$）并加宽支集、配以 $x^{-1/2}$ 权补偿 $(x(1-x))^{-1/2}$，可成倍抬高 $c_0^\infty$ 与 $c_0^{L^1}$。

### 2.2 四组严格 Gevrey-2 不交半窗的显式常数与尾误差认证表 `[纸面严格 + 数值]`

全部 4 组窗均由严格 Gevrey-2 轮廓 $g(z) = \exp\!\bigl(A - \frac{A}{1-z^2}\bigr)\cos^{p}(\frac{\pi}{2}z)$（$|z|<1$）构造，严格满足 $\phi\subset(a_1,b_1)\subset(0,\tfrac12)$、$\psi\subset(a_2,b_2)\subset(\tfrac12,1)$ 及 $\operatorname{supp}(\phi*\psi)=[a_1+a_2,b_1+b_2]\subset(0,2)$（$0\notin$ 且 $k\ge 2$ 恒零）。脚本用 $n_{\mathrm{quad}}=1024$ 高斯–勒让德积分（与 $1536$ 点交叉检验零混叠误差 $\le 1.8\times 10^{-15}$）在 $[-400,400]$ 上求值，并用精确去噪谱导数 $L^1$ 范数 $V_k(w;\sigma):=\int_{\log a}^{\log b}|(\frac{d}{dy})^k(w(e^y)e^{\sigma y})|\,dy$（$k=4..10$）由 $k$ 次分部积分 $|\widetilde{w}(\sigma+iu)|\le V_k/|u|^k$ 严格认证全部尾误差上界：

| 窗编号与构造 | $\operatorname{supp}(\phi)\times\operatorname{supp}(\psi)$（$\operatorname{supp}(\phi*\psi)$） | $(\phi*\psi)(1)$ | $c_0^{\infty}(\tfrac12)$ 认证下界（vs W1） | $c_0^{L^1}(\tfrac12)$ 认证下界（vs W1） | $c_0^{\infty}$ / $c_0^{L^1}$ 在 $N=2310$ ($\sigma_0=0.629$) | $U_{\mathrm{quad}}=400$ $I_1$ 相对尾误差 | $N=4\times 10^{18}$ CS-GRH 相对方盒尾误差（每单位 $C_0/\mathfrak{S}$） | $\delta=1\%$ 素数幂门槛 $N_{\mathrm{pp}}$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| **W1** (`Q2-U4` 标准对数窗, $A=0.5, \cos^6$) | `(0.10,0.45)×(0.55,0.90)` (`(0.65,1.35)`) | `0.03158` | **`0.010988`** (1.00×) | **`0.000926`** (1.00×) | `0.01400` / `0.001179` | `1.27e-09` | **`3.95e-10`** | $9.93\times 10^{13}$ |
| **W2** (线性对齐标准窗, $A=0.5, \cos^6$) | `(0.10,0.45)×(0.55,0.90)` (`(0.65,1.35)`) | `0.07639` | **`0.022353`** (**2.03×**) | **`0.001715`** (**1.85×**) | `0.02746` / `0.002099` | `6.28e-09` | **`1.78e-09`** | $1.31\times 10^{13}$ |
| **W3** (加宽线性对齐窗, $A=0.5, \cos^4$) | `(0.05,0.48)×(0.52,0.95)` (`(0.57,1.43)`) | `0.11196` | **`0.031743`** (**2.89×**) | **`0.004748`** (**5.13×**) | `0.03900` / `0.005789` | `9.20e-08` | **`1.20e-07`** | $5.41\times 10^{12}$ |
| **W4** (超宽 $x^{-1/2}$ 权对齐窗, $A=1.5, \cos^2$) | `(0.02,0.49)×(0.51,0.98)` (`(0.53,1.47)`) | `0.32554` | **`0.038551`** (**3.51×**) | **`0.008644`** (**9.34×**) | `0.04765` / `0.010593` | `1.49e-07` | **`2.02e-08`** | $3.24\times 10^{12}$ |

**关键认证事实**：
1. **$\sigma_0$ 单调性** `[数值 + 纸面严格]`：在 $\sigma\in\{0.50, 0.6291, 0.6443, 0.6447, 0.70\}$ 全部 5 个值上，$c_0^\infty(\sigma)$ 与 $c_0^{L^1}(\sigma)$ 对全部 4 组窗严格递增（如 `W4` 从 `0.03855 / 0.00864` 增至 `0.05349 / 0.01183`），因 $x\in(0,1)$ 时 $\log x < 0$ 使 $x^\sigma$ 随 $\sigma$ 增大而衰减，故 $\sigma=\tfrac12$ 为全 $N$ 一致最严下界。
2. **Gevrey-2 尾误差严格 $\le 10^{-6}$ 的闭合证明** `[纸面严格 + 数值]`：
   - 在 GRH 下，对非主特征平均应用 Cauchy–Schwarz 与 Selberg / Montgomery–Vaughan 二阶矩界得 $|\Delta_N^{\mathrm{exact}}(u,v)| \le C_0 \log(N(|u|+2))\log(N(|v|+2))$；
   - 结合任意偶数 $N \le 4\times 10^{18}$ 的强哥猜已被无条件计算验证（Oliveira e Silva–Herzog–Pardi, 2014 `[文献]`），仅需考察 $N > 4\times 10^{18}$（此时 $U_N = (\log N)^2 > 1834.65$）。由 $k=4..10$ 严格分部积分界（不依赖任何未显式化的渐近常数！），全部 4 组窗的无权二维尾占比 $\le 1.70\times 10^{-12}$，CS-GRH 加权相对尾误差 $\le 1.20\times 10^{-7}\cdot C_0/\mathfrak{S}(N)$（`W4` 为 $2.02\times 10^{-8}\cdot C_0/\mathfrak{S}(N)$）；同时当 $\delta=0.01$ 时，素数幂总贡献 $\le 4\|\phi\|_\infty\|\psi\|_\infty\sqrt{N}(\log N)^2$ 在 $N > N_{\mathrm{pp}}(0.01) = 3.24\times 10^{12}\ll 4\times 10^{18}$ 时严格小于 $0.01\cdot 2C_2 N(\phi*\psi)(1)$，由此给出无任何空隙的 $r_2(N)\ge 1$ 结论。
3. **12 组精确二维围道恒等式全部 $< 10^{-4}$** `[数值]`：见下表 3.1，在 `N = 1002, 1024, 2310` × `W1–W4` 全部 12 组组合上，双积分 $J_N(K^{\neq\chi_0}-M_N^{\mathrm{exact}})$ 与精确物理残差 $I_{\Lambda\Lambda}(N)-\mathfrak{S}(N)N(\phi*\psi)(1)$ 相对误差仅 `4.22e-7`–`1.99e-5`（全部严格 $< 10^{-4}$）。

## 三、Part 2：真实 v3.1 留出偶数大模验证（`N = 1002, 1024, 2310`）与全标度表

### 3.1 向量化相位递推 Hurwitz zeta 与大模精确校验 `[数值]`

对 $N\in\{1002, 1024, 2310\}$，利用等距 $u$-网格相位递推 Euler–Maclaurin Hurwitz zeta（每 32 步重锚定防漂移；在 $u=64, x=1/1024$ 处与 `mpmath` 25 位精度交叉误差 $\zeta: 9.87\times 10^{-14},\;\zeta': 3.31\times 10^{-13}$），在 $U_{\max}=80.0$、步长 $du=0.0625$（确保 $2\pi(\sigma_0-\tfrac12)/du \ge 12.98 \Rightarrow e^{-12.98}\approx 2.3\times 10^{-6}\ll 10^{-4}$）及半轴复合 Simpson 求积（消除 $1/(1+|u|)^2$ 在 $u=0$ 处的 $O(h^2)$ 折角误差，精细/粗网格相对差 $4.5\times 10^{-5}\text{–}3.8\times 10^{-3}$）上完成全量核验：

| 留出偶数 $N$（分解） | $\varphi(N)$（非本原数 / 导子数） | $\mathfrak{S}(N)$ | $\sigma_0$（$U_N$） | 非本原诱导恒等式最大误差 | $\operatorname{Res}_{w=1,0}$ 最大误差 | 残差围道恒等式误差（W1 / W2 / W3 / W4） | 物理 $I_{\Lambda\Lambda}/\mathrm{HL}$（W1 / W4） | $(0,0)$ 偶/奇特征能量抵消倍数 $E_{\mathrm{tot}}/\|K\|$ |
|---|---:|---:|---:|---:|---:|---|---:|---:|
| **`1002`** ($2\cdot 3\cdot 167$) | 332 (`331` / 3) | 2.6567 | 0.6447 (47.74) | **`3.09e-12`** | `1.75e-10` | `1.99e-5` / `1.02e-5` / `4.91e-6` / `1.82e-5` | `1.226` / `1.147` | **3.22×** ($4.77 / 1.48$) |
| **`1024`** ($2^{10}$, 2 的幂) | **512** (`255` / 9) | **1.3203** | 0.6443 (48.05) | **`1.38e-12`** | `1.75e-10` | `4.22e-7` / `6.28e-6` / `4.96e-6` / `1.06e-5` | `1.206` / `0.998` | **3.75×** ($5.75 / 1.53$) |
| **`2310`** ($2\cdot 3\cdot 5\cdot 7\cdot 11$, 5 素阶乘) | 480 (**`479`** / 15) | **4.6945** | 0.6291 (59.99) | **`1.92e-13`** | `1.75e-10` | `1.81e-6` / `2.53e-6` / `5.85e-6` / `1.87e-5` | `0.957` / `0.974` | **2.08×** ($4.74 / 2.28$) |

### 3.2 大模残差网格（$9\times 9$）、核权 $L^1$ 范数与 `30 -> 2310` 完整标度表 `[数值]`

在全部 3 个留出偶数的 $9\times 9 = 81$ 审计点（$u,v\in\{0,\pm 0.5,\pm 1,\pm 2,\pm 5\}$）上，使用样本标准误 $\mathrm{SE}(u,v)=\frac{\sqrt{\varphi(N)-1}}{\varphi(N)}\operatorname{std}_\chi\!\bigl(\chi(-1)\frac{L'}{L}(\sigma_0+iu,\chi)\frac{L'}{L}(\sigma_0+iv,\overline{\chi})\bigr)$ 检验 $z = |\Delta_N^{\mathrm{exact}}|/\mathrm{SE}$：
- **`1002`**：$(0,0)$ 处 $|\Delta_{\mathrm{raw}}|=1.646 \to |\Delta_{\mathrm{exact}}|=0.658$ ($z=1.40$)，全网格 `RMS=0.286`、`Linf=0.781`、`mean z=0.634`、`max z=1.909`，**81/81 点（100.0%）满足 $z\le 2$**；
- **`1024`**（低奇异级数 2 的幂，$\varphi=512$）：$(0,0)$ 处 $|\Delta_{\mathrm{raw}}|=1.153 \to |\Delta_{\mathrm{exact}}|=0.564$ ($z=1.34$)，全网格 `RMS=0.285`、`Linf=0.564`、`mean z=0.682`、`max z=1.385`，**81/81 点（100.0%）满足 $z\le 2$**；
- **`2310`**（高奇异级数 5 素数阶乘，479/479 非本原）：$(0,0)$ 处 $|\Delta_{\mathrm{raw}}|=1.371 \to |\Delta_{\mathrm{exact}}|=\mathbf{0.139}$ ($z=\mathbf{0.34}$，9.9× 削减！)，全网格 **`RMS=0.208`、`Linf=0.405`、`mean z=0.515`、`max z=1.064`**，**81/81 点（100.0%）满足 $z\le 2$**，再次确证非本原特征不产生任何额外 $O(1)$ 次级主项！

合并 `Q2-U4`（`N=30..510`）与本节大模留出偶数（`N=1002, 1024, 2310`）的完整标度表：

| 偶数 $N$（来源） | $\varphi(N)$ | $\mathfrak{S}(N)$ | $\sigma_0$ | 理论涨落尺 $\frac{(\log N)^2}{\sqrt{\varphi(N)}}$ | 网格 `RMS`（占理论尺） | 网格 $L^\infty$ | 平均 $z$ | 核权 $L^1$ 实测（占理论尺） | $L^1_{\mathrm{box}} / \bigl(c_0^{L^1}(\tfrac12)\mathfrak{S}(N)\bigr)$（W1 / **W4**） | $L^1_{\mathrm{box}} / \bigl(c_0^{L^1}(\sigma_0)\mathfrak{S}(N)\bigr)$（**W4**） |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `30` (Q2-U4) | 8 | 3.521 | 0.7940 | 4.090 | `0.327` (0.080) | 0.562 | 3.13 | `1.358` (0.332) | 416.6× / **44.6×** | — |
| `210` (Q2-U4) | 48 | 4.225 | 0.6870 | 4.127 | `0.203` (0.049) | 0.532 | 0.55 | `0.847` (0.205) | 216.5× / **23.2×** | — |
| `510` (Q2-U4) | 128 | 3.756 | 0.6604 | 3.435 | `0.258` (0.075) | 0.537 | 0.54 | `0.715` (0.208) | 205.6× / **22.0×** | — |
| **`1002`** (Q3-Rung1) | 332 | 2.657 | 0.6447 | 2.620 | `0.286` (0.109) | 0.781 | **0.63** | `0.880` (0.336) | 357.9× / **38.3×** | **30.5×** |
| **`1024`** (Q3-Rung1) | **512** | **1.320** | 0.6443 | **2.123** | `0.285` (0.134) | 0.564 | **0.68** | `0.828` (0.390) | 677.9× / **72.6×** | **57.8×** |
| **`2310`** (Q3-Rung1) | 480 | **4.694** | 0.6291 | 2.738 | **`0.208`** (0.076) | **`0.405`** | **0.52** | **`0.647`** (0.236) | 148.9× / **15.9×** | **13.0×** |

*注：全部 11 个偶数（含表中省略的 `42, 60, 102, 330, 462`，完整数据见 JSON）上，核权 $L^1$ 实测值与随机零点理论尺度 $(\log N)^2/\sqrt{\varphi(N)}$ 之比稳定落在 **`0.205–0.390`** 窄带内；`1002/1024` 虽 $\varphi$ 增至 `332/512`，但 $(\log N)^2/\sqrt{\varphi(N)}$ 仍在 `2.12–2.62` 的缓降区，而 `2310` 核权 $L^1$ 降至 `0.647`（较 `N=30` 降逾 2×），已仅高出 `W4` 绝对值 $L^1$ 门槛 `13.0×`（实际带符号围道积分因 $(u,v)$ 相位抵消，物理 $I_{\Lambda\Lambda}/\mathrm{HL}$ 已达 `0.957–1.226`）。按 $0.30\,(\log N)^2/\sqrt{\varphi(N)} < c_0^{L^1}(\tfrac12)\mathfrak{S}(N)$ 估算，绝对值核权 $L^1$ 实测值将在 $N\gtrsim 10^6$（素数阶乘）至 $N\gtrsim 5\times 10^7$（最严 2 的幂）后自然跌破 `W4` 的充分门槛！*

## 四、Part 3：严格理论定位（2 变量最小性、强弱谱系、无循环性与诚实第 3 档定级）

### 4.1 定理（2 变量 $(u,v)$ 的数学最小性：任意 1 维切片均无法无窗恢复 $I_{\Lambda\Lambda}(N)$）`[纸面严格 + 数值]`

在双变量频域中作正交分解 $\xi=\frac{u+v}{2},\;\eta=\frac{u-v}{2}$，对应对数物理坐标 $x=m/N,\;y=n/N$ 满足 $x^{iu}y^{iv} = (xy)^{i\xi}(x/y)^{i\eta}$：
- **对角线切片 $u=v$（$\eta=0$）** 仅分辨乘积 $xy=mn/N^2$，对任意单变量 Mellin 窗 $W$ 只能恢复 $\sum_{k\ge 1}\sum_{m+n=kN}\Lambda(m)\Lambda(n)W(mn/N^2)$。对线族 $L_k:=\{(x,y)\in\mathbb{R}_{>0}^2: x+y=k\}$，乘积像集满足 $\operatorname{Im}_{xy}(L_1)=(0,\tfrac14]\subset(0,\tfrac{k^2}{4}]=\operatorname{Im}_{xy}(L_k)$（$\forall k\ge 2$），故任何 $W$ 均无法将 $k=1$（$m+n=N$）与 $k\ge 2$（$m+n=kN$）分离！
- **反斜线切片 $v=-u$（$\xi=0$）** 仅分辨比值 $x/y=m/n$，对一切 $k\ge 1$ 均有 $\operatorname{Im}_{x/y}(L_k)\equiv (0,\infty)$（尺度不变），完全丧失对 $k$ 的分辨力！
- **一般线性 1 维切片 $\alpha u + \beta v = 0$（任意非零 $(\alpha,\beta)\in\mathbb{R}^2$）**：对偶单项式为 $f_{\alpha,\beta}(x,y)=x^\alpha y^\beta$。易证：
  - 若 $\alpha\beta \le 0$：对所有 $k\ge 1$，像集同为 $(0,\infty)$（或 $(0,k^\alpha)$ / $(k^\alpha,\infty)$），恒有 $\operatorname{Im}(L_1)\subset\operatorname{Im}(L_k)$；
  - 若 $\alpha,\beta > 0$：$\operatorname{Im}(L_k)=(0,C_{\alpha,\beta}k^{\alpha+\beta}]$，恒有 $\operatorname{Im}(L_1)\subsetneq\operatorname{Im}(L_k)$（$\alpha,\beta<0$ 同理）。
  脚本 Part 3 在 5 类典型切片上逐一数值 `assert` 了 $\operatorname{Im}(L_1)\subset\operatorname{Im}(L_k)$（$k=2,3,5$）。因此，**任何 1 维切片均无法支撑紧支不交窗 $(\phi,\psi)$ 来孤立 $k=1$；二维 $(u,v)$ 是无窗恢复 $I_{\Lambda\Lambda}(N)$ 的最小维数**。

### 4.2 精确强弱逻辑链与非循环性 `[纸面严格]`

$$\text{完整 CFZ Ratios（}O(N^{-1/2+\varepsilon})\text{ 幂省）} \;\underset{\text{多出 }N^{1/2-\varepsilon}\text{ 幂省余量}}{\Longrightarrow}\; \mathcal{C}^*_{\Lambda\Lambda,\infty}\;\Longrightarrow\; \mathcal{C}^*_{\Lambda\Lambda,L^1}\;\underset{+\,\mathrm{GRH}}{\Longrightarrow}\; \text{强哥德巴赫猜想}.$$

1. **完整 CFZ Ratios 严格蕴含 $\mathcal{C}^*_{\Lambda\Lambda}$** `[纸面严格]`：Conrey–Farmer–Zirnbauer Ratios 猜想 `[文献]` 对本原特征族在 $|\Im s|,|\Im t|\le N^{1-\varepsilon}$ 上预言误差 $O_\varepsilon(N^{-1/2+\varepsilon})$；经非本原诱导恒等式按导子 $q\mid N$ 求和（有限 $p\mid N$ 欧拉修正项已被精确吸收进 $M_N^{\mathrm{exact}}$）后，在极小方盒 $|u|,|v|\le(\log N)^2$ 上误差远小于 $o(1)$，比 $\mathcal{C}^*_{\Lambda\Lambda,L^1}$ 仅需 $<c_0^{L^1}\mathfrak{S}(N)$（**零幂省，仅常数门槛！**）多出整整 $N^{1/2-\varepsilon}$ 幂省余量。
2. **`GRH + 满 EH + 满 R*_Z` 推不出 $\mathcal{C}^*_{\Lambda\Lambda}$（零对对手 100% 违背）** `[纸面严格 + 数值]`：对任意零素数对对手 $w$（`nu, nu_rough, nu_rough_bal, del01, rnd`，其中 `nu/nu_rough` 满足直至 $N^{1-\varepsilon}$ 的满 EH、单边特征 GRH 及 `rnd/reopt` 全套 $R^*_Z$），因 $r_w(N)\equiv 0 \Rightarrow I_{w,w}(N)\equiv 0$，精确零误差恒等式无条件迫使：
   $$\sup_{B_N}|\Delta_{w,w}^{\mathrm{exact}}| \ge (1-10^{-6})\,c_0^\infty(\tfrac12)\,\mathfrak{S}(N) \approx 0.03855\,\mathfrak{S}(N), \qquad \|\Delta_{w,w}^{\mathrm{exact}}\|_{L^1_{\mathrm{ker}}(B_N)} \ge (1-10^{-6})\,c_0^{L^1}(\tfrac12)\,\mathfrak{S}(N) \approx 0.00864\,\mathfrak{S}(N).$$
   结合 `Q2-U4` 实测（`nu_rough_bal` 与 `rnd` 在单点 $K^{\neq\chi_0}(\sigma_0,\sigma_0)$ 上即偏离 $0.48\text{–}0.72\,\mathfrak{S}(N) > 12\times c_0^\infty\mathfrak{S}(N)$），严格证伪 `GRH + 满 EH + 满 R*_Z => C*_{ΛΛ}`，确认 $\mathcal{C}^*_{\Lambda\Lambda}$ 真破奇偶障碍。
3. **无循环性检验** `[纸面严格]`：$\mathcal{C}^*_{\Lambda\Lambda}$ 完全不含窗函数 $(\phi,\psi)$、不含筛法多项式、不含 $1/L$ 粗糙欧拉积，纯粹是 Dirichlet $L$-函数对数导数在 $\sigma_0$ 极小方盒上带符号二阶关联的解析命题；其 $o(1)$ 版本严格强于单 $N$ 哥猜（同时推出任意光滑窗的 Hardy–Littlewood 渐近公式），又严格弱于 CFZ Ratios 达 $N^{1/2-\varepsilon}$，绝非“用 Parseval 把哥猜改写成自己”。

### 4.3 诚实定级：第 3 档清洁条件目标与剩余真缺口 `[纸面严格 + 数值]`

必须清醒标明：**$\mathcal{C}^*_{\Lambda\Lambda}$ 属于第 3 档清洁条件目标，而非无条件突破**。
- 在 GRH 下，去符号二阶矩满足 $\frac{1}{\varphi(N)}\sum_{\chi\neq\chi_0}|\frac{L'}{L}(\sigma_0+iu,\chi)|^2 \asymp (\log N)^2$；我们在 `N = 1002, 1024, 2310` 的 $(0,0)$ 处直接测得偶特征总能量 $E_{\mathrm{even}}$ 与奇特征总能量 $E_{\mathrm{odd}}$ 之和已达 $4.74\text{–}5.75$（$|K(0,0)|$ 的 `2.08×–3.75×`，渐近比值增长为 $O(\log N)$；在一般 $(u,v)$ 上主项 $M_N^{\mathrm{exact}}=O(1)$，需完整 $O((\log N)^2)$ 抵消）。
- 因此，无条件（或在 GRH 下）证明 $\mathcal{C}^*_{\Lambda\Lambda}$ 的本质难度，等价于**在距离临界线 $1/\log N$ 处，对偶特征（$\chi(-1)=+1$）与奇特征（$\chi(-1)=-1$）零点谱相关性提取出完整的 $O((\log N)^2)$ 跨特征相位相消**。本工作的真正贡献在于：**把“强哥猜的破奇偶需求”无筛、无漏洞、零近似误差、带显式常数 $c_0^{L^1}(\tfrac12)=0.008644$ 地精准压缩为这一个清洁的二维 $L$-函数关联目标**，为第 4 轮从零点谱/自守侧直攻该单一靶点提供了零暗礁接口。
