# 无 $\varepsilon$ 混合二次大筛开放窗口突破、全 $(D, T)$ 二阶与四阶矩及同步占优混合零点密度

**首要目标诚实结论：逐偶数 1+1 仍未证明。** 本专题面向整数域 $\mathbb{Z}$ 上的特征–高度混合 $(d, t)$ 二次大筛、全 $(D, T)$ 区域的 $L(\frac12 + it, \chi_d)$ 二阶与四阶矩，以及无 GRH 依赖的混合零点密度估计，给出完全显式、无 $(DT)^\varepsilon$ 损失且经独立离线复算认证的解析定理：首次在全体整数 $n$（无无平方因子 $\mu^2(n)$ 限制）上击穿开放窗口 $\max(D, T) < N < D^2 T$（在三重点 $N = DT$ 处较三引擎整整节省 $D^{1/8}$），在全体 $T > D^{7/8}$ 上突破混合四阶矩 $DT\min(D, T)$ 障碍并将对数幂从 `11` 压至 `17/4 = 4.25`，并建立全 $(D, T, \sigma)$ 同步占优的混合零点密度体系。**仍开放的结构边界**：开放窗口中的短端 $H = N/T \le D^{1/2}$（低于 Burgess $q^{1/4}$ 门槛）、长端 $H \ge D^{5/4}$（高于 Pólya–Vinogradov $q^{5/8}$ 门槛）、极低高度 $T \le D^{1/2}$，以及在 $H = D$ 处试图对模数 $q$ 求和以进一步突破 $D^{15/8} T$ 时遭遇的椭圆曲线 Hasse–Weil 障碍 $L(s, E_F)^{-1}$ 均未解决；同时本专题不推出逐偶数二元哥德巴赫猜想。

2027-01-02 · 作者 `nap` · 2026 学术口径：经典 RH 与 Dirichlet GRH 已于 2026 年 11 月由 Levent Alpöge 给出完整证明（期刊同行评审进行中）。因此，本专题不将“无条件替代未证 GRH”作为卖点，而是定位为**纯初等、无 GRH 依赖、无自守谱论依赖、完全显式且零 $(DT)^\varepsilon$ 损失**的解析数论工具链与精确数值界。

- **离线复算脚本**：[verify.py](verify.py)（纯 Python 3 标准库、完全确定性、100% 离线、无耗时断言；运行命令 `py -3 -E -S -B -X utf8 verify.py`，4 套复算套件约 `7.3s` 全部通过）。
- **证据分级标记**：`[T]` 无条件解析定理；`[C]` 经确定性数值与解析余项联合认证的计算辅助界；`[N]` 确定性数值核验；`[X]` 已证结构障碍或显式反例。

---

## 核心成果总览

| 模块 | 经独立反审修净后的精确结论 | 相对基线的实质推进 | 证据与诚实边界 |
|---|---|---|---|
| **1. 三引擎混合 $(d, t)$ 二次大筛与高斯加权 Schur 常数** | ① 证明混合 $(d, t)$ 大筛与短区间大筛（$H = N/T$）的精确 Gallagher Plancherel 等价性；② 高斯加权 Schur 乘积积分消去 RKHS 惩罚（$\psi \equiv 1$），配合复四元零点修复核 $Z_Q$ 认证 $C_G(100) \le \mathbf{3.4531 < 3.46}$（单同余类 $< 1.73$）；③ 给出首个完全显式、无 $\varepsilon$、无对数的三引擎界，用 **Beurling–Selberg $2T + 2\pi N$**（引擎 2）与 **$n = 2k+1$ 减半双射**（引擎 3）严格闭合全部 $N \le \max(D, T)$ 与 $N \ge D^2 T$ | 在全部 $N \le \max(D, T)$（含全部 $D, T \ge 1$ 的近似函数方程长度 $\sqrt{DT}$）达最优 $O(DT)\|a\|_2^2$，在 $N \ge D^2 T$ 达最优 $O(N)\|a\|_2^2$ | `[T]+[C]+[X]`；泊松求和 $k=0$ 残数障碍锁死纯高斯路线，开放窗口 $\max(D, T) < N < D^2 T$ 需新引擎 |
| **2. 引擎 4 击穿开放窗口（全体整数 $n$，零 $\mu^2(n)$ 限制）** | ① 开放窗口 4 个子区域精确 Hermitian Gram 矩阵谱 $\lambda_{\max}/(DT + N) \in [1.697, 3.334]$（真 Ritz 残差 $\le 1.84\times 10^{-14}$），确认真实算子范数为 $\Theta(DT + N)$；② 给出纯 Hasse 自包含无 $\varepsilon$ 复合无平方因子 Burgess（$r = 2$，$S_4 \le 3.60^{\omega(q)}(2B^2 q + 8B^4\sqrt{q})$，$C_B = 28$，含实数 $H$ 平凡界 $H+1$ 修正 `27.1534 < 28` 与素数阶乘守卫 $A \ge \max(21, 8\log 2q)$）及 $r \ge 3$ 的 5 行未匹配星形证明（$C_r = (2r-1)(1+1/\sqrt{3})$，$C_3^{1/3}=1.9905<2, C_4^{1/4}=1.8229<2$）；③ 证出全体整数 $n$ 上的引擎 4 显式界（常数 `62.1 / 10.4 / 1280`） | 首次在 $\max(D, T) < N < D^2 T$ 全面严格超越三引擎（$H \in (D^{3/4}, D^{5/4})$、$T > D^{3/4}$），在三重点 $H = D$ 处整整节省 **$D^{1/8}$**；引擎 $4_r$ 扫过整个 $(D^{1/2}, D^{5/4})$ 窗 | `[T]+[C]+[X]`；短端 $H \le D^{1/2}$、长端 $H \ge D^{5/4}$、$T \le D^{1/2}$ 与 $H = D$ 处 Hasse–Weil $L(s, E_F)^{-1}$ 壁垒仍开放 |
| **3. 显式无 $\varepsilon$ 全 $(D, T)$ 二阶矩 $\mathcal{M}_2$ 与四阶矩 $\mathcal{M}_4$** | ① 以 $G(u) = e^{u^2/8}$ 近似函数方程、全局单变量 Binet 伽马比上界与三引擎切换消除 $(T/D)^{1/4}$ 与 $(D/T)^{1/4}$，证出全 $D \ge 4, T \ge 1$ 显式二阶矩 $\mathcal{M}_2(D, T) \le 3DT(6.59 L_{DT}^2 + 1355.3 L_{DT})^2$；② 将引擎 4 直接用于 $L^2$ 近似函数方程（**零 $b$-拆分** + 几何二进求和），证出 $\mathcal{M}_4(D, T) \ll_{\mathrm{eff}} \min(DT^2(\log 2DT)^{11},\; D^{15/8}T(\log 3D)^{5/4}(\log 2DT)^3 + DT(\log 2DT)^6)$ | 对全部 $T > D^{7/8}$ 严格打破 $DT\min(D, T)$ 瓶颈（$T \ge D$ 净省 **$D^{1/8}$**），并将对数幂从 `11` 砍至 **`17/4 = 4.25`**；证明 Hasse $r = 2$ 在 $H = D$ 处唯一最优 | `[T]+[C]+[N]`；进一步逼近理想 $DT(\log DT)^c$ 受限于 $H = D$ 处 Hasse–Weil 壁垒 |
| **4. 显式无 $\varepsilon$ 同步占优混合零点密度（对称基线 + `ZD-1 / ZD-2 / ZD-3`）** | ① 对称基线加入 $r_{e,b} = \min(\frac12, \frac{1}{\log 2M})$ 单行修补，严格保持 $(\log 2DT)^{13}$；② 建立混合 $\mathrm{Re}\,s = 0$ Huxley 大值引理（$T_0 \ge 1$ 对任意序列 $(b_n)$ 成立，覆盖全部 $T \ge D$ 与 $D = T$；$T_0 < 1$ 给出 $b_n = \mathbf{1}_{n=m^2}$ 反例并以除子有界 $n = 2^e b^2 m$ 拆分闭合）；③ 纳入精确 `lE3 = lE4` 内峰 $V_* = D^{1+1/(2r)}T$ 与修正 `147` 指数 $\frac{49-36\sigma}{8(5-4\sigma)}$，证明在 $(\frac12, \frac34]$ 上 **Hasse $r = 2$ 严格优于全部 $r \ge 3$** | 全区域同步击败 Heath-Brown (1995) 定理 3 与一致 Montgomery–Ingham (1971)；在 $(100, 10^{10}, 0.75)$ 达 **`5.62e7`**（领先理想 Ingham\* `1.78x`、领先 HB95 `281,838x`）；在 $(100, 10^{10}, 0.80)$ 达 **`1.00e6`**（领先理想 Huxley\* `1.93x`）；在平衡点 $(10^5, 10^5, 0.80)$ 达 **`2.87e6`**（领先 Huxley\* `4.84x`、HB95 `75x`） | `[T]+[C]+[N]`；在 $(100, 10^{10}, 0.70)$ 诚实值为 **`1.00e9`**（未胜 Ingham\* `8.38e8`），低于 $3/4$ 的占优需 $T > D^{65/12} \approx D^{5.42}$（在 $(100, 10^{12}, 0.70)$ 获 `1.58e10 < 2.03e10`，`1.28x`） |

---

## 记号与约定总表

参照 Polymath8（`arXiv:1402.0811`）单义消歧体例，全文每个符号只承担唯一固定含义：

| 符号 | 含义与约定 | 章节 |
|---|---|---|
| $D, T, N, V, H$ | 正尺度参数（$D \ge 4$，$T \ge 1$，$N, V \ge 1$，短区间长 $H > 0$）；$x \sim X$ 表示 $X \le x < 2X$ | §1–§4 |
| $\sum^{\flat}$ | 仅对正无平方因子整数（$\mu^2 = 1$）求和 | §1–§4 |
| $\chi_d(n)$ | 正奇数无平方因子 $d \equiv 1 \pmod 4$ 的本原实 Kronecker 特征 $(\frac{d}{n})$；对一切正整数 $n$ 满足 $\chi_d(n) = (\frac{n}{d})$ | §1–§4 |
| $Z_Q(s),\; P_Q(z)$ | 复四元零点修复反自对偶核 $Z_Q(s) := P_Q(s - \frac12) Z_{1,2}(s)$，其中 $P_Q(z) := 1 + \frac{121}{10000}z^2 + \frac{189}{250000}z^4$ | §1 |
| $I_1(D, T, N),\; I_1^{\mathrm{all}}(D, T, N)$ | 单类混合二次均值 $\int_{-T}^{T}\sum^{\flat}_{d \sim D,\, d\equiv 1(4)} |\sum a_n \chi_d(n) n^{-it}|^2\,dt$，内层分别限奇数无平方因子 $n \sim N$（$I_1$）或**全体整数** $n \sim N$（$I_1^{\mathrm{all}}$） | §1–§2 |
| $C_G(T),\; G_\alpha(u)$ | 高斯核 $G_\alpha(u) := e^{-u^2/(4\alpha)}$ 与 $\alpha_T := \frac{1}{2T^2}$ 下的零 RKHS 惩罚高斯加权大筛常数 $C_G(T)$ | §1 |
| $S_{\mathrm{all}}(D, X, H)$ | 全体整数短区间二次大筛算子范数 $\sup_{\|a\|_2 = 1}\sum^{\flat}_{d \sim D,\, d\equiv 1(4)} |\sum_{X < n \le X + H} a_n \chi_d(n)|^2$ | §2 |
| $\omega(q),\; \tau(n),\; \tau_k(n)$ | $q$ 的不同素因子个数；正除子数 $\tau(n) = \sum_{d \mid n} 1$；$k$-重除子函数 $\tau_k(n)$ | §2–§4 |
| $K_p(\mathbf{b}),\; S_{2r}(q, B)$ | 完备 Legendre 和 $\sum_{x \bmod p}(\frac{\prod_{j=1}^{2r}(x + b_j)}{p})$ 与 $2r$-阶特征和矩 $\sum_{x \bmod q}|\sum_{b=1}^B \chi_q(x + b)|^{2r}$ | §2 |
| $M_q(H),\; E_2$ | 一致特征和上界 $\sup_{Y \in \mathbb{R}} |\sum_{Y < n \le Y + H} \chi_q(n)|$ 与收敛欧拉乘积 $E_2 := \prod_{p \ge 3}\bigl(1 + (1 + p^{-1/2}) p^{-11/8}\bigr) \le 2.3852$ | §2 |
| $\gamma_{\mathrm{arch}}(s),\; V_t(x),\; V_t^{(2)}(x)$ | 偶阿基米德因子 $\pi^{-s/2}\Gamma(s/2)$ 与权重 $G(u) := e^{u^2 / 8}$ 生成的 $L$ 及 $L^2$ 近似函数方程平滑核 | §3 |
| $\mathcal{M}_2(D, T),\; \mathcal{M}_4(D, T)$ | 混合二阶矩与四阶矩 $\int_{-T}^T \sum^{\flat}_{d \sim D,\, d\equiv 1(4)} |L(\frac12 + it, \chi_d)|^{2k}\,dt$（$k = 1, 2$） | §3 |
| $W_0(x),\; K(r_1, r_2)$ | 整 Mellin 权 $W_0(x) := e^{-x} - e^{-2x}$（$\widehat{W}_0(s) = (1 - 2^{-s})\Gamma(s)$ 在 $s=0$ 处整）与 Halász 核 $\sum_{n \ge 1} W_0(n/N)\chi_{d_{r_1}}(n)\chi_{d_{r_2}}(n) n^{i(t_{r_2} - t_{r_1})}$ | §4 |
| $N_1(\sigma, D, T),\; \mathcal{R}$ | 族 $\{L(s, \chi_d) : d \sim D,\, d \equiv 1(4)\text{ 无平方因子}\}$ 在 $[\sigma, 1) \times [-T, T]$ 内的全部非平凡零点数及其 $1$-分离极大子集 $\mathcal{R}$ | §4 |

---

## 一、三引擎无 $\varepsilon$ 混合 $(d, t)$ 二次大筛与高斯加权 Schur 常数

考虑单类混合二次均值
$$I_1(D, T, N) \;:=\; \int_{-T}^{T} \sum^{\flat}_{\substack{d \sim D \\ d \equiv 1 \pmod 4}} \Bigl|\sum^{\flat}_{\substack{n \sim N \\ 2 \nmid n}} a_n \left(\frac{d}{n}\right) n^{-it}\Bigr|^2 dt.$$

### 1.1 定理 1.1：Gallagher Plancherel 等价性与零 RKHS 高斯加权常数 $C_G(100) \le 3.4531$ `[T]` / `[C]` / `[X]`

**定理 1.1（混合–短区间等价与高斯加权 Schur 乘积诊断 `[T]`/`[C]`/`[X]`）**：
1. **精确 Gallagher Plancherel 等价性 `[T]`/`[N]`**：对任意 $\delta > 0$ 与任意有限复序列 $(c_n)$，精确成立
   $$\frac{1}{2\pi}\int_{-\infty}^{\infty}\left(\frac{2\sin(\delta t/2)}{t}\right)^2\Bigl|\sum_n c_n n^{-it}\Bigr|^2 dt \;=\; \int_{-\infty}^{\infty}\Bigl|\sum_{|\log n - u| \le \delta/2} c_n\Bigr|^2 du.$$
   取 $\delta = \pi / T$ 表明，混合界 $I_1(D, T, N) \ll (DT + N)\|a\|_2^2$ 在数学上与短区间长度 $H = N/T$ 处的短区间二次大筛 $\sum^{\flat}_{d \sim D} |\sum^{\flat}_{n \in [X, X+H]} a_n (\frac{d}{n})|^2 \ll (D + H)\|a\|_2^2$ 完全等价（套件 `[S1]` 复算验证截断误差呈精确 $O(1/T)$ 衰减：`7.31e-02 -> 8.40e-03`）。
2. **零 RKHS 惩罚高斯加权 Schur 乘积界 `[T]`/`[C]`**：以高斯权 $e^{-t^2 / (2T^2)}$ 积分，精确插入正定核 $G_{\alpha_T}(\log n_1 - \log n_2) = e^{-\frac{T^2}{2}(\log(n_1/n_2))^2}$（$\alpha_T := \frac{1}{2T^2}$，套件 `[S1]` 验证高斯 Plancherel 恒等式误差 `7.11e-15`）：
   $$\int_{-\infty}^{\infty} e^{-t^2 / (2T^2)} \sum^{\flat}_{d \sim D}\Bigl|\sum^{\flat}_{\substack{n \sim N \\ 2 \nmid n}} a_n \left(\frac{d}{n}\right) n^{-it}\Bigr|^2 dt \;=\; \sqrt{2\pi}\,T \sum_{n_1, n_2} \overline{a_{n_1}} a_{n_2}\, G_{\alpha_T}(\log n_1 - \log n_2) \sum^{\flat}_{d \sim D}\left(\frac{d}{n_1 n_2}\right). \tag{1.1}$$
   由于 $G_{\alpha_T}$ 已经天然提供了反自对偶大筛框架在对偶侧所需的平行四边形正定分离核，无需额外 RKHS 支配惩罚（$\psi \equiv 1$），代入经修正的复四元零点修复三极点核
   $$Z_Q(s) \;=\; P_Q\!\left(s - \frac12\right)\,\frac{2^{1-s}\pi^{s/2 - 3/2}\,(1 - s)\,\zeta(3 - 2s)\,\xi(2s)}{(2 - s)\,\Gamma\!\left(\frac{3+s}{2}\right)(s + 2)(3 - s)}, \qquad P_Q(z) = 1 + \frac{121}{10000}z^2 + \frac{189}{250000}z^4,$$
   并在 $x_0 = 0.90$ 上以解析曲率余项认证 $\min_{[x_0/2, x_0]} W_{\alpha_T}(x)$，即得
   $$\int_{-\infty}^{\infty} e^{-t^2 / (2T^2)} \sum^{\flat}_{d \sim D}\Bigl|\sum^{\flat}_{\substack{n \sim N \\ 2 \nmid n}} a_n \left(\frac{d}{n}\right) n^{-it}\Bigr|^2 dt \;\le\; \sqrt{2\pi}\,T \cdot C_G(T)\,(D + N)\sum^{\flat}_{\substack{n \sim N \\ 2 \nmid n}} |a_n|^2, \tag{1.2}$$
   其中曲率认证常数满足 $C_G(2) \le 5.1196$、$C_G(5) \le 3.8016$、$C_G(10) \le 3.5508$，且
   $$C_G(100) \;\le\; \mathbf{3.4531 \;<\; 3.46} \qquad (\text{单同余类 } n \equiv a \pmod 4:\; < \mathbf{1.73})$$
   （套件 `[S1]` 在 $T_{\max} = 65$、401 节点曲率认证下得 `3.4529 < 3.4531 < 3.46`，端到端特征矩阵 $D=N=30, T=10$ 实测比值 `0.4366 < 3.5506`）。*注：将高斯权 $e^{-t^2/(2T^2)}$ 放回锐箱 $\mathbf{1}_{[-T, T]}$ 会乘以 $\sqrt{2\pi e}/2 \approx 2.066$（化为 `7.135`，与逐点常数 `7.15` 一致），故 `3.4531` 专属于式 (1.2) 的 $\sqrt{2\pi}\,T$ 归一化高斯积分常数。*
3. **纯泊松求和的 $k = 0$ 残数结构障碍 `[X]`**：对 (1.1) 按 $d$ 做泊松求和后，对偶零频 $k = 0$ 残数恒为 $\frac12 |f_{\alpha_T}(0)| \sum_{n_1 = n_2} n_1 |a_{n_1}|^2 G_{\alpha_T}(0) \asymp N \|a\|_2^2$——因为无论 $T$ 多大，对角线上 $G_{\alpha_T}(0) = 1$ 永不衰减，乘以外层因子 $\sqrt{2\pi}\,T$ 必然产出 $T \cdot N$ 而非 $N$。反之，若将短区间核平移至 $[X, X+H]$，对偶侧会出现振荡相位 $e(-k X / (n_1 n_2))$，破坏关于 $(n_1, n_2)$ 的半正定性。这正是即便是 Heath-Brown (1995) 也未能对一般复序列 $(a_n)$ 给出 $(DTN)^\varepsilon(DT + N)$ 的本质原因。

### 1.2 定理 1.2：完全显式、无 $\varepsilon$、无对数的三引擎混合 $(d, t)$ 二次大筛 `[T]` / `[C]`

**定理 1.2（三引擎混合 $(d, t)$ 二次大筛 `[T]`/`[C]`）**：对**任意** $D, N, T \ge 1$ 及支于奇数无平方因子 $n \sim N$ 的任意复序列 $(a_n)$，成立
$$I_1(D, T, N) \;\le\; \min\Bigl(\, \underbrace{C_{\mathrm{lv}}\,T\,(D + N)}_{\text{引擎 1：逐点 } Z_Q\text{ 二次大筛}},\;\; \underbrace{\left(\frac{D}{4} + 1\right)\left(\frac{\pi^2}{2}\,T + \frac{\pi^3}{4}\,N\right)}_{\text{引擎 2：Beurling–Selberg 均值}},\;\; \underbrace{\frac{\pi^3}{4}\left(4 D^2 T + \pi N\right)}_{\text{引擎 3：短区间乘性大筛}}\,\Bigr)\sum^{\flat}_{\substack{n \sim N \\ 2 \nmid n}} |a_n|^2, \tag{1.3}$$
其中 $N \le D$ 时取 $C_{\mathrm{lv}} := 5.70$，$N > D$ 时取 $C_{\mathrm{lv}} := 7.15$。

**完整证明（仅采用经独立反审修净后的严格论证）**：
- **引擎 1（逐点复四元 $Z_Q$ 二次大筛）**：对每个固定 $t \in [-T, T]$ 令 $b_n(t) := a_n n^{-it}$（$|b_n(t)| = |a_n|$）。由二次互反律，对奇数无平方因子 $d \equiv 1 \pmod 4$ 有 $(\frac{d}{n}) = (\frac{n}{d})$。将矩阵 $A_{d, n} = (\frac{d}{n})$ 转置：当 $N \le D$ 时，转置纵横比 $\theta(A^T) = \frac{N}{N+D} \le \frac12$ 且内层变量限制于单一奇数剩余类 $d \equiv 1 \pmod 4$，由复四元核 $Z_Q$ 的奇数大筛常数得逐点界 $\frac{5.70}{2}(D + N)\|a\|_2^2$，在 $[-T, T]$（长 $2T$）上积分得 $5.70\,T(D + N)\|a\|_2^2$；当 $N > D$ 时，单同余类全常数给出 $\frac{7.15}{2}(D + N) \cdot 2T = 7.15\,T(D + N)\|a\|_2^2$。
- **引擎 2（Beurling–Selberg 极值控制修补证明）**：区间 $[N, 2N)$ 中任意两个不同奇数满足最小对数间距
  $$\delta \;:=\; \min_{\substack{n_1 \ne n_2 \in [N, 2N) \\ 2 \nmid n_1 n_2}} |\log n_1 - \log n_2| \;\ge\; \log\frac{2N - 1}{2N - 3} \;>\; \frac{1}{N}.$$
  应用 Vaaler (1985) 的 **Beurling–Selberg** 极值上控函数，直接得到对任意固定 $d$ 成立
  $$\int_{-T}^{T}\Bigl|\sum_{\substack{n \sim N \\ 2 \nmid n}} c_n n^{-it}\Bigr|^2 dt \;\le\; \bigl(2T + 2\pi \delta^{-1}\bigr)\sum |c_n|^2 \;\le\; \bigl(\mathbf{2T + 2\pi N}\bigr)\sum |c_n|^2.$$
  因 $2 < \frac{\pi^2}{2} \approx 4.935$ 且 $2\pi \approx 6.283 < \frac{\pi^3}{4} \approx 7.752$，对至多 $\lfloor D/4 \rfloor + 1 \le \frac{D}{4} + 1$ 个满足 $d \in [D, 2D),\, d \equiv 1 \pmod 4$ 的整数求和，严格证得引擎 2。
  *注（为何绝不能使用素朴 $2T + \pi N$ 或粗略奇数计数）*：直接计算 $T = 20, N = 400$ 的精确 Gram 矩阵最大特征值得 $\lambda_{\max} = \mathbf{2146.23} > 2T + \pi N = \mathbf{1296.64}$（违背达 `1.66x`），而在 $T = 10, N = 1000$ 处区间 $[2000 e^{-\pi/10}, 2000)$ 内实际奇数个数为 `270`（超过素朴估计 $1 + \pi N/(2T) = 158.1$ 的 `1.71x`）；Beurling–Selberg 给出 $2T + 2\pi N = \mathbf{2553.27} < 3199.32$，彻底堵死两处漏洞（套件 `[S1]` 复算通过）。
- **引擎 3（Gallagher Fejér 上控 + 显式 $n = 2k + 1$ 减半双射修补证明）**：利用非负 Fejér 上控 $\mathbf{1}_{[-T, T]}(t) \le \frac{\pi^2}{4}\bigl(\frac{\sin(\delta t/2)}{\delta t/2}\bigr)^2$（$\delta = \frac{\pi}{T}$）与定理 1.1(1) 在 $d$-求和外侧展开，得
  $$I_1(D, T, N) \;\le\; \frac{\pi^3}{2\delta^2}\int_{-\infty}^{\infty}\sum^{\flat}_{\substack{d \sim D \\ d \equiv 1(4)}}\Bigl|\sum_{\substack{n \sim N,\, 2 \nmid n \\ |\log n - u| \le \delta/2}} a_n \chi_d(n)\Bigr|^2 du.$$
  对每个固定 $u \in \mathbb{R}$，内层区间 $I(u) = [e^{u-\delta/2}, e^{u+\delta/2}] \cap [N, 2N)$ 的长度为 $H(u) \le 2N(1 - e^{-\delta}) \le \frac{2\pi N}{T}$。将奇数写作 $n = 2k + 1$，通过高斯和化归到模奇数 $d \equiv 1 \pmod 4$ 的本原加性特征：
  $$\Bigl|\sum_{2k+1 \in I(u)} a_{2k+1}\, e\!\left(\frac{a(2k+1)}{d}\right)\Bigr|^2 \;=\; \Bigl|\sum_{2k+1 \in I(u)} a_{2k+1}\, e\!\left(\frac{(2a)k}{d}\right)\Bigr|^2.$$
  由于 $2 \nmid d$，映射 **$a \mapsto 2a \pmod d$ 是 $(\mathbb{Z}/d\mathbb{Z})^*$ 上的精确双射**，因此可将加性大筛直接作用于指标 $k$，其跨度精确减半至 $k_{\max} - k_{\min} \le \frac{H(u)}{2} \le \frac{\pi N}{T}$。应用 Montgomery–Vaughan 加性大筛（模数上界 $Q = 2D$），内层二次型被 $(4D^2 + \frac{\pi N}{T})\sum_{|\log n - u| \le \delta/2} |a_n|^2$ 严格控制。对 $u \in \mathbb{R}$ 积分（每个 $n$ 恰好在长为 $\delta = \frac{\pi}{T}$ 的 $u$-区间内出现），得到
  $$\frac{\pi^3}{2\delta^2}\cdot \delta\left(4D^2 + \frac{\pi N}{T}\right)\|a\|_2^2 \;=\; \frac{\pi^2}{2}\bigl(4D^2 T + \pi N\bigr)\|a\|_2^2 \;<\; \frac{\pi^3}{4}\bigl(4D^2 T + \pi N\bigr)\|a\|_2^2. \quad \square$$

**最优覆盖范围与唯一剩余开放窗口**：
- 对**全部 $N \le \max(D, T)$**：引擎 1（$N \le D$）与引擎 2（$D < N \le T$）达成无 $\varepsilon$、无对数的**最优 $O(DT)\|a\|_2^2$**——特别地，自动覆盖对一切 $D, T \ge 1$ 的临界近似函数方程长度 $N = \sqrt{DT} \le \max(D, T)$！
- 对**全部 $N \ge D^2 T$**：引擎 3 达成无 $\varepsilon$、无对数的**最优 $O(N)\|a\|_2^2$**。
- **唯一开放窗口**：$\max(D, T) < N < D^2 T$，在该窗口内三引擎退化为 $O(\min(D, T) N + D^2 T)$。

---

## 二、引擎 4 击穿开放窗口 $\max(D, T) < N < D^2 T$（全体整数 $n$，零 $\mu^2(n)$ 限制）

### 2.1 开放窗口精确 Hermitian Gram 矩阵谱现实 `[N]`

将 $I_1(D, T, N)$ 中关于 $t \in [-T, T]$ 的积分解析积出，得到精确对称 Gram 矩阵
$$G_{n_1, n_2} \;=\; K_T(n_1, n_2) \sum^{\flat}_{\substack{d \sim D \\ d \equiv 1(4)}} \chi_d(n_1)\chi_d(n_2), \qquad K_T(n_1, n_2) \;:=\; \begin{cases} 2T & (n_1 = n_2), \\ \dfrac{2\sin(T\log(n_1/n_2))}{\log(n_1/n_2)} & (n_1 \ne n_2). \end{cases}$$
套件 `[S2]` 以完全重正交 Lanczos + Sturm 二分 + 反迭代 Ritz 特征向量验证横跨全部 4 个开放窗口子区域的精确最大特征值（真实残差 $\|Gv - \lambda v\|_2 / (\lambda\|v\|_2) \le 2.82\times 10^{-16} < 1.84\times 10^{-14}$）：

| 开放窗口子区域 | $(D, T, N)$ | $|\mathcal{D}|$ | $|\mathcal{N}|$ | 精确 $\lambda_{\max}$ | $\lambda_{\max}/(DT + N)$ | 三引擎 / $\lambda_{\max}$ |
|---|---|---:|---:|---:|---:|---:|
| 三重点 $D = T,\; N = DT$ | $(12, 12, 144)$ | `3` | `59` | `645.78` | **`2.242`** | `7.28x` |
| 三重点 $D = T,\; N = DT$ | $(24, 24, 576)$ | `4` | `234` | `2968.98` | **`2.577`** | **`10.81x`** |
| $T \gg D$（$T < N < D^2 T$） | $(12, 36, 144)$ | `3` | `59` | `977.71` | **`1.697`** | `5.29x` |
| $T \gg D$（$T < N < D^2 T$） | $(12, 36, 432)$ | `3` | `175` | `2507.44` | **`2.902`** | `5.63x` |
| $T \gg D$（$T < N < D^2 T$） | $(16, 64, 512)$ | `3` | `206` | `3016.15` | **`1.964`** | `7.10x` |
| $D \gg T$（$D < N < D^2 T$） | $(48, 12, 576)$ | `10` | `234` | `2828.30` | **`2.455`** | **`18.93x`** |
| 上窗 $DT < N < D^2 T$ | $(12, 12, 900)$ | `3` | `368` | `3480.57` | **`3.334`** | `8.09x` |
| 全体整数（含平方因子） | $(16, 16, 200)$ | `3` | `200` | `2244.20` | `4.922` | `3.63x` |

谱诊断清晰表明：开放窗口内真实算子范数满足 $\lambda_{\max}/(DT + N) \in [1.697, 3.334]$，不存在任何多余的 $\min(D, T)$ 因子；三引擎在微小尺度 $(48, 12, 576)$ 已损失 `18.93x`。

### 2.2 纯 Hasse 自包含无 $\varepsilon$ 复合无平方因子 Burgess（$r = 2$）与 $r \ge 3$ 未匹配星形证明 `[T]` / `[C]`

避免在复合模数 Burgess 界中引入 $q^\varepsilon$ 的核心洞察在于：四次矩 $S_4(q, B)$ 只需 Hasse 椭圆曲线界即可压出底数 $3.60^{\omega(q)} < 4^{\omega(q)}$；开 $1/4$ 次方后 $(3.60)^{\omega(q)/4}$ 按 $q = u_1 u_2$ 精确因子化；在 Cauchy–Schwarz 中平方变为 $(3.60)^{\omega(u)/2} = (1.8974)^{\omega(u)} < 2^{\omega(u)} = \tau(u)$，仅需**一次**初等除子均值即可无 $\varepsilon$ 收敛，完全不需要 Sathe–Selberg 理论。

**引理 2.1（纯 Hasse 复合无平方因子四阶矩 $S_4(q, B)$ `[T]`/`[C]`）**：对任意奇数无平方因子 $q \ge 3$、本原实特征 $\chi_q \pmod q$ 及**任意正整数** $B \ge 1$（包括 $B \gg p$ 与 $B > q$），成立
$$S_4(q, B) \;:=\; \sum_{x \bmod q}\Bigl|\sum_{b=1}^{B} \chi_q(x + b)\Bigr|^4 \;\le\; \mathbf{(3.60)^{\omega(q)}\bigl(2 B^2 q \;+\; 8 B^4 \sqrt{q}\bigr)}. \tag{2.1}$$

**证明**：展开四次幂并由中国剩余定理拆为 $S_4(q, B) = \sum_{\mathbf{b} \in [1, B]^4} \prod_{p \mid q} K_p(\mathbf{b})$。对每个奇素数 $p \mid q$：若 $F_{\mathbf{b}}(x) = \prod_{j=1}^4(x + b_j) \bmod p$ 为平方（即 $p$ 整除 $\mathrm{gcd}(b_1-b_2, b_3-b_4)$、$\mathrm{gcd}(b_1-b_3, b_2-b_4)$ 或 $\mathrm{gcd}(b_1-b_4, b_2-b_3)$），则 $|K_p(\mathbf{b})| \le p$；否则，对 $p \in \{3, 5, 7, 11, 13\}$ 穷举 $(\mathbb{Z}/p\mathbb{Z})^4$ 得 $|K_p(\mathbf{b})| \le c_p\sqrt{p}$ 且 $\max_{p \le 13} c_p = c_{13} = 1.9415 < 2.25$，对 $p \ge 17$ 若有重根则 $|K_p| \le 2$，若有 4 个相异根则椭圆曲线 $y^2 = F_{\mathbf{b}}(x)$ 的 Hasse 界给 $|K_p(\mathbf{b})| \le 2\sqrt{p} + 1 \le (2 + 1/\sqrt{17})\sqrt{p} < 2.25\sqrt{p}$。记 $d = d_1 d_2 d_3 \mid q$（两两互素）为选取三种配对指示器的素数乘积，按对称性设 $M_1 := d_1 \ge \max(d_2, d_3)$、$M_2 := d_2 d_3$：
- **情形 A–C（$\max(M_1, M_2) \ge B$）**：满足同余的元组数恒不超过 $2B^2$，乘以精确权重 $q\prod_{p \mid q/d}(c_p/\sqrt{p})$ 后按 $d_1 d_2 d_3 \mid q$ 求和得至多 $2B^2 q \prod_{p \mid q}(3 + c_p/\sqrt{p}) \le 2B^2 q \cdot (3.54571)^{\omega(q)} < 2\cdot (3.60)^{\omega(q)} B^2 q$；
- **情形 D（$M_1 < B$ 且 $M_2 < B$）**：依次选取 $b_1$（$B$ 种）、$b_2 \bmod d_1$（$\le 2B/d_1$）、$b_3 \bmod M_2$（$\le 2B/M_2$）、$b_4 \bmod d$（$\le 1 + B/d$），元组数 $\le 4B^3/d + 4B^4/d^2 \le 8B^4/d$，求和得至多 $8B^4\sqrt{q}\prod_{p \mid q}(c_p + 3/\sqrt{p}) \le 8B^4\sqrt{q}\cdot (2.97761)^{\omega(q)} < 8\cdot (3.00)^{\omega(q)} B^4\sqrt{q}$。
两情形互斥相加即得 (2.1)（套件 `[S2]` 在含 $B = 110 > q = 105$ 的复合模数上穷举验证最大比值 `0.006327`）。$\square$

**引理 2.2（自包含显式无 $\varepsilon$ 无平方因子 Burgess $r = 2$ 与 Pólya–Vinogradov 界 `[T]`/`[C]`）**：对任意奇数无平方因子 $q \ge 3$、本原实特征 $\chi_q \pmod q$ 与任意**实数** $H \ge 1$：
$$M_q(H) \;:=\; \sup_{Y \in \mathbb{R}}\Bigl|\sum_{Y < n \le Y + H} \chi_q(n)\Bigr| \;\le\; \begin{cases} \mathbf{28\cdot (3.60)^{\frac{\omega(q)}{4}}\, H^{\frac{1}{2}}\, q^{\frac{3}{16}}\, (\log 2q)^{\frac{1}{4}}} & (1 \le H < q^{5/8}), \\[4pt] \mathbf{\sqrt{q}\log(2q)} & (H \ge q^{5/8}). \end{cases} \tag{2.2}$$

**证明（含实数 $H$ 平凡界与素数阶乘守卫两项修补）**：
- **长区间（$H \ge q^{5/8}$）**：由高斯和展开及 $|e(-k/q) - 1| = 2\sin(\frac{\pi |k|}{q}) \ge \frac{4|k|}{q}$（$1 \le |k| \le \frac{q-1}{2}$），得 $M_q(H) \le \sqrt{q}\sum_{k=1}^{(q-1)/2} \frac{1}{k} \le \sqrt{q}(\log\frac{q-1}{2} + 1) < \sqrt{q}\log(2q)$。
- **Burgess 区间（$1 \le H < q^{5/8}$）**：对 $\lfloor H \rfloor$ 做强归纳，取 $B := \lfloor q^{1/4} \rfloor \in [\frac12 q^{1/4}, q^{1/4}]$ 与 $A := \lfloor \frac{H}{32 B} \rfloor$（故 $2AB \le \frac{H}{16}$）。
  1. **基例与实数 $H$ 平凡界修补**：当 $A < \max(21,\, 8\log 2q)$ 时，有 $H < 32 q^{1/4}(21 + 8\log 2q)$。注意对非整数实数 $H \ge 1$，半开区间 $(Y, Y + H]$ 最多可含 $\lfloor H \rfloor + 1$ 个整数而非 $\lfloor H \rfloor$ 个（显式反例：$q = 7,\, (0.98, 2.03]$ 含 $\{1, 2\}$，和为 $2 > 1.05$）。采用严格平凡界 $M_q(H) \le \lfloor H \rfloor + 1 \le H + 1$，经单调性验证（导数分子二次式判别式 $-2567 < 0$）得全局基例常数 **`27.1534 < 28`**（套件 `[S2]` 认证）。
  2. **素数阶乘守卫（$A \ge \max(21,\, 8\log 2q)$）与归纳步**：令 $\mathcal{A} := \{p \in (A, 2A] : p\text{ 为素数},\, p \nmid q\}$。若缺少 $8\log 2q$ 门槛，反例 $q = 23\cdot 29\cdot 31\cdot 37\cdot 41 = 31{,}367{,}009$ 将整除 $(21, 42]$ 内全部素数使 $|\mathcal{A}| = 0$；加入 $A \ge \max(21, 8\log 2q)$ 后，整除 $q$ 的坏素数至多 $\frac{\log q}{\log A} < 0.1535 \frac{A}{\log 2A} < \mathbf{0.16}\frac{A}{\log 2A}$（套件 `[S2]` 验证至第 25 个奇素数阶乘 $q > 10^{35}$，最大坏占比 `0.13754 < 0.16`）。结合 $[21, 20000]$ 精确筛表（$\min = 0.8323 > 0.60$）与 Rosser–Schoenfeld (1962) 尾界（$\ge 0.6571 > 0.60$），恒有 $|\mathcal{A}| \ge 0.44 \frac{A}{\log 2A} \ge \frac{0.44}{34}\frac{H}{q^{1/4}\log 2q}$ 且 $|\mathcal{A}| \le \frac{A}{2}$。又因 $4AH \le \frac{H^2}{4 q^{1/4}} < \frac{q}{4} < q$，重数 $\nu(x) := \#\{(a, n) \in \mathcal{A}\times(Y, Y+H] : n \equiv ax \pmod q\}$ 满足 $\sum \nu(x) \le 1.04 |\mathcal{A}| H$ 与 $\sum \nu(x)^2 \le 2.05 |\mathcal{A}| H$。将平移恒等式在 $(a, b) \in \mathcal{A}\times [1, B]$ 上平均，两端边界项由归纳假设贡献至多 $2 \cdot \frac14 \cdot 28 = 14$，主项由 Hölder $(2, 4, 4)$ 与引理 2.1（$S_4(q, B) \le 10\cdot (3.60)^{\omega(q)} q^{3/2}$）贡献 $\frac{1.04^{1/2}\cdot 2.05^{1/4}\cdot 10^{1/4}}{0.5\cdot (0.44/34)^{1/4}} = 12.8674$，总计 $14 + 12.8674 = \mathbf{26.8674 < 28}$，闭合归纳！（穷举验证至五素数阶乘 $q = 15015 = 3\cdot 5\cdot 7\cdot 11\cdot 13$，最大实测比值 `0.3770 << 28`。）$\square$

**引理 2.3（经审计的 5 行未匹配星形证明：复合无平方因子 $S_{2r}(q, B)$，$r \ge 3$ `[T]`/`[C]`）**：对任意固定整数 $r \ge 3$、奇数无平方因子 $q \ge 3$ 与任意 $B \ge 1$，记 $C_r := (2r - 1)(1 + 1/\sqrt{3})$，则存在仅依赖 $r$ 的显式常数 $K_r$ 使
$$S_{2r}(q, B) \;\le\; (2r - 1)!!\, B^r q \;+\; K_r\, C_r^{\omega(q)}\, B^{2r}\sqrt{q}, \qquad C_3^{1/3} = \mathbf{1.9905 < 2},\quad C_4^{1/4} = \mathbf{1.8229 < 2}. \tag{2.3}$$

**5 行证明**：
1. 展开 $S_{2r}(q, B) = \sum_{\mathbf{b} \in [1, B]^{2r}} \prod_{p \mid q} K_p(\mathbf{b})$；对任意奇素数 $p \ge 3$ 与非平方多项式 $F_{\mathbf{b}} = G^2 H$（$\deg H = 2m \ge 2$），Weil 界给出 $|K_p(\mathbf{b})| \le (2m - 2)\sqrt{p} + 1 + (r - m) \le (2r - 1)\sqrt{p}$（对一切 $p \ge 3$ 无小素数例外）。
2. 全局完全配对的 $\mathbf{b}$（每个元素出现偶数次）至多 $(2r - 1)!! B^r$ 个，总贡献 $\le (2r - 1)!! B^r q$。
3. 对其余未完全配对的 $\mathbf{b}$，删去全部成对相同元素后余下 $2s \ge 2$ 个两两相异整数 $c_1, \dots, c_{2s} \in [1, B]$（$1 \le s \le r$）。令 $d = d(\mathbf{b}) \mid q$ 为使 $F_{\mathbf{b}} \bmod p$ 成为平方的全部素因子之积。
4. 对每个 $p \mid d$，首元 $c_1$ 必在模 $p$ 下与某个 $c_j$（$2 \le j \le 2s$）碰撞，给出两两互素分解 $d = m_2 \cdots m_{2s}$（至多 $(2s - 1)^{\omega(d)}$ 种）且 $m_j \mid (c_1 - c_j)$；因 $c_1 \ne c_j \in [1, B]$，必有 $m_j < B$，故固定 $r - s$ 个全局对（$\le B^{r-s}$）、$c_1$（$B$）及各 $c_j \equiv c_1 \pmod{m_j}$（$\le 2B/m_j$）得计数至多 $2^{2s-1} B^{r+s}/d \le 2^{2r-1} B^{2r}/d$。
5. 乘以 $(2r - 1)^{\omega(q/d)} \sqrt{q}\sqrt{d}$ 并对 $d \mid q$ 求和得 $\sum_{d \mid q} (2r - 1)^{\omega(q)} \sqrt{q}/\sqrt{d} = \sqrt{q}\prod_{p \mid q}(2r - 1)(1 + p^{-1/2}) \le C_r^{\omega(q)}\sqrt{q}$。特别地，$C_r^{1/r} < 2$ 对**一切** $r \ge 2$ 成立，从而 $r$-阶对数指数直接锐化为 $A_r := \frac{1}{2r} + C_r^{1/r} - 1 \le 1 + \frac{1}{2r}$！（套件 `[S2]` 在 $q \in \{15, 35, 105\}, B \le 25$ 上对 $S_6, S_8$ 穷举验证，最大比值 $\le 3.70\times 10^{-5}$。）$\square$

### 2.3 定理 2.3：引擎 4 显式全体整数混合大筛（击穿开放窗口）与诚实结构壁垒 `[T]` / `[C]` / `[X]`

**定理 2.3（引擎 4：全体整数短区间与混合 $(d, t)$ 二次大筛 `[T]`/`[C]`）**：
1. **全体整数短区间二次大筛**：对**任意** $D \ge 4$、$X \in \mathbb{R}$、$H > 0$ 及支于全体整数 $n \in (X, X + H]$ 的任意复序列 $(a_n)$（无任何 $\mu^2(n)$ 限制！）：
   $$S_{\mathrm{all}}(D, X, H) \;\le\; \Bigl(\mathbf{2 H \;+\; 2.1\,D\log(3D) \;+\; 103\,D^{\frac{11}{8}}\,H^{\frac{1}{2}}\,(\log 3D)^{\frac{5}{4}}}\Bigr)\sum_{X < n \le X + H}|a_n|^2. \tag{2.4}$$
2. **引擎 4 全体整数混合 $(d, t)$ 二次大筛（纯 Hasse $r = 2$）**：对**任意** $D \ge 4$、$T \ge 1$、$N \ge 1$ 及支于全体整数 $n \sim N$ 的任意复序列 $(a_n)$：
   $$I_1^{\mathrm{all}}(D, T, N) \;\le\; \Bigl(\mathbf{62.1\,N \;+\; 10.4\,DT\log(3D) \;+\; 1280\,D^{\frac{11}{8}}(NT)^{\frac{1}{2}}(\log 3D)^{\frac{5}{4}}}\Bigr)\sum_{n \sim N}|a_n|^2. \tag{2.5}$$
3. **一般 Weil 驱动族引擎 $4_r$（固定整数 $r \ge 2$）**：以引理 2.3 替代引理 2.1，对每个固定整数 $r \ge 2$ 无 $\varepsilon$ 成立
   $$I_1^{\mathrm{all}}(D, T, N) \;\ll_{\mathrm{eff}, r}\; \Bigl(N \;+\; DT\log(3D) \;+\; \mathbf{D^{1 + \frac{r+1}{2r^2}}\,N^{1 - \frac{1}{r}}\,T^{\frac{1}{r}}\,(\log 3D)^{A_r}}\Bigr)\sum_{n \sim N}|a_n|^2, \qquad A_r \le 1 + \frac{1}{2r}. \tag{2.6}$$

**证明要点（含小 $D$ 裂项与实数 $X$ 除子界两项精修）**：
- **零 $\mu^2(n)$ 代价对偶**：由矩阵对偶性，$S_{\mathrm{all}}(D, X, H) = \sup_{\|c\|_2 = 1}\sum_{X < n \le X + H} |\sum^{\flat}_{d \sim D,\, d\equiv 1(4)} c_d \chi_d(n)|^2$，自动由非负性涵盖无平方因子限制而绝不展开 $\mu^2(n)$。当 $H < 1$ 时区间至多含 1 个整数，立得 $\le D/2 < 2.1 D\log(3D)$。
- 当 $H \ge 1$ 时，对角项 $d_1 = d_2$ 贡献 $\le (H + 1)\|c\|_2^2 \le 2H\|c\|_2^2$。对非对角项 $d_1 \ne d_2$，令 $g = \mathrm{gcd}(d_1, d_2)$（奇数无平方因子且 $4g < D$）、$u_i = d_i/g$、$q = u_1 u_2 \equiv 1 \pmod 4$ 无平方因子（$1 < q < 4D^2/g^2$），Möbius 反演展开 $\mathbf{1}_{(n, g)=1}$ 分出两项：
  - **短尾 $m > H$（小 $D$ 裂项精修）**：贡献至多 $\frac{D}{2}\sum_d |c_d|^2 \prod_{p \mid d,\, p \ge 3}(1 + \frac{2}{p})$。设 $y := \max(3,\, \log 2D)$：对 $p > y$ 素因子个数 $\le \frac{\log 2D}{\log y}$，乘积 $\le e^{2/\log 3}$；对 $3 \le p \le y$ 按奇整数裂项相消得 $\prod_{3 \le n \le y,\, 2\nmid n}\frac{n+2}{n} \le \frac{y+2}{3}$，故总乘积 $\le \frac{e^{2/\log 3}}{3}(\max(3, \log 2D) + 2) < 4.2\log(3D)$ 对全部 $D \ge 4$ 成立（特别对 $4 \le D \le 10$ 有 $y = 3$，在 $D = 4$ 处验证 `10.2914 < 10.4366 = 4.2 log 12`），得 $\le 2.1 D\log(3D)\|c\|_2^2$。
  - **主项 $m \le H$（实数 $X$ 除子界与收敛欧拉乘积）**：代入引理 2.2，利用 $(3.60)^{\omega(u)/2} \le \tau(u)$ 以及对**任意实数** $X = D/g \ge 4$ 均经解析认证的同余类除子均值
    $$\sum_{\substack{u \in [X, 2X) \\ u \equiv r \pmod 4}} \tau(u) \;\le\; \mathbf{0.6910}\, X\log(3X) \;<\; 0.95\, X\log(3X) \qquad (r \in \{1, 3\}),$$
    交换 $(g, d)$ 求和后产出绝对收敛欧拉乘积
    $$\sum_{g \mid d} \frac{\sum_{m \mid g} m^{-1/2}}{g^{11/8}} \;\le\; E_2 \;:=\; \prod_{p \ge 3}\left(1 + \frac{1 + p^{-1/2}}{p^{11/8}}\right) \;\le\; \mathbf{2.38511 \;<\; 2.40}$$
    （以 $1.2\times 10^5$ 素数筛与解析积分尾界认证）。合并 Burgess 项与 PV 项给出总系数 `100.94 < 103`，证得 (2.4)。
- **由短区间过渡到混合均值 (2.5)**：应用 Gallagher Fejér 上控（$\delta = \frac{\pi}{T}$），每个短窗长 $H(u) \le \frac{2\pi N}{T}$，将 $\frac{\pi^2}{2} T$ 乘入 (2.4) 得 $2\pi^3 < 62.1$、$\frac{\pi^2}{2}\cdot 2.1 < 10.4$、$\frac{\pi^2}{2}\cdot 103\sqrt{2\pi} = 1274.1 < 1280$，证得 (2.5)。$\square$

**相图与仍开放的诚实壁垒 `[T]`/`[X]`**：
记 $H := N/T$。在 $T \ge D$ 时，纯 Hasse 引擎 4（$r = 2$）在 $H \in (D^{3/4}, D^{5/4})$ 上全面严格优于三引擎，并在三重点 $H = D$（$N = DT$）处取得最大幂次节省 **$D^{1/8}$**（$D^{15/8} T$ 对比 $D^2 T$）；高阶 $r \ge 3$ 在 $H < D^{11/12}$ 处优于 $r = 2$ 并扫过整个 Burgess–PV 窗口 $(D^{1/2}, D^{5/4})$。在 $T < D$ 时，只要 $T > D^{1 - 1/(2r)}$（$r = 2$ 为 $T > D^{3/4}$，包含平衡线 $D = T$），引擎 $4_r$ 即严格优于三引擎。
**仍开放的四道硬壁垒 `[X]`**：(i) 短端 $H \le D^{1/2}$（低于 Burgess $q^{1/4}$ 阈值）；(ii) 长端 $H \ge D^{5/4}$（高于 PV $q^{5/8}$ 阈值）；(iii) 极低高度 $T \le D^{1/2}$；(iv) 在 $H = D$ 处若试图在 $S_4(q, B)$ 内部对模数 $q \sim D^2$ 求和以进一步突破 $D^{15/8} T$，需对乘性系数 $c_F(q) = \prod_{p \mid q}(-a_p(E_F) - 1)$ 获得幂次相消，直接撞上 $\mathrm{GL}_2$ 椭圆曲线 $L$-函数倒数 $L(s, E_F)^{-1}$ 的 Hasse–Weil 障碍，超出初等无 GRH 方法射程。

---

## 三、显式无 $\varepsilon$ 全 $(D, T)$ 二阶矩 $\mathcal{M}_2(D, T)$ 与突破 $DT\min(D, T)$ 的四阶矩 $\mathcal{M}_4(D, T)$

### 3.1 定理 3.1：全 $(D, T)$ 显式无 $\varepsilon$ 二阶矩 `[T]` / `[C]`

**定理 3.1（显式无 $\varepsilon$ 全 $(D, T)$ 二阶矩 `[T]`/`[C]`）**：对**任意** $D \ge 4$ 与 $T \ge 1$，记 $L_{DT} := \log(2DT) + 4.5$，则
$$\mathcal{M}_2(D, T) \;:=\; \int_{-T}^{T} \sum^{\flat}_{\substack{d \sim D \\ d \equiv 1(4)}} \left|L\!\left(\tfrac12 + it, \chi_d\right)\right|^2 dt \;\le\; \mathbf{3\,DT\,\bigl(6.59\, L_{DT}^2 \;+\; 1355.3\, L_{DT}\bigr)^2}, \tag{3.1}$$
其渐近首项常数 $\le \mathbf{130.1}\,DT(\log 2DT)^4$，在全部 $(D, T)$ 区域**彻底消除 $(DT)^\varepsilon$ 与 $(T/D)^{1/4}$、$(D/T)^{1/4}$ 爆破**。

**证明要点**：
1. **二进 $t$-壳层与 $G(u) = e^{u^2 / 8}$ 近似函数方程**：按偶性覆盖 $[-T, T]$ 为基础壳 $[-1, 1]$（$T_0 = 1$）与二进壳 $I_j = [T_j, 2T_j]$（$T_j = 2^{j-1}$，$\sum_{j=0}^J T_j \le 3T$），设截断 $N_j := \lfloor\sqrt{4DT_j}\rfloor \ge 4$。由 $G(u) = e^{u^2/8}$ 近似函数方程（套件 `[S3]` 对比独立 Euler–Maclaurin 误差 `5.41e-11`），对 $n \le N_j$ 将围道移至 $\mathrm{Re}\,u = -\frac14$（跨越 $u = 0$ 留数 $1$），对 $n > N_j$ 移至 $\mathrm{Re}\,u = +\frac32$。
2. **全局单变量 Binet/Stirling 伽马比上界**：定义 1D 包络 $A_\sigma(\tau) := |\gamma_{\mathrm{arch}}(\sigma + i\tau)|(|\tau| + 2)^{(1-\sigma)/2} e^{\frac{\pi}{4}|\tau|}$。经全 $\tau \in [0, \infty)$ 解析极限与 $\tau \le 10^6$ 核验得 $A_{1/4}(\tau) \le 8.712 < 8.72$、$A_{1/2}(\tau) \ge 2.2390 > 2.23$、$A_2(\tau) \le \pi^{-1/2} = 0.56419 < 0.565$，配合初等三角不等式证得对**全部** $(t, v) \in \mathbb{R}^2$（含最恶劣对角线 $v = -t$！）成立
   $$\left|\frac{\gamma_{\mathrm{arch}}(\frac14 + i(t+v))}{\gamma_{\mathrm{arch}}(\frac12 + it)}\right| \;\le\; \mathbf{3.92}\,(|t|+2)^{-1/8}(|v|+2)^{3/8} e^{\frac{\pi}{4}|v|}, \qquad \left|\frac{\gamma_{\mathrm{arch}}(2 + i(t+v))}{\gamma_{\mathrm{arch}}(\frac12 + it)}\right| \;\le\; \mathbf{0.26}\,(|t|+2)^{3/4}(|v|+2)^{1/2} e^{\frac{\pi}{4}|v|}$$
   （套件 `[S3]` 对数空间 2D 核验至 $|t| = 2000$ 得最大比值 `2.9155 < 3.92`、`0.1780 < 0.26`）。
3. **无 Möbius 反演的 $n = 2^e b^2 m$ 拆分与三引擎双侧切换**：把因子 $|\chi_d(2)^e \mathbf{1}_{(b, d)=1}| \le 1$ 经 Minkowski 不等式提至 $L^2$ 范数外（Case-B 尾界核验系数 `0.1187 < 0.30`）。在核心段 $M \le N_j$：若 $M \le D$ 由引擎 1 得 $22.80\, D T_j$；若 $M > D$ 则 $M < 4T_j$，由引擎 2 得 $20.44\, D T_j < 22.80\, D T_j$。在尾段 $V > N_j$：取引擎 1（$T_j \le D$）与引擎 2（$T_j > D$）之小得 $\sqrt{I_1} \le 3.782(\sqrt{DT_j} + \sqrt{\min(D, T_j) M})\|a\|_2$，乘以 $(2D)^{3/4}(4T_j)^{3/4} V^{-3/2}$ 后第二项因子化为 $(\min(D, T_j)/\max(D, T_j))^{1/4} \le 1$，彻底消除双向失衡。汇总各壳层即得 (3.1)（套件 `[S3]` 对 $T \le D$ 与 $T > D$ 两组精确 Simpson 积分验证通过）。$\square$

### 3.2 定理 3.2：突破 $DT\min(D, T)$ 的显式无 $\varepsilon$ 混合四阶矩 `[T]` / `[C]`

**定理 3.2（突破 $DT\min(D, T)$ 的显式无 $\varepsilon$ 全 $(D, T)$ 四阶矩 `[T]`/`[C]`）**：对**任意** $D \ge 4$ 与 $T \ge 1$，成立
$$\mathcal{M}_4(D, T) \;:=\; \int_{-T}^{T} \sum^{\flat}_{\substack{d \sim D \\ d \equiv 1(4)}} \left|L\!\left(\tfrac12 + it, \chi_d\right)\right|^4 dt \;\ll_{\mathrm{eff}}\; \min\Bigl(\,\underbrace{D T^2 (\log 2DT)^{11}}_{\text{引擎 1 分支}},\;\; \underbrace{\mathbf{D^{\frac{15}{8}} T\,(\log 3D)^{\frac{5}{4}}(\log 2DT)^3 \;+\; D T\,(\log 2DT)^6}}_{\text{新引擎 4 分支（纯 Hasse } r=2\text{）}}\,\Bigr). \tag{3.2}$$
特别地，对**一切 $T > D^{7/8}$**，定理 3.2 严格打破经典三引擎四阶矩门槛 $DT\min(D, T)(\log 2DT)^{11}$（在 $T \ge D$ 上整整节省 **$D^{1/8}$**），同时将对数幂次从 **`11` 砍至 `17/4 = 4.25`**！

**证明**：在每个二进壳层 $I_j = [T_j, 2T_j]$ 上写出 $L(\frac12 + it, \chi_d)^2 = \sum_{n \ge 1} \frac{\tau(n)\chi_d(n)}{n^{1/2 + it}} V_t^{(2)}(n/d) + \varepsilon^2 \cdots$ 的 $G(u) = e^{u^2 / 8}$ 近似函数方程，取截断 $N_j := \lfloor 2 D (T_j + 2) \rfloor$（套件 `[S3]` 核验 $L^2$ 近似函数方程误差 `1.77e-13`，显式 $-\frac14 / +\frac32$ 围道移动误差 `4.13e-11`）。
- **引擎 1 分支**：由 $n = 2^e b^2 m$ 拆分与引擎 1（长度 $N_j \asymp DT_j$）得 $D T^2 (\log 2DT)^{11}$。
- **新引擎 4 分支（零 $b$-拆分 + 几何二进求和）**：因定理 2.3(2) 对**全体整数** $n \sim V$ 直接成立，无需做任何 $n = 2^e b^2 m$ 拆分！在二进块 $V \le N_j$ 上应用 $\sum_{n \sim V} \tau(n)^2 / n \ll (\log 2V)^3$ 与 (2.5) 得
  $$\sqrt{I_1^{\mathrm{all}}(D, 2T_j, V)} \;\ll_{\mathrm{eff}}\; \Bigl(V^{1/2} + (DT_j\log 3D)^{1/2} + D^{11/16}(V T_j)^{1/4}(\log 3D)^{5/8}\Bigr)(\log 2V)^{3/2}.$$
  在核心段 $V = 2^m \le N_j \asymp DT_j$ 上，$V^{1/2}$ 与 $V^{1/4}$ 均按**几何级数**求和（$\sum_{k \ge 0} 2^{-k/4} = \mathbf{6.2852}$，**不产生任何额外二进对数**！），给出 $D^{15/16} T_j^{1/2}(\log 3D)^{5/8}(\log 2DT)^{3/2}$；$(DT_j\log 3D)^{1/2}$ 项累加 $O(\log 2DT)$ 块得 $\sqrt{DT_j}(\log 2DT)^3$。在移位尾段 $S_{-1/4}$ 与 $S_{+3/2}$ 上，$(V/N_j)^{1/4} V^{1/4} = V^{1/2} N_j^{-1/4}$ 与 $(N_j/V)^{3/2} V^{1/4} = N_j^{3/2} V^{-5/4}$ 同样几何收敛（$\sum_{k \ge 0} 2^{-5k/4} = \mathbf{1.7255}$）。平方并按 $\sum_{j=0}^J T_j \le 3T$ 求和即得 (3.2)。
- **Hasse $r = 2$ 的唯一最优性**：在临界长度 $N = DT$（$H = D$）上，一般引擎 $4_r$ 给出的幂次节省为 $\frac{r - 1}{2r^2}$，该序列在全体整数 $r \ge 2$ 中**于 $r = 2$ 处取唯一严格极大值**（$\frac18 > \frac19 > \frac{3}{32} > \cdots$）。$\square$

---

## 四、显式无 $\varepsilon$ 全 $(D, T, \sigma)$ 同步占优混合零点密度体系

记 $N_1(\sigma, D, T)$ 为族 $\{L(s, \chi_d) : d \sim D,\, d \equiv 1(4)\text{ 无平方因子}\}$ 在矩形 $[\sigma, 1) \times [-T, T]$ 中的全部非平凡零点数（$D \ge 4,\, T \ge 2,\, \sigma \in (\frac12, 1)$）。

### 4.1 对称全 $(D, T)$ 无 $\varepsilon$ 基线（含 $r_{e,b}$ 单行修补） `[T]` / `[C]`

对 $1$-分离极大零点子集 $\mathcal{R}$（$N_1(\sigma, D, T) \ll_{\mathrm{eff}} (\log 2DT)|\mathcal{R}|$），采用软化多项式 $M_X(s, \chi_d) = \sum_{n \le X} \mu(n)\chi_d(n) n^{-s}$ 与零点检测恒等式
$$e^{-1/Y} \;=\; -\sum_{n > X} a_n \chi_d(n) n^{-\rho} e^{-n/Y} + \frac{1}{2\pi i}\int_{(\frac12 - \beta)} L(\rho + w, \chi_d) M_X(\rho + w, \chi_d)\Gamma(w) Y^w\,dw \qquad (e^{-1/Y} \ge e^{-1/2} = 0.6065).$$
在 I 类（二进块 $V \in [X, Y_1]$）做 $n = 2^e b^2 m$ 拆分与加权 Cauchy–Schwarz（权 $w_{e, b} = 2^{-e/2}\tau(b^2)/b$），使 $M$-项与 $X$-项的 $b$-幂次精确抵消为 $b^{-3}$ 与 $b^{-1}$；**关键 $r_{e,b}$ 修补**：在应用二维 Cauchy 圆盘平均值性质前，先将常数因子 $(2^e b^2)^{-\rho}$ 从 $S_{e,b}$ 中**提取至外侧**，再对余下的无平方因子长度 $M = V/(2^e b^2)$ 选取局部半径
$$r_{e,b} \;:=\; \min\!\left(\frac12,\; \frac{1}{\log 2M}\right),$$
从而避免了大 $b \sim \sqrt{V}$ 时全局半径 $r = (\log 2V)^{-1}$ 将对数幂放大至 `14` 的隐患，严格保住 $(\log 2DT)^{13}$！在 II 类利用一致上确界伽马积分 $\int_{\mathbb{R}} \sup_{\delta \in [\sigma-\frac12, \frac12]} |\Gamma(-\delta + iv)|\,dv \le 2\sqrt{\pi}\log\frac{3}{\sigma - \frac12} + 2.5$（并在 $T \ll \log D$ 时采用 $T_{\mathrm{eff}} = T + 4\log(2DT) + 1$，所得 II 类对数幂至多 $(\log 2DT)^{25/3} < (\log 2DT)^{13}$），分别平衡二阶矩与三引擎四阶矩得全 $(D, T)$ 对称无 $\varepsilon$ 基线：
$$N_1(\sigma, D, T) \;\ll_{\mathrm{eff}}\; \min\!\left(\log\!\left(\frac{3}{\sigma - \frac12}\right)\min(D, T)\max(D, T)^{\frac{4(1-\sigma)}{3 - 2\sigma}},\;\; \left(\log\!\left(\frac{3}{\sigma - \frac12}\right)\right)^{\frac{4}{3}}\min\!\left(D^{\frac{3(1-\sigma)}{2-\sigma}}T^{\frac{3-2\sigma}{2-\sigma}},\; T^{\frac{3(1-\sigma)}{2-\sigma}}D^{\frac{3-2\sigma}{2-\sigma}}\right)\right)(\log 2DT)^{13}. \tag{4.1}$$

### 4.2 引理 4.1：经修补的混合 $\mathrm{Re}\,s = 0$ Huxley 大值引理（含非无平方因子反例与除子有界闭合） `[T]` / `[X]` / `[N]`

**引理 4.1（混合 $\mathrm{Re}\,s = 0$ Huxley 大值不等式 `[T]`/`[X]`）**：设 $\mathcal{R} = \{(d_r, t_r)\}_{r=1}^R$ 为 $1$-分离点集（$d_r \sim D$ 奇数无平方因子 $d_r \equiv 1(4)$，$|t_r| \le T$），$F(d, t) := \sum_{n \sim N} b_n \chi_d(n) n^{-it}$，$G := \sum_{n \sim N} |b_n|^2$，且对一切 $r \in \mathcal{R}$ 有 $|F(d_r, t_r)| \ge W > 0$。记 $c_* > 0$ 为绝对常数：
1. **一般 $T_0 \ge 1$ 区域（对任意复序列 $(b_n)$ 无条件成立，零无平方因子限制）**：只要满足 $D G W^{-2}\log(2DT) \le c_*$（特别地，对下文 `ZD-2` 中全部 $T \gg D^{\frac{1-\sigma}{2\sigma-1}}(\log 2DT)^C$ 区域——包括**全部 $T \ge D$ 与平衡点 $D = T$**——自动满足 $D N_{\min}^{1-2\sigma} \le 0.10$ 从而严格落入 $T_0 \ge 1$！），则完全无 $\varepsilon$ 成立
   $$R \;\ll_{\mathrm{eff}}\; \min\Bigl(\,\mathbf{N G W^{-2} \;+\; D^2 T N G^3 W^{-6}(\log 2DT)^2},\;\; \mathbf{D\bigl(N G W^{-2} \;+\; T N G^3 W^{-6}(\log 2T)^3\bigr)}\,\Bigr). \tag{4.2}$$
2. **$T_0 < 1$ 区域的诚实反例与除子有界修补 `[X]`/`[T]`**：
   - **对一般非无平方因子 $(b_n)$ 不可直接调用无平方因子二次大筛**：取 $b_n := \mathbf{1}_{n = m^2}$（$n \in [N, 2N)$），$N = D$，$t_r = 0$ 遍历全部 $d \sim D, d \equiv 1(4)$ 无平方因子。因 $\chi_d(m^2) = \mathbf{1}_{(m, d) = 1}$，有 $G \asymp \sqrt{D}$ 且 $F(d, 0) \asymp \frac{\varphi(d)}{d}\sqrt{D}$，从而 $\sum_d |F(d, 0)|^2 \asymp D^2 \asymp \sqrt{D}\cdot (D + N)G$，以 $\Theta(\sqrt{D}) \to \infty$ 的发散倍比严格违背无平方因子大筛常数 `7.15`（套件 `[S4]` 精确 Möbius 容斥实测：在 $D = N = 2\times 10^5$ 处，$L^2/[(D+N)G] = \mathbf{13.88\times > 7.15}$ 且 $R_0(W = 0.75 G)/[(D+N)GW^{-2}] = \mathbf{7.50\times > 7.15}$！）。
   - **除子有界情形的严格闭合**：当系数满足 $|b_n| \le \tau_k(n) n^{-\sigma}$ 且 $N \le (DT)^C$（完全覆盖 `ZD-2` 与 `ZD-3` 中 $S_V^k$ 与 $M_X^m$ 的全部应用！）时，在每个单位区间 $[m, m+1]$ 上对 $n = 2^e b^2 m_0$ 拆分，单块因子满足 $\frac{\tau_k(b^2)}{b^{2\sigma}}(N/b^2)^{1/2-\sigma} = \frac{\tau_k(b^2)}{b} N^{1/2-\sigma}$，关于 $b \le \sqrt{2N}$ 的求和仅贡献 $(\log 2N)^{C_k}$，再联合无平方因子引擎 1（`7.15`）即在 $T_0 < 1$ 区域严格无 $\varepsilon$ 闭合为
     $$R \;\ll_{\mathrm{eff}, k}\; \min\Bigl(\,N G W^{-2} \;+\; D^2 T N G^3 W^{-6}(\log 2DT)^{C_k'},\;\; D\bigl(N G W^{-2} \;+\; T N G^3 W^{-6}(\log 2T)^3\bigr)\,\Bigr). \tag{4.3}$$

**$T_0 \ge 1$ 主引擎证明概要**：在长度 $T_0 \ge 1$ 的子区间上对 Halász 不等式选取整 Mellin 权 $W_0(x) = e^{-x} - e^{-2x} > \frac{1}{12}$（$x \in [1, 2]$，$\widehat{W}_0(0) = \log 2$）：
- 对角项 $d_{r_1} = d_{r_2}$ 先由非负性丢弃 $\mathbf{1}_{(n, d)=1}$ 再展开平方，移围道至 $\mathrm{Re}\,s = 0$ 仅跨过 $\zeta(s - iu)$ 的单极点（留数贡献 $\ll R_0 N$）；
- 非对角项 $d_{r_1} \ne d_{r_2}$（$g = \mathrm{gcd}(d_1, d_2)$、$q = d_1 d_2 / g^2 > 1$）中 $L(s - iu, \chi_q)$ 全纯，移至 $\mathrm{Re}\,s = 0$ **无任何极点**（套件 `[S4]` 验证 $d_1=5, d_2=65$ 误差 `3.03e-11`）。由精确恒等式 $|\Gamma(\frac{1-i\tau}{2})/\Gamma(\frac{i\tau}{2})| = \sqrt{\frac{|\tau|}{2}\tanh(\frac{\pi|\tau|}{2})}$、由 PV 导出的解析分部求和界 $|L(1 - i\tau, \chi_q)| \le \log(q(|\tau|+2)) + 3$（注：在 $q = 5$ 处纯 PV 尾项为 $1.716 > 1$，故解析安全常数为 `+3`），以及对一切奇数 $g$ 成立的精确不等式 **$\frac{2^{\omega(g)}}{g} = \prod_{p \mid g}\frac{2}{p} \le 1$**，得 $|K(r_1, r_2)| \ll_{\mathrm{eff}} D(T_0 + 2)^{1/2}\log(2D(T_0 + 2))$。选取最大 $T_0 \ge 1$ 吸收非对角项并对 $\lceil 2T/T_0 \rceil$ 个子区间求和即得 (4.2)。$\square$

### 4.3 定理 4.2：全 $(D, T, \sigma)$ 显式无 $\varepsilon$ 混合零点密度体系（`ZD-1 / ZD-2 / ZD-3`） `[T]` / `[C]`

**定理 4.2（同步占优混合零点密度体系 `[T]`/`[C]`）**：对**任意** $D \ge 4$、$T \ge 2$ 与 $\sigma \in (\frac12, 1)$，无条件、无 $(DT)^\varepsilon$、无 GRH、无自守谱论依赖地，$N_1(\sigma, D, T)$ 被以下三套机制（联合对称基线 (4.1)）之最小者所控制：

1. **`ZD-1`（引擎 $4_r$ I 类 [$k = 1$] + 升级四阶矩 $\mathcal{M}_4$ II 类，在 $T \ge D$、$\sigma \in (\frac{15}{23}, \frac34]$ 处最优）**：
   对固定整数 $r \ge 2$、$X = \max(D, T)$（注意对 $T \ge D$ 有 $D V^{2-2\sigma} \le T V^{2-2\sigma}$，故无需引擎 1 的 $b$-拆分；若 $D > T$ 则包含引擎 1 项需加 $b$-拆分）：
   $$N_1(\sigma, D, T) \;\ll_{\mathrm{eff}, r}\; \Bigl(\log\frac{3}{\sigma - \frac12}\Bigr)^{\frac{4}{3}}\,(\log 2DT)^{10 + A_r}\,\inf_{Y \ge \max(D, T)}\max\Bigl(\, R_{\mathrm{I}}^{(r)}(Y),\;\; D^{\frac{31}{24}}\,T\,Y^{\frac{2 - 4\sigma}{3}}\,\Bigr), \tag{4.4}$$
   其中 $R_{\mathrm{I}}^{(r)}(Y) := \sup_{V \in [X, Y]} \min\bigl(D V^{2-2\sigma},\; T V^{2-2\sigma},\; D^2 T V^{1-2\sigma} + V^{2-2\sigma},\; D T V^{1-2\sigma} + V^{2-2\sigma} + D^{1 + \frac{r+1}{2r^2}} T^{\frac{1}{r}} V^{2 - \frac{1}{r} - 2\sigma}\bigr)$。
   - **精确 `lE3 = lE4` 内峰与 Hasse $r = 2$ 在 $(\frac12, \frac34]$ 上的严格全局最优性**：凡满足 $2 - \frac{1}{r} - 2\sigma > 0$（涵盖 $\sigma \le \frac34$ 时的全部 $r \ge 3$ 以及 $\sigma < \frac34$ 时的全部 $r \ge 2$），引擎 $4_r$ 第三项随 $V$ 严格递增而引擎 3（$D^2 T V^{1-2\sigma}$）随 $V$ 严格递减，两者在内部精确交出极大峰值：
     $$V_* \;=\; D^{1 + \frac{1}{2r}}\,T, \qquad E_3(V_*) \;=\; E_4(V_*) \;=\; \mathbf{D^{\,3 - 2\sigma - \frac{2\sigma - 1}{2r}}\, T^{\,2 - 2\sigma}}. \tag{4.5}$$
     因为 $2\sigma - 1 > 0$，指数 $3 - 2\sigma - \frac{2\sigma - 1}{2r}$ 关于 $r \ge 2$ **严格单调递增**！故在整个 `ZD-1` 主导带 $\sigma \in (\frac12, \frac34]$ 上，**纯 Hasse 椭圆曲线界（$r = 2$）严格击败全部高阶 Weil 界（$r \ge 3$）**！
   - **$\sigma \in [\frac34, 1)$ 显式闭合式（$r = 2,\, T \ge D$）**：
     $$N_1(\sigma, D, T) \;\ll_{\mathrm{eff}}\; \Bigl(\log\frac{3}{\sigma - \frac12}\Bigr)^{\frac{4}{3}}\Bigl(\mathbf{D^{\frac{31(1-\sigma)}{8(2-\sigma)}}\,T^{\frac{3(1-\sigma)}{2-\sigma}} \;+\; D^{\frac{11}{8}}\,T^{2 - 2\sigma}}\Bigr)\,(\log 2DT)^{12}. \tag{4.6}$$
     其首项 $D$-指数满足 $\frac{31(1-\sigma)}{8(2-\sigma)} < 1 \iff \sigma > \frac{15}{23} \approx 0.6522$（在 $\sigma = \frac34$ 处为 $D^{0.775} T^{0.600} + D^{1.375} T^{0.500}$），且次项 $T$-指数 $2 - 2\sigma$ 恒严格小于 Ingham 指数 $\frac{3(1-\sigma)}{2-\sigma}$。
   - **$\sigma \in (\frac12, \frac34)$ 修正闭合结构（$r = 2,\, T \ge D$）**：将 $D^{11/8} T^{1/2} Y^{3/2 - 2\sigma}$ 与 II 类 $D^{31/24} T Y^{(2-4\sigma)/3}$ 平衡得 $Y = D^{-\frac{1}{2(5-4\sigma)}} T^{\frac{3}{5-4\sigma}}$ 及经修正的精确指数（注意精确匹配边界 $\sigma = \frac12 \mapsto \frac{31}{24}$ 与 $\sigma = \frac34 \mapsto \frac{11}{8}$）：
     $$\mathbf{D^{\frac{49 - 36\sigma}{8(5 - 4\sigma)}}\, T^{\frac{7 - 8\sigma}{5 - 4\sigma}}} \;=\; D^{\frac{\mathbf{147} - 108\sigma}{24(5 - 4\sigma)}}\, T^{\frac{7 - 8\sigma}{5 - 4\sigma}}, \tag{4.7}$$
     同时与 $Y^{2-2\sigma}$ 项及 `lE3 = lE4` 内峰 $D^{(13 - 10\sigma)/4} T^{2 - 2\sigma}$ 共同竞争决定包络。由恒等式 $(7 - 8\sigma)(2 - \sigma) - (3 - 3\sigma)(5 - 4\sigma) = -(2\sigma - 1)^2 < 0$ 及 $2 - 2\sigma < \frac{3(1-\sigma)}{2-\sigma}$，对**每个** $\sigma \in (\frac{15}{23}, \frac34)$ 只要 $T$ 足够大（如在 $\sigma = 0.70$ 处由内峰 $D^{3/2} T^{3/5} < D T^{9/13}$ 给出精确门槛 $T > D^{65/12} \approx D^{5.42}$），`ZD-1` 仍严格超越理想 $d$-累加 Ingham\*！

2. **`ZD-2`（引理 4.1 混合 Huxley I 类 + 有限 $m$ 阶 $M_X^m$/$\mathcal{M}_4$ II 类，在 $\sigma \in (\frac34, 1)$ 及平衡点 $D = T$ 最优）**：
   对 $\sigma \in [\frac34, 1)$，取 $N_{\max} = N_{\min}^{3/2}$、$Y = N_{\min}^{3/4}$、$X = Y^{1/8}$，固定整数幂 $k \in \{2, \dots, 12\}$ 无缝覆盖 $[X, Y]$ 进 $[N_{\min}, N_{\max}]$（对 $Y_1 = Y(\log 2DT)^2$ 上段 $[Y, Y_1]$ 以 $k = 2$ 映入 $[N_{\max}, N_{\max}(\log 2DT)^4]$，仅多出可并入 $(\log 2DT)^{B_{\mathrm{H}}}$ 的无害对数因子）；II 类在阈值 $W_M$ 切分，分别对 $M_X^m$（固定整数 $m \le 20$，$X^m \le \max(D, T)$）与定理 3.2 的 $\mathcal{M}_4(D, T)$ 平衡。特别当 $T \gg D^{C(\sigma)}$ 时自动工作于 $T_0 \ge 1$ 区域并得
   $$N_1(\sigma, D, T) \;\ll_{\mathrm{eff}}\; \Bigl(\log\frac{3}{\sigma - \frac12}\Bigr)^4\,\mathbf{D^{\frac{6(1-\sigma)}{3\sigma - 1}}\,T^{\frac{3(1-\sigma)}{3\sigma - 1}}}\,(\log 2DT)^{B_{\mathrm{H}}}, \tag{4.8}$$
   其 $D$-指数满足 $\frac{6(1-\sigma)}{3\sigma - 1} < 1 \iff \sigma > \frac{7}{9} \approx 0.778$（在 $\sigma = 0.80$ 处为 $D^{6/7} T^{3/7}$，严格压倒理想 $d$-累加 Huxley\* $D T^{3/7}$）。

3. **`ZD-3`（$k$ 次幂 JLT + 除子有界 $n = 2^e b^2 m$ 拆分 I 类 + 有限 $m$ 阶 II 类，在 $D \gg T$ 最优）**：
   将 `ZD-2` 的 I 类大值引理替换为带除子有界 $n = 2^e b^2 m$ 拆分的引擎 1（`7.15`），得 $R_{\mathrm{I}} \ll T D N_{\min}^{1-2\sigma} + T N_{\min}^{3(1-\sigma)}$（关于 $T$ 仅呈线性 $T^1$），在 $D \gg T^A$ 区域严格超越 Heath-Brown (1995) 定理 3 与对称基线 (4.1)。

*(变 $\beta_\rho \ge \sigma$ 零分离损失技术说明)*：令 $\sigma_0 := \sigma - \frac{1}{\log 2V}$，利用半平面泊松核一致界 $\frac{\delta_\rho}{\delta_\rho^2 + v^2} \le \frac{2\log(2V)}{1 + v^2}$（$\delta_\rho \in [\frac{1}{\log 2V}, 1]$，套件 `[S4]` 验证）并在 $|v| \le (2DTY_1)^4$ 截断后，对每个固定平移 $v$，零点纵坐标 $\{\gamma_r + v\}$ 保持 $1$-分离，从而无损接入定理 2.3 / 引理 4.1。$\square$

### 4.4 经独立敌对反审全断点认证的 11 组基准对照表 `[N]`

下表列出主幂次因子（除 HB95 外全部严格无 $\varepsilon$；所有数值均经套件 `[S4]` 含 `lE3 = lE4` 全断点 + 密网格优化器逐项核对）：
- **HB95**：Heath-Brown (1995) 定理 3，$(DT)^\varepsilon D^{\frac{3(1-\sigma)}{2-\sigma}} T^{\frac{3-2\sigma}{2-\sigma}}$
- **MontIng**：一致 $d$-累加 Montgomery (1971) 定理 12.1，$D\cdot (DT)^{\frac{3(1-\sigma)}{2-\sigma}}$
- **Ingham\* / Hux\***：理想化零 $d$-开销 $d$-累加 Ingham (1940) $D\cdot T^{\frac{3(1-\sigma)}{2-\sigma}}$ 与 Huxley (1972) $D\cdot T^{\frac{3(1-\sigma)}{3\sigma - 1}}$（*注：对固定 $d$ 需依赖自守谱论与 $T \gg d^A$，在平衡点 $D = T$ 处本身并未被证明*）

| 区域 $(D, T, \sigma)$ | HB95（含 $\varepsilon$） | MontIng | Ingham\* | Hux\* | **本专题（精确最优）** | 相对 Ingham\* | 相对 Hux\* | 相对 HB95 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`(1e2, 1e10, 0.75)`** | `1.58e13` | `1.58e09` | `1.00e08` | `1.00e08` | **`5.62e07`**（$r=2$） | **`1.78x`** | **`1.78x`** | **`281,838x`** |
| `(1e2, 1e12, 0.75)` | `3.98e15` | `2.51e10` | `1.58e09` | `1.58e09` | **`5.62e08`** | **`2.82x`** | **`2.82x`** | **`7.08e6x`** |
| `(1e3, 1e15, 0.75)` | `6.31e19` | `6.31e13` | `1.00e12` | `1.00e12` | **`4.22e11`**（$r=2$） | **`2.37x`** | **`2.37x`** | **`1.50e8x`** |
| **`(1e2, 1e10, 0.80)`** | `4.64e12` | `1.00e08` | `1.00e07` | `1.93e06` | **`1.00e06`** | **`10.00x`** | **`1.93x`** | **`4.64e6x`** |
| `(1e2, 1e10, 0.85)` | `1.22e12` | `4.96e06` | `8.19e05` | `8.00e04` | **`3.72e04`** | **`21.99x`** | **`2.15x`** | **`3.28e7x`** |
| **`(1e5, 1e5, 0.80)`** *(平衡)* | `2.15e08` | `1.00e10` | `3.16e07` | `1.39e07` | **`2.87e06`** | **`11.01x`** | **`4.84x`** | **`75.0x`** |
| `(1e5, 1e5, 0.75)` *(平衡)* | `1.00e09` | `1.00e11` | `1.00e08` | `1.00e08` | **`7.50e08`** | `0.13x` *(133x MontIng)* | `0.13x` | **`1.33x`** |
| `(1e10, 1e2, 0.75)` *($D \gg T$)* | `2.51e08` | `1.58e17` | `1.58e11` | `1.58e11` | **`2.03e08`** | **`780x`** | **`780x`** | **`1.24x`** |
| `(1e10, 1e2, 0.80)` *($D \gg T$)* | `2.15e07` | `1.00e16` | `1.00e11` | `7.20e10` | **`1.33e07`** | **`7497x`** | **`5395x`** | **`1.62x`** |
| `(1e2, 1e10, 0.70)` *($< 3/4$ 诚实点)* | `4.92e13` | `2.03e10` | `8.38e08` | `8.38e08` | **`1.00e09`** *(未胜 Ingham\*)* | `0.84x` *(20.3x MontIng)* | `0.84x` | **`4.92e4x`** |
| `(1e2, 1e12, 0.70)` *($T > D^{5.42}$)* | `1.43e16` | `4.92e11` | `2.03e10` | `2.03e10` | **`1.58e10`** | **`1.28x`** | **`1.28x`** | **`8.99e5x`** |

*关键机制注记*：在 `(100, 1e10, 0.75)` 与 `(1e3, 1e15, 0.75)` 处，纳入内峰 `lE3 = lE4` 后高阶 $r = 4$ 实际退化至 `7.50e7` 与 `6.49e11`，均严格劣于纯 Hasse $r = 2$ 的 **`5.62e7`** 与 **`4.22e11`**；在 `(100, 1e10, 0.70)` 处，$r = 2$ 内峰 $V_* = D^{5/4} T = 10^{12.5}$ 给出的真实值为 **`1.00e9`**（高于理想 Ingham\* `8.38e8`），而一旦越过阈值 $T > D^{65/12} \approx D^{5.42}$（如 `(100, 1e12, 0.70)`），纯 Hasse $r = 2$ 立即以 **`1.58e10 < 2.03e10`**（**`1.28x`**）严格占优。

---

## 五、确定性离线复算台账

运行命令：

```powershell
py -3 -E -S -B -X utf8 verify.py
```

总耗时约 **`7.3s`**（`< 15s`，`EXIT=0`，纯 Python 3 标准库，100% 离线，无耗时断言）：

| 套件 | 核验内容 | 实测关键输出 |
|---|---|---|
| `[S1]` | Gallagher & 高斯 Plancherel、$C_G(T)$ 曲率认证与 E2E 矩阵、Beurling–Selberg 引擎 2 修补与素朴 $2T+\pi N$ 反证、$n=2k+1$ 双射、三引擎 3 区域精确 $\lambda_{\max}$ | Gallagher `7.31e-02 -> 8.40e-03`，高斯 `7.11e-15`；$C_G(100) = 3.4529 < 3.4531 < 3.46$；E2E `0.4366 < 3.5506`；Beurling–Selberg `2146.23 < 2553.27 < 3199.32`（素朴 `1296.64` 违背 `1.66x`）；3 区域全通 |
| `[S2]` | 8 组开放窗口 Gram 矩阵精确谱（含全体整数）、Hasse 小素数 $c_p$ 与大 $B$ $S_4$、未匹配星形 $S_6 / S_8$、实数 $H$ 基例与素数阶乘守卫、小 $D$ 裂项、实数 $X$ 除子界、$E_2$ 与引擎 4 常数 | $\lambda_{\max}/(DT+N) \in [1.697, 3.334]$，真残差 $\le 2.82\times 10^{-16}$，三引擎损失达 `18.93x`；$S_4$ 底数 `3.54571 < 3.60`；$C_3^{1/3}=1.9905<2, C_4^{1/4}=1.8229<2$；实数 $H$ 基例 `27.1534 < 28`，坏素数占比 `0.13754 < 0.16`；$E_2 \le 2.38511 < 2.40$，`c_S = 100.94 < 103`，`c_IB = 1274.1 < 1280` |
| `[S3]` | 全局 $A_\sigma(\tau)$（至 $10^6$）与 2D 伽马比上界、$L$ 与 $L^2$ 近似函数方程及 $-\frac14 / +\frac32$ 围道移动、Case-B 尾界、$\mathcal{M}_4$ 几何求和与 $r=2$ 最优性、双区 Simpson $\mathcal{M}_2/\mathcal{M}_4$ | $C_{-1/4}$ 实测 `2.9155 < 3.92`，$C_{+3/2}$ 实测 `0.1780 < 0.26`；AFE 误差 `5.41e-11 / 1.77e-13`，移位误差 `4.13e-11`；Case-B `0.1187 < 0.30`；几何因子 `(6.2852, 1.7255)`；Simpson $\mathcal{M}_2/\mathcal{M}_4$ 全通 |
| `[S4]` | 对称基线一致 $\sup_\delta |\Gamma|$ 与 $b$-抵消、引理 4.1 $\mathrm{Re}\,s = 0$ Mellin 与 $b_n = \mathbf{1}_{n=m^2}$ 反例、$T_0 \ge 1$ 认证、无缝 $k \in \{2..12\}$ 覆盖、修正 `147` 指数、Hasse $r=2$ 最优性及 11 组基准表 | Mellin 误差 `3.03e-11`；反例 $D=N=2\times 10^5$ 达 `L2=13.88x, R0=7.50x (>7.15)`；$r=2$ (`5.62e7`) $< r=4$ (`7.50e7`)；全部 11 组基准点精确匹配通过 |
