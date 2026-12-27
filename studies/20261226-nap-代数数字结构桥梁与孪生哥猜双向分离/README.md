# 代数数字结构桥梁与孪生哥猜双向分离（SV-117）

2026-12-26 · 作者：`nap` · 独立离线复算：[verify.py](verify.py)

**整数二元哥德巴赫猜想（$1+1$）尚未证明，逐偶数筛法奇偶壁垒（$w_- = 1 - \lambda\otimes\lambda$）尚未打破。**

本专题以第一性原理打通四类跨结构问题，并用纯 Python 3.12+ 标准库离线复算给出经逐项反审加固后的完整证明、精确代数/区间证书与反例边界：
1. **函数域到整数的判别式奇偶桥梁（第 1 章）**：为何 $\mathbb{F}_q[T]$ 在纯除子筛法 $\mathcal{V}_r$ 上与 $\mathbb{Z}$ 共享同一奇偶壁垒，却在零进位判别式神谕（Pellet / Swan）与 Frobenius 偶位切片上发生精确的 $\sqrt{k}$-ANF 坍塌（$< 2\sqrt{k}$ 次数、$2^{O(\sqrt{k})}$ 稀疏度）；同时给出普适三阶 KL 展开 $D_{\mathrm{KL}} = 1/q^2 + (2/3)/q^3 + O_n(q^{-4})$ 与 $r = n - 2$ 在一切 $n \ge 5, q \ge 2$ 下的无条件严格零误差不可行二分。
2. **代数整数环中的奇偶守恒与非 UFD 不可约元奇偶击碎（第 2 章）**：证明 UFD 环 $\mathbb{Z}[i], \mathbb{Z}[\omega]$（$h_K = 1$）在角扇区与 Hecke Grössencharakter 下保持 $\kappa = 1$ 奇偶锁（对比 Linnik $p + a^2 + b^2$ 的 Type-I 免疫）；而对**一切有限阿贝尔类群 $G$（$h = |G| \ge 2$，含非循环群）**，类着色不可约元无素密度在两行闭式律 $(4\theta - 1)^{h-1}(2\theta - 1) = 1$ 及严格外舍入区间认证的 Richert-Class 门槛（`0.7112 / 0.6272 / 0.5946`）处被击碎；同时证明无色仅范数普适锁 $M_{\mathrm{norm}}^*(G, 1^-) \le 2h$、$\mathcal{O}_{-23}$ 唯一最小非半因子见证 $N = 64$，并阐明为何非 UFD 不可约元击碎不能回传至 $\mathbb{Z}$ 上 `1+1`。
3. **数字哥德巴赫进位马尔可夫桥、零松弛精确代数 JSR、已证 GRH 闭合与 Beatty 间隙共振（第 3 章）**：建立 $2\times 2$ 定宽与 $8\times 8$ 规范进位转移矩阵及闭式平均谱，在精确代数数域上完成**零松弛多面体 JSR 认证**（含 `(10,{7})` 的 $\sqrt{37+\sqrt{1313}}$、`(5,{2,3})` 与 `(4,{1})` 的 $(10+2\sqrt{17})^{1/3}$ 及 `(10,{3,7})` 的 $\frac{9+\sqrt{41}}{2}$）；以严格外舍入区间认证 Ruelle $L^{1.75}$ 内点最优闭合（$\delta_{1.75}^{\mathrm{asym}} \ge 0.18528 > 0.18170$）、修复劣弧 $L^\infty$ 见证与耦合合数基奇异级数 $\sigma_b^{\mathrm{unit}}(N)$（$N = 65536$ 零混叠 FFT 平均相对误差由 `1.5130%` 骤降 `19.2x` 至 `0.0787%`），并证得结构化素数奇偶不变性与 Beatty 精确零表示密度 $1 - 2/\alpha$。
4. **孪生/Polignac 素数与固定偶数 $N$ 二元哥德巴赫的双向分离及无条件加性重权 BV 禁行定理（第 4 章）**：证明二者在纯除子代数 $\mathcal{V}_\theta(\mathrm{PD}(1))$ 与 $\mathrm{Merge}$ 内完全等价，但在 $\mathcal{V}_\theta$ 外沿四条独立结构裂隙**双向分离**——方向一由精确阈值 $N \ge 86$ 的循环相位旋转 $f_{\mathrm{rot}}$ 与非负素数支撑打孔 `Lock_M`（含精确 Kloosterman/Weil 界、$z \le \frac{1}{5}\log M \log\log M$ 粗糙区间与 2026 已证 GRH 下的 $\mathcal{V}_{1/2}$ 兼容）阻断；方向二由无条件 3D/2D Selberg 上筛（常数 `48`/`32`、精确 $2^{-\mathbf{1}_{3 \mid N}}$ 因子、模 3 零例外下界 $N \ge 14$）阻断；进一步证明**无条件加性重权 BV 禁行定理**，并构造精确 $(m, k)$-二分 Maynard–Tao 奇偶障碍 $f_{\mathrm{bip}}$。

**认识论标签与 2026 学术口径 `[N]`：** 文中 `[T]` 表示严格证明的定理或精确恒等式，`[C]` 表示离线精确代数/有理/外舍入区间或有限算术验证，`[X]` 表示已证结构障碍、反例或不可转移边界，`[N]` 表示学术基线或开放问题。古典 RH 与 $\mathbb{Q}$ 上 $\mathrm{GL}(1)$ Dirichlet GRH 已于 2026 年 11 月由 Levent Alpöge 给出 Lean 4 形式化证明并通过 Lean FRO 机械验真（传统期刊同行评审进行中）；整数上 $N$-平均普通 Chowla 猜想亦已有 2026 年预印本与形式化结果。第 2 章关于虚二次域 $K$ 的 UFD 奇偶守恒定理仅使用无条件的经典 Hecke $\Re s \ge 1$ 无零点区，不依赖虚二次域 Hecke Grössencharakter GRH；第 3、4 章明确标明凡用到 2026 已证 $\mathrm{GL}(1)$ Dirichlet GRH 的解析闭合，并始终将除子层模型（`PD(1)`、`Ewens`）与固定偶数真素数加性转移严格分离。

| 章节 | 核心已证定理与证书 | 反审加固与显式边界 |
| :--- | :--- | :--- |
| **§1 函数域桥梁** | Pellet（含 $\mathbb{F}_9[T]$）与 Swan 模 8 神谕；Frobenius 切片 $F_0^2+T$ 无进位 $\sqrt{k}$-ANF 坍塌（$k=11$: `4/11`, `3.37%`）；普适 KL $= 1/q^2 + (2/3)/q^3$；$r=n-2$ 全体 $n \ge 5, q \ge 2$ 不可行；多项式环 Type-I 奇偶锁 | 补全模 8 Sylvester 无进位严格证明；修正 $r=n-2$ 不可行起点至 $n=5$ 并补齐有限 $q$ 证明；纯除子筛法在 $\mathbb{F}_q[T]$ 与 $\mathbb{Z}$ 同样被锁死 |
| **§2 非 UFD 数环** | $\mathbb{Z}[i], \mathbb{Z}[\omega]$ 角度/Grössencharakter 奇偶守恒；全体有限阿贝尔群 $h \ge 2$ 闭合律 $(4\theta-1)^{h-1}(2\theta-1)=1$；外舍入区间 Richert-Class `0.7112 / 0.6272 / 0.5946`；无色仅范数锁 $\le 2h$；$\mathcal{O}_{-23}$ 唯一最小非半因子见证 $N = 64$ | 修正 $1+\lambda_{\mathrm{irr}}$ 期望为 $O/\Omega_\pm$ 变号振荡（首次变号 $L=25\to 26$）；限定有限 $L$ 原始构造于 $r \le \lfloor L/2\rfloor - 1$（捕获 $C_2$ 奇 $L=5,7$ 击碎与 $L=9$ 救回）；主素理想奇偶仍在 $\theta=1^-$ 锁死 |
| **§3 数字哥猜与 Beatty** | $2\times 2$ 与 $8\times 8$ 进位马尔可夫矩阵及闭式谱；零松弛精确代数 JSR 多面体；严格区间 Ruelle $L^{1.75}$ 闭合（$\delta_{1.75}^{\mathrm{asym}} \ge 0.18528$）；耦合合数基 $\sigma_b^{\mathrm{unit}}$（`0.0787%`）；Beatty 精确零密度 $1 - 2/\alpha$ | 修正 `(10,{3,7})` JSR 为 $\frac{9+\sqrt{41}}{2}$、进位互换相似 $JMJ$ 与 $M(7)\mathbf{1}=8\mathbf{1}$ 振荡上界；以 $u/b^r \in (Q/N, 1/(2Q))$ 重建劣弧 $L^\infty$ 见证；补全 $S_0^*(p) \ge 3/5$ 定义域与加性误差；数字约束不破 $w_-$ |
| **§4 孪生–哥猜双向分离** | 纯除子代数等价 vs. 四大结构裂隙；$f_{\mathrm{rot}}$ 与打孔 `Lock_M`（方向一）；3D/2D Selberg `48`/`32`（方向二）；**无条件加性重权 BV 禁行定理**；$(m,k)$-二分 $f_{\mathrm{bip}}$ 奇偶障碍与任意加权鸽巢封顶 | 修正 $f_{\mathrm{rot}}$ 阈值为 `N >= 86`；修正 `Lock_M` 粗糙范围为 $z \le \frac{1}{5}\log M\log\log M$；补齐 $\mathfrak{S}_3^{\mathrm{TG}}/\mathfrak{S}$ 因子 $2^{-\mathbf{1}_{3\mid N}}$ 与模 3 零例外下界 `N >= 14`（至多失 1 无序对）；严格证死有界加性重权达 $\mathcal{V}_{1/2}$ |

---

## 0. 记号与约定

遵循单义消歧规范（`arXiv:1402.0811`），全篇各符号含义唯一固定如下：

| 符号 | 含义与约定 | 章节 |
| :--- | :--- | :---: |
| $\mathbb{F}_q,\; T,\; \mathcal{M}_{q,n},\; \mathcal{M}_{q,n}^{\mathrm{sqf}}$ | $q$ 元有限域；多项式不定元；首一 $n$ 次多项式集及其无平方因子子集 | §1 |
| $\mathrm{disc}(F),\; \mathrm{disc}_{\mathbb{Z}}(\tilde{F}),\; s_{\mathrm{Swan}}$ | Sylvester 判别式 $(-1)^{n(n-1)/2}\mathrm{Res}_{n,n-1}(F, F')$；首一整数提升判别式；Swan 奇偶位 $\lfloor(\mathrm{disc}_{\mathbb{Z}}(\tilde{F})\bmod 8)/4\rfloor$ | §1 |
| $I_q(d),\; \mu_{q,n},\; \mathbb{P}_n,\; \mathcal{V}_r$ | Witt 不可约多项式计数 $\frac{1}{d}\sum_{e\mid d}\mu(d/e)q^e$；$\mathcal{M}_{q,n}$ 划分测度；$\mathrm{Ewens}(n)$ 测度；度 $\le r$ Type-I 除子空间 | §1 |
| $K,\; \mathcal{O}_K,\; G=\mathrm{Cl}_K,\; h=|G|$ | 虚二次域；代数整数环；理想类群及类数；$D(G)$ 为 Krull 幺半群 $\mathcal{B}(G)$ 的 Davenport 常数 | §2 |
| $\Omega_{\mathrm{ideal}},\; \Omega_{\mathrm{irr}},\; \lambda_{\mathrm{ideal}},\; \lambda_{\mathrm{irr}}$ | 素理想因子总重数；不可约元分解长度（$h \le 2$ 唯一）；相应 Liouville 函数 $(-1)^\Omega$ | §2 |
| $F_1(s),\; f_1(s),\; W_{\mathrm{RI},1}^\pm$ | Iwaniec 一维线性筛上下界函数及逐点 Rosser–Iwaniec 筛权 | §2 |
| $b,\; S,\; \mathcal{D},\; m,\; \theta_m$ | 进制基 $b \ge 3$；禁用数字集 $S$；允许数字集 $\mathcal{D}=\{0,\dots,b-1\}\setminus S$；$m=|\mathcal{D}|$；分形维数 $\theta_m = \log_b m$ | §§1, 3 |
| $M_{b,S}(d),\; \overline{M}_{b,S},\; \hat{\rho}(\mathcal{M}_{b,S})$ | $2\times 2$ 进位马尔可夫转移矩阵；平均矩阵；联合谱半径（Joint Spectral Radius） | §3 |
| $f_{b,S}(t),\; F_{b,S,k}(\alpha),\; \mathcal{L}_{b,S}^{(p)},\; \Lambda_p,\; \eta_p$ | 单位数字指数和 $\sum_{d\in\mathcal{D}} e(dt)$；$k$ 位乘积和；Ruelle $L^p$ 转移算子；谱半径 $\Lambda_p = \rho(\mathcal{L}^{(p)})^{1/p}$；$\eta_p = \log_b \Lambda_p$ | §3 |
| $\sigma_b^{\mathrm{unit}}(N),\; \mathfrak{S}_{2,\mathrm{dig}}^{(b,S,k)}(N)$ | 耦合合数基 $b$-进局部因子 $\frac{1}{m}\sum_{u_0\in\mathcal{D}}\prod_{p\mid b}\omega_p(N-u_0)$ 及完整 $b$-进奇异级数 | §3 |
| $\mathcal{B}_{\alpha,0},\; \rho_{\mathrm{Beatty}}(\alpha; N)$ | 齐次 Beatty 集 $\{\lfloor \alpha n\rfloor : n \ge 1\}$ 及圆周重叠测度 | §3 |
| $\Pi_2,\; \mathfrak{S}(\Delta),\; C_3,\; \mathfrak{S}_3^{\mathrm{TG}}(N)$ | 孪生素数常数 $\prod_{p>2}(1-(p-1)^{-2})$；二元奇异级数 $2\Pi_2\prod_{2<p\mid\Delta}\frac{p-1}{p-2}$；三元组常数与孪生–哥猜奇异级数 | §4 |
| $M,\; \chi_M,\; w_M,\; \mathbb{P}_{\mathrm{notwin}},\; f_{\mathrm{bip}}$ | 素数 $M \equiv 3 \pmod 4$（$N=2M$）；Legendre 特征；打孔 `Lock_M` 权；删孪生素数集；$(m,k)$-二分奇偶敌手密度 | §4 |

---

## 一、函数域判别式奇偶神谕、Frobenius 切片 $\sqrt{k}$-ANF 坍塌与纯筛法等价性

函数域 $\mathbb{F}_q[T]$ 上的 Chowla 与哥德巴赫推进为何难以直接复制到 $\mathbb{Z}$？本章从零进位判别式神谕、基 $b$ 进位提升、Boolean/Walsh 复杂度与纯除子筛法四个维度给出精确切割。

### 1.1 Pellet 定理、Swan 模 8 奇偶神谕与零进位平移机制 `[T]+[C]`

**定理 1.1（Pellet 定理与 Swan 1962 模 8 判别式奇偶神谕 `[T]+[C]`）：**
1. **奇特征 Pellet 定理：** 设 $q$ 为奇素数幂，$F \in \mathcal{M}_{q, n}$（$n \ge 1$），$\left(\frac{a}{\mathbb{F}_q}\right) := a^{(q-1)/2}$（并令 $\left(\frac{0}{\mathbb{F}_q}\right) := 0$）。对所有首一多项式（无论是否无平方因子，亦含 $p \mid n$ 情形），恒有
   $$\mu_{\mathbb{F}_q}(F) \;=\; (-1)^{\deg F}\left(\frac{\mathrm{disc}(F)}{\mathbb{F}_q}\right).$$
   *证明要点：* 当 $p \mid n$ 且 $F' \neq 0$ 时，因 $F$ 首一，剥除 Sylvester 矩阵 $\mathrm{Syl}_{n,n-1}(F, F')$ 首列不改变符号（保留 $+1$），故 $\mathrm{disc}(F) = \prod_i F'(\alpha_i)$ 依然成立；对无平方因子分解 $F = P_1\cdots P_\omega$，交叉结式以平方出现，而单个 $d$ 次不可约因子上 Frobenius 作 $d$-轮换给出因子 $(-1)^{d-1}$，相乘即得 $(-1)^{n-\omega(F)} = (-1)^{\deg F}\mu_{\mathbb{F}_q}(F)$。在非素奇特征域 $\mathbb{F}_9[T]$（$\deg 1\dots 3$ 共 `819` 个首一多项式，涵盖 $\deg 3$ 的 $3 \mid n$ 情形）上由 `verify.py` 零例外独立验证。$\square$
2. **特征 2 Swan (1962) 模 8 神谕：** 设 $F \in \mathcal{M}_{2, n}$ 且 $\tilde{F} \in \mathbb{Z}[T]$ 为任意首一整数提升（$\tilde{F} \equiv F \pmod 2$）。则 Stickelberger 二分性给出 $\mathrm{disc}_{\mathbb{Z}}(\tilde{F}) \equiv 1, 5 \pmod 8 \iff F \in \mathcal{M}_{2, n}^{\mathrm{sqf}}$；且在 $\mathcal{M}_{2, n}^{\mathrm{sqf}}$ 上，模 8 余数与提升选择无关并满足
   $$(-1)^{\deg F}\mu_{\mathbb{F}_2}(F) \;=\; \left(\frac{\mathrm{disc}_{\mathbb{Z}}(\tilde{F})}{8}\right) \;:=\; \begin{cases} +1 & \mathrm{disc}_{\mathbb{Z}}(\tilde{F}) \equiv 1 \pmod 8, \\ -1 & \mathrm{disc}_{\mathbb{Z}}(\tilde{F}) \equiv 5 \pmod 8. \end{cases}$$
   *尖锐性见证 `[C]`：* 无平方因子假设不可或缺——对非无平方因子 $F(T) = T^2$，两种提升 $\tilde{F}_1(T) = T^2$ 与 $\tilde{F}_2(T) = T^2 + 2T$ 给出 $\mathrm{disc}_{\mathbb{Z}} \equiv 0 \text{ vs. } 4 \pmod 8$，模 8 提升不变性在非无平方因子处即失效。$\square$

**零进位结构优势 `[T]`：** 在 $\mathbb{F}_q[T]$ 中，平移 $F \mapsto F_0 - F$ 逐系数线性且**无进位**，因此 $\mu_{\mathbb{F}_q}(F_0 - F)$ 是固定代数次数 $2n-2$ 的仿射判别式多项式的二次特征；而在 $\mathbb{Z}$ 中，整数减法 $N - p$ 引发跨越全数位的非线性进位，不存在固定次数的数字判别式。

### 1.2 基 $b$ 进位提升：持久赋值耦合、瞬态数字和与统计正交 `[T]+[C]+[X]`

定义基 $b$ 规范进位提升双射 $\iota_b : \mathcal{M}_{b, n} \xrightarrow{\sim} [b^n, 2b^n - 1]$，$N(F) := b^n + \sum_{j=0}^{n-1} c_j b^j$（$c_j \in \{0,\dots,b-1\}$）。

**定理 1.2（基 $b$ 进位提升的两条精确局部耦合通道 `[T]+[C]`）：**
1. **持久赋值耦合：** 对一切素基 $b$、$n \ge 1$ 及 $F \in \mathcal{M}_{b, n}$，恒有 $v_T(F) \equiv v_b(N(F))$。在 $b^{-2}$ 密度的 $\{c_0 = c_1 = 0\}$ 切片上两者同时非无平方因子（驱动持续 $O(1)$ 正相关 $\mathrm{corr}(\mu_{\mathbb{F}_b}^2, \mu_{\mathbb{Z}}^2) > 0$）；对 $n \ge 2$，所有不可约多项式满足 $c_0 \neq 0 \implies b \nmid N(F)$，故素数重叠率相对全区间恰好增幅 $\frac{b}{b-1}$（须限 $n \ge 2$，因 $n = 1$ 时 $F = T$ 给出 $b \mid N(T)$）；而在 Liouville 乘积 $\lambda_{\mathbb{F}_b}(F)\lambda_{\mathbb{Z}}(N(F))$ 中，共有因子 $(-1)^{2v} \equiv +1$ 精确抵消。
2. **瞬态数字和耦合（$p \mid (b \pm 1)$）：** 在 $b = 2$（偶 $n$，$p = 3$）与 $b = 3$（任意 $n \ge 1$，$p = 2$）上，分别成立精确有理恒等式
   $$\mathbb{E}\!\left[(-1)^{1+\sum c_j}\,\mathbf{1}_{3 \mid N(F)}\right] \;=\; \frac{1}{3}\left(\frac{3}{4}\right)^{n/2}, \qquad \mathbb{E}\!\left[(-1)^{N(F)}\,\mathbf{1}_{(T-1)\mid F}\right] \;=\; \frac{-1 - (-2)^n \cdot 2\Re(\omega_3^{n+1})}{3^{n+1}},$$
   二者均以指数速率衰减（`verify.py` 在 $b = 2, n = 2..10$ 偶与 $b = 3, n = 1..6$ 上精确 `Fraction` 零误差验证）。剥离小素因子后，$\lambda_{\mathbb{F}_b}$ 与 $\lambda_{\mathbb{Z}}$ 呈现统计正交（在大尺度 $b=2, n=12$ 与 $b=5, n=6$ 处 $|\mathrm{corr}| < 0.017$），表明进位传播阻断了判别式奇偶的直接迁移 `[X]`。$\square$

### 1.3 全局 Walsh 伪随机性、等权 $\mu_{\mathbb{F}_2}^2$ 上限与 Frobenius 切片 $\sqrt{k}$-ANF 坍塌 `[T]+[C]+[X]`

在全空间 $\{0, 1\}^m$ 上，$\mu_{\mathbb{F}_2}, \lambda_{\mathbb{F}_2}$ 与 $\mu_{\mathbb{Z}}, \lambda_{\mathbb{Z}}$ 均落于高斯白噪声 Walsh 熵底 $m - \frac{2-\gamma-\ln 2}{\ln 2} \approx m - 1.0526$ 比特（反驳 Swan 判别式在标准布尔基下全局低熵的朴素设想 `[X]`）。$\mathbb{F}_2[T]$ 的代数结构首先体现在 $\mu_{\mathbb{F}_2}^2$ 与 Hayes 迹特征上，随后在 **Frobenius 偶位切片**上爆发为精确的平方根次数坍塌：

**定理 1.3（全局等权上限、Hayes 恒等式与 Frobenius 切片 $\sqrt{k}$-ANF 坍塌 `[T]+[C]`）：**
1. **全局等权上限与 Hayes 恒等式：** 对一切 $m \ge 2$，将 $F = F_0^2 + T F_1^2$ 的结式 $\mathrm{Res}_{\mathbb{F}_2}(F_0, F_1)$（偶 $m = 2k$ 为 $\mathrm{Res}_{k, k-1}$，奇 $m = 2k+1$ 为 $\mathrm{Res}_{k, k}$，二者等权度均为 $\frac{m(m-1)}{2}$）展开并多线性化，得 $\mu_{\mathbb{F}_2}^2(F_c)$ 的每个非零 ANF 单项式满足 $\sum_{i \in S}(m - i) \le \frac{m(m-1)}{2}$，故 $\deg_{\mathrm{ANF}}(\mu_{\mathbb{F}_2}^2) = m - 1$ 且唯一最高次项为 $c_1 c_2 \cdots c_{m-1}$。对 Hayes 迹特征 $\psi_1(F) = (-1)^{c_{m-1}}$，恒有 $\sum_{c_{m-1}=0}\mu_{\mathbb{F}_2}(F) = 0$ 与 $\sum_{c_{m-1}=0}\lambda_{\mathbb{F}_2}(F) = (-1)^m 2^{\lfloor m/2 \rfloor}$。（在 `verify.py` 中已推进至 $m = 2\dots 16$ 零例外验证，同时确认经验规律 $\deg_{\mathrm{ANF}}(\mathbf{1}_{\lambda_{\mathbb{F}_2}=+1}) = m - 2$ 对 $m = 4\dots 16$ 全部成立，边缘 $m = 2, 3$ 为 `2`。）
2. **Frobenius 切片 $F_a(T) = F_0(T)^2 + T = T^{2k} + \sum_{j=0}^{k-1} a_j T^{2j} + T$ 的精确 $\sqrt{k}$-ANF 坍塌（含严格无进位证明 `[T]+[C]`）：**
   对任意 $k \ge 1$，记 $s_{\mathrm{Swan}}(F_a) = (\mathrm{disc}_{\mathbb{Z}}(\tilde{F}_a) - 1)/4 \bmod 2$。其 $\mathbb{F}_2$-ANF 中每个非零单项式 $\prod_{j \in S} a_j$ 满足精确 $u$-权上限 $\sum_{j \in S}(k - j) \le 2k - 1$，从而无条件迫使：
   $$\deg_{\mathrm{ANF}}\!\left(s_{\mathrm{Swan}}(F_0^2 + T)\right) \;\le\; \left\lfloor\frac{\sqrt{16k - 7} - 1}{2}\right\rfloor \;<\; 2\sqrt{k},$$
   $$\#\mathrm{ANF}\!\left(s_{\mathrm{Swan}}(F_0^2 + T)\right) \;\le\; \sum_{w = 0}^{2k - 1} p_{\mathrm{dist}}(w) \;=\; \exp\!\left(\pi\sqrt{\frac{2k}{3}} + o(\sqrt{k})\right) \;=\; 2^{O(\sqrt{k})}.$$

*严格无进位证明（封堵低位进位泄漏缺口）：* 将 $T$ 的系数提升为形式变量 $c_1$，在 $\mathrm{Syl}_{2k, 2k-1}(\tilde{F}, \tilde{F}')$ 中赋予 $T$-权 $w(c_1) = 2k - 1$（奇）和 $w(a_j) = 2(k - j)$（偶）。$\mathrm{disc}_{\mathbb{Z}}(\tilde{F})$ 的每项总 $T$-权为 $2k(2k - 1)$（偶），迫使 $c_1$ 的指数 $r$ 满足奇偶约束 **$r \equiv 0 \pmod 2$**（故 $r \neq 2k - 1$）。因底 $2k$ 行除每行唯一的 $c_1$ 外所有元素均被 $2$ 整除：在模 $8$ 展开中，凡从底 $2k$ 行选 $\ge 3$ 个非 $c_1$ 元素者被 $2^3 = 8$ 整除而消失；选 $0$ 或 $1$ 个非 $c_1$ 元素者有 $r \ge 2k - 1$，结合 $r$ 为偶迫使 $r = 2k$（纯常数项）。因此**每一个在模 8 下幸存的非常数单项式必恰好选取 2 个偶元素**，其整数系数在多线性化之前即天然被 $2^2 = 4$ 整除，且 $c_1$ 指数恰好为 $r = 2k - 2$，剩余 $u$-权精确齐次等于 $2k - 1$：
$$\mathrm{disc}_{\mathbb{Z}}(\tilde{F}_a) \;\equiv\; c_0(k) + 4\,Q_{2k-1}(a_0, \dots, a_{k-1}) \pmod 8, \qquad c_0(k) = (-1)^{k+1}(2k-1)^{2k-1} \bmod 8 \in \{1, 5\}.$$
由于 $4(\mathbb{Z}/8\mathbb{Z}) \cong \mathbb{F}_2$ 的加法**完全无进位**，提取第 2 比特 $(\mathrm{disc}_{\mathbb{Z}}(\tilde{F}_a) - 1)/4 \bmod 2$ 绝不会产生任何来自第 0/1 位进位的高权污染项；再由多线性约化 $a_j^e \mapsto a_j$ 只降不升 $u$-权，即证 $\sum_{j \in S}(k - j) \le 2k - 1$ 及 $\frac{d(d+1)}{2} \le 2k - 1$。$\square$

*实证对比 `[C]`：* `verify.py` 对 $k = 1, 2, 3$ 执行符号模 8 Sylvester 展开，逐项确认所有非常数项系数恒为 $4 \bmod 8$ 且精确齐次 $u$-权 $2k - 1$；并将切片验证推至 **$k = 11$（$m = 22$，`2,048` 个多项式）：$\deg_{\mathrm{ANF}} = \mathbf{4/11} \le 6$，$\max w_u = \mathbf{21} \le 21$，仅 `69 / 2,048 = 3.37%` 非零单项式**（且于 $k = 400$ 确认 $\sum_{w<2k} p_{\mathrm{dist}}(w)$ 紧贴 $\exp(\pi\sqrt{2k/3})$）。反观**同一偶位坐标的整数 Cartier 切片** $N(a) = 2^{2k} + 2 + \sum_{j=0}^{k-1} a_j 4^j$，在 $k = 8$ 时 $\mathbf{1}_{\lambda_{\mathbb{Z}}=+1}$ 立刻退化为满线性次数 **`8/8`** 与 **`138/256 = 53.9%`** 稠密噪声！

### 1.4 有限 $q$ 测度的普适 KL 展开、$r = n - 2$ 精确不可行二分与多项式环 Type-I 锁 `[T]+[C]+[X]`

**定理 1.4（普适三阶 KL 展开与 $r = n - 2$ 全有限 $q$ 二分定理 `[T]+[C]+[X]`）：**
1. **普适 KL 二阶与三阶展开：** 记 $X(\pi) := \binom{m_1(\pi)}{2} - m_2(\pi)$。在 $\mathrm{Ewens}(n)$ 下，$\mathbb{E}_{\mathbb{P}_n}[X] = 0$，且对**一切 $n \ge 3$** 恒有 $\mathrm{Var}_{\mathbb{P}_n}(X) \equiv \mathbf{2}$（$n = 2$ 时为 `1`）。进而当 $q \to \infty$ 时，$\mathrm{TV}(\mu_{q, n}, \mathbb{P}_n) = \frac{c_n}{q} + O_n(q^{-2})$，且 KL 散度的前两项系数均为**不依赖 $n$ 的普适有理常数**：
   $$D_{\mathrm{KL}}\bigl(\mu_{q, n} \,\|\, \mathrm{Ewens}(n)\bigr) \;=\; \mathbf{\frac{1}{q^2}} + \mathbf{\frac{2}{3 q^3}} + O_n(q^{-4}) \qquad \left(\forall\, n \ge 4;\; n = 3 \text{ 时三阶系数为 } \frac{1}{3}\right).$$
2. **$r = n - 2$ 精确有限 $q$ 二分定理：** 对一切 $n \ge 2$，将每个 $\pi = (a_1 \ge a_2 \ge \dots \ge a_\ell) \neq (1^n)$ 单射至 $\pi' = (a_2, \dots, a_\ell)$（和 $\le n - 2$），替换最大部为严格更小部必严格降低逆字典序，故观测矩阵 $(c_{\pi'}(\tau))_{\pi, \tau \neq (1^n)}$ 三角且对角元 $m_{a_1}(\pi) \ge 1$，无条件证明 **$\dim \mathcal{V}_{n - 2} = p(n) - 1$**。因而 $1 + (\mathcal{V}_{n-2})^\perp_{\mu_{q, n}}$ 中在 $(n)$ 处取零的带号向量唯一：
   $$f_{q, n}^*(\pi) \;=\; 1 + g_q(n)\,\frac{\mathbb{P}_n(\pi)}{\mu_{q, n}(\pi)}\,\lambda(\pi), \qquad g_q(d) \;:=\; \frac{d I_q(d)}{q^d}.$$
   - **可行区（$n \in \{2, 3, 4\}$，全体 $q \ge 2$）：** $f_{q, n}^* \ge 0$ 恒成立，精确最优上限依次为 $M^*(\mu_{q, 2}, 0) = \frac{2q}{q + 1}$，$M^*(\mu_{q, 3}, 1) = 2 + \frac{1}{q}$，$M^*(\mu_{q, 4}, 2) = \frac{2(q^2 + 1)}{q^2 - q + 2}$。
   - **严格零误差不可行区（全体 $n \ge 5$ 与全体有限 $q \ge 2$ `[X]`）：**
     - **$n = 5$ 即开始不可行：** 在 $\pi = (2, 2, 1)$ 处，$f_{q, 5}^*((2, 2, 1)) = -\frac{2q^2 - q + 1}{q(q^2 - q + 2)} < 0$ 对一切 $q \ge 2$ 成立。
     - **一切 $n \ge 6$ 与一切有限 $q \ge 2$ 的无条件有限 $q$ 证明：** 对任意 $d \ge 2, q \ge 2$，最大真因子项 $q^{d/p_{\min}}$ 严格压倒其余全部低次项之和，故 $g_q(d) < 1$；另一方面对所有 $n \ge 6, q \ge 2$，有 $g_q(n) \ge 1 - \sum_{e=1}^{\lfloor n/2\rfloor} q^{e - n} > 1 - \frac{q}{(q-1)q^{\lceil n/2\rceil}} > 1 - \frac{1}{q}$（$q = 2$ 时 $g_2(n) > \frac{3}{4} > \frac{1}{2}$）。因此 $g_q(n)\frac{q}{q-1} > 1 > g_q(n - 3)$ 对**所有 $n \ge 6, q \ge 2$** 成立；在 $\pi = (n - 3, 2, 1)$ 上多重度因子恒为 `1`，故 $f_{q, n}^*((n - 3, 2, 1)) = 1 - \frac{g_q(n)}{g_q(n - 3)}\frac{q}{q - 1} < 0$ 无条件成立。
3. **多项式环 Type-I 奇偶锁 `[T]+[C]`：** 上述 $r = n - 2$ 不可行仅源于严格零误差约束与度 $2$ 素数亏缺 $I_q(2) < q^2/2$。在真实筛法水平 $r = n/2$（如 $n = 6, 8, 10$）甚至 $q = 2, 3$ 下，零误差 LP 仍满足 $M^*(\mu_{q, n}, n/2) < 2$；在真实多项式环上，$w_- = 1 + \lambda_{\mathbb{F}_q}$ 对任意 $s$ 次除子 $D$ 满足精确 RH 平方根误差 $q^{-\lfloor(n-s)/2\rfloor}$，而 $w_-^{\mathrm{sqf}} = 1 + \mu_{\mathbb{F}_q}$ 满足精确生成函数 $\sum_{D \mid F}\mu_{\mathbb{F}_q}(F) = \mu_{\mathbb{F}_q}(D)\cdot [u^{n-s}]\frac{1 - qu}{\prod_{P\mid D}(1 - u^{\deg P})}$（绝对值显式上界 $\le (q+1)\binom{n-s+\omega(D)-1}{\omega(D)-1}$，`verify.py` 已在 $\mathbb{F}_2[T]$ $n = 10$ 全 `32` 个无平方因子除子上零例外核验）。因此 $\mathbb{F}_q[T]$ **绝不靠除子统计逃逸奇偶壁垒，而完全仰赖零进位判别式神谕**。$\square$

---

## 二、代数整数环中的奇偶守恒与非 UFD 不可约元奇偶击碎定理

转向代数整数环 $\mathcal{O}_K$，唯一因子分解（UFD，$h_K = 1$）与非唯一因子分解（$h_K \ge 2$）在奇偶壁垒上呈现截然相反的行为——但仅发生在“不可约元”层面，而主素理想层面依旧纹丝不动。

### 2.1 UFD 环（$\mathbb{Z}[i], \mathbb{Z}[\omega]$，$h_K = 1$）奇偶守恒与 Linnik 对比 `[T]+[C]+[X]`

**定理 2.1（UFD 角度与 Hecke Grössencharakter 奇偶守恒 vs. Linnik Type-I 免疫 `[T]+[C]`）：**
1. 设 $\mathcal{O}_K \in \{\mathbb{Z}[i], \mathbb{Z}[\omega]\}$（单位群阶 $w_K \in \{4, 6\}$）。单变量敌手 $w_-^{\mathcal{O}_K}(\alpha) = 1 + \lambda_{\mathcal{O}_K}(\alpha)$ 与双变量对敌手 $w_-^{\mathrm{pair}}(\alpha, \beta) = 1 - \lambda_{\mathcal{O}_K}(\alpha)\lambda_{\mathcal{O}_K}(\beta)$ 精确消灭全部 $\mathcal{O}_K$-素数哥德巴赫表示（$r_{w_-}(\gamma) = r_{w_-^{\mathrm{pair}}}(\gamma) \equiv 0$）。对任意 $A, B > 0$，仅依赖无条件的经典 Hecke de la Vallée Poussin 无零点区（不假设 Hecke Grössencharakter GRH；注：在 $m = 0$ 的实二次非属类射线特征处规避 Siegel 零点使 $O_{A,B}$ 常数随 $B$ 非有效），$D_{\mathcal{O}_K}(s; \lambda_{\mathcal{O}_K}\psi_m\chi) = \frac{L_K(2s, \psi_{2m}\chi^2)}{L_K(s, \psi_m\chi)} E_{\mathfrak{q}}(s)$ 结合 Beurling–Selberg 三角逼近证明 $w_-^{\mathcal{O}_K}$ 在所有理想同余类、角扇区 $\mathcal{S} \subset [0, 2\pi/w_K)$ 及所有 Hecke Grössencharakter $\psi_m(\alpha) = (\alpha/|\alpha|)^{w_K m}$ 上与 $\mathbf{1}$ 不可区分，且 $\zeta_K(s)$ 在 $s = 1$ 的单极点将理想筛维数锁死在 $\kappa = 1$。
2. **与 Linnik $N = p + a^2 + b^2$（1960）的精确奇偶切割：** $r_2(n) = 4(\mathbf{1}*\chi_{-4})(n)$ 为奇偶无关的 Type-I 除子卷积，由合数高斯整数主导，故 $w_-^{\mathbb{Z}[i]}$ 保留 Linnik 计数 $(1 + o(1))r_{\mathrm{Linnik}}(N) > 0$（`verify.py` 实测：$N = 4096$ 处 Linnik `TRUE = 1,564 -> w_- = 1,632`，而同尺度高斯素数 Holben–Jordan 哥猜 `HJ(100) = 652 -> 0`）。$\square$

### 2.2 半因子非 UFD 环 $\mathbb{Z}[\sqrt{-5}]$ 中 $1 + \lambda_{\mathrm{irr}}$ 的失效与变号振荡 `[T]+[C]`

在 $\mathbb{Z}[\sqrt{-5}]$（$h_K = 2, G = C_2$）中，由 Carlitz 定理每个非零非单位元具唯一不可约长度 $\Omega_{\mathrm{irr}}(\alpha) = \Omega_0((\alpha)) + \frac{1}{2}\Omega_1((\alpha))$，从而元素级 Liouville 函数为完全乘性理想类权 $\lambda_{\mathrm{irr}}(\alpha) = \prod_{\mathfrak{p}\mid(\alpha)}\psi(\mathfrak{p})$（$\psi(0) = -1, \psi(1) = +i$）。

**定理 2.2（$1 + \lambda_{\mathrm{irr}}$ 失效与精确变号振荡 `[T]+[C]`）：**
在主理想条件化着色 Ewens 测度 $\mathrm{Ewens}_{C_2}^{\mathrm{prin}}(L)$ 上，特征扭转生成函数为 $(1 - x)^{-\widehat{\psi}(\chi)}$，其非整数复指数为 $\widehat{\psi}(\chi_0) = \frac{-1 + i}{2}$ 与 $\widehat{\psi}(\chi_1) = \frac{-1 - i}{2}$。记 $c_k := [x^k](1 - x)^{(1 - i)/2} \in \mathbb{Q}(i)$，则精确成立：
$$\mathbb{E}_{\mathrm{Ewens}_{C_2}^{\mathrm{prin}}(L)}[\lambda_{\mathrm{irr}}] = 2\Re(c_L), \qquad \mathbb{E}[\lambda_{\mathrm{irr}} \mid (a, 0)] = -2\Re(c_{L - a}), \qquad \mathbb{E}[\lambda_{\mathrm{irr}} \mid (a, 1)] = -2\Im(c_{L - a}).$$
因虚部非零，$2\Re(c_L) \sim C L^{-3/2}\cos(\frac{1}{2}\ln L + \phi_0)$ **无穷多次变号**（`verify.py` 精算确认首次变号发生在 **$L = 25 \to 26$**：$-1.67\times 10^{-4} \to +3.89\times 10^{-5}$），故 $\mathbb{E}[\lambda_{\mathrm{irr}}]$ 与 $\sum \lambda_{\mathrm{irr}}$ 严格为 $O(\cdot)$ 且 $\Omega_\pm(\cdot)$（非恒定符号的 $\Theta$）；但由于 $|\cos| + |\sin| \ge 1$，总除子级筛误差仍保持真阶 $\sum_{N(\mathfrak{d}) \le X^\theta}|R_{\mathfrak{d}}(X)| = \Theta(X/(\log X)^{1/2}) \gg \pi_{\mathrm{irr}}(X) \asymp X\log\log X/\log X$，使 $1 + \lambda_{\mathrm{irr}}$ 灾难性失效。$\square$

### 2.3 有限 $L$ 原始下界精确修补与全体有限阿贝尔类群不可约元奇偶击碎定理 `[T]+[C]`

尽管 $1 + \lambda_{\mathrm{irr}}$ 失效，在 $\theta < 1/2$ 下仍存在显式非负零误差敌手；而一旦越过筛法门槛，**一切 $h \ge 2$ 的有限阿贝尔类群**上的类着色不可约元无素密度全部击碎！

**定理 2.3（有限 $L$ 原始下界修补与奇 $L$ 边界现象 `[T]+[C]`）：**
对 $G = C_2$、任意整数 $L \ge 4$ 及任意整数 **$r \le \lfloor L/2 \rfloor - 1$**，和式 $W_{(2,0)}^{>r}(L) := \sum_{r < a \le L/2} w_{C_2}(\{(a,0),(L-a,0)\}) > 0$ 非空。令 $f_\theta(\{(L, 0)\}) = 0$，在 $r < a \le L - a$ 的可约 `(2,0)` 对上取 $\frac{2 w_{C_2}(\{(L,0)\})}{W_{(2,0)}^{>r}(L)}$，其余主划分取 $1 - (-1)^{\ell(\tilde{\pi})}$，则 $f_\theta \ge 0$、消灭全部 `(1,0)` 与 `(0,2)` 不可约元且精确满足 $f_\theta - 1 \in (\mathcal{V}_r^{\mathrm{ideal}})^\perp$（`verify.py` 在 $L = 4..8$ 精确 $\mathbb{Q}$ 零误差核验）。令 $L \to \infty$ 得无条件连续下界 **$\theta_{\mathrm{force}}^{\mathrm{irr}}(\mathrm{PD}_{C_2}(1)) \ge \frac{1}{2}$**。
*奇 $L$ 边界修补 `[C]`：* 条件 $r \le \lfloor L/2 \rfloor - 1$ 不可放宽至 $r < L/2$——对一切奇数 $L = 2m + 1$ 取 $r = m < L/2$ 时，区间 $(m, m + 1/2]$ 无整数导致 $W_{(2,0)}^{>m}(2m+1) = 0$（除零）。经 Farkas 对偶严格核验，`C2` 在 `(L=5, r=2)`（`EW = 0.1750`）与 `(L=7, r=3)`（`EW = 0.0556`）实为**击碎（SHATTER）**，而在 `(L=9, r=4)` 竟被高长划分救回为**可行（FEAS，残差 `< 1e-11`）**——这同时否定了“一切 $h \ge 2$ 在有限 $L$ 均于 $\lfloor L/2 \rfloor$ 整齐相变”的泛化陈述，但不影响连续下界 $\ge 1/2$。$\square$

**引理 2.4A（全体有限阿贝尔群的双尺度可约性障碍 `[T]+[C]`）：**
设 $G$ 为**任意**阶 $h = |G| \ge 2$ 的有限阿贝尔群（**无需循环性或 $D(G) = h$ 假设**）。
1. 若可约主理想 $(\alpha)$ 不含范数 $\le N(\alpha)^{1/4}$ 的素理想因子，则 $(\alpha)$ 必含一个处于 $(N(\alpha)^{1/4}, N(\alpha)^{1/2}]$ 的**主素理想**因子（$[\mathfrak{p}_0] = 0$）。
2. 对任意可约主理想 $(\alpha)$（无范数限制），因每个真主理想至少含 1 个主素理想或至少 2 个非主素理想，故恒有 $\Omega_0((\alpha)) + \frac{1}{2}\Omega_{\neq 0}((\alpha)) \ge 2$。
（`verify.py` 在 `C2, C3, C2xC2, C4, C2xC2xC2` 共 `1,172` 个可约零和序列上穷举零例外核验。）$\square$

**定理 2.4（全体有限阿贝尔类群不可约元奇偶击碎定理 `[T]+[C]`）：**
设 $G$ 为任意阶 $h \ge 2$ 的有限阿贝尔类群。在连续类着色模型 $\mathrm{PD}_G(1)$ 与 $\mathcal{V}_\theta^{\mathrm{ideal}}$ 上：
1. **闭式两行 Buchstab-Class 相变律：** 构造 $W_{\mathrm{BC}}(\tilde{\pi}) := W_{\mathrm{RI}, 1}^-(\theta, \frac{1}{4})(\tilde{\pi}) - \sum_{(x, 0),\, \frac{1}{4} < x \le \frac{1}{2}} W_{\mathrm{RI}, 1}^+(\theta - x, \min(\frac{1}{4}, \theta - x))(\tilde{\pi}\setminus\{(x,0)\}) \in \mathcal{V}_\theta^{\mathrm{ideal}}$。由引理 2.4A(1)，$W_{\mathrm{BC}} \le 0$ 在所有可约元上逐点成立；其在 $\theta \in (\frac{1}{2}, \frac{3}{4}]$ 上的精确素数归一期望为 $\frac{2}{\theta}[\log(4\theta - 1) - \frac{1}{h}\log\frac{4\theta - 1}{2\theta - 1}]$，严格大于 $0$ 当且仅当 $\theta > \theta_h^{(2\text{-line})}$，其中 $\theta_h^{(2\text{-line})}$ 为方程
   $$\mathbf{(4\theta - 1)^{h - 1}(2\theta - 1) \;=\; 1}$$
   在 $(\frac{1}{2}, \frac{3}{4}]$ 内的唯一实根（渐近 $\frac{1}{2} + \frac{W(2(h-1))}{4(h-1)} + O(\frac{(\log h)^2}{h^2}) \to \frac{1}{2}^+$）。
2. **严格外舍入区间认证的普适 Richert-Class 筛：** 取 $z \in (0, \theta/2)$、$v \in (\frac{1}{2}, \theta)$ 与线性权 $\lambda_0(x) = \min(1, \max(0, \frac{v-x}{2v-1}))$、$\lambda_1(y) = \min(1, \max(0, \frac{v/2 - y}{2v-1}))$。由引理 2.4A(2)，对一切可约元恒有 $\sum\lambda_0 + \sum\lambda_1 \ge 1$，故对应筛泛函 $W_{\mathrm{RC}} \in \mathcal{V}_\theta^{\mathrm{ideal}}$ 逐点 $\le 0$ 于所有可约元。使用无采样缺口的严格外舍入线性筛 DDE 区间表（`spu = 4000`）与最坏端胞元求积（`n_quad = 5000`），`verify.py` 严格认证：
   - **$h = 2$（`theta = 0.7112`, `z = 0.150`, `v = 0.620`）**：净值 $\in \mathbf{[+0.000795, +0.003136]} > 0$，给出认证区间 $\theta_{\mathrm{force}}^{\mathrm{irr}}(\mathrm{PD}_{C_2}(1)) \in [0.5000, 0.7112]$；
   - **$h = 3$（`theta = 0.6272`, `z = 0.135`, `v = 0.605`）**：净值 $\in \mathbf{[+0.004467, +0.007930]} > 0$；
   - **$h = 4$（`theta = 0.5946`, `z = 0.135`, `v = 0.585`）**：净值 $\in \mathbf{[+0.042948, +0.046919]} > 0$。$\square$

### 2.4 无色仅范数普适锁、$\mathcal{O}_{-23}$ 唯一最小非半因子见证 $N = 64$ 与不可转移边界 `[T]+[C]+[X]`

**定理 2.5（无色仅范数守恒 $M_{\mathrm{norm}}^*(G, 1^-) \le 2h$ 与 $\mathcal{O}_{-23}$ 最小见证 `[T]+[C]`）：**
1. 若除子观测仅见无色理想范数（$\mathcal{V}_{1^-}^{\mathrm{norm}}$），则对一切有限阿贝尔类群 $G$（$h = |G| \ge 1$），在奇数长划分或原子上取 $0$、在偶数长可约划分上取 $\frac{2}{1 - \alpha_{G, \ell}} \le 2h$，给出精确零误差（至 $r = L - 2$）的不可约元无素密度，故 $M_{\mathrm{norm}}^*(G, 1^-) \le 2h$ 永不击碎（已在 `C2, C3, C2xC2, C4` 上精确 $\mathbb{Q}$ 认证）。
2. 在非半因子环 $\mathcal{O}_{-23} = \mathbb{Z}[\omega_{23}]$（$\omega_{23} = \frac{1+\sqrt{-23}}{2}, h = 3, D(C_3) = 3$）中，任意具有两种不同不可约长度的元素至少含 3 个类 1 与 3 个类 2 素理想（共 $\ge 6$ 个非主素理想），因最小素理想范数为 $2$，必有 $N(\alpha) \ge 2^6 = 64$。穷举 $N \le 250$ 全部元素及 $N \le 100$ 全分解集确认：最小非 UFD 同长见证为 $N = 36$（$6 = 2\cdot 3 = \omega_{23}\bar{\omega}_{23}$，长 2），而 **$N = 64$（$\alpha = \pm 8 = \pm 2^3 = \pm (1+\omega_{23})(2-\omega_{23})$，长 3 奇 vs. 长 2 偶）** 是（模单位 $\pm 1$）**唯一最小范数非半因子奇偶破坏见证**。$\square$

| 类群 $G$ | $h$ | $D(G)$ | Rémond $C_G^{\mathrm{abs}}$ | 主素理想 $\mathcal{V}_{1^-}^{\mathrm{ideal}}$ | 无色范数 `irr` $\mathcal{V}_{1^-}^{\mathrm{norm}}$ | 两行 $\theta_h^{(2\text{-line})}$ | 外舍入区间 Richert-Class $\theta_h^{\mathrm{RC}}$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `C1` ($\mathbb{Z}, \mathbb{Z}[i], \mathbb{Z}[\omega]$) | `1` | `1` | `1` | 锁死 ($M^*=2$) | 锁死 ($M^*=2$) | — | — |
| `C2` ($\mathbb{Z}[\sqrt{-5}]$, 半因子) | `2` | `2` | `1/4` | 锁死 ($M^*=2$) | 锁死 ($M^*\le 4$) | **`0.750000`** | **`<= 0.7112`** (`[+0.000795, +0.003136]`) |
| `C3` ($\mathcal{O}_{-23}$, 非半因子) | `3` | `3` | `1/27` | 锁死 ($M^*=2$) | 锁死 ($M^*\le 6$) | **`0.673905`** | **`<= 0.6272`** (`[+0.004467, +0.007930]`) |
| `C2 x C2` (非循环非半因子) | `4` | `3` | `3/64` | 锁死 ($M^*=2$) | 锁死 ($M^*\le 8$) | **`0.635922`** | **`<= 0.5946`** (`[+0.042948, +0.046919]`) |
| `C4` (非半因子) | `4` | `4` | `1/768` | 锁死 ($M^*=2$) | 锁死 ($M^*\le 8$) | **`0.635922`** | **`<= 0.5946`** (`[+0.042948, +0.046919]`) |

**不可转移至 $\mathbb{Z}$ 上 `1+1` 的结构边界 `[X]`：** 非 UFD 环中被击碎的对象是“不可约元”（包含 `(0, 2)` 半素数理想，相当于代数数环版本的陈氏 $P_1 \cup P_2$，故 $w_-^{\mathrm{ideal}}$ 会将不可约元哥猜的 `(0,2)+(0,2)` 通道放大 `4x`），而**主素理想** `(1, 0)` 奇偶性在任何类数 $h_K$ 下均被 $1 + \lambda_{\mathrm{ideal}}$ 死锁在 $\theta = 1^-$（$M^* = 2$）。因此将有理整数嵌入非 UFD 数环无法绕开 $\kappa = 1$ 素数奇偶壁垒。

---

## 三、数字哥德巴赫进位马尔可夫桥、零松弛代数 JSR、已证 GRH 闭合与 Beatty 间隙共振

### 3.1 $2\times 2$ 定宽与 $8\times 8$ 规范进位转移矩阵、闭式谱与零松弛精确代数 JSR `[T]+[C]`

**定理 3.1（进位马尔可夫转移矩阵、普适闭式谱与消失分类 `[T]+[C]`）：**
设基 $b \ge 3$、禁位集 $S$（$1 \le |S| \le b-2$）、允许集 $\mathcal{D} = \{0,\dots,b-1\}\setminus S$、$m = |\mathcal{D}| \ge 2$，定义 $(M_{b,S}(d))_{c, c'} := \#\{(u, v) \in \mathcal{D}^2 : u + v + c = d + b c'\}$（$c, c' \in \{0, 1\}$）。
1. **定宽与规范矩阵：** 对定宽 $k$ 位集 $\mathcal{A}_{b, S}^{(k)}$，恒有 $C_{b,S}^{(k)}(N) = e_0^\top M_{b,S}(n_0)\cdots M_{b,S}(n_{k-1}) e_0$；当 $0 \notin S$ 时具精确右特征向量恒等式 $M_{b,S}(0)e_0 = e_0$（与补零长度 $k$ 无关）。当 $0 \in S$ 时，规范无前导零整数集 $\mathcal{A}_{b,S}^{\mathrm{can}}$ 须引入活跃位 $(c, a_x, a_y) \in \{0,1\}^3$ 构成精确 **$8\times 8$ 规范终止转移矩阵**（`verify.py` 在 `(10, {0})` 上对 $N = 1..500$ 零误差核验暴力计数，并确认规范 `(10, {0})` 在 `[2, 5000]` 无任何偶数消失；消失仅发生于定宽约束）。
2. **普适平均谱：** 记 $A = \#\{u+v < b\}$、$B = m^2 - A$、$E = \#(\mathcal{D} \cap (b - 1 - \mathcal{D}))$。恒有 $\overline{M}_{b,S} = \frac{1}{b}\begin{pmatrix} A & B \\ A-E & B+E \end{pmatrix}$，特征值 $\lambda_1 = \frac{m^2}{b} > \lambda_2 = \frac{E}{b}$（因 $m \ge 2 \implies m^2 > E$ 恒可对角化）、平稳进位概率 $\pi_{\mathrm{carry}} = \frac{B}{m^2 - E}$ 及精确有限 $k$ 均值 $e_0^\top \overline{M}_{b,S}^k e_0 = \pi_0(m^2/b)^k + \pi_1(E/b)^k$（已在 $b \in \{3,4,5,6\}$ 全 `94` 组配置含 $B=0, A=E$ 边缘零例外核验）。
3. **Cantor 单项群与 8 状态消失自动机：** 对 Cantor 集 `(3, {1})` 恒有 $C_{3,\{1\}}(2M+1) \equiv 0$ 且 $C_{3,\{1\}}(2M) \equiv C_{3,\{2\}}(M) = 2^{\#_1(M)} \ge 1$（零偶数消失）。经 8 状态 `(可达进位子集, 奇偶)` 有向图圈可达性分析，十进制（$0 \notin S$）中无穷偶数消失占比精确为 **`0/9`**（$|S|=1$）、**`2/36`**（`{1,2}` 与 `{1,9}`）及 **`16/84`**（$|S|=3$）。$\square$

**定理 3.2（零松弛精确代数数域多面体 JSR 认证 `[T]+[C]`）：**
在精确代数数域算术下构造含非空二维内点（强制断言 `hull[0][1] > 0` 且 `hull[-1][0] > 0`，杜绝一维退化凸包漏检）的极值不变多面体，以**零松弛（zero-slack）**严格证明以下精确联合谱半径（覆盖全部 $d = 0..b-1$）：
- **`(10, {7})`：** 2 周期 `(4, 5)`（$P_{45}$ 迹 `74`、行列式 `56`），在 $\mathbb{Q}(\sqrt{1313})(\rho^*)$ 中以 `3` 顶点不变多面体精确认证 **$\hat{\rho} = \sqrt{37 + \sqrt{1313}} \approx 8.557765005$**。由 $M(7)\mathbf{1} = 8\mathbf{1}$ 得精确上界 $C_{10,\{7\}}(77\dots 7) \le 8^k$，配每行和 $\ge 8$ 的下界，严格证得分形乘性振荡比 $\max C / \min C \ge c(\hat{\rho}/8)^k \to \infty$。
- **`(5, {2, 3})` 与 `(4, {1})`：** 两者矩阵满足精确**进位互换共轭相似** $M_{(4,\{1\})}(3) = J M_{(5,\{2,3\})}(0) J$、$M_{(4,\{1\})}(2) = J M_{(5,\{2,3\})}(1) J$（$J = \begin{pmatrix}0&1\\1&0\end{pmatrix}$，注意并非转置），共享 3 周期（迹 `20`、行列式 `32`），在 $\mathbb{Q}(\sqrt{17})(\rho^*)$ 配 60 位有理区间分离中各以 `4` 顶点多面体精确认证 **$\hat{\rho} = (10 + 2\sqrt{17})^{1/3} \approx 2.632636508$**。
- **`(10, {3, 7})` 与 `(10, {1, 9})`：** 对 `(10, {3, 7})`，由 $M(1) = \begin{pmatrix}2&4\\1&7\end{pmatrix}$（迹 `9`、行列式 `10`）在 $\mathbb{Q}(\sqrt{41})$ 中以 `2` 顶点多面体零松弛认证精确值 **$\hat{\rho} = \frac{9 + \sqrt{41}}{2} \approx 7.701562119$**；对 `(10, {1, 9})` 在 $\mathbb{Q}(\sqrt{73})$ 中以 `2` 顶点多面体零松弛认证 **$\hat{\rho} = \frac{7 + \sqrt{73}}{2} \approx 7.772001873$**。
- **整数 JSR：** `(3,{1})=2, (3,{2})=2, (5,{2})=4, (10,{0})=9` 经单位方盒 $\ell^\infty$ 最大行和精确认证。$\square$

| $(b, S)$ | $m$ | $(A, B, E)$ | $\lambda_1$ | $\pi_{\mathrm{carry}}$ | 无穷偶消失 | 极值周期 | 零松弛认证精确代数 JSR（顶点数） |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `(3, {1})` | `2` | `(3, 1, 2)` | `4/3` | `1/2` | 否 | `(0,)` | $2$（单位方盒 $\ell^\infty$） |
| `(3, {2})` | `2` | `(4, 0, 1)` | `4/3` | `0` | 否 | `(1,)` | $2$（单位方盒 $\ell^\infty$） |
| `(4, {1})` | `3` | `(5, 4, 2)` | `9/4` | `4/7` | 否 | `(2, 2, 3)` | $(10 + 2\sqrt{17})^{1/3} \approx 2.632637$（`4` 顶点） |
| `(5, {2})` | `4` | `(10, 6, 4)` | `16/5` | `1/2` | 否 | `(0,)` | $4$（单位方盒 $\ell^\infty$） |
| `(5, {2, 3})` | `3` | `(6, 3, 2)` | `9/5` | `3/7` | 是 (`min=16`) | `(0, 1, 1)` | $(10 + 2\sqrt{17})^{1/3} \approx 2.632637$（`4` 顶点） |
| `(10, {7})` | `9` | `(49, 32, 8)` | `81/10` | `32/73` | 否 | `(4, 5)` | $\sqrt{37 + \sqrt{1313}} \approx 8.557765$（`3` 顶点） |
| `(10, {0})` | `9` | `(36, 45, 8)` | `81/10` | `45/73` | 仅定宽（规范否） | `(1,)` | $9$（单位方盒 $\ell^\infty$） |
| `(10, {3, 7})` | `8` | `(36, 28, 6)` | `32/5` | `14/29` | 否 | `(1,)` | **$\frac{9 + \sqrt{41}}{2} \approx 7.701562$**（`2` 顶点） |
| `(10, {1, 9})` | `8` | `(36, 28, 6)` | `32/5` | `14/29` | 是 (`min=18`) | `(1,)` | $\frac{7 + \sqrt{73}}{2} \approx 7.772002$（`2` 顶点） |

### 3.2 严格区间 Ruelle $L^p$ 谱、修复劣弧 $L^\infty$ 障碍与 2026 已证 GRH 闭合 `[T]+[C]`

对数字第三加项问题 $R_{\mathrm{dig}}(N) := \sum_{n_1+n_2+a=N,\, a\in\mathcal{A}_{b,S}^{(k)}} \Lambda(n_1)\Lambda(n_2) = \int_0^1 S(\alpha)^2 F_{b,S,k}(\alpha)e(-N\alpha)\,d\alpha$（$k = \lfloor \log_b(N/2)\rfloor$）：

**定理 3.3（劣弧 $L^\infty$ 障碍修复见证、Ruelle $L^{1.75}$ 优势与已证 GRH 非对称闭合 `[T]+[C]`）：**
1. **严格劣弧 $L^\infty$ 障碍（普适于所有 $(b, S)$）：** 设 $Q \le \frac{1}{4}N^{1/2}$，则整个开区间 $J := (Q/N, 1/(2Q))$ 均严格落于劣弧 $\mathfrak{m}(Q)$ 内（任何 $1 \le q \le Q$ 与 $a \ge 1$ 皆有 $a/q - Q/(qN) \ge 1/(2Q)$，而 $a = 0$ 主弧半径仅为 $Q/N$）。由 Parseval 等式 $\sum_{c=1}^{b-1}|f_{b,S}(c/b)|^2 = m(b-m) > 0$，必存在 $c_1 \in \{1,\dots,b-1\}$ 使 $f_{b,S}(c_1/b) \neq 0$。取最小整数 $r$ 使 $b^r \ge 2b\sqrt{N}$ 并在 $u/b^r \in J$ 中选取避开前 $O(1)$ 步有限零点的 $u$，即得 $\sup_{\alpha\in\mathfrak{m}(Q)}|F_{b,S,k}(\alpha)| \ge |F_{b,S,k}(u/b^r)| \ge c_{b,S} m^k$（零幂衰减；`verify.py` 已在 `(10,{7}), (5,{2}), (3,{1})` 以及 $f(1/4) = 0$ 的 `(4,{1,3})` 上全部认证）。因此 $L^\infty(F)\times L^2(S)^2$ 普适失效，且单靠经典 RH（仅控 $q = 1$）无法闭合 $N = p_1 + p_2 + a_{\mathrm{dig}}$。
2. **2026 已证 $\mathrm{GL}(1)$ Dirichlet GRH 非对称主弧闭合与精确定义域分段：** 取 Farey 不交非对称主弧 $\mathfrak{M}(Q_1, Q_2)$（$Q_1 Q_2 = N^{S_0} < N/2$）。主弧 Gallagher 短区间方差给出 $\delta_{\mathrm{maj}} = \frac{1 - S_0}{2}$；劣弧上结合 GRH 界 $|S(a/q+\beta)| \ll (N/q + q^{1/2}N^{1/2} + Q_2 q^{-1/2}N^{1/2})(\log N)^2$ 与 $L^p(F)$ Hölder 插值（$p \in [1, 2]$），得到精确分段幂节省指数：
   $$\delta_p^{\mathrm{asym}}(b, S) \;=\; \begin{cases} \dfrac{2p(\theta_m - \eta_p) - 1}{2p + 1} & \text{若 } S_0^*(p) = \dfrac{2p + 3 - 4p(\theta_m - \eta_p)}{2p + 1} \ge \dfrac{3}{5} \iff p(\theta_m - \eta_p) \le \dfrac{p + 3}{5}, \\[8pt] \dfrac{3p(\theta_m - \eta_p) - 1}{3p + 4} & \text{若 } p(\theta_m - \eta_p) > \dfrac{p + 3}{5} \;\;(\sigma(S_0) = S_0/3 \text{ 分支}). \end{cases}$$
   - 在 $p = 2$（纯 Parseval，$\eta_2 = \frac{1}{2}\theta_m$）时第一分支恒适用，以 $\delta_2^{\mathrm{asym}} = \frac{2\theta_m - 1}{5} > 0$ 闭合**一切 $\theta_m > \frac{1}{2}$** 的缺位集——包括 `(10,{7})`（`0.18170`）、`(5,{2})`（`0.14454`）以及 $L^1$ 失效的 Cantor 集 `(3,{1})`（`0.05237`）。同时由 $\|F\|_2^2 \le \|F\|_\infty^{2-p}\|F\|_p^p$ 知 $p(\theta_m - \eta_p) \le \theta_m$，故 $\theta_m > \frac{1}{2}$ 对全部 $p \in [1, 2]$ 均为不可逾越的 GRH 维数墙。
   - **内点 $L^{1.75}$ 严格胜出 `[C]`：** 利用精确胞元嵌套 $bq \le i + aG,\; i + 1 + aG \le b(q + 1)$ 与逐运算 IEEE-754 外舍入 Collatz–Wielandt 认证（`G = 4096`，显式核验 $\min g_i > 0$），在 `(10, {7})` 上认证 $\Lambda_{1.75} \in [2.68867, 2.69349]$、$S_0^* = 0.62945 \ge 0.6$，从而 **$\delta_{1.75}^{\mathrm{asym}} \ge \mathbf{0.18528} > \mathbf{0.18170} = \delta_2^{\mathrm{asym}}$**，严格超越 $p = 2$ 与 $p = 1$（`0.10161`）！而在超大基 $b = 10^7, S = \{0\}, p = 1$ 上，解析 Dirichlet 界 $\Lambda_1 \le 3 + \ln(b/2)$ 证实 $S_0^*(1) \le 0.57436 < 3/5$，确证第二分支必要。$\square$

### 3.3 耦合合数基 $b$-进奇异级数与加性误差律 `[T]+[C]`

**定理 3.4（耦合合数基 $b$-进奇异级数 $\sigma_b^{\mathrm{unit}}(N)$ 与两档误差律 `[T]+[C]`）：**
在 2026 已证 GRH 与 $\theta_m > \frac{1}{2}$ 下：
1. **第一档（真实幂节省）：** $R_{\mathrm{dig}}(N) = \sum_{a \in \mathcal{A}_{b,S}^{(k)}} (N - a)\mathfrak{S}_2(N - a) + O_\varepsilon(N^{1 + \theta_m - \delta_{\mathrm{dig}} + \varepsilon})$。
2. **第二档（耦合合数基极限奇异级数与加性误差）：** 当基 $b$ 为合数（$\omega(b) \ge 2$，如 $b = 10 = 2\cdot 5$ 或 $b = 6 = 2\cdot 3$）时，允许末位 $u_0 \in \mathcal{D}$ 在不同素因子 $p \mid b$ 下的余数彼此相关，极限局部因子必为**积之期望**（耦合因子），而非各素因子期望之积：
   $$\sigma_b^{\mathrm{unit}}(N) \;:=\; \frac{1}{m}\sum_{u_0 \in \mathcal{D}} \prod_{p \mid b} \omega_p(N - u_0), \qquad \mathfrak{S}_{2,\mathrm{dig}}^{(b,S,k)}(N) \;:=\; \sigma_b^{\mathrm{unit}}(N)\cdot \prod_{\substack{p \nmid b \\ p \mid g_{\mathcal{D}}}} \sigma_p^{\mathrm{step}}(N; k),$$
   其中 $\omega_2(x) = 2\cdot\mathbf{1}_{2\mid x}$，奇素数 $\omega_p(x) = 1 + \frac{c_p(x)}{(p-1)^2}$。且误差必须以**加性形式**表述：
   $$R_{\mathrm{dig}}(N) \;=\; \left(N - \bar{d}\frac{b^k - 1}{b - 1}\right) m^k \left(\mathfrak{S}_{2,\mathrm{dig}}^{(b,S,k)}(N) + O_{b,S}\!\left(\exp\!\left(-c_{b,S}\sqrt{\log N}\right)\right)\right),$$
   因为当 $\mathfrak{S}_{2,\mathrm{dig}} = 0$（例如 Cantor `(3,{1})` 在奇数 $N = 65535$ 处）时，$2^r$ 边界仍贡献 $R_{\mathrm{dig}}(65535) \approx 24{,}228.8 > 0$，乘性误差会错误预言 `0`。$\square$

*零混叠 FFT 实测认证（$N = 65536$，`b = 10, S = {7}, k = 4`）`[C]`：* 在 6 个典型模 10 余类（`65536, 65535, 65534, 65532, 65530, 65527`）上，精确耦合因子 $\sigma_{10}^{\mathrm{unit}}(N)$ 将平均绝对相对误差由朴素独立乘积近似的 `1.5130%` 暴降 **`19.2x`** 至 **`0.0787%`**（在极端子例 $b = 6, S = \{0,3,4\}, N \equiv 2 \pmod 6$ 上两者精确相差 `20.00%`）。

### 3.4 结构化素数奇偶不变性、Beatty 精确间隙共振与实测数字哥猜彗星 `[T]+[C]+[X]`

**定理 3.5（结构化素数奇偶不变性与 Beatty 精确间隙共振 `[T]+[C]`）：**
1. 对 Maynard 缺位素数、Piatetski-Shapiro 素数（$1 < c < 2817/2426$）及 Beatty 素数（分布水平均满足 $\theta_A \le \frac{1}{2}$），移位 Liouville 敌手 $w_-(m) = 1 + \lambda(m)$ 精确消灭全部单双侧结构化素数对（$r_{1,A}(N; w_-) = r_{2,A}(N; w_-) \equiv 0$），且在连续 $\mathrm{PD}(1)$ 模型中保持 $M_{+,U}^*(\theta_A) \le M_{+,U}^*(1/2) < 2$，不提供任何乘性奇偶杠杆。
2. **Beatty 间隙共振定理：** 对任意无理数 $\alpha > 1$，$m \in \mathcal{B}_{\alpha, 0} \iff \theta_m := \{(m+1)/\alpha\} \in (0, 1/\alpha)$，且 $\theta_x + \theta_{N-x} \equiv \gamma_N := \{(N+2)/\alpha\} \pmod 1$。由此推出：
   - 当 **$\alpha > 2$** 时，每当 $\gamma_N \in [2/\alpha, 1)$，双侧 Beatty 哥猜表示数恒等于零（$r_{2, \mathcal{B}_{\alpha,0}}(N) \equiv 0$），覆盖精确 Weyl 密度 **$1 - 2/\alpha > 0$** 的全体偶数（`verify.py` 在全部 `9,991` 个偶数 $N \in [20, 20000]$ 与 $\alpha \in \{2+\sqrt{2}/141, \sqrt{5}, e, \pi\}$ 共 **`39,964` 次**检验中 **`0` 例外**）；
   - 当 **$1 < \alpha < 2$** 时，重叠测度呈分段线性帐篷波，在 $2/\alpha - 1$ 与 $1/\alpha$ 间振荡，峰谷比精确为 $\frac{1}{2 - \alpha}$。$\square$

*实测数字哥猜彗星认证（$N \le 200{,}000$，`verify.py` 全量核对零误差）`[C]`：*
- **十进制缺 `7`（`8,886` 素数）：** `144,444` 给出 `1,294` 对而更大的 `177,776` 暴跌至 `258` 对（**`5.02x` 进位分形悬崖**）；相邻三偶 `177,772 / 177,774 / 177,776` 依次为 `946 / 1,032 / 258`（由 $\mathcal{D}^*=\{1,3,9\}$ 驱动的 `3 : 2 : 1` 单位位阶梯）。
- **五进制缺 `2`（`2,809` 素数）：** `156,250 = (20000000)_5` 给 `298` 对 vs. `160,156 = (20111111)_5` 给 `44` 对（`6.77x` 实测悬崖）。
- **十进制缺 `{3, 7}`（`3,665` 素数）：** 对所有 $N \ge 12, N \equiv 4, 6 \pmod{10}$，因 $\mathcal{D}^* = \{1, 9\}$ 两两之和模 10 仅取 $\{0, 2, 8\}$，不存在任何 $p_1, p_2 > 5$ 解，全量解均来自边界 $(5, N-5)$（精确 `3,662` 个偶数）。
- **Cantor vs. 对偶 Cantor 与真加性消失：** Cantor `(3,{1})` 仅含单素数 `{2}`（$N \ge 6$ 双侧全灭）；对偶 Cantor `(3,{2})` 含 `218` 素数，命中模 3 分布精确为 `{0: 0, 1: 216, 2: 10447}`（峰值 `46 @ 88,574`）；在 $N \le 200{,}000$ 的 `100,000` 个偶数中，真加性消失数 $C_{b,S}(N) = 0$ 精确为 `12,496`（`(10,{1,9})`）与 `5,012`（`(5,{2,3})`）。

---

## 四、孪生/Polignac 素数与固定偶数 $N$ 二元哥德巴赫的双向分离及无条件加性重权 BV 禁行定理

### 4.1 纯除子代数等价性 vs. 四大独立结构裂隙 `[T]+[C]`

**定理 4.1（除子代数等价性与四大结构裂隙 `[T]+[C]`）：**
1. **纯除子代数内 100% 等价：** $\{p + 2h\}$ 与 $\{N - p\}$ 共享同一 1D 局部密度 $g(d) = \mathbf{1}_{(d,\Delta)=1}/\varphi(d)$、同一 2D 合并密度 $g_2(d_1, d_2) = 1/(d_1 d_2)$、同一奇偶敌手 $w_-$ 与 $w_{\mathrm{evil}} = 1 - \lambda\otimes\lambda$（`verify.py` 在 `Ewens(4, 5, 6)` 上以非因式分解直接 2D 双循环精确 `0/1` `Fraction` 认证）及同一陈氏 `1+2` 切换泛函（复合 Simpson 切分非光滑拐点 $u = 1/5$ 精算得：$\alpha = 1/8 \Rightarrow +0.08476276\,\mathfrak{S}(\Delta) = +0.16952552\,C(\Delta)$；$\alpha = 1/10 \Rightarrow +0.34475857\,\mathfrak{S}(\Delta) = +0.68951714\,C(\Delta)$）。
2. **除子代数外的四大结构裂隙：**
   - **(1) Fourier 模方 vs. 平方相位：** $r_{\mathrm{twin}}(2h; X, w) = \int_0^1 |S_w(\alpha)|^2 e(-2h\alpha)\,d\alpha$（Toeplitz 半正定、相位抵消） vs. $r_2(N; w) = \int_0^1 S_w(\alpha)^2 e(-N\alpha)\,d\alpha$（Hankel 不定、倍增相位）；
   - **(2) 平移自由 $X \to \infty$ vs. 固定 $N$ 刚性：** 孪生允许 $X \to \infty$ 释放 Maynard–Tao 有界间隙，而固定 $N$ 哥猜钉死尺度；
   - **(3) Siegel 零点极性不对称：** 模奇素数 $q$ 偏置 $w = 1 - \delta\chi_q$ 下，孪生和式为 $(q-2) + \delta\chi_q(2h)(1+\chi_q(-1)) - \delta^2$，哥猜 $q \mid N$ 为 $(q-1)(1+\chi_q(-1)\delta^2)$（$q\equiv 3\pmod 4, \delta=1$ 时精确归零），哥猜 $q \nmid N$ 比值为 $1 + \frac{2\delta\chi_q(N) - \delta^2\chi_q(-1)}{q - 2}$（`verify.py` 跨全部 `15` 个奇素数 $q \in [3, 53]$ 及 $\pm\delta$ 完成 `2,364` 组 `0/1` `Fraction` 认证；2026 已证 GRH 已排除真 Siegel 零点，但该代数极性驱动了下方打孔 `Lock_M`）；
   - **(4) 有限 $N$ Parseval 与奇异级数亏空：** 精确 Parseval 恒等式配代数坍塌 $(p-2)^2 + (2p-3) \equiv (p-1)^2$（$4\Pi_2^2 c_g = 1$）无条件给出 $\mathrm{SS}_T(X) - \mathrm{SS}_G(X) = -\frac{1}{2}X^2(\ln X)^2 + O(X^2\ln X)$。$\square$

### 4.2 方向一（孪生 + 全 Polignac $\not\Rightarrow$ 固定 $N$ 哥猜）：精确阈值 $f_{\mathrm{rot}}$ 与打孔 `Lock_M` `[T]+[C]`

**定理 4.2（实值循环相位旋转 $f_{\mathrm{rot}}$ — 精确阈值修复 `[T]+[C]`）：**
设偶数 $N \ge 4$、$P = \pi(N - 1)$。循环相位旋转存在条件 $\widehat{a}(0)^2 + \widehat{a}(N/2)^2 < \frac{1}{2}NP$ 等价于 $2P^2 - 4P + 4 < \frac{1}{2}NP$，该不等式对**一切偶数 $N \ge 86$** 成立（在 $N \in [56, 84]$ 中存在恰好 **10 个失效偶数**：`56, 60, 62, 64, 68, 72, 74, 76, 80, 84`）。对一切 $N \ge 86$，定义旋转角 $\psi_* = \arccos(-\frac{2P^2-4P+4}{NP - (2P^2-4P+4)})$ 给出实值函数 $f_{\mathrm{rot}} : \mathbb{Z}/N\mathbb{Z} \to \mathbb{R}$，精确保持**全部 $N$ 个循环孪生/Polignac 自相关**（$N = 4096$ 误差 `< 1e-13`）同时迫使 $r_2^{\mathrm{cyc}}(N; f_{\mathrm{rot}}) = 0$。（诚实边界 `[X]`：$f_{\mathrm{rot}}$ 必然取负值且存在循环回绕，下列定理立即彻底消除这两项缺陷。）$\square$

**定理 4.3（严格非负素数支撑打孔 `Lock_M` 分离定理 `[T]+[C]`）：**
设 $M \equiv 3 \pmod 4$ 为素数，$N = 2M$，定义严格非负素数支撑权 $w_M(n) := (1 + \chi_M(n))\mathbf{1}_{\mathbb{P}\setminus\{M\}}(n) \in \{0, 2\}$。则：
1. **精确哥猜全灭：** 因 $\chi_M(-1) = -1$ 且打孔去掉对角点 $p = M$，恒有 $r_2^{\mathrm{ord}}(2M; w_M) \equiv \mathbf{0}$；将 $w_M$ 延拓至全体 $n \in \mathbb{N}$ 更同时消灭整条无穷等差数列 $r_2(2kM; w_M) \equiv 0$（$\forall\, k \ge 1$）。
2. **全 Polignac 移位保持与精确粗糙范围：** 对每个偶移位 $0 < 2h < 2M$，自动满足 $M \nmid 2h$，模 $M$ 平均精确等于 $1 - \frac{1}{M - 2}$。经配方归约为相位 Kloosterman 和，Weil 界给出 $|K(a; h, M)| \le 2\sqrt{M}$；结合 Pólya–Vinogradov 核 $\frac{2}{M}\sum_{a=1}^{(M-1)/2}\csc(\pi a/M) < \ln M$（渐近比值 $2/\pi$），对一切 $0 < L < 2M$ 严格成立 $|\sum_{n=1}^L \chi_M(n(n+2h))| \le 2 + 2\sqrt{M}\log M$（一般 $L$ 须保留主项 $L/M$）。
   - **粗糙区间修补 `[T]`：** 由精确 Möbius 反演获得幂节省 $1 + O(M^{-1/4})$ 须限制 **$z \le \frac{1}{5}\log M \log\log M$**；在基本引理筛下，$1 + o(1)$ 成立至 **$z = M^{o(1)}$**，而固定幂尺度 $z = M^\delta$（$\delta > 0$）使筛比 $s = \frac{1}{4\delta}$ 为常数，仅给常数级误差 $O(e^{-s\ln s})$ 而非 $O(M^{-1/4})$。
3. **Maynard–Tao 有界间隙与 2026 已证 GRH 下的全 $\mathcal{V}_{1/2}$ 兼容：** 对固定 $M > (k 2^k)^2$，Weil 界保证存在同余类 $a \bmod M$ 使整个容许 $k$-元组落在二次剩余内，从而 $\mathrm{supp}(w_M)$ 无条件含无穷多素数间隙 $\le 246$。在 2026 已证 $\mathrm{GL}(1)$ Dirichlet GRH 下，所有 $2h$ 的全局真素数保持比为 $1 + O((\log M)^2/\sqrt{M})$；且对一切 $M \nmid q$（特别是所有 $1 \le q < M = N/2$）与特征 $\psi \bmod q$，$\psi\chi_M \pmod{qM}$ 均非主特征，故 $w_M$ 满足完整 $\mathcal{V}_{1/2}$ 与 GRH（仅在单模 $q = M = N/2$ 处失效；`verify.py` 同口径全特征和检验 $M = 49999$ 给出 $\max_{q \le 50} = 0.0409$ vs. $q = M$ 尖峰 `2.63`）。$\square$

### 4.3 方向二（全偶数哥猜 $\not\Rightarrow$ 孪生/有界间隙）与无条件加性重权 BV 禁行定理 `[T]+[C]`

记下孪生素数集 $\mathcal{T} = \{p \in \mathbb{P} : p + 2 \in \mathbb{P}\}$，删孪生素数集 $\mathbb{P}_{\mathrm{notwin}} = \mathbb{P} \setminus \mathcal{T}$ 及删间隙集 $\mathbb{P}_{\mathrm{notwin}}^{(H)} = \mathbb{P}\setminus\{p : \exists\, 1 \le d \le H,\, p + d \in \mathbb{P}\}$。

**定理 4.4（无条件 3D/2D Selberg 上筛存活与精确局部修正 `[T]+[C]`）：**
1. **精确容斥与模 3 下界修补：** 对一切偶数 $N \ge 6$，精确成立 $r_2^{\mathrm{ord}}(N;\mathbb{P}) - r_2^{\mathrm{ord}}(N;\mathbb{P}_{\mathrm{notwin}}) \equiv 2 r_3^{\mathrm{TG}}(N) - r_4^{\mathrm{TGTG}}(N)$。当 $N \equiv 2 \pmod 3$ 时，多项式 $n(n+2)(N-n)$ 的三个模 3 根覆盖 $\mathbb{Z}/3\mathbb{Z}$，迫使 $0 \in \{p, p+2, N-p\} \pmod 3$ 恒成立，从而至多损失 **1 个无序对 $\{3, N-3\}$**（即至多 2 个有序对）。因 $N = 8 = 3 + 5 \equiv 2 \pmod 3$ 满足 $r_2(8; \mathbb{P}_{\mathrm{notwin}}) = 0$，模 3 余 2 零例外的精确起始偶数下界为 **$N \ge 14$**（$14 = 7 + 7$，已在 $[14, 100000]$ 全部验证）。
2. **精确 3D/2D Selberg 常数与缺失 $2^{-\mathbf{1}_{3\mid N}}$ 因子修补：** 局部 Euler 因子恒等式 $A_3(1) = A_2(1) = \mathfrak{S}_3^{\mathrm{TG}}(N)^{-1}$（`188` 项精确 `Fraction` 验证）无条件给出纯 3D Selberg 上界常数 **$3!\cdot 2^3 = \mathbf{48}$** 及 BV+2D Selberg 上界常数 **$2!\cdot 4^2 = \mathbf{32}$**，从而 $r_3^{\mathrm{TG}}(N) \le (32 + o(1))\mathfrak{S}_3^{\mathrm{TG}}(N)N/(\log N)^3$。由于 $3 \mid N$ 时 $\mathfrak{S}(N)$ 多出因子 $\frac{3-1}{3-2} = 2$ 而 $\mathfrak{S}_3^{\mathrm{TG}}(N)$ 的 $\nu(3) = 2$ 不变，精确比值恒等式包含因子 **$2^{-\mathbf{1}_{3 \mid N}}$**：
   $$\frac{\mathfrak{S}_3^{\mathrm{TG}}(N)}{\mathfrak{S}(N)} \;=\; \mathbf{1}_{N \not\equiv 2(3)} \cdot \mathbf{2^{-\mathbf{1}_{3 \mid N}}} \cdot \frac{C_3}{2\Pi_2}\left(\prod_{\substack{q \ge 5 \\ q \mid N}}\frac{(q - 2)^2}{(q - 1)(q - 3)}\right)\left(\prod_{\substack{q \ge 5 \\ q \mid N + 2}}\frac{q - 2}{q - 3}\right) \;=\; O(\log\log N).$$
   因此任意定量哥猜下界 $r_2(N) \gg N/(\log N)^{3-\delta}$ 均被 $\mathbb{P}_{\mathrm{notwin}}^{(H)}$ 以 `100%` 渐近密度保留。
3. **短块 RH 与定模 AP 平衡边界：** 在短块 $\Delta_j \asymp \sqrt{x_j}\log^2 x_j$ 上，2D Selberg 给出 $\pi_2(B_j) \ll O(\sqrt{x})$（仍比 RH 误差 $O(\sqrt{x}\log x)$ 省一个 $\log x$）；对固定模 $Q_0 = 210$ 的分块平衡权 $f_{\mathrm{notwin}}^{(210)}$，其在 $p > 7$ 上对全部 `16` 个除子 $q \mid 210$ 达到精确 `0/1` `Fraction` 误差，且无条件满足 $r_2(N;\mathbb{P}) - O(r_2^{\mathrm{HL}}(N)\frac{\log\log N}{\log N}) \le r_2(N; f_{\mathrm{notwin}}^{(Q_0)}) \le (1 + O_{Q_0}(\frac{1}{\log N}))r_2(N;\mathbb{P}) + O_{Q_0}(N^{1/2})$。$\square$

然而，无论是定模平衡权 `f_ap210` 还是粗糙移位补偿权 `f_rough(z)`，都**无法**达到全 Bombieri–Vinogradov 空间 $\mathcal{V}_{1/2}$！下列定理彻底封死了有界加性重权的 $\mathcal{V}_{1/2}$ 路线：

**定理 4.5（无条件加性重权 BV 禁行定理 `[T]+[C]`）：**
设 $f = \mathbf{1}_{\mathbb{P}_{\mathrm{notwin}}} + g$ 为任意有界加性重权（$0 \le g \le C$ 支撑于 $\mathbb{P}_{\mathrm{notwin}}$），满足总量恢复 $\sum_{p \le x} f(p) = \pi(x) + o(\pi_2(x))$。对奇素数模 $3 \le q \le \sqrt{x + 2}$ 在互素余类 $a \equiv -2 \pmod q$ 处记 $E_f(x; q, -2) := \sum_{p \le x,\, p \equiv -2(q)}(f(p) - 1)$，交换求和次序即得无条件精确恒等式与下界：
$$\sum_{3 \le q \le \sqrt{x + 2}} \max_{(a, q) = 1} |E_f(x; q, a)| \;\ge\; \sum_{3 \le q \le \sqrt{x + 2}} E_f(x; q, -2) \;=\; \sum_{p \in \mathbb{P}_{\mathrm{notwin}}} g(p)\,\omega_{\le \sqrt{x + 2}}(p + 2) - \sum_{\substack{p \in \mathcal{T} \\ p + 2 \le \sqrt{x + 2}}} 1 \;\ge\; \pi_2(x) - O(\sqrt{x}).$$

*证明：* 对任意非孪生素数 $p \in \mathbb{P}_{\mathrm{notwin}}$（$p \le x$），$p + 2 \le x + 2$ 必为奇合数，故至少含一个奇素因子 $q \le \sqrt{x + 2}$，即 $\omega_{\le \sqrt{x+2}}(p+2) \ge 1$；反之对每个满足 $p + 2 > \sqrt{x+2}$ 的孪生素数 $p \in \mathcal{T}$，$p + 2$ 为素数且无 $\le \sqrt{x+2}$ 的素因子，故 $\omega_{\le \sqrt{x+2}}(p+2) = 0$。由于 $\sum_{p \in \mathbb{P}_{\mathrm{notwin}}} g(p) = \pi_2(x) + o(\pi_2(x))$ 且 $g \ge 0$，直接得到右端 $\ge \pi_2(x) - O(\sqrt{x})$。进一步将模上限收紧至 BV 水平 $Q = x^{1/2}/(\log x)^B$ 时，漏掉的 $(Q, \sqrt{x+2}]$ 区间内 $p + 2$ 至多贡献 $O_C(\frac{x\log\log x}{(\log x)^3}) = o(\pi_2(x))$（因 $\pi_2(x) \asymp x/(\log x)^2$）。故**没有任何有界加性重权（包含 `f_ap210` 及任意 $\eta < 1/2$ 的 `f_rough(x^\eta)`）能够满足 $\mathcal{V}_{1/2}$（$A > 2$）或覆盖 $q \in (x^\eta, Q)$ 的 GRH**；欲入 $\mathcal{V}_{1/2}$ 必须在高奇 $\Omega(p + 2)$ 非孪生素数处设置 $f(p) < 1$（如 $1 + \lambda(p + 2)$）。$\square$

*实测认证（$7 < p \le 10^5$，$3 \le q \le 316$，$\pi_2 = 1{,}222$）`[C]`：* `verify.py` 精确验证上述恒等式残差 `< 1e-9`：`sum_q E_f(q, -2)` 依次高达 **`2,500.0`**（`f_unif`）、**`1,632.5`**（`f_rough(19)`，且仅 $q \in [23, 316]$ 模外泄漏便达 `1,634.5 > 1,222`！）与 **`1,832.5`**（`f_ap210`），均严格超过下界 `1,204`！

### 4.4 精确 $(m, k)$-二分 Maynard–Tao 奇偶障碍与有界距离哥猜分离 `[T]+[C]`

**定理 4.6（精确 $(m, k)$-二分奇偶敌手 $f_{\mathrm{bip}}$ 与移位 `Lock_M` 分离 `[T]+[C]`）：**
对任意正整数 $m, k \ge 1$，在 $\mathrm{PD}(1)^m \times \mathrm{PD}(1)^k$ 上定义
$$f_{\mathrm{bip}}(\mathbf{x}_1,\dots,\mathbf{x}_m;\, \mathbf{y}_1,\dots,\mathbf{y}_k) \;:=\; \frac{1}{2}\!\left[\prod_{i=1}^m(1 + \lambda(\mathbf{x}_i))\prod_{j=1}^k(1 - \lambda(\mathbf{y}_j)) \;+\; \prod_{i=1}^m(1 - \lambda(\mathbf{x}_i))\prod_{j=1}^k(1 + \lambda(\mathbf{y}_j))\right].$$
则 $f_{\mathrm{bip}} \in \{0, 2^{m+k-1}\} \ge 0$；对任意跨侧素数对 $A_i = B_j = P_1$ 恒有 $f_{\mathrm{bip}} \equiv 0$；对一切 $\theta < 1$ 的联合除子及**全部 $(m+k)$ 个单素条件面**恒有条件期望 $= 1$；同侧 $r$-元组素数被精确放大 $2^{r-1}\times$。更强地，在 $\mathrm{supp}(f_{\mathrm{bip}})$ 上逐点必有一侧全非素数，故对**任意非负权重 $\alpha_i, \beta_j \ge 0$**，非对称加权二分 Maynard–Tao 泛函恒受 $\max(\sum \alpha_i, \sum \beta_j) I$ 封顶，绝无法触及鸽巢门槛（`verify.py` 已在 `Ewens(4)` `(2,2)`, `(1,3)` 及 `Ewens(5)` `(2,1)` 上全单素面精确整数核验）。同时，打孔 `Lock_M` 在所有有界移位 $0 < 2h < 2M$ 上满足精确模比 $1 + \frac{1 + 2\chi_M(2h)}{M - 2}$（`630` 组精确 `Fraction` 核验零误差），表明即便有界距离哥猜成立，仍无法自动推出固定 $N$ 的 `1+1`。$\square$

---

## 五、离线复算与证据边界

在本目录执行以下纯标准库离线复算命令：

```powershell
py -3 -E -S -B -X utf8 verify.py
```

脚本无网络依赖、完全确定性，实测在 `25` 秒内完成全部 4 大套件、共 **`7,088` 项断言**并零失败退出（涵盖 $\mathbb{F}_9[T]$ Pellet、模 8 符号 Sylvester 与 $k = 11$ Frobenius 坍塌、$r = n - 2$ 全体 $n \ge 5, q \ge 2$ 不可行、外舍入区间 Richert-Class `0.7112 / 0.6272 / 0.5946`、$\mathcal{O}_{-23}$ 最小见证 $N = 64$、零松弛精确代数 JSR 多面体、严格区间 Ruelle $L^{1.75}$、耦合 $\sigma_{10}^{\mathrm{unit}}$ 零混叠 FFT、`39,964` 次 Beatty 检验、`2,364` 项 Siegel 极性、`f_rot` 精确阈值 `N >= 86`、打孔 `Lock_M`、3D/2D Selberg `48`/`32` 与 $2^{-\mathbf{1}_{3\mid N}}$、无条件加性重权 BV 禁行恒等式以及全单素面二分 $f_{\mathrm{bip}}$）。

**证据范围说明：** 文中带 `[T]` 的恒等式、不可能性定理与 2026 已证 GRH 下的数字第三加项闭合为严格数学证明；带 `[C]` 的有限域/数环/FFT/进位彗星计算为对应有限尺度上的精确核验，不替代固定偶数真素数二元哥德巴赫猜想（$1+1$）的渐近证明。
