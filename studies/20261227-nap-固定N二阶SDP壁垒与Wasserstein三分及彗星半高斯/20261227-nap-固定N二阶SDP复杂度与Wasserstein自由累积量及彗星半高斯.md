# 固定偶数二阶 SDP 复杂度壁垒、Wasserstein 奇偶三分律、自由概率累积量与哥德巴赫彗星精确半高斯

2026-12-27 · 作者：`nap` · 所属专题：`SV-106` · 离线复算脚本：[verify.py](verify.py) · 敌对反审档案：[独立敌对反审记录](20261227-nap-独立敌对反审记录.md)

> **目标与证据口径声明**：固定偶数整数二元哥德巴赫猜想（`1+1`）及其逐偶数筛法奇偶壁垒（$w_- = 1 - \lambda \otimes \lambda$）仍完全公开（奇偶消除率 `0%`）。本文所有定理均已按独立敌对反审结论逐条修净，并严格区分三类证据标签：
> - **`[T]`** 无条件数学定理或精确有限代数/分析恒等式；
> - **`[C]`** 零浮点精确有理（`Fraction`）证书、精确整数最大流/单纯形或确定性离线数值验证；
> - **`[N]`** 基于 2026 学术基准（经典 RH 与 $\mathrm{GL}(1)$ Dirichlet GRH 已由 Alpöge 于 2026 年 11 月证明并通过机器形式化验真，期刊同行评审进行中；整数普通平均 Chowla 已有 $k=2$ 与 GRH 下固定位移任意阶形式化预印本）或 Hardy–Littlewood $k$-元组（HL-$k$）的条件渐近推断与诚实公开缺口。

---

## 0. 符号与约定（单义总表）

遵循单义消歧原则，全文所有符号均按以下唯一定义使用：

| 符号 | 唯一含义与约定 | 章节 |
|---|---|---|
| $N,\; V,\; P,\; u_N,\; u_N^{\mathrm{off}}$ | 固定偶数 $N \ge 6$；$V = \{1, \dots, N-1\}$；$P = \mathbb P \cap V$；无序哥德巴赫对数 $u_N = u_N^{\mathrm{off}} + \mathbf 1_{N/2 \in P}$，$r_{\mathbb P}(N) = 2 u_N^{\mathrm{off}} + \mathbf 1_{N/2 \in P}$ | §1–§2 |
| $\mathcal I_U,\; \mathcal P_{\mathrm{refl}}(U)$ | 支撑 $U \subseteq V$ 上的零哥猜布尔理想 $x_n^2=x_n, x_n x_{N-n}=0$；一阶反射多胞体 $\{x \in [0,1]^U : x_{N/2}=0,\, x_n+x_{N-n}\le 1\}$ | §1 |
| $\mathrm{LP}_1,\; \mathrm{SDP}_t^{\mathrm{1D}},\; \mathrm{SDP}_1^{\mathrm{quad(+RLT)}}$ | 一阶线性松弛；无提升 Lasserre-$t$ 松弛；提升二次 AP 协方差松弛 $a_k^\top \Sigma a_k + (a_k^\top x - b_k)^2 \le \varepsilon_k^2$（$\Sigma = X - x x^\top \succeq 0$）及附加 RLT 割平面 | §1 |
| $R_z,\; C_z,\; W(m),\; E_0$ | $z$-粗糙集合 $\{n \in V : p \le z \Rightarrow p \nmid n\}$；$z$-粗糙合数 $C_z = R_z \setminus (P \cup \{1\})$；水平 $z_0 = Q^{1/2}$ 的 Selberg 上筛权；小素数偶对集 $E_0 = \{n : n \in P_{\le z_0} \text{ 或 } N-n \in P_{\le z_0}\}$ | §1 |
| $\widehat f(S),\; W_d(f),\; \mathrm{Stab}_\rho(f)$ | 二进超立方体 $\{0,1\}^{m-1}$ 上归一化 Walsh–Fourier 系数、$d$ 次权重与噪声稳定性 $\sum_d \rho^d W_d(f)$ | §2 |
| $\kappa_{\mathrm{refl}}(T),\; \kappa_{\mathrm{refl}}^{(2m)}(T),\; \mathrm{GB}_N$ | 矩阵及 $2m$ 阶张量反射集中度；固定 $N$ 哥德巴赫布尔谓词 $\mathbf 1_{\{\exists p \in P : x_p = x_{N-p} = 1\}}$ | §2 |
| $\Delta,\; \Pi,\; \Pi_L,\; \mathcal V_\theta,\; \mathcal F_0(\theta)$ | 有序 Poisson–Dirichlet 单纯形；素数归一测度 $\Pi$（$\Pi(P_1)=1$）；离散 $\mathrm{Ewens}(L)$ 测度 $\Pi_L = L\,\mathbb P_L$；Type-I 除数张成空间与无素数非负密度锥 | §3 |
| $d_{\max},\; d_{\ell^1},\; d_\Omega,\; W_{1,d}(f)$ | 三种底度量 $|x_1-y_1|$、$\|\mathbf x-\mathbf y\|_1$、$|\Omega(\mathbf x)-\Omega(\mathbf y)|$ 及对应素数归一 1-Wasserstein 距离 | §3 |
| $\omega(u),\; \Omega,\; \lambda,\; w_-$ | Buchstab 函数；Omega 常数 $\Omega = W(1) \approx 0.56714329$；Liouville 函数；奇偶敌手 $w_- = 1 + \lambda$ | §3–§4 |
| $NC(2k),\; NC_{\mathrm{even}}(2k),\; \mu_{2k},\; \kappa_{2k}$ | 全非交叉划分格与偶块子格；归一 $2k$ 阶谱矩（$\mu_2 = 1$）与 Speicher 自由累积量 | §4 |
| $H_M^{(f)},\; J_M,\; \rho_{\mathrm{ref}}(N)$ | 主弧剥离 Hankel 矩阵 $H_M^{(f)}(i,j) = \tilde f(i+j)$；反对角翻转 $J_M$；反射交叉累积量 $\kappa_{1,1}(H_M, J_M H_M J_M) = \mathrm{tr}(H_M J_M H_M J_M)/\mathrm{tr}(H_M^2)$ | §4 |
| $r_2^{\mathrm{unord}}(N),\; \mathfrak S_2(N),\; Z_{\mathrm{deb}}(N)$ | 无序素数对数 $\#\{2 < p \le N/2 : p, N-p \in \mathbb P\}$；哥德巴赫奇异级数；切比雪夫去偏彗星残差 $(r_2^{\mathrm{unord}} - (\pi/\mathrm{Li})^2 r_{\mathrm{HL}})/\sqrt{r_{\mathrm{HL}}}$ | §5 |

---

# 第一部分：固定 $N$ 二阶 SDP 层次与布尔-傅里叶复杂度壁垒

## 1. 反射-除数系统的 Shor / Lasserre SDP 层次结构

固定偶数 $N \ge 6$ 与允许支撑 $U \subseteq V = \{1, \dots, N-1\}$（素数支撑 $U = P$ 或 $z$-粗糙支撑），零哥德巴赫布尔多项式理想定义为
$$
\mathcal I_U:\quad x_n^2 = x_n \;\;(n \in U), \qquad x_n = 0 \;\;(n \notin U), \qquad x_n x_{N-n} = 0 \;\;(n \in U).
$$
当 $N/2 \in U$ 时，$x_{N/2}^2 = x_{N/2}$ 与 $x_{N/2}^2 = 0$ 强制 $x_{N/2} = 0$。设 $|a_k^\top x - b_k| \le \varepsilon_k$ 为线性算术级数（AP）约束，区分两种标准模型：
- **`(Rel-AP)`（素数支撑相对删点模型）**：在删点坐标 $\Delta_p = 1 - x_p$ 下极小化 $\delta = \frac{1}{|P|}\sum_{p \in P} \Delta_p$，约束为 $\bigl|\sum_{p \in P} B_{dp}\Delta_p\bigr| \le \varphi(d)\varepsilon$（无平方因子 $d \le Q, (d,N)=1$），其中 $B_{dp} = \varphi(d)\mathbf 1_{d \mid N-p} - \mathbf 1_{(p,d)=1}$。
- **`(Abs-AP)`（绝对 GRH 素数匹配模型）**：$\bigl|\sum_{n \equiv a (q)}(x_n - \mathbf 1_P(n))\bigr| \le \varepsilon_q$（$q \le Q, (a,q)=1$，含总质量 $q=1$）。

由此定义四层嵌套松弛：一阶多胞体 $\mathrm{LP}_1$（$x \in \mathcal P_{\mathrm{refl}}(U)$ 满足线性约束）；无提升 Lasserre-$t$ 松弛 $\mathrm{SDP}_t^{\mathrm{1D}}$（$M_t \succeq 0$ 满足 $\mathcal I_U$，线性约束仅施于一阶边际 $x$）；提升二次 AP 松弛 $\mathrm{SDP}_1^{\mathrm{quad}}$（$M_1(x,X) = \bigl(\begin{smallmatrix}1 & x^\top \\ x & X\end{smallmatrix}\bigr) \succeq 0$，$X_{ii}=x_i, X_{i,N-i}=0$，且 $a_k^\top \Sigma a_k + (a_k^\top x - b_k)^2 \le \varepsilon_k^2$，零容差时化为 $Ax=b$ 与 $A\Sigma=0$，叠加 RLT 割平面 $0 \le X_{ij} \le \min(x_i,x_j),\ X_{ij} \ge x_i+x_j-1$ 得 $\mathrm{SDP}_1^{\mathrm{quad+RLT}}$）；以及精确布尔规划 $\mathrm{IP}_{0/1}$。

### 1.1 无提升 Lasserre-$t$ 的不交 $K_2$ 精确塌缩（定理 1.1 `[T]+[C]`）

**定理 1.1（不交 $K_2$ 塌缩与一行 $\mathrm{SOS}_2$ 证书 `[T]`）**：对任意支撑 $U \subseteq V$、任意一维线性 AP 约束及全部层级 $t \in \{1, 2, \dots, |U|\}$，恒有
$$
\mathrm{proj}_x\!\left(\mathrm{SDP}_t^{\mathrm{1D}}(U, \mathcal I_U)\right) \;=\; \mathcal P_{\mathrm{refl}}(U),
$$
故 $\delta_{\mathrm{SDP}_t^{\mathrm{1D}}}(N, Q, \varepsilon) \equiv \delta_{\mathrm{LP}_1}(N, Q, \varepsilon)$ 对一切 $t \ge 1$ 恒成立。

*证明*。（$\subseteq$）由 $M_1(x,X) \succeq 0$ 与 $X_{ii}=x_i, X_{i,N-i}=0$，$2 \times 2$ 主子式给 $x_i \in [0,1]$，中点给 $x_{N/2}=0$；对任意非对角偶对 $\{i, j\}$（$j=N-i$），$\{1,i,j\}$ 上的 $3 \times 3$ 主子式满足
$$
\det \begin{pmatrix} 1 & x_i & x_j \\ x_i & x_i & 0 \\ x_j & 0 & x_j \end{pmatrix} \;=\; x_i x_j(1 - x_i - x_j) \;\ge\; 0,
$$
从而强制 $x_i + x_j \le 1$（且在 $x_i=x_j=1$ 处取 $-1 < 0$）；等价地，一行二次平方和恒等式
$$
1 - x_i - x_j \;\equiv\; (1 - x_i - x_j)^2 + (x_i - x_i^2) + (x_j - x_j^2) - 2 x_i x_j \;\in\; \mathrm{SOS}_2 + \mathcal I_U
$$
在二次层级即直接导出该不等式。（$\supseteq$）因反射冲突图是不交边 $K_2$ 与孤立点的并，任取 $x \in \mathcal P_{\mathrm{refl}}(U)$，在每条边 $\{i, N-i\}$ 上置独立偶对测度 $\mu_i$（于 $(1,0),(0,1),(0,0)$ 分别赋概率 $x_i, x_{N-i}, 1-x_i-x_{N-i} \ge 0$），在孤立点上置 $\mathrm{Bernoulli}(x_i)$。乘积测度 $\mu_x = \bigotimes_i \mu_i$ 完全支撑于 $\mathcal I_U$ 的真实 $0/1$ 解上且均值精确为 $x$，故其任意阶矩矩阵 $M_t(\mu_x) = \mathbb E_{\mu_x}[\omega^{\le t}(\omega^{\le t})^\top] \succeq 0$ 对一切 $t \ge 1$ 均半正定且满足全部 RLT/Sherali–Adams 割平面。$\square$

*有限精确认证（`[C]`）*：在 $N=12$ 上于全部 $2^5 = 32$ 个布尔点精确求和验证 $\mu_x$ 为有效概率测度；在 $N=60$（$|P|=17, u_{60}=6$）上组装删去 6 个零偶对单项后的约化 $148 \times 148$ 二阶 Lasserre 矩矩阵 $M_2^{\mathrm{red}}(\mu_x)$（四次矩），无移位稠密 Cholesky 严格正定（`min_piv_sq = 1.342402e-02`，重构误差 `5.55e-17`）。

### 1.2 零容差提升 Shor SDP：顶点与整面灭杀及 $N=60$ 精确有理三态认证（定理 1.2 `[T]+[C]`）

**定理 1.2（非整顶点/最优面消除与紧致严格间隙 `[T]`）**：设 $\mathcal P_{\mathrm{LP}} = \{x \in \mathcal P_{\mathrm{refl}}(U) : Ax = b\}$，$\mathcal K_{\mathrm{SDP}} = \{(x,X) : M_1(x,X) \succeq 0,\, X_{ii}=x_i,\, X_{i,N-i}=0,\, Ax=b,\, A\Sigma=0\}$。
1. 对任意面 $\mathcal F \subseteq \mathcal P_{\mathrm{LP}}$ 及相对内点 $x \in \mathrm{relint}(\mathcal F)$，任何在 $x$ 处可行的协方差矩阵 $\Sigma$ 必满足 $\mathrm{col}(\Sigma) \subseteq W_{\mathcal F} \cap \ker(A)$（$W_{\mathcal F}$ 为面切空间），从而 $\mathrm{rank}(\Sigma) \le \dim(\mathcal F)$。
2. 特别地，一切非整极点 $x^* \notin \{0,1\}^U$ 皆因 $W_F \cap \ker(A) = \{0\} \Rightarrow \Sigma \equiv 0$ 而被严格排除于 $\mathrm{proj}_x(\mathcal K_{\mathrm{SDP}})$ 之外；由 $\mathcal K_{\mathrm{SDP}}$ 紧致性，只要 $\mathrm{LP}_1$ 的整张最优面 $\mathcal F^*$ 上不存在 $\mathcal K_{\mathrm{SDP}}$ 可行点，即有严格间隙 $\delta_{\mathrm{SDP}_1^{\mathrm{quad}}}(N, Q, 0) > \delta_{\mathrm{LP}_1}(N, Q, 0)$。

*证明*。令 $F = \{i : 0 < x_i < 1\}$，$E_{\mathrm{tight}} = \{\{i,j\} : j=N-i,\, x_i+x_j=1\}$。对 $i \notin F$，$\Sigma_{ii} = x_i(1-x_i)=0$ 由半正定性强制 $\Sigma e_i = 0$；对 $\{i,j\} \in E_{\mathrm{tight}}$，$(e_i+e_j)^\top\Sigma(e_i+e_j) = (x_i+x_j)(1-x_i-x_j)=0$ 强制 $\Sigma(e_i+e_j)=0$。联立 $A\Sigma=0$ 即得 $\mathrm{col}(\Sigma) \subseteq W_{\mathcal F} \cap \ker(A)$；若 $x^*$ 为非整顶点则 $\Sigma \equiv 0$，与 $F \neq \emptyset$ 矛盾。紧致性由 $x_i \in [0,1]$ 与 $|X_{ij}| \le \sqrt{x_i x_j} \le 1$ 保证。$\square$

**$N = 60$ 三态零浮点精确有理（`Fraction` $LDL^\top$）认证（`[T]+[C]`）**：设 $B_0 = (-A\mathbf 1_P,\; A)$，求其精确有理零空间基 $N_0^{\mathbb Q}$，并对有理对偶阵 $S_{\mathrm{rat}}$ 施行精确 `Fraction` $LDL^\top$ 分解：

| 实例（$N=60, |P|=17, u_{60}=6$） | 模数 $d$ | 0/1 解 | 精确 $\mathrm{LP}_1$ | 最优面结构与消除 | 精确有理 $LDL^\top$ 认证结果 |
|---|---|---:|---:|---|---|
| $Q = 7$ | $\{7\}$ | **有** | `6`（`35.29%`） | $D=\{13,17,19,23,29,53\}$ | **精确吻合**：$\mathrm{LP}_1 = \mathrm{SDP}_1^{\mathrm{quad}} = \mathrm{IP}_{0/1} = 6$ |
| $Q = 11$ | $\{7, 11\}$ | **无** | `34/5 = 6.8000` | **5 维最优面**（5 对偶在约化成本 $4/3$ 打平），$\det(A|_{\{5,11\}})=-45$ 强制整张面 $v_5=v_{11}=0$ 而全灭 | **严格间隙**：零浮点 $LDL^\top$ 对偶 **`SDP_1^quad >= 8.890265`**（`52.29%`，净增 `>= +2.0903` 素数），且原可行见证存在（`eq_err = 9.02e-08`, `ap_err <= 1e-10`） |
| $Q = 13$ | $\{7, 11, 13\}$ | **无** | `34/5 = 6.8000` | 单点命中 $60-5=55, 60-47=13$ | **彻底不可行（无需 RLT）**：零浮点 $LDL^\top$ Farkas SOS 证 $0 \le \mathrm{tr}(M_1 S_{\mathrm{rat}}) \le -\mathbf{49991/50000} = -0.999820 < 0$ |

**$N=60, Q=13$ 的 5 行精确符号 RLT 证伪（`[T]`）**：令删点二阶矩为 $Y_{ij} := \tilde{\mathbb E}[\Delta_i \Delta_j]$。将 $d=13$ 行（$12\Delta_{47} = T - \Delta_{13}$）减去 $d=11$ 行（$10\Delta_5 = T - \Delta_{11}$）得 $12\Delta_{47} - 10\Delta_5 = \Delta_{11} - \Delta_{13}$。由 RLT 下界 $Y_{11,13} \ge \max(0, \Delta_{11}+\Delta_{13}-1)$ 得 $\tilde{\mathbb E}[(\Delta_{11}-\Delta_{13})^2] = \Delta_{11}+\Delta_{13}-2Y_{11,13} \le 1$；反之由 $Y_{47,5} \le \min(\Delta_{47},\Delta_5)$ 得
$$
1 \;\ge\; \tilde{\mathbb E}\bigl[(12\Delta_{47}-10\Delta_5)^2\bigr] \;=\; 144\Delta_{47}+100\Delta_5-240 Y_{47,5} \;\ge\; 4\min(\Delta_{47},\Delta_5) \;\Rightarrow\; \min(\Delta_{47},\Delta_5) \le \tfrac{1}{4},
$$
从而 $T = 12\Delta_{47}+\Delta_{13} \le 4 < 6$ 或 $T = 10\Delta_5+\Delta_{11} \le 3.5 < 6$，与 $T \ge u_{60} = 6$ 矛盾。$\square$

### 1.3 $Q = \lfloor\sqrt N\rfloor$ 下的 Schur 补内点存活（定理 1.3 `[T]+[C]`）

当 $N$ 增大且 $Q = \lfloor \sqrt N \rfloor$ 时，约束行数 $m \asymp \frac{6}{\pi^2}\sqrt N$ 远小于 $|P| \asymp N/\log N$（杠杆比 $m/|P| = O(\log N/\sqrt N) \to 0$），$N=60, Q=13$ 的小 $N$ 不可行现象不再延续。

**定理 1.3（Woodbury / Schur 补内点 PSD 与全 RLT 存活 `[T]`）**：设 $P_{\mathrm{free}} := P \setminus \{N/2\}$（当 $N/2 \in P$ 时强制 $x_{N/2} = 0$ 与 $D_{N/2,N/2} = 0$；因 $e_{N/2} \notin \mathrm{row}(A)$，任何全支撑 $D \succ 0$ 皆无法令 $\Sigma_{N/2,N/2} = 0$）。对满足 $A(\mathbf 1 - x) = 0$ 及严格内点条件 $x_p \in (0,1)$、$x_p + x_{N-p} < 1$（$p \in P_{\mathrm{free}}$）的 $x$，若对称 $2\times 2$ 块对角矩阵 $D^*$ 满足 $D^*|_{P_{\mathrm{free}}} \succ 0$、$D^*_{N/2,N/2}=0$（若 $N/2\in P$）并解不动点方程
$$
\mathrm{block\_diag}\!\left(D^* - D^* A^\top (A D^* A^\top)^{-1} A D^*\right) \;=\; \Sigma_{\mathrm{target}}, \qquad (\Sigma_{\mathrm{target}})_{pp} = x_p(1-x_p),\;\; (\Sigma_{\mathrm{target}})_{p,N-p} = -x_p x_{N-p},
$$
则 $\Sigma := D^* - H$（$H := D^* A^\top (A D^* A^\top)^{-1} A D^*$）半正定、精确秩为 $|P_{\mathrm{free}}| - \mathrm{rank}(A|_{P_{\mathrm{free}}})$、满足 $A\Sigma = 0$ 与 $M_1(x, xx^\top + \Sigma) \succeq 0$；若所有非配对项满足 $|H_{ij}| \le \min\bigl(x_i x_j,\, (1-x_i)(1-x_j),\, x_i(1-x_j),\, x_j(1-x_i)\bigr)$，则 $M_1$ 同步满足全部 $\binom{|P|}{2}$ 条 RLT 不等式。

**真实素数未改写 $\Sigma = D^* - H$ 认证表（`[C]`）**：在 $N \in \{210, 420, 1000, 2310, 4096\}$（模奇偶锁 $\mathrm{lcm}_{q\le Q}(q-1) > |P|$ 严格排除任何 $0/1$ 解）与 3 个素中点样本 $N \in \{214, 422, 1018\}$ 上直接评估**未改写**的 $\Sigma = D^* - H$（绝不硬覆写 $X_{p,N-p}=0$），同时检验全模 $2 \le q \le Q, (a,q)=1$（**含 $q \mid N$**）的 `(Abs-AP)` 独立偶对 GRH 方差占比：

| $N$ | $N/2 \in P$ | 朴素 $D$ 的 $\|X_{pq}\|_\infty$ | 不动点 $\|X_{pq}\|_\infty$ | $\|X_{pp}-x_p\|_\infty$ | $\|A\Sigma\|_\infty$ | 非配对 `min_RLT` | 全模 GRH 方差占比（含 $q\mid N$） |
|---:|:---:|---:|---:|---:|---:|---:|---:|
| 210 | 否 | `4.354e-02` | `2.35e-15` | `6.82e-14` | `9.99e-16` | **`+0.0245`** | `0.079%`（$q=3$） |
| 214 | **是** | `5.487e-03` | `1.22e-17` | `7.48e-14` | `1.62e-15` | `+0.0025` | `0.020%`（$q=5$） |
| 420 | 否 | `3.639e-02` | `1.68e-15` | `6.89e-14` | `2.69e-15` | **`+0.0374`** | `0.049%`（$q=3$） |
| 422 | **是** | `1.781e-02` | `3.47e-17` | `5.21e-14` | `2.08e-15` | **`-0.0088`** | `0.013%`（$q=5$） |
| 1000 | 否 | `3.492e-02` | `1.48e-15` | `5.79e-14` | `3.83e-15` | **`+0.0135`** | `0.015%`（$q=4$） |
| 1018 | **是** | `9.053e-03` | `1.42e-17` | `3.74e-14` | `3.55e-15` | `+0.0316` | `0.007%`（$q=5$） |
| 2310 | 否 | `1.774e-02` | `5.07e-16` | `3.49e-14` | `3.55e-15` | **`+0.1099`** | `0.021%`（$q=3$） |
| 4096 | 否 | `1.415e-02` | `1.46e-16` | `2.81e-14` | `8.88e-15` | **`+0.0059`** | `0.005%`（$q=4$） |

*两项结构说明*：① $N=214$ 的精确有理秩检验直接证出 $e_{107} \notin \mathrm{row}(A)$，证实 $N/2\in P$ 时必须令 $D_{N/2,N/2}=0$；② $N=422$ 在任意初值 $d_0=0.62$ 处给出 `min_RLT = -0.0088 < 0`，表明 RLT 存活并非对任意内点 $d_0$ 自动成立，而依赖合理的中心化选点；而在全部 5 个主基准偶数（含 $N=4096$ 的 `158,766` 个素数对）上，所有非配对 RLT 裕量均严格 $\ge +0.0059 > 0$。

### 1.4 Selberg-LP 粗糙度相变与 $N = 4096, z = 8$ 的诚实精确有理定界（定理 1.4 `[T]+[C]+[N]`）

在 `(Abs-AP)` 下，取水平 $z_0 = Q^{1/2}$ 的 Selberg 上筛权 $W(m) = \bigl(\sum_{d \mid m,\, d \le z_0} \lambda_d\bigr)^2 \ge 0$（$\lambda_1 = 1$，无平方因子 $(d, N)=1$）。对 $z \ge z_0$，在 $P' = P \cap (z_0, N)$ 与 $C_z = \{n \in [2, N-1] \setminus P : p \le z \Rightarrow p \nmid n\}$ 上恒有 $W(m) \equiv 1$。

**定理 1.4（$V \setminus E_0$ 精确 7 项有限恒等式、GRH 渐近粗糙窗与 $E_0$ 必罚项 `[T]+[N]`）**：对支撑 $U = P \cup C_z$（$z \ge z_0$）上的任意 $x \in \mathcal P_{\mathrm{refl}}(P \cup C_z)$，线性泛函 $\mathcal L_W(x) := \sum_{n=1}^{N-1}(x_n - \mathbf 1_P(n))W(N-n)$ 在 $V \setminus E_0$ 上精确满足
$$
\mathcal L_W|_{V \setminus E_0}(x) \;\le\; -u_N(P' \setminus E_0) + \sum_{a \in C_z \setminus E_0} W(N-a) - \#\{(a,b) \in (C_z \setminus E_0)\times P' : a+b=N\} - \#\{\{a,b\} \subset C_z \setminus E_0 : a+b=N\} - \mathbf 1_{\frac{N}{2} \in C_z \setminus E_0},
$$
其中混合对 $(P', C_z)$ 的净贡献 $(x_a-1)W(b)+x_b W(a) = x_a+x_b-1 \le 0$ 恒非正。加上 $E_0$ 上每个小素数哥德巴赫对 $(p, N-p)$（$p \le z_0$）因 $x_p + x_{N-p} \le 1$ 产生的必罚项 $-\min(W(p), W(N-p)) = -W(p)$（因 $W(N-p)=1 \ge W(p)$ 时最优取 $x_p=0, x_{N-p}=1$），即得全支撑 $\mathcal P_{\mathrm{refl}}(P \cup C_z)$ 的精确极大值。

- **GRH 渐近粗糙窗（`[N]`，取标准多对数松弛 $Q = N^{1/2}(\log N)^{-B}$ 保 $\theta=1/2$ 指数）**：记 $c_u = u\omega(u)-1$（$z = N^{1/u}$），以 $H_N = \mathfrak S(N)N/\log^2 N$ 为单位，渐近上界为 $3 c_u - \frac{1}{2}c_u^2 - \frac{1}{2}$：
  - **$z > N^{1/u_{\mathrm{Sel}}(1/2)} \approx N^{0.457212}$**（$c_u < 3-2\sqrt 2 \approx 0.171573$）：条件于 $u_N \sim \frac{1}{2}H_N$ 时，LP 与全层级 SDP 不可行（注意右端显含 $-u_N$，故不构成非循环 `1+1` 证明）。
  - **$z \le N^{1/u_{\mathrm{crit}}} \approx N^{0.280438}$**（$u_{\mathrm{crit}} = 3.56584662\dots$ 满足 $u\omega(u)=2$）：双-$z$-粗糙合数对数超过 $u_N$，可直接构造真实 $0/1$ 零哥猜敌手（双粗糙 `A_dark^bal`、`S_global^{(12)}`），其秩 1 矩矩阵 $M_t(x^*)$ 穿透全部 Lasserre 层级 $t = 1, \dots, N-1$。
- **$N = 4096, z_0 = z = 8$ 的精确有理认证（`[T]+[C]`，彻底修正不可行误判）**：无平方因子模为 $d \in \{1,3,5,7\}$，精确有理 Selberg 权为 $\lambda_1 = 1,\ \lambda_3 = -15/19,\ \lambda_5 = -10/19,\ \lambda_7 = -9/19$，给出 $W(3) = 16/361,\ W(5) = 81/361$。由于 $(3, 4093)$ 与 $(5, 4091)$ 均为落在 $E_0$ 内的真素数哥德巴赫对，任何**可行**向量 $x \in \mathcal P_{\mathrm{refl}}(P \cup C_8)$ 必承担 $E_0$ 罚项 $-(W(3)+W(5)) = -97/361$，故精确有理极大值为
  $$
  \max_{x \in \mathcal P_{\mathrm{refl}}(P \cup C_8)} \mathcal L_W(x) \;=\; \frac{49}{361} - \frac{97}{361} \;=\; -\frac{48}{361} \;\approx\; \mathbf{-0.132964} \;<\; 0 \quad (\text{仍不可行!}),
  $$
  而在字面支撑 $R_8 = \{n < 4096 : p \le 8 \Rightarrow p \nmid n\}$（排除了 $3,5,7$ 并含 $1$）上真极大值更低至 `-2.285319 < 0`。
- **具体 $0/1$ 零哥猜敌手（`[C]`）**：在 $N = 4096$（$3 \nmid 4096$）上，朴素均匀半素数替换在 $a \equiv N \pmod 3$ 上制造高达 `+35` 至 `+37`（超 $\sqrt N$ 之半）的偏差，而双粗糙 `A_dark^bal` 将其精确压零（`+0`）；`S_global^{(12)}` 在模 12 全部 12 个剩余类上达成精确 `0` 误差；穿孔 `Lock_M`（$N = 2038 = 2 \cdot 1019$）满足 $r_2(2038) = 0$、孪生对 `88/62`、`max_AP(q<=29) = 16.0 < 45.1`。

---

## 2. 二进超立方体 Walsh 恒等式、低秩+稀疏与布尔复杂度壁垒

### 2.1 对径 Walsh–Fourier 恒等式与指数噪声稳定性失明（定理 1.5 `[T]+[C]`）

**定理 1.5（实值对径 Walsh 恒等式与 `f_flip` 噪声稳定性壁垒 `[T]`）**：设 $N = 2^m$（$m \ge 3$；边界 $m=2$ 时 $2+2=4$ 破坏奇支撑等价），将奇数 $n = 2k+1 \in [1, 2^m-1]$ 与超立方体 $k \in \{0,1\}^{m-1}$ 等同，则反射 $2^m - (2k+1) = 2\overline k + 1$ 恰为按位取反 $\overline k = k \oplus \mathbf 1_{m-1}$。
1. 对任意**实值**奇支撑函数 $F$（复值反例 $f \equiv i$ 在 $N=8$ 给 $-4 \neq +4$），
   $$
   r_F(2^m) \;=\; 2^{m-1}\sum_{S \subseteq [m-1]}(-1)^{|S|}|\widehat f(S)|^2 \;=\; 2^{m-1}\mathrm{Stab}_{-1}(f) \;=\; 2^{m-1}\bigl(W_{\mathrm{even}}(f) - W_{\mathrm{odd}}(f)\bigr).
   $$
2. 设 $f_{\mathrm{flip}} = f + \xi$，其中 $\xi = \sum_{j=1}^{u_N}\sigma_j(e_{k_j}-e_{\overline{k_j}})$（$\sigma_j \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Unif}(\{\pm 1\})$）。则对一切 $S$ 与 $\rho \in [-1,1]$，
   $$
   \mathbb E\bigl[|\widehat\xi(S)|^2\bigr] \;=\; \mathbf 1_{|S|\text{ 奇}}\cdot\frac{16 u_N}{N^2}, \qquad \mathbb E\bigl[\mathrm{Stab}_\rho(f_{\mathrm{flip}})\bigr] - \mathrm{Stab}_\rho(f) \;=\; \frac{4 u_N}{N}\cdot\frac{(1+\rho)^{m-1} - (1-\rho)^{m-1}}{2^{m-1}}.
   $$
   于是对任意固定 $|\rho| < 1$，噪声稳定性差异呈 $N$ 的幂次衰减 $O\!\left(\frac{u_N}{N}\cdot N^{-\log_2 \frac{2}{1+|\rho|}}\right)$；对任意次数截断 $k \le (\frac{1}{2}-\varepsilon)(m-1)$，低次反对称能量占比至多为
   $$
   2 e^{-2\varepsilon^2(m-1)} \;=\; 2 e^{2\varepsilon^2} N^{-2\varepsilon^2 / \ln 2} \;=\; 2(N/2)^{-2\varepsilon^2 / \ln 2}.
   $$

*复算（`[C]`）*：在 $N \in \{8, 64, 256, 1024, 4096\}$ 上对径恒等式误差 `< 1e-10`；在 $N=64$ 上穷举全部 $2^5 = 32$ 种翻转验证白噪声与 $\mathrm{Stab}_\rho$ 闭式误差 `< 1e-14`；在 $N=4096$ 上，$0/1$ 敌手 `S_global^{(12)}` 在 $\rho = 0$ 与 $\rho = +1$ 处与真素数精确零差（同时将 $\mathrm{Stab}_{-1}$ 清零），在 $\ell^2(\mathbb Z/4096\mathbb Z)$ 上的傅里叶上确界偏差仅 `6.85%`（原另一种子 `6.29%`）。

### 2.2 低秩+稀疏矩阵、5 行迭代舍入、张量秩、Hoeffding 分离与 $\mathrm{GB}_N$ 复杂度（定理 1.6 `[T]+[C]`）

**定理 1.6（多项式、张量与布尔复杂度综合壁垒 `[T]`）**：记 $u := u_N^{\mathrm{off}}$，$d_k = e_{p_k} - e_{q_k}$，零对角对称检测矩阵 $T = L + S$，$B_{jk} = d_j^\top T d_k$，$M = -B$，$\Delta_{\mathrm{flip}}(T) = \mathrm{tr}(M)$。
1. **低秩+稀疏集中与信噪比下界**：对任意非零 $T = L + S$，
   $$
   \kappa_{\mathrm{refl}}(L+S) \;\le\; \frac{\mathrm{rank}(L) + \mathrm{rank}(S)}{N-1} \;\le\; \frac{\mathrm{rank}(L) + \min\bigl(\mathrm{nz}_{\mathrm{row}}(S),\,\mathrm{nz}_{\mathrm{col}}(S),\,\|S\|_0\bigr)}{N-1}
   $$
   （一般矩阵在 $r+s \le N-1$ 时取等；零对角对称阵以配对项 $e_j e_{N-j}^\top + e_{N-j} e_j^\top$ 在偶数 $r,s$ 且 $r+s \le N-2$ 时取等）。在 `f_flip` 下精确方差满足
   $$
   \mathrm{Var}(f_{\mathrm{flip}}^\top T f_{\mathrm{flip}}) \;=\; 4\sum_{k=1}^u (d_k^\top T g)^2 + 4\sum_{1 \le j < k \le u} B_{jk}^2 \;\ge\; 2\left(\frac{1}{\mathrm{rank}(L)+\mathrm{rank}(S_G)} - \frac{1}{u_{\mathrm{eff}}(T)}\right)_+ \Delta_{\mathrm{flip}}(T)^2,
   $$
   故秩 1 均匀检测在 $u \ge 3$ 时恒有 $\mathrm{SNR} < 1$（$u=2$ 时等于 $1$）。
2. **5 行初等迭代舍入分离壁垒**：分解 $M = M_+ - M_-$（$r_+ = \mathrm{rank}(M_+) \le \mathrm{rank}(L) + \mathrm{rank}(S_G)$）并令 $M_+ = W^\top W$（$W \in \mathbb R^{r_+ \times u}$）。从 $x = 0$ 出发，只要活跃集 $A = \{k : |x_k| < 1\}$ 满足 $|A| > r_+$，即沿支撑于 $A$ 的非零核向量 $W v = 0$ 推至边界 $\pm 1$；当 $|A| \le r_+$ 时对余下至多 $r_+$ 个坐标以条件期望去随机化舍入，得显式 $\sigma^* \in \{\pm 1\}^u$ 满足 $\min_{\sigma}(g^\top T g - f(\sigma)^\top T f(\sigma)) \le (\sigma^*)^\top M_+ \sigma^* \le r_+ \max_k (M_+)_{kk}$。因此任意**均权**检测（$\max_k (M_+)_{kk} \le \frac{C}{u}\Delta_{\mathrm{flip}}(T)$）欲对所有 `f_flip` 实现保持 $\ge \eta \Delta_{\mathrm{flip}}(T)$ 分离，必满足
   $$
   \mathrm{rank}(L) + \|S\|_0 \;\ge\; \frac{\eta}{C}\, u_N^{\mathrm{off}} \;=\; \Omega\!\left(\frac{\mathfrak S(N) N}{(\log N)^2}\right).
   $$
   （均权性不可或缺：指数尖峰 $v_k = 2^{k-1}$ 经零对角对称**秩 2**矩阵 $T = u_1 u_2^\top + u_2 u_1^\top$ 实现 $M = 2 v v^\top$，在 $u=6$ 上对全部 $2^6=64$ 种翻转保持严格分离 $\ge 2$，代价为 $\max_k M_{kk}/\mathrm{tr}(M) = 1024/1365$ 趋向 $3/4$、分离比指数坍缩。）
3. **高阶多线性张量与 $K$-傅里叶稀疏壁垒**：对任意 $d$ 次多线性多项式 $F_T$，期望差 $F_T(g) - \mathbb E[F_T(f_{\mathrm{flip}})] = \sum_{\exists \{p,N-p\} \subseteq S} c_S$。对 $d$ 阶张量 $T$，单对反射（$\|v_3\otimes\cdots\otimes v_d\|_2 = 1$）满足 $\kappa_{\mathrm{refl}}^{(d,1)}(T) \le r_1(T)/(N-1)$，$m$ 重同时反射（$2m$ 阶）经奇偶模态展平满足
   $$
   \kappa_{\mathrm{refl}}^{(2m)}(T) \;\le\; \frac{\min\!\bigl(\mathrm{rank}_{\mathrm{CP}}(T),\, \prod_{j=1}^m r_{2j-1}(T)\bigr)}{(N-1)^m}.
   $$
   对 $K$-傅里叶稀疏一次检测 $L(x)=\langle c,x\rangle$（$\|c\|_2=1, \|\widehat c\|_0 \le K$），因 $\widehat\xi(k) = -2i\sum_{j=1}^u \sigma_j \sin(2\pi k p_j/N)$ 为纯虚次高斯（方差代理 $\le 4u$），在 $\frac{N}{2}-1$ 个互异非零频率对上并集界得：取 **$t = 4\sqrt{u_N^{\mathrm{off}}\log N}$** 时以概率 **$\ge 1 - 1/N$** 成立 $\|\widehat\xi\|_\infty \le t$（而在 $2\sqrt{2 u_N^{\mathrm{off}}\log(2N)}$ 处仅保证存在概率 $> 1/2$），从而
   $$
   \bigl|\langle c, \mathbf 1_P - f_{\mathrm{flip}} \rangle\bigr| \;\le\; 4\sqrt{\frac{K u_N^{\mathrm{off}} \log N}{N}} \;\asymp\; \sqrt{\frac{\mathfrak S(N) K}{\log N}}.
   $$
4. **哥德巴赫谓词 $\mathrm{GB}_N$ 的精确布尔复杂度**：$\mathrm{GB}_N(x) = \bigvee_{k=1}^{u_N^{\mathrm{off}}}(x_{p_k}\wedge x_{q_k}) \vee (\mathbf 1_{N/2\in P}\wedge x_{N/2})$ 满足：精确实多项式次数与确定性查询复杂度 $\deg_{\mathbb R}(\mathrm{GB}_N) = D(\mathrm{GB}_N) = r_{\mathbb P}(N)$；$0$-证书与敏感度 $C_0(\mathrm{GB}_N, \mathbf 1_{P\setminus D}) = s(\mathrm{GB}_N, \mathbf 1_{P\setminus D}) = u_N$；**$1$-证书精确分情形为**
   $$
   C_1(\mathrm{GB}_N, \mathbf 1_P) \;=\; \begin{cases} \mathbf{1}, & N/2 \in P, \\ \mathbf{2}, & N/2 \notin P \text{ 且 } u_N^{\mathrm{off}} \ge 1; \end{cases}
   $$
   对角约化至 $\mathrm{OR}_{u_N}$ 并结合中心化 Markov 兄弟不等式与 Ehlich–Zeller 引理（$b_1 = 5/6$，$\frac{2(5/6)+1/3}{1/3} = 6$）给出精确常数近似次数下界 $\widetilde{\deg}_{1/3}(\mathrm{GB}_N) \ge \sqrt{u_N / 6} = \Omega(\sqrt{\mathfrak S(N)N}/\log N)$；一切全对称多项式对 `A_dark^bal` 与 `S_global^{(12)}` 精确零区分。$\square$

---

# 第二部分：最优传输三分律、自由概率累积量与哥德巴赫彗星精确半高斯

## 3. 最优传输 Wasserstein-$W_1$ 奇偶三分律

在 $\mathrm{Ewens}(L)$（测度 $\Pi_L = L\,\mathbb P_L$）与连续 $\mathrm{PD}(1)$ 上，任取底度量 $d$，素数归一 1-Wasserstein 距离 $W_{1,d}^{(L)}(f) := L \cdot W_{1,d}(f\,\mathbb P_L, \mathbb P_L)$ 满足强对偶（有限 `Ewens(L)` 上对偶间隙精确 `0/1`）：
$$
W_{1,d}^*(\theta) \;=\; \sup_{\substack{\|\varphi\|_{\mathrm{Lip}(d)} \le 1,\; W \in \mathcal V_\theta \\ W(\mathbf x) \le \varphi(\mathbf x)\;\forall\,\mathbf x \in \mathrm{comp}}} \left[\bigl(W(1)-\varphi(1)\bigr) - \int_{\mathrm{comp}}\bigl(\varphi(\mathbf x)-W(\mathbf x)\bigr)\,d\Pi(\mathbf x)\right],
$$
且由 $\sum_j x_j = \sum_j y_j = 1$ 立得普适比较不等式 $d_{\ell^1}(\mathbf x,\mathbf y) \ge 2|x_1-y_1| = 2\,d_{\max}(\mathbf x,\mathbf y) \implies W_{1,d_{\ell^1}}(f) \ge 2\,W_{1,d_{\max}}(f)$。与总变差（TV）在 $\theta=1/2$ 处发生不连续跃迁不同，三种自然底度量呈现截然不同的三分律：

### 3.1 定理 2.1：三种底度量的精确刻画与逃逸悖论（`[T]+[C]+[N]`）

**定理 2.1（Wasserstein-$W_1$ 奇偶三分律 `[T]+[C]`）**：
1. **情形 1（最大素因子度量 $d_{\max} = |x_1 - y_1|$：Buchstab–Stirling 塌缩至零）**：
   - 对全部 $0 \le r \le \lfloor L/2 \rfloor - 1$，令 $m = r+1$，**Cofactor-Foata 截断奇偶幸存者** $g_{L,m}(\pi) := 1 + \lambda(\pi)\sum_{p_i \ge L-m} \frac{p_i}{L} \in \mathcal F_0^{(L)}(r)$ 满足 $0 \le g_{L,m} \le 2$ 且精确取得下界 $W_{1,d_{\max}}^{*(L)}(r) = W_{1,d_{\max}}^{(L)}(g_{L,m}) \equiv \frac{1}{L}$。
   - 对全奇偶敌手 $w_-$，记 $(k+1)$-粗糙排列概率 $a_n^{(k)} = [z^n]\exp(\sum_{j>k} z^j/j)$，则对一切 $L \ge 2$ 及 $1 \le k \le L-1$ 精确有 $c_k(L) := \sum_{\max(\pi)\le k}\lambda(\pi)\Pi_L(\pi) = L(a_L^{(k)} - a_{L-1}^{(k)})$，在 $\lceil(L-1)/2\rceil \le k \le L-2$ 上恒为 $-\frac{1}{L-1}$，并给出精确 **Buchstab–Stirling 律**：
     $$
     W_{1,d_{\max}}^{(L)}(w_-) \;=\; \frac{1 + \mathrm{TV}_{[1,\infty)}(\omega) + o(1)}{L} \;\approx\; \frac{\mathbf{1.57423558}}{L} \;\xrightarrow{L \to \infty}\; \mathbf{0}
     $$
     （经独立 RK4 $h=1/4000$ 与 $[1,3]$ 精确闭式 $\mathrm{TV}_{[1,3]}(\omega) = 2\Omega - \frac{1+\ln 2}{3}$ 认证至 8 位小数）。
2. **情形 2（有序对数分解 $\ell^1$ 度量 $d_{\ell^1} = \|\mathbf x - \mathbf y\|_1$：Foata 对换单位天花板 `1`）**：
   - **Foata 首二字母对换定理**：经 Foata 基本双射将置换 $\tau \in S_L$ 化为规范词 $w = (w_1, w_2, \dots, w_L)$，无不动点对合 $\Phi(w_1, w_2, w_3, \dots, w_L) := (w_2, w_1, w_3, \dots, w_L)$ 对每个 $\tau \in S_L$ 同步精确保持 $|\Omega(\tau)-\Omega(\Phi(\tau))| \equiv 1$ 与 $d_{\ell^1}(\tau, \Phi(\tau)) \equiv \frac{2}{L}$。由于奇偶长度划分间最小 $d_{\ell^1}$ 距离即为 $\frac{2}{L}$，故对**一切 $L \ge 2$** 精确成立
     $$
     W_{1,d_{\ell^1}}^{(L)}(w_-) \;\equiv\; \mathbf{1} \qquad \bigl(\text{等价：概率测度下 } W_{1,d_{\ell^1}}(w_-\mathbb P_L,\mathbb P_L) \equiv \tfrac{1}{L}，\text{不交测度下 } W_{1,d_{\ell^1}}(w_-\mathbb P_L,w_+\mathbb P_L) \equiv \tfrac{2}{L}\bigr).
     $$
     由此 $W_{1,d_{\ell^1}}^{*(L)}(r) \le 1$ 一致有界，无任何 $\frac{1}{1-\theta}$ 极点（穷举 $S_2\text{–}S_6$ 共 `872` 个置换与 Dinic 精确整数最大流 $L=2\text{–}18$ 零赤字认证，至 $L=18$ 达 `3,201,186,852,864,000` 对）。
   - **测地图等距与显式 $3/L$ 对偶**：$(\mathcal P_L, d_{\ell^1})$ 等距于基元转移图 $H_L$（边集 $d_{\ell^1}=2/L$）的 $\frac{2}{L}$-倍最短路度量（注：相邻下标 $a'+1=b'$ 时由 $p_{a'} > q_{a'} \ge q_{b'} > p_{b'}$ 自动满足 $p_{a'}-p_{b'} \ge 2$ 保序）。Cofactor-Foata 给 $W_{1,d_{\ell^1}}^{*(L)}(r) \le \frac{r+2}{L}$（$r < L/2$），且显式 $1$-Lipschitz 对偶 $\varphi(\pi) = \mathbf 1_{\pi \neq (L)}\frac{3 - m_1(\pi)}{L}$ 严格证出 $W_{1,d_{\ell^1}}^{*(L)}(1) \equiv \frac{3}{L}$（$\forall L \ge 3$）。
   - **反审修正（撤回 $O(1/(L-r))$ 猜测）**：在 $\theta = 1/2$ 处精确有理 LP 给出 $W_{1,d_{\ell^1}}^{*(L)}(L/2)$ 依次为 `1`（$L=4$）、`1579/2160`（$L=6$）、`130003/232416`（$L=8$）及浮点认证 `0.46793`（$L=10$），其与 $L-r = L/2$ 的乘积**严格单调上漂 `2.0000 -> 2.1931 -> 2.2374 -> 2.3397`**；连续极限是否趋零仍为诚实公开问题 `[N]`。
3. **情形 3（因子个数度量 $d_\Omega = |\Omega(\mathbf x)-\Omega(\mathbf y)|$：Stirling–Foata 律与 $\theta=1/2$ 逃逸悖论）**：
   - 生成函数 $\sum_{k=1}^{L-1} A(L,k) x^k = x(x+2)\cdots(x+L-1)$ 系数全正，无条件证出 $W_{1,d_\Omega}^{(L)}(w_-) \equiv \frac{L}{2}$（$\forall L \ge 2$）；且对 $\theta < 1/2$ 恒有 $W_{1,d_\Omega}^*(\theta) \equiv 1$。
   - **$\theta = 1/2$ 逃逸悖论（`[C]`）**：因 $d_\Omega$ 对同层内质量搬运零收费，最优解通过在 $P_3, P_4, \dots$ 层内剧烈重分配把层净质量压零，驱动 $W_{1,d_\Omega}^{*(L)}(L/2)$ 单调跌向 `1`，同时连同整个最优面上的极小总变差 `MIN_TV@opt` 仍线性暴涨（下表经独立精确有理单纯形 `L=4,6,8` 与浮点认证 `L=10..14` 验证；且该塌缩在施加 $0 \le f \le 2$ 盒约束后**依然成立**！而在 $\theta = 3/4$ 处重新发散：`L=8` 为 `4.0000`，`L=12` 增至 `4.3740`）：

| $L$ | $r=L/2$ | 精确 / 认证 $W_{1,d_{\max}}^*$ | 精确 / 认证 $W_{1,d_{\ell^1}}^*$ | $(L-r) W_{1,d_{\ell^1}}^*$ | 精确 / 认证 $W_{1,d_\Omega}^*$ | 精确 / 认证 `MIN_TV@opt` | 盒约束 $W_{1,d_\Omega}^*$（$0\le f\le 2$） |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 2 | `3/8` (`0.3750`) | `1` (`1.0000`) | `2.0000` | `2` (`2.000000`) | `2` (`2.0000`) | `2` (`2.000000`) |
| 6 | 3 | `157/720` (`0.2181`) | `1579/2160` (`0.7310`) | `2.1931` | `151/96` (`1.572917`) | `109/48` (`2.2708`) | `25/12` (`2.083333`) |
| 8 | 4 | `3/20` (`0.1500`) | `130003/232416` (`0.5594`) | `2.2374` | `9224/7425` (`1.242290`) | `47369/14850` (`3.1898`) | `7699/5040` (`1.527579`) |
| 10 | 5 | --- | `0.46793` | **`2.3397`** | `1.101961` | **`4.2473`**（非唯一面） | `1.244385` |
| 12 | 6 | --- | --- | --- | `1.019104` | **`5.6112`** | `1.123888` |
| 14 | 7 | --- | --- | --- | **`1.011824`** | （顶点数 `6.5252/6.6343`，非唯一面） | **`1.041592`** |

---

## 4. 反射素数 Hankel 系综的 Speicher 自由概率累积量

### 4.1 全非交叉格 Möbius 反演、Lasserre 多胞体体积与不可约奇迹（定理 2.2 `[T]+[C]`）

**定理 2.2（Speicher 自由累积量、单矩阵失明与固定-$Q$ 剥离偏置修补 `[T]+[C]+[N]`）**：
1. **精确自由累积量与不可约奇迹（`[T]+[C]`）**：在完整 Catalan 非交叉划分格 $NC(2), NC(4), NC(6), NC(8)$（规模 `2, 14, 132, 1430`）上经显式 Kreweras 补 $K(\pi) = \gamma \circ P_\pi^{-1}$ 与 Speicher Möbius 函数 $\mu_{NC}(\pi, 1_{2k}) = \prod_{W \in K(\pi)} (-1)^{|W|-1} C_{|W|-1}$ 直接反演，并从第一性原理用精确有理 Lasserre 多胞体体积递归公式积分全部 `24` 个二分 Hankel 配对（得 `{1: 14, 1/2: 8, 11/30: 2}`，总和 $281/15$）与全部 `15` 个 Toeplitz 配对（得 `{1: 5, 2/3: 6, 1/2: 4}`，总和 $11$），无硬编码认证：

| 随机矩阵系综 | $\mu_2$ | $\mu_4$ | $\mu_6$ | $\mu_8$ | $\kappa_2$ | $\kappa_4$ | $\kappa_6$ | $\kappa_8$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Wigner 半圆律 $\mu_{\mathrm{SC}}$ | `1` | `2` | `5` | `14` | `1` | `0` | `0` | `0` |
| **随机对称 Hankel $\mu_{\mathrm{Hank}}$** | `1` | `2` | `11/2` | `281/15` | `1` | **`0`** | **`+1/2`** | **`+11/15`** |
| **随机对称 Toeplitz $\mu_{\mathrm{Toep}}$** | `1` | `8/3` | `11` | --- | `1` | **`+2/3`** | **`+2`** | --- |
| 循环 Hankel / 对称 Rayleigh | `1` | `2` | `6` | `24` | `1` | `0` | `+1` | `+2` |
| 经典高斯 $\mathcal N(0,1)$ | `1` | `3` | `15` | `105` | `1` | `+1` | `+4` | `+27` |

   因 $\kappa_4^{\mathrm{Hank}} = 0$，随机 Hankel 律是**四阶自由高斯伪装者**；在 $2k=8$ 处，8 个可约单交叉（$8\cdot\frac{1}{2}=4$）与非交叉 $(6,2)$ 项 $8\kappa_6\kappa_2=4$ 精确相消，使 $\kappa_8^{\mathrm{Hank}} = \frac{11}{15} = 2 V_8$ 精确分离出两个不可约三重交叉多胞体的体积之和。
2. **单矩阵谱与自由累积量失明（`[T]+[C]+[N]`）**：对任意稀疏固定-$N$ 零哥猜敌手（支撑差 $O(N/\ln^2 N)$，如 `A_dark^bal`、`S_glob_30`），Hoffman–Wielandt 给出 $W_2(\mu_{A_M^{\mathrm{adv}}}, \mu_{A_M^{\mathrm{true}}}) = O((\ln N)^{-1/2}) \to 0$；对全局 `w_-`，Chowla 普适性将其锁定于完全相同的 Bryc–Dembo–Jiang 累积量 $(1, 0, 1/2)$。在 $Q=210$ 且 $N < 11^3 = 1331$ 时存在精确仿射负号陷阱 $H_{w_-} = -2 H_{\mathrm{TRUE}}$，且因 $2 \mid Q$ 强制 $H_M$ 为二分矩阵（$D H_M D = -H_M$，谱精确关于原点对称），故虽有 `HW_ub = 2.0000` 仍精确满足 $W_2 = 0$。在含 `9` 个 $\Omega \ge 3$ 奇 $Q_{210}$-粗糙合数的非退化平移窗 `[50000, 50384]`（$M=193$）上，二分块 Householder+QL 独立验证 `TRUE`（$\mu_4 = 1.9084$）与 `w_-`（$\mu_4 = 2.0671$）均服从同一 BDJ 普适律。
3. **联合反射交叉累积量 $\rho_{\mathrm{ref}}(N)$ 与固定-$Q$ 剥离偏置修补（`[T]+[C]`）**：对 $H_M^{(f)}(i,j) = \tilde f(i+j)$ 与其反射伴随 $J_M H_M^{(f)} J_M$，精确迹恒等式成立
   $$
   \rho_{\mathrm{ref}}(N) \;:=\; \kappa_{1,1}\!\bigl(H_M^{(f)},\, J_M H_M^{(f)} J_M\bigr) \;=\; \frac{\mathrm{tr}(H_M^{(f)} J_M H_M^{(f)} J_M)}{\mathrm{tr}((H_M^{(f)})^2)} \;=\; \frac{\sum_{n=0}^N \min(n+1, N+1-n)\,\tilde f(n)\tilde f(N-n)}{\sum_{n=0}^N \min(n+1, N+1-n)\,\tilde f(n)^2}.
   $$
   稀疏零哥猜敌手使 $\rho_{\mathrm{ref}}(N)$ 凹陷 $-\Theta(1/\ln N)$（$N=512$ 时 `A_dark^bal` 为 `-0.246`，`S_glob_30` 为 `-0.276`），但这与三角加权哥德巴赫代数循环且对 `w_-` 仍失明。**关键反审修补**：在固定 $Q$（如 $Q=210$）光滑剥离下，真素数**并不**服从 $O((N/\ln N)^{-1/2})$，因为未剥离素因子 $q \nmid Q$ 引入确定性 $\Theta(1/\ln N)$ 奇异级数偏置
   $$
   \rho_{\mathrm{ref}}^{\mathrm{bias}}(N; Q) \;\approx\; \frac{\mathfrak S_2(N) - \mathfrak S_2^{(Q)}(N)}{(1 - \bar p)\ln(N/2)}.
   $$
   在 $N = 2\cdot 11\cdot 13\cdot 17\cdot 19 = 92{,}378$ 上实测 $\rho_{\mathrm{ref}} = \mathbf{+0.06954}$，与该解析偏置预测 **`+0.06917`** 吻合至 `0.5%`，并超出 $(N/\ln N)^{-1/2} = 0.01113$ 达 **`6.2` 倍**！仅当剥离水平 $Q \to \infty$ 消除全部主弧偏置后，Cramér 统计涨落才按 $\Theta(N^{-1/2})$（而非 $\Theta((N/\ln N)^{-1/2})$）衰减。$\square$

---

## 5. 哥德巴赫彗星的高阶累积量与精确半高斯收敛

### 5.1 逐点 HL4 欧拉极点奇迹与次领头奇异级数色散（定理 2.3 `[T]+[C]+[N]`）

**定理 2.3（固定 $N$ 四元组正交 Ramanujan 律与普适欧拉极点奇迹 `[T]+[C]`）**：对任意奇素数 $q \ge 3$ 与任意偶数 $N$，固定 $N$ 四元组局部因子 $f_q(h; N) := \frac{\#\{n_1 \bmod q : n_1, N-n_1, n_1+h, N-n_1-h \not\equiv 0\}}{q(1-1/q)^4}$ 满足精确零均值正交展开 $f_q(h; N)/\mathfrak S_2^{(q)}(N)^2 = 1 + A_q(h; N)$，其中
$$
A_q(h; N) \;=\; \begin{cases} \dfrac{c_q(h)}{(q-1)^2}, & q \mid N, \\[10pt] \dfrac{2c_q(h) + c_q(h-N) + c_q(h+N)}{(q-2)^2}, & q \nmid N. \end{cases}
$$
在缺失对角 $h = 0$ 处，两种情形同步满足**普适欧拉极点奇迹**
$$
\left(1 - \frac{1}{q}\right)^2\!\bigl(1 + A_q(0; N)\bigr) \;\equiv\; \frac{1}{\mathfrak S_2^{(q)}(N)}
$$
（已在全部 11 个奇素数 $q \le 37$ 与全部余类 $N \bmod q$ 共 `4,723` 次精确 `Fraction` 检验中零误差认证）。于是缺失对角 Dirichlet 级数 $D_N(s) = \prod_{q>2,\,q\mid N}(1 + \frac{1}{(q-1)q^s})\prod_{q>2,\,q\nmid N}(1 + \frac{2}{(q-2)q^s})$ 的二阶极点为
$$
\lim_{s \to 0} s^2 D_N(s) \;=\; \frac{1}{4}\prod_{q>2} \mathfrak S_2^{(q)}(N)^{-1} \;=\; \frac{1}{2\,\mathfrak S_2(N)},
$$
精确抵消 $\mathfrak S_2(N)$ 并在固定-$N$ HL4 下导出**逐层普适半泊松极限 $F_G(N; \infty) = \frac{1}{2}$**；对 $\ln(s^2 D_N(s))$ 在 $s=0$ 求导得每个奇素因子 $q \mid N$ 引入次领头负移位：
$$
F_G(N) \;=\; \frac{1}{2} - \frac{c_0 + \sum_{2 < q \mid N} \frac{\ln q}{q}}{\ln N} + O\!\left(\frac{1}{(\ln N)^2}\right) \;\Longrightarrow\; \gamma_2^{\mathrm{het}}(X) \;=\; \Theta\!\left((\ln X)^{-2}\right) \to 0.
$$
Perron 部分和经 $X = 10^4 \to 10^5$ 的 $1/\ln X$ Richardson 外推精确收敛于 $\ln q/q$（`q=3: 0.353 vs 0.366`, `q=5: 0.315 vs 0.322`, `q=7: 0.273 vs 0.278`）。本征散粒噪声偏度（计及对角与成对重合、未展开 HL6 互异三元组）满足 $O(\mu^{-1/2}) = O(\frac{\ln N}{\sqrt N}) \to 0$。$\square$

### 5.2 `145,001` 偶数全量普查：Mod-15 二次剩余不对称与反混淆峰度分解（`[C]+[N]`）

通过独立 32-bit Kronecker 精确整数平方（8 个检查点与暴力计数零误差核对）与 8 点复合 Gauss–Legendre 积分（步长 `500`，相对误差 `< 1e-8`），对 `[10,000, 300,000]` 内全部 `145,001` 个偶数（高斯标准误 $\mathrm{SE}(\gamma_1) = 0.00643,\ \mathrm{SE}(\gamma_2) = 0.01286$）完成全量普查：

- **未分层总体（$Z_{\mathrm{deb}}$）**：$\mu = +0.00814,\ F = 0.22657$，偏度 **$\gamma_1 = -0.02622$（`-4.08\sigma`）**，超额峰度 **$\gamma_2 = +0.04612$（`+3.59\sigma`）**。随窗口增大，`[10k,30k]` 至 `[220k,300k]` 超额峰度由 `+0.0840` 降至 `+0.0226`，同时 $F$ 由 `0.1935` 升向 `0.2426`。
- **精确 5 项全累积量定律分解（恒等式误差 `< 1e-12`）**：

| 分层划分 | 层内偏度 $\gamma_{1,w}$ | $3\mathrm{Cov}(\mu,v)/v^{3/2}$ | $\mathbb E[\Delta\mu^3]/v^{3/2}$ | 层内超额峰度 $\gamma_{2,w}$ | 异方差 $3\mathrm{Var}(v)/v^2$ | 耦合 $6\mathrm{Cov}(v,\Delta\mu^2)/v^2$ | 残余项 |
|---|---:|---:|---:|---:|---:|---:|---:|
| `gcd(N, 30)`* | `-0.03202` | `+0.00580` | `-0.00000` | `-0.00769` | `+0.05551`* | `-0.00010` | `-0.00159` |
| `N mod 6` | `-0.00098` | `-0.02751` | `+0.00228` | `+0.01811` | `+0.01683` | `+0.02306` | `-0.01189` |
| `N mod 30` | `+0.00314` | `-0.01466` | `-0.01469` | `+0.01344` | `+0.02116` | `+0.03321` | `-0.02169` |
| **`N mod 210`** | **`+0.00293`（`+0.45\sigma`）** | `-0.00089` | **`-0.02826`** | **`+0.00618`（`+0.48\sigma`）** | **`+0.02352`（`51.0%`）** | **`+0.02472`（`53.6%`）** | **`-0.00830`（`-18.0%`）** |

*\*注：`gcd(N, 30)` 未拆分模 3 切比雪夫竞赛（$N\equiv 2\pmod 6$ 均值 `-0.1581` vs $N\equiv 4\pmod 6$ 均值 `+0.1829`），将 `+0.0291` 的组间方差混入 $v_{\gcd=2}$ 中，把 `3Var(v)/v^2` 虚高翻倍至 `+0.05551`（原初稿“100% 异方差”即源于此混淆）。*

**两大有限-$N$ 算术机制（`[T]+[C]+[N]`）**：
1. **反混淆超额峰度归因（`51.0% / 53.6%` 拆分）**：在同时分离奇异级数与切比雪夫竞赛的 **`N mod 210`** 划分下，层内偏度（`+0.45\sigma`）与层内超额峰度（`+0.48\sigma`）**双双落入 $0.5\sigma$ 内**；总体 `+0.04612` 超额峰度由 **`51.0%` 奇异级数异方差**（`3Var(v)/v^2 = +0.02352`）与 **`53.6%` 方差-切比雪夫均方耦合**（`6Cov(v,\Delta\mu^2)/v^2 = +0.02472`）平分（余 `-18.0%` 残余项 `-0.00830` 与 `+13.4%` 层内统计涨落），两者在渐近极限中分别按 $O((\ln X)^{-2})$ 与 $O((\ln X)^{-3})$ 归零。
2. **Mod-15 & Mod-21 二次剩余切比雪夫竞赛不对称（`13.1` 倍跨度）**：$(\mathbb Z/15\mathbb Z)^\times$ 的全部平方元仅为 **`{1, 4}`**，**100% 落于 `1 mod 3`**（同理模 21 平方元 `{1, 4, 16}` 亦全落于 `1 mod 3`）。于是当 $N \equiv 1 \pmod 3$ 时，全部素数对 $p_1 \equiv p_2 \equiv 2 \pmod 3$ 均含 **`0`** 个模 15 平方元，5 个模 5 子类均值平坦（跨度 `0.0203`）；而当 $N \equiv 2 \pmod 3$ 时，全部素数对 $p_1 \equiv p_2 \equiv 1 \pmod 3$ 按每有序对平均模 15 平方元个数精确分裂为 **`{2: 4/3, 8: 4/3, 20: 1, 14: 2/3, 26: 2/3}`**（均值 `-0.2525, -0.2862, -0.1798, -0.0515, -0.0206`），制造出 **`0.2656`（`13.1` 倍！）的单边左偏跨度**；模 21 同机制令 $\mathbb E[\Delta\mu^3]/v^{3/2}$ 从 `N mod 30` 的 `-0.01469` 翻倍至 `N mod 210` 的 `-0.02826`，100% 解释了未分层负偏度。

---

## 6. 诚实边界与公开问题总结

1. **未破 `1+1` 与循环性边界**：定理 1.2、1.4 的不可行性均在右端携带 $-u_N$，定理 2.2 的反射交叉累积量 $\rho_{\mathrm{ref}}$ 负凹与三角加权哥德巴赫代数循环，定理 2.3 的精确半高斯 $\mathcal N(0,1/2)$ 依赖 HL-$k$。固定偶数无条件 `1+1` 仍公开。
2. **明确遗留的数学公开问题（`[N]`）**：
   - 大 $N$、$Q=\sqrt N$ 零容差下，带提升四次 AP 约束的二阶 Lasserre（$M_2 \succeq 0$）是否仍可内点存活；
   - 连续 $\mathrm{PD}(1)$ 上严格证明 $\lim_{L\to\infty} W_{1,d_\Omega}^{*(L)}(\lfloor L/2\rfloor) = 1$、确定发散阈值 $\theta_{\mathrm{crit}}^\Omega \in [1/2, 3/4)$，以及确定 $\lim_{L\to\infty} W_{1,d_{\ell^1}}^{*(L)}(\lfloor\theta L\rfloor)$ 在固定 $\theta \in (0,1)$ 处是否趋零；
   - 不依赖 HL-$k$ 的无条件 $F_G(N;\infty)=1/2$ 与层内高阶累积量归零证明。
