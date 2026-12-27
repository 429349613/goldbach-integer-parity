# Wave9R3P-PATCH4 终审补丁定稿报告：Pre-CS `(2,4,4)` 诚实分层（Tier A 无条件工具库 + Tier B 谱归约义务）与 `W25-5` 完整无条件双线性 `BV(1/2)` 及 `d=1` 质量平移定理

2026-12-26 · 角色：`Wave9R3P-PATCH4` · 只读基线：`429349613/goldbach-integer-parity @ 1248b3e` · 敌对审稿源：`redteam_r2_track4.md`（私有审稿记录，未入公开仓） & `redteam_r3_track4.md`（私有审稿记录，未入公开仓） · 独立复算脚本：[verify_r3_4_patched.py](verify.py)（纯 Python 3.12 标准库，`-E -S -B -X utf8`，实测 **`1.09 s`** / 墙钟 **`1.14 s`**，`EXIT 0`，零 `__pycache__`）

> **严正诚实声明与四级标签规范（Brutal Honesty Banner — 必读）：**
> 1. **本报告没有证明整数二元哥德巴赫猜想（`1+1`），没有打破逐偶数奇偶壁垒（$w_- = 1 - \lambda\otimes\lambda$），也没有突破任意系数双 Type-II `B22Separated` 的 `5/4` 锁。**
> 2. **关于 `7/6` 的硬性基准澄清（Codex Round-2 顶栏警示）：** 对非负全光滑六因子和 $\Sigma_{\mathrm{preCS}}(N)$，平凡除数界 $\sum_{n < N} \tau_3(n)\tau_3(N - n) \ll_\varepsilon N^{1+\varepsilon}$ 已严格优于 $N^{7/6 + \varepsilon}$。因此平衡中心 $(1/3)^6$ 处的 **`7/6` 严格只是相对于双 $\mathrm{GL}_3$ Voronoi 方法 `5/4` 的内部相对基准**，不能单独宣称在 $(1/3)^6$ 处得到任何非平凡哥德巴赫信息或 $\tau_3 \times \tau_3$ 主项渐近！
> 3. **Part I 严格三层边界（本轮彻底闭合 Codex Round-3 全部 3 条 Catch `CATCH-R3-4-1..3`）：**
>    - **Tier A `[PROVED UNCONDITIONAL]`**（PR-ready）：全部精确代数/分析恒等式、局域密度与几何定理——耦合 $W_b$ 二维 Poisson 恒等式、**精确零频分支表示 $\mathcal M_0(N)$**、**正重叠阿基米德积分 $I(W)$（精确 Jacobian $\kappa_1/(rs)$ 与 $I(W) > 0$ 充要条件）**、**从零推导并穷举验证的精确局部 $p$-adic 密度 $\sigma_p(N) = 1 - 4p^{-2} + 4p^{-3} - p^{-4}$ ($p \nmid N$) 及 $p^k \parallel N$ 的完整 Hensel 极限 $\sigma_p(N)$（严格区分素模 $\sigma_p^{(1)}(0)$）**、一致 $L^1$ Fourier 平移、精确 6 变量 GCD 双射、精确外层整数 $X_0(v^*, q_A^*)$ + **显式定义的光滑紧支撑平台函数 $\eta \in C_c^\infty([1/16, 16])$（$\eta|_{[1/8, 8]} \equiv 1$）Mellin 反演恒等式**、严格 $K \le N^{-\delta}$ vs $K \asymp 1$ 频带边界、带 $e \mid (\ell_1,\ell_2)$ 与 $(e,R_1)=1$ 的精确 Hecke 平方恒等式、Atkin–Lehner 零相位与 Kıral–Young Lemma 2.5 矩阵恒等式、修复对角为 $1$ 的分段良素 Gram $G_{f,p}$ 及精确 Toeplitz 谱密度一致下界、仅用 $g_{d,\mathrm{out}} \mid \tilde v_1 q''_A$ 的 15 变量精确 `Fraction` 吸收账本、以及定向反对称与单纯形有理体积定理。**Tier A 严禁包含未经独立证明的零频或全和幂次渐近公式 $\mathfrak S(N)I(W)N + O_\varepsilon(N^{1-\delta+\varepsilon})$！**
>    - **显式主项渐近桥梁注记（Explicit Main-Term Asymptotic Bridge — 独立于 Tier A）：** 将离散零频分支 $\mathcal M_0(N)$ 进一步渐近求值为 $\mathfrak S_{\tau_3 \times \tau_3}(N)\, I(W)\, N + O_\varepsilon(N^{1-\delta_0+\varepsilon})$ 须另行完成标准多变量光滑除数和 / 圆法主弧 / Euler–Maclaurin 渐近证明；将非零频合并成完整主项渐近更须叠合 Tier B `SB-1..SB-4`（且仅于 $R_{\min} < 1/2$ 或 $h < 0$ 处误差低于 $N^1$）。
>    - **Tier B `[CONDITIONAL SPECTRAL REDUCTION]`**：完整的 Route `(2, 4, 4)` `N^{7/6+\varepsilon}` / `95/96` 与 Route `(2, 2, \infty)` 谱归约（写作相对精确零频分支 $\mathcal M_0(N)$ 的误差），显式列出全部 **4 项待逐行闭合的谱桥梁验证义务**（`SB-1` 坏素数非无平方旧形式 Gram、`SB-2` 任意水平正交 Eisenstein 四阶大筛、`SB-3` 对一切 $T \ge 1$ 一致的单 $N'$ 逆 Kuznetsov 二阶矩、`SB-4` 对一切 $X_0(v^*, q_A^*) \in [N^{-10}, N^\varepsilon]$ 一致的 Bessel 积分变换尾项与例外谱界）。*（跨轮注记：独立后续报告 `r4_2`（`wave9_round4/r4_2_precs_b22_sb1_and_polytope`）已无条件闭合 `SB-1`；为保持本补丁包 `r3_4_patched` 100% 自包含且不引入外部依赖，本稿仍保留 `SB-1..SB-4` 全部四项自包含声明。）*
> 4. **Part II（Candidate 2C — 与 Part I 完全解耦，可独立作为 `IP-4x` 候选入库）：** **定理 2C-1**（精确非循环划分 $R_{1,2} = S - C - P_{\mathrm{low}}$）、**定理 2C-2**（含 Brun–Titchmarsh 窄盒边界、$P \ge N^{1/3}$ 诱导导子归约、$(d,N)>1$ 及 $p_1=p_2$ 对角的完整自包含 PR-ready 无条件双线性 `BV(1/2)`）、**定理 2C-3**（纯无条件 $d=1$ 质量平移与 Rosser–Iwaniec 精确恒等式）及 **引理 2C-3a**（全区间 $u \ge 3$ 的 4 行纯解析证明 $B(u) \le \frac{2}{3}u - (1 - \log 2)$）均为 **`[PROVED UNCONDITIONAL]`**，零 HL 依赖，且已获 Codex Round-3 定点复核通过；所有归一化渐近常数与 `2/\theta + 1 > B(3/\theta) + 1` 比较严格隔离在 **`[CONDITIONAL ON HL]`** 下。

---

## 零、Codex Round-3（`CATCH-R3-4-1..3`）与 Round-2（`CATCH-R2-4-1..7`）全量闭环总账

### 0.1 Codex Round-3 全部 3 条 Catch 外科级精确闭环表

| Codex R3 Catch | 原评级 | 本轮外科级精确修补（零回归） | 现行标签 | `verify_r3_4_patched.py` 对应回归 |
|---|---|---|---|---|
| **`CATCH-R3-4-1`** | **FATAL** | 1. 从零严格推导六变量同余方程 $auv + bqr \equiv N \pmod{p^j}$ 之精确解数 $S_{p^j}(N)$ 与局部密度 $\sigma_p^{(j)}(N) = S_{p^j}(N)/p^{5j}$：<br>• **$p \nmid N$**：$S_p(N) = p(p-1)^2(p^2+2p-1) = p^5 - 4p^3 + 4p^2 - p$，每解非奇异故对一切 $j \ge 1$ 精确恒定 $\sigma_p(N) = \mathbf{1 - 4p^{-2} + 4p^{-3} - p^{-4}} = 1 - ((2p-1)/p^2)^2$（$p=3$ 精确给出 **`56/81 = 168/243`**，彻底替代旧错 `65/81`！）；<br>• **$p^k \parallel N$（$k \ge 1$）**：显式区分素模密度 $\sigma_p^{(1)}(0) = 1 + 4p^{-1} - 8p^{-2} + 5p^{-3} - p^{-4}$（含奇异解 $(0,\dots,0)$）与完整 Hensel 极限 $\sigma_p(N) = \lim_{j\to\infty} S_{p^j}(N)/p^{5j} = \sigma_p^{(k+1)}(N) = 1 + \sum_{e=1}^k \frac{1-p^{-1}}{p^e}(1+e(1-p^{-1}))^2 - \frac{1}{p^{k+2}}(1+(k+1)(1-p^{-1}))^2 > 1$（例如 $p=2, k=1$：`17/16` vs `25/16`；$p=3, k=1$：`344/243` vs `131/81`）。<br>2. 同步修订正文 §1.1b 与 §三 PR-Ready 总表全部出现处。 | `[PROVED UNCONDITIONAL]` | **Suite 1G**：穷举验证 $p \in \{2, 3, 5, 7, 11\}$（并在 $m \in \{2, 3, 4, 5, 7\}$ 上与直接六重嵌套循环 138,163 个六元组逐一比对）及模 $p^2, p^3$（$p=2,3$，全残基精确 `Fraction` 匹配 + 2D Poisson 零频局部因子完全吻合 + $c_0 = 0.217779 > 0$） |
| **`CATCH-R3-4-2`** | **MAJOR** | 彻底撤出 Tier A 中未经证明的 $\mathcal M(N) = \mathfrak S(N)I(W)N + O_\varepsilon(N^{1-\delta+\varepsilon})$ 幂次渐近断言！在 §1.1c 与 §三 严格拆分为：<br>• **Tier A `[PROVED UNCONDITIONAL]`**：耦合 $W_b$ 2D Poisson 精确恒等式、精确零频分支表示 $\mathcal M_0(N)$、精确阿基米德重叠积分 $I(W)$（同步修正原式 Jacobian 笔误：前因子为 $\kappa_1/(rs)$ 而非 $\kappa_1\kappa_2/(rs)$，对称性零误差）与 $I(W)>0$ 充要条件、以及精确局部 $p$-adic 密度 $\sigma_p(N)$ 与 $\mathfrak S_{\tau_3\times\tau_3}(N) \ge c_0 > 0$；<br>• **显式主项渐近桥梁注记（Tier A 外）**：明示从 $\mathcal M_0(N)$ 提取 $\mathfrak S(N)I(W)N + O(N^{1-\delta+\varepsilon})$ 需独立的多变量光滑除数和 / 圆法 / Euler–Maclaurin 渐近证明，全和渐近更依赖 Tier B `SB-1..SB-4`。 | Tier A 恒等式 `[PROVED UNCONDITIONAL]`；渐近桥梁严格单列于 Tier A 之外 | **Suite 1F**（正向重叠 `540` vs 零和 `0` + 非对称 $(\kappa_1,\kappa_2)=(0.8,1.3)$ Jacobian 对称误差 `0.0e+00`）& **Suite 2A**（2D Poisson 相对误差 `1.7e-15` / `8.1e-16`） |
| **`CATCH-R3-4-3`** | **MINOR** | 在定理 2A-A2 第 4 条中显式构造光滑紧支撑平台函数 $\eta \in C_c^\infty([1/16, 16])$（$0 \le \eta \le 1$ 且 $\eta|_{[1/8, 8]} \equiv 1$），证明在整个二进支撑 $|k|/K_0, |\ell|/L_0, t \in [1/2, 2]$ 上 $X/X_0(v^*, q_A^*) = s_k s_\ell / t \in [1/4, 4] \subset [1/8, 8] \implies \eta(X/X_0) \equiv 1$，且对 $t \notin [1/2, 2]$ 两端因 $\operatorname{supp}\Phi_{\mathrm{raw}} \subseteq [1/2, 2]$ 同为零，同时保证 Kuznetsov 测试函数 $\phi_u(X) = \eta(X/X_0)(X/X_0)^{iu} \in C_c^\infty([X_0/16, 16 X_0])$。 | `[PROVED UNCONDITIONAL]` | **Suite 1A**：显式实现 $C_c^\infty([1/16, 16])$ 平台 $\eta$，验证全支撑盒上 $\eta \equiv 1$、盒外 $\eta \equiv 0$，并带 $\eta$ 验证 Gaussian（`2.3e-16`）及紧支撑 $C_c^\infty([1/2, 2])$ 权（内点及外点全测，误差 `4.8e-12`） |

### 0.2 Codex Round-2 全部 7 条 Catch（`CATCH-R2-4-1` .. `CATCH-R2-4-7`）零回归保留总账

| Codex R2 Catch | 原评级 | 现行状态（均零回归通过 `verify_r3_4_patched.py`） | 现行标签 | 对应回归 |
|---|---|---|---|---|
| **CATCH-R2-4-1** | FATAL | 精确外层整数 $X_0(v^*, q_A^*) := \frac{4\pi\sqrt{K_0 L_0 N_3}}{q_A^* Q_B^* \sqrt{v^*}}$ 使 $X = X_0(v^*, q_A^*) s_k s_\ell / t$ 零误差，并已由 `CATCH-R3-4-3` 补齐显式平台函数 $\eta \in C_c^\infty([1/16, 16])$（**CLOSED**）。 | `[PROVED UNCONDITIONAL]` | Suite 1A（`X_err = 0.0e+00`，`Gauss = 2.3e-16`，`Cc_inf_with_eta = 4.8e-12`） |
| **CATCH-R2-4-2** | FATAL | 仅当严格次单位 $K \le N^{-\delta}$（$h \le -\delta < 0$）时分部积分杀死 $k \neq 0$；$K \asymp 1$（含 $h=0$）保留 $1 \le |k| \le \max(1, K) N^\varepsilon$（**CLOSED**）。 | `[PROVED UNCONDITIONAL]` | Suite 1B（`|\hat w(1)| = 0.203257` vs 次单位 `7.6e-11`）& Suite 2B |
| **CATCH-R2-4-7** | FATAL | 精确 Hecke 平方要求 $e \mid \gcd(\ell'_1, \ell'_2)$ 且 $(e, R_1)=1$，排除 `(4,3)` 非法 $e=2$（**CLOSED**）。 | `[PROVED UNCONDITIONAL]` | Suite 1C（$1\le \ell_1,\ell_2\le 40$，$R_1\in\{1,6,12,30\}$，误差 `3.6e-15`） |
| **CATCH-R2-4-3** | MAJOR | 诚实拆分 Tier A vs Tier B（`SB-1..SB-4`）；修复良素 $G_{f,p}$ 对角为 $1$ 并证出精确 Toeplitz 谱下界 $S_{f,p}(\theta) > 0$；纠错文献引用（**CLOSED**）。 | Tier A `[PROVED UNCONDITIONAL]` + Tier B `[CONDITIONAL SPECTRAL REDUCTION]` | Suite 1D（`sym_err = 3.1e-14`，五对角 `<2.6e-12` 至 $a=30$） |
| **CATCH-R2-4-4** | MAJOR | 仅用合法外层 $1/g_{d,\mathrm{out}}$（$g_{d,\mathrm{out}} \mid \tilde v_1 q''_A$），15 变量 $\times$ 8 角点精确 `Fraction` 指数全 $\le 0$（**CLOSED**）。 | `[PROVED UNCONDITIONAL]` | Suite 1E（临界 `(1,1,1)` 14 负 1 零 + 联合 $(K_0,L_0)$ 单调性） |
| **CATCH-R2-4-5** | MAJOR | Part II 定理 2C-1、2C-2、2C-3 与引理 2C-3a 100% 脱离 HL；归一化常数严格隔离于推论 2C-3b `[CONDITIONAL ON HL]`（**CLOSED**）。 | 2C-1..3a `[PROVED UNCONDITIONAL]`；2C-3b `[CONDITIONAL ON HL]` | Suite 3A/3B/3C（全通过） |
| **CATCH-R2-4-6** | MINOR | 显式正重叠支撑条件 + 精确局部 $p$-adic 密度 $\sigma_p(N)$ + 零频恒等式与渐近主项严格分离（已由 `CATCH-R3-4-1/2` 彻底闭环，**CLOSED**）。 | `[PROVED UNCONDITIONAL]` | Suite 1F（`0` vs `540` 命中，Jacobian 对称 `0.0e+00`）& Suite 1G |

*(注：第一轮 Codex 全部 11 条 Catch `CATCH-IDEA2-1..6` 与 `10..14` 的修补成果均完整保留并在 `verify_r3_4_patched.py` Suite 2–3 中复验通过。)*

---

## 一、Part I（`Candidate 2A`）：光滑 $\tau_3 \times \tau_3$ Pre-CS $\Gamma_0(v^* q^*_A)$ 的分层定稿

### 1.1 研究对象、正重叠阿基米德积分、精确局部 $p$-adic 密度与渐近主项边界（闭合 `CATCH-R2-4-6` & `CATCH-R3-4-1/2`）

考虑六因子全光滑移位卷积和：
$$\Sigma_{\mathrm{preCS}}(N) \;=\; \sum_{\substack{a, u_1, v_1, b, q_A, q_B \ge 1 \\ a u_1 v_1 + b q_A q_B = N}} W_a\!\left(\frac{a}{A}\right) W_u\!\left(\frac{u_1}{U_1}\right) W_v\!\left(\frac{v_1}{V_1}\right) W_b\!\left(\frac{b}{B}\right) W_{q_A}\!\left(\frac{q_A}{Q_A}\right) W_{q_B}\!\left(\frac{q_B}{Q_B}\right),$$
其中 $W_\bullet \in C_c^\infty([1/2, 2])$ 为固定非负光滑函数，$A = N^{\alpha_1}, U_1 = N^{\alpha_2}, V_1 = N^{\alpha_3}$ 与 $B = N^{\beta_1}, Q_A = N^{\beta_2}, Q_B = N^{\beta_3}$（$\alpha_i, \beta_j > 0$，$\sum \alpha_i = \sum \beta_j = 1$），令 $\kappa_1 := A U_1 V_1 / N \asymp 1$、$\kappa_2 := B Q_A Q_B / N \asymp 1$。记 $m_1 = \alpha_2 + \alpha_3 = 1 - \alpha_1$，$m_2 = \beta_2 + \beta_3 = 1 - \beta_1$，$h = m_1 + m_2 - 1 = 1 - \alpha_1 - \beta_1 = m_2 - \alpha_1$。

#### 1.1a 正重叠阿基米德积分 $I(W)$ 与正支撑充要条件 `[PROVED UNCONDITIONAL]`
令 $a = A x, u_1 = U_1 y, v_1 = V_1 z, b = B w, q_A = Q_A r, q_B = Q_B s$，由 $(A U_1 V_1)(B Q_A Q_B)\,\delta(N(\kappa_1 x y z + \kappa_2 w r s - 1)) = \kappa_1 \kappa_2 N \cdot \frac{1}{\kappa_2 r s}\delta\!\left(w - \frac{1 - \kappa_1 x y z}{\kappa_2 r s}\right) = \frac{\kappa_1 N}{r s}\delta\!\left(w - \frac{1 - \kappa_1 x y z}{\kappa_2 r s}\right)$，精确阿基米德重叠积分（同步修正原稿 Jacobian 中多余的 $\kappa_2$ 笔误，使其在交换 $(a,u_1,v_1,\kappa_1) \leftrightarrow (b,q_A,q_B,\kappa_2)$ 下严格对称）为：
$$\begin{aligned}
I(W) &\;:=\; \kappa_1 \iiiint\!\!\int_{(0,\infty)^5} W_a(x) W_u(y) W_v(z) W_{q_A}(r) W_{q_B}(s)\, W_b\!\left(\frac{1 - \kappa_1 x y z}{\kappa_2 r s}\right) \frac{dx\,dy\,dz\,dr\,ds}{r s} \\
&\;=\; \kappa_1 \kappa_2 \int_{-\infty}^{\infty} \left(\iiint_{(0,\infty)^3} W_a(x) W_u(y) W_v(z)\, e(\tau \kappa_1 x y z)\,dx\,dy\,dz\right)\left(\iiint_{(0,\infty)^3} W_b(w) W_{q_A}(r) W_{q_B}(s)\, e(\tau \kappa_2 w r s)\,dw\,dr\,ds\right) e(-\tau)\,d\tau.
\end{aligned}$$
- **正重叠充要条件（闭合 `CATCH-R2-4-6`）：** 若支撑无交（如 Codex 反例：$\kappa_1 = \kappa_2 = 1$ 且六权均支撑于 $(1.5, 1.8)$，此时 $\kappa_1 x y z > 3.375 > 1$），则 $\Sigma_{\mathrm{preCS}}(N) \equiv 0$ 且 $I(W) = 0$。反之，**当且仅当**存在内部点 $(x_0, y_0, z_0, w_0, r_0, s_0) \in \prod_{i=1}^6 \operatorname{int}(\operatorname{supp} W_i)$ 满足 $\kappa_1 x_0 y_0 z_0 + \kappa_2 w_0 r_0 s_0 = 1$（例如 $\kappa_1 = \kappa_2 = 1$ 时六权在 $2^{-1/3} \approx 0.7937$ 附近严格为正），由连续性有 $I(W) > 0$。*（Suite 1F 在 $N = 27000, \kappa_1 = \kappa_2 = 1$ 上实测：`(1.5, 1.8)^6` 给 `0` 命中，`(0.65, 0.95)^6` 给 `540` 命中；非对称 $(\kappa_1, \kappa_2) = (0.8, 1.3)$ 处按 $b$ 与按 $a$ 消元之 Jacobian 相对误差 `0.0e+00`。）*

#### 1.1b 精确局部 $p$-adic 密度 $\sigma_p(N)$ 与奇异级数 $\mathfrak S_{\tau_3 \times \tau_3}(N)$（闭合 `CATCH-R3-4-1`） `[PROVED UNCONDITIONAL]`
对任意素数 $p$、幂次 $j \ge 1$ 及整数 $N$，定义
$$S_{p^j}(N) \;:=\; \#\bigl\{(a, u, v, b, q, r) \in (\mathbb Z / p^j \mathbb Z)^6 : a u v + b q r \equiv N \pmod{p^j}\bigr\}, \qquad \sigma_p^{(j)}(N) \;:=\; \frac{S_{p^j}(N)}{p^{5j}}, \qquad \sigma_p(N) \;:=\; \lim_{j \to \infty} \sigma_p^{(j)}(N).$$

**命题 1.1（$auv + bqr \equiv N \pmod{p^j}$ 之精确解数与完整 $p$-adic 局部密度） `[PROVED UNCONDITIONAL]`：**
1. **素模直接计数与 $p \nmid N$ 精确公式：** 在 $(\mathbb Z / p\mathbb Z)^3$ 中，$a u v \equiv c \pmod p$ 对每个非零残基 $c \in (\mathbb Z/p\mathbb Z)^\times$ 恰有 $(p-1)^2$ 个解（任取 $a, u \in (\mathbb Z/p\mathbb Z)^\times$ 后 $v$ 唯一确定），对 $c \equiv 0 \pmod p$ 恰有 $p^3 - (p-1)^3 = 3p^2 - 3p + 1$ 个解。从而：
   - **当 $p \nmid N$ 时：** $(auv, bqr)$ 取 $(0, N)$、$(N, 0)$ 或 $(c, N-c)$（$c \in (\mathbb Z/p\mathbb Z)\setminus\{0, N\}$，共 $p-2$ 种），得精确多项式
     $$\begin{aligned}
     S_p(N) &= 2\bigl(p^3 - (p-1)^3\bigr)(p-1)^2 + (p-2)(p-1)^4 \\
     &= (p-1)^2\bigl[(6p^2 - 6p + 2) + (p^3 - 4p^2 + 5p - 2)\bigr] \;=\; (p-1)^2(p^3 + 2p^2 - p) \\
     &= p(p-1)^2(p^2 + 2p - 1) \;=\; p\bigl(p^4 - (2p-1)^2\bigr) \;=\; p^5 - 4p^3 + 4p^2 - p.
     \end{aligned}$$
     因 $p \nmid N$，任一模 $p$ 解必有 $p \nmid auv$ 或 $p \nmid bqr$，故梯度 $\nabla(auv + bqr) = (uv, av, au, qr, br, bq) \not\equiv 0 \pmod p$，**每个模 $p$ 解均非奇异**。由 Hensel 引理，每个模 $p^j$ 解恰提升为 $p^5$ 个模 $p^{j+1}$ 解，因此对**一切 $j \ge 1$** 精确稳定：
     $$\boxed{\sigma_p(N) \;=\; \sigma_p^{(j)}(N) \;=\; \frac{S_p(N)}{p^5} \;=\; 1 - 4p^{-2} + 4p^{-3} - p^{-4} \;=\; 1 - \left(\frac{2p - 1}{p^2}\right)^2 \;>\; 0 \qquad (\forall\, j \ge 1,\; p \nmid N).}$$
     特别地，于 $p = 3$ 且 $3 \nmid N$ 处给出 $S_3(N) = 168$、$\sigma_3(N) = \mathbf{168/243 = 56/81}$（与 Codex Round-3 独立反例探测精确吻合，彻底修正旧稿错误的 `1 - 3p^{-2} + 4p^{-3} - p^{-4}` 所给 `65/81`！）。
   - **当 $p \mid N$ 时（显式区分素模 $j = 1$ 与完整 Hensel $p$-adic 极限！）：**
     - **素模 $j = 1$ 密度：** $(auv, bqr)$ 取 $(0, 0)$ 或 $(c, -c)$（$c \not\equiv 0 \pmod p$，共 $p-1$ 种），精确得
       $$S_p(0) \;=\; \bigl(p^3 - (p-1)^3\bigr)^2 + (p-1)^5 \;=\; p^5 + 4p^4 - 8p^3 + 5p^2 - p,$$
       $$\sigma_p^{(1)}(0) \;=\; \frac{S_p(0)}{p^5} \;=\; 1 + 4p^{-1} - 8p^{-2} + 5p^{-3} - p^{-4} \;=\; 1 + \frac{(p-1)(2p-1)^2}{p^4}$$
       （满足精确总和恒等式 $S_p(0) + (p-1) S_p(1) = p^6$）。因 $a u v + b q r \equiv 0 \pmod p$ 在 $(0,0,0,0,0,0)$ 等处存在奇异解（$\nabla \equiv 0 \pmod p$），**素模密度 $\sigma_p^{(1)}(0)$ 严格不等于完整 $p$-adic 极限 $\sigma_p(N)$**！
2. **全幂次精确指数和恒等式与 $p^k \parallel N$ 的完整 Hensel $p$-adic 极限：**
   对任意 $e \ge 0$ 与 $(a, p) = 1$，经变量替换 $x \mapsto a^{-1}x$ 及对 $z \bmod p^e$ 求和，三元乘积指数和精确等于
   $$G(p^e) \;:=\; \sum_{x, y, z \bmod p^e} e\!\left(\frac{a x y z}{p^e}\right) \;=\; p^e \cdot \#\bigl\{(x, y) \in (\mathbb Z/p^e\mathbb Z)^2 : p^e \mid x y\bigr\} \;=\; p^{2e}\bigl(1 + e(1 - p^{-1})\bigr)$$
   （按 $r = v_p(x) \in \{0,\dots,e\}$ 分类：$r = e$ 贡献 $p^e$，每个 $0 \le r \le e - 1$ 贡献 $\varphi(p^{e-r}) \cdot p^r = p^e(1 - p^{-1})$）。将 $S_{p^j}(N) = p^{-j}\sum_{t \bmod p^j} e(-t N / p^j) \bigl(\sum_{x,y,z \bmod p^j} e(txyz/p^j)\bigr)^2$ 按 $d = (t, p^j) = p^{j-e}$ 分组，得对**一切 $p, j \ge 1, N \in \mathbb Z$** 的精确恒等式：
   $$\sigma_p^{(j)}(N) \;=\; \frac{S_{p^j}(N)}{p^{5j}} \;=\; \sum_{e = 0}^{j} \frac{c_{p^e}(N)}{p^{2e}}\bigl(1 + e(1 - p^{-1})\bigr)^2,$$
   其中 $c_{p^e}(N)$ 为 Ramanujan 和（对 $k = v_p(N) \ge 0$：$c_1 = 1$，$c_{p^e} = p^e(1 - p^{-1})$ 于 $1 \le e \le k$，$c_{p^{k+1}} = -p^k$，$c_{p^e} = 0$ 于一切 $e \ge k + 2$）。从而对一切正整数 $N \ge 1$ 及 $p^k \parallel N$（$k \ge 1$），$\sigma_p^{(j)}(N)$ 在**一切 $j \ge k + 1$ 处精确稳定**，其完整 $p$-adic 极限为：
   $$\boxed{\sigma_p(N) \;=\; \lim_{j \to \infty} \frac{S_{p^j}(N)}{p^{5j}} \;=\; \sigma_p^{(k+1)}(N) \;=\; 1 + \sum_{e = 1}^{k} \frac{1 - p^{-1}}{p^e}\bigl(1 + e(1 - p^{-1})\bigr)^2 - \frac{1}{p^{k+2}}\bigl(1 + (k + 1)(1 - p^{-1})\bigr)^2.}$$
   - 特别地，当 $p \parallel N$（$k = 1$）时展开为 $\sigma_p(N) = 1 + 4p^{-1} - 8p^{-2} - 4p^{-3} + 11p^{-4} - 4p^{-5}$（在 $p=2$ 给 $17/16 \neq \sigma_2^{(1)}(0) = 25/16$；在 $p=3$ 给 $344/243 \neq \sigma_3^{(1)}(0) = 131/81$）；当 $2^2 \parallel N$（$k = 2$）时 $\sigma_2(N) = \sigma_2^{(3)}(4) = 107/64 \neq \sigma_2^{(2)}(4) = 33/16$。
   - **一致正下界：** 对一切 $p \ge 2, k \ge 1$，$e = k+1$ 负项与 $e = k$ 正项之比等于 $\frac{1}{p(p-1)}\bigl(1 + \frac{1-p^{-1}}{1+k(1-p^{-1})}\bigr)^2 \le \frac{1}{p(p-1)}\bigl(\frac{3p-2}{2p-1}\bigr)^2 \le \frac{8}{9} < 1$，故 $\sigma_p(N) > 1$ 恒成立！联立 $p \nmid N$ 处 $\sigma_p(N) = 1 - ((2p-1)/p^2)^2 \in [7/16, 1)$ 及 $\sum_p p^{-2} < \infty$，Euler 乘积 $\mathfrak S_{\tau_3 \times \tau_3}(N) := \prod_p \sigma_p(N)$ 绝对收敛且对一切 $N \ge 1$ 一致满足
     $$\mathfrak S_{\tau_3 \times \tau_3}(N) \;\ge\; c_0 \;:=\; \prod_{p} \left(1 - \left(\frac{2p - 1}{p^2}\right)^2\right) \;\approx\; 0.217779 \;>\; 0$$
     （对偶数 $N$ 更有 $\mathfrak S_{\tau_3 \times \tau_3}(N) \ge \frac{17}{16}\cdot \frac{16}{7}\, c_0 \approx 0.528892$）。

**表 1-0：精确穷举验证的局部 $p$-adic 密度对照表（Suite 1G，$p \in \{2,3,5,7,11\}$ 及模 $p^2, p^3$ 全残基核验）**

| $p$ | $S_p(1)$（$p \nmid N$） | 精确 $\sigma_p(N)$（$p \nmid N$，$\forall j \ge 1$） | $S_p(0)$（模 $p$） | 素模 $\sigma_p^{(1)}(0)$（$j = 1$） | 完整 Hensel 极限 $\sigma_p(N)$（$p \parallel N$，$j \ge 2$） |
|---:|---:|---:|---:|---:|---:|
| `2` | `14` | **`7/16`** | `50` | `25/16` | **`17/16`**（且 $2^2 \parallel N$ 为 `107/64`） |
| `3` | **`168`** | **`56/81`**（Codex 反例精确值！） | `393` | `131/81` | **`344/243`** |
| `5` | `2720` | **`544/625`** | `4745` | `949/625` | **`4576/3125`** |
| `7` | `15624` | **`2232/2401`** | `23905` | `3415/2401` | **`23544/16807`** |
| `11` | `156200` | **`14200/14641`** | `209561` | `19051/14641` | **`208600/161051`** |

#### 1.1c 零频精确表示与主项渐近桥梁之严格分离（闭合 `CATCH-R3-4-2`）
- **Tier A `[PROVED UNCONDITIONAL]` 严格仅包含：**
  1. 定理 2A-A1 & 2A-A2 给出的耦合 $W_b$ 二维 Poisson 精确恒等式，以及其中的**精确零频率分支表示**：
     $$\mathcal M_0(N) \;:=\; \sum_{\substack{g_1 g_2 g_3 \mid N \\ \text{互素条件}}} \sum_{e \mid g_3} \mu(e) \sum_{\substack{\tilde v_1, q''_A, q''_B \ge 1 \\ \text{互素条件},\,(e, q)=1}} W_v\!\left(\frac{g_1 \tilde v_1}{V_1}\right) W_{q_A}\!\left(\frac{g_{1A}g_{2A}g_{3A} q''_A}{Q_A}\right) W_{q_B}\!\left(\frac{g_{1B}g_{2B}g_{3B} q''_B}{Q_B}\right) \frac{A'' U'' \varphi(q)}{q^2}\, \widehat F_{v^*, q}(0, 0),$$
     其中 $q = q''_A q''_B$，$v^* = e \tilde v_1$，$\widehat F_{v^*, q}(0, 0) = \iint_{(0,\infty)^2} W_a(x) W_u(y) W_b\!\left(\frac{N_3 - A'' U'' v^* x y}{B q}\right) dx\,dy$（且由 Suite 1G 精确验证：$\mathcal M_0(N)$ 中 $(\tilde v_1, q''_A, q''_B)$ 权重 $\frac{\varphi(q)}{q}$ 与 3 步 GCD/阶段 I 莫比乌斯剥离在 $p \nmid N$ 处精确产出 $(1-p^{-1})^2(1+2p^{-1}-p^{-2}) = 1 - 4p^{-2} + 4p^{-3} - p^{-4} = \sigma_p(N)$，在 $p \parallel N$ 处 7 支总和精确产出 $(1-p^{-1})^2(1+6p^{-1}+3p^{-2}-4p^{-3}) = \sigma_p(p)$！）；
  2. §1.1a 的精确正重叠阿基米德积分 $I(W)$ 与 $I(W) > 0$ 充要条件；
  3. §1.1b 的精确局部 $p$-adic 密度 $\sigma_p(N)$ 与收敛奇异级数下界 $\mathfrak S_{\tau_3 \times \tau_3}(N) \ge c_0 > 0$。
- **显式主项渐近注记（Explicit Main-Term Asymptotic Bridge — 严禁并入 Tier A！）：**
  **本报告不在 Tier A 中宣称无条件渐近公式 $\mathcal M_0(N) = \mathfrak S_{\tau_3 \times \tau_3}(N)\, I(W)\, N + O_\varepsilon(N^{1-\delta+\varepsilon})$ 或 $\Sigma_{\mathrm{preCS}}(N) = \mathfrak S_{\tau_3 \times \tau_3}(N)\, I(W)\, N + O_\varepsilon(N^{1-\delta+\varepsilon})$。**
  对 6 变量光滑三元除数关联提取带一致幂次节省的完整渐近 $\mathfrak S_{\tau_3 \times \tau_3}(N)\, I(W)\, N + O_\varepsilon(N^{1-\delta+\varepsilon})$，须另行独立完成：
  1. 对离散零频和 $\mathcal M_0(N)$ 实施标准多变量光滑除数和 / 圆法主弧渐近或莫比乌斯剥离 + Euler–Maclaurin 求和，以严格证出 $\mathcal M_0(N) = \mathfrak S_{\tau_3 \times \tau_3}(N)\, I(W)\, N + O_\varepsilon(N^{1-\delta_0+\varepsilon})$；以及
  2. 联立单频误差项与 Tier B 谱桥梁义务 `SB-1..SB-4` 闭合非零双频 $(k\ell \neq 0)$ 贡献（且仅在 $R_{\min} < 1/2$ 或 $h < 0$ 区域内误差低于 $N^1$）。

> **适用范围重申：** 以下仅适用于**全光滑** $\tau_3 \times \tau_3$；对任意系数的双 Type-II `B22Separated`，仍锁死于 `SV-77` Theorem D1 的 `5/4`，且全路线对 $w_-, w_+, w_{\mathrm{evil}}$ 及奇数 $N$ 均 100% 奇偶透明。

---

### 1.2 Tier A `[PROVED UNCONDITIONAL]`：100% 无条件已证代数、分析与几何核心（PR-Ready）

本小节全部定理均**无任何未证谱假定**，且**不包含任何未经证明的渐近主项幂次误差**，可直接纳入正式 PR。

#### 定理 2A-A1（全公因子 1-to-1 双射与两阶段莫比乌斯剥离） `[PROVED UNCONDITIONAL]`
任意满足 $a u_1 v_1 + b q_A q_B = N$ 的正整数 6 元组经三步公因子剥离：
1. $g_{1A} = (v_1, q_A)$，$g_{1B} = (v_1/g_{1A}, q_B)$，$g_1 = g_{1A} g_{1B} \mid N$，$v_1 = g_1 \tilde v_1, q_A = g_{1A}\tilde q_A, q_B = g_{1B}\tilde q_B, N_1 = N/g_1$；
2. $g_{2A} = (u_1, \tilde q_A)$，$g_{2B} = (u_1/g_{2A}, \tilde q_B)$，$g_2 = g_{2A} g_{2B} \mid N_1$，$u_1 = g_2 u'_1, \tilde q_A = g_{2A} q'_A, \tilde q_B = g_{2B} q'_B, N_2 = N_1/g_2$；
3. $g_{3A} = (N_2, q'_A)$，$g_{3B} = (N_2/g_{3A}, q'_B)$，$g_3 = g_{3A} g_{3B} \mid N_2$，$a = g_3 a'', q'_A = g_{3A} q''_A, q'_B = g_{3B} q''_B, N_3 = N_2/g_3$；

与满足 $g_1 g_2 g_3 N_3 = N$、$a'' u'_1 \tilde v_1 + b q''_A q''_B = N_3$ 及互素条件
$$\bigl(g_{1B}, g_{2A} g_{3A} q''_A\bigr) = \bigl(g_{2B}, g_{3A} q''_A\bigr) = \bigl(g_{3B}, q''_A\bigr) = 1, \quad \bigl(\tilde v_1, g_2 g_3 q''_A q''_B\bigr) = \bigl(u'_1, g_3 q''_A q''_B\bigr) = \bigl(N_3, q''_A q''_B\bigr) = 1$$
的 12 元组构成精确 1-to-1 双射（Suite 2A 在 $N \in \{12, 24, 30, 36\}$ 上全穷举验证，0 漏 0 重）。随后分两阶段做精确莫比乌斯反演：
- **阶段 I（Poisson 前）：** $\mathbf 1_{(u'_1, g_3 q''_A q''_B)=1} = \mathbf 1_{(u'_1, q''_A q''_B)=1} \sum_{e \mid g_3,\, (e, q''_A q''_B)=1} \mu(e) \mathbf 1_{e \mid u'_1}$。令 $u'_1 = e u''_1$、$v^* := e \tilde v_1$，约化尺度 $A'' = A/g_3, U'' = U_1/(g_2 e), V^* = V_1 e / g_1, Q''_A = Q_A/(g_{1A}g_{2A}g_{3A}), Q''_B = Q_B/(g_{1B}g_{2B}g_{3B}), Q'' = Q''_A Q''_B$；
- **阶段 II（仅在 $k\ell \neq 0$ 分支上，Kuznetsov 前）：** $\mathbf 1_{(q''_B, N_3)=1} = \sum_{c \mid N_3,\, (c, v^*)=1} \mu(c) \mathbf 1_{c \mid q''_B}$。令 $q''_B = c q^*_B$、$q^*_A := c q''_A$、$Q^*_A := c Q''_A$、$Q^*_B := Q''_B / c$（保持 $Q^*_A Q^*_B = Q''$ 且 $q := q''_A q''_B = q^*_A q^*_B$）。
- **关键两两互素推论：** 由 $(\tilde v_1, g_3 q''_A)=1$、$(e, q''_A)=1$、$(c, e \tilde v_1)=1$ 及 $(N_3, q''_A)=1$，四个正整数 **$e,\; c,\; \tilde v_1,\; q''_A$ 严格两两互素**！从而水平 $R := v^* q^*_A = e \cdot c \cdot \tilde v_1 \cdot q''_A$ 满足 $(v^*, q^*_A) = (v^*, q^*_B) = 1$ 且 $(e c, \tilde v_1 q''_A) = 1$。

#### 定理 2A-A2（耦合 $W_b$ 二维 Poisson、精确外层整数 $X_0(v^*, q_A^*)$ + 显式平台 $\eta$ Mellin 分离与严格次单位频带截断 — 闭合 `CATCH-R2-4-1`, `CATCH-R2-4-2` & `CATCH-R3-4-3`） `[PROVED UNCONDITIONAL]`
1. **耦合二维 Poisson 恒等式：** 对一切满足 $(v^*, q) = 1$ 的正整数（**无需 $(N_3, q) = 1$**），令 $F_{v^*, q}(x, y) := W_a(x) W_u(y) W_b\!\left(\frac{N_3 - A'' U'' v^* x y}{B q}\right)$，精确有
   $$S(v^*, q) \;=\; \frac{A'' U''}{q^2} \sum_{k \in \mathbb Z} \sum_{\ell \in \mathbb Z} \widehat F_{v^*, q}\!\left(\frac{k A''}{q},\, \frac{\ell U''}{q}\right) S\!\left(\ell,\, k N_3 \overline{v^*};\, q\right)$$
   （Suite 2A 实测 Codex $N=1500$ 相对误差 `1.7e-15`，非互素非无平方 $N=4000$ 误差 `8.1e-16`）。
2. **严格频带截断（闭合 `CATCH-R2-4-2`）：** 记盒对偶尺度 $K := Q''/A'' = \frac{N^h}{g_1 g_2} \le N^h$、$L := Q''/U'' = \frac{N^{m_2-\alpha_2} e}{g_1 g_3} \le N^{m_2-\alpha_2}$（因 $e \mid g_3 \implies e \le g_3$）。由 $|\partial_x^{J_1}\partial_y^{J_2} F_{v^*, q}| \ll_{J_1, J_2} 1$，反复分部积分给出 $|\widehat F_{v^*, q}(\eta_1, \eta_2)| \ll_{J_1, J_2} (1 + |\eta_1|)^{-J_1}(1 + |\eta_2|)^{-J_2}$，其中 $|\eta_1| = \frac{|k| A''}{q} \asymp \frac{|k|}{K}$、$|\eta_2| = \frac{|\ell| U''}{q} \asymp \frac{|\ell|}{L}$。从而：
   - **当 $K \ge N^{-\varepsilon}$（特别含 $K \asymp 1$ 及 $h = 0$ 边界！）：** 非零频率 $k = \pm 1, \dots$ **绝不被杀死**（Suite 1B 精确复现 Codex 的 $K=1$ 紧支撑 $C^\infty$ bump 在 $k=1$ 处 $|\hat w(1)| = 0.203257$！），必须保留全部有限频带 $1 \le |k| \le \max(1, K) N^\varepsilon$（由 $|\eta_1| \le N^\varepsilon$ 定出的 $1 \le |k| \le K N^\varepsilon$）及 $1 \le |\ell| \le \max(1, L) N^\varepsilon$，仅截去 $|k| > K N^\varepsilon$ 或 $|\ell| > L N^\varepsilon$ 的 $O(N^{-100})$ 尾项。
   - **仅当严格次单位尺度 $K \le N^{-\delta}$（固定 $\delta > 0$，这在严格内点 $h \le -\delta < 0$ 上对全部 GCD 一致成立）：** 对一切 $k \neq 0$ 有 $|\eta_1| \gg |k| N^\delta$，取 $J_1 > 100/\delta + 2$ 才严格将全部 $k \neq 0$ 压至 $O(N^{-100})$（Suite 1B 在 Codex bump 取 $K = 0.002$ 得 $|\hat w(500)| = 7.6\times 10^{-11}$），此时仅余分支 1（精确零频 $\mathcal M_0(N)$ + $(0, \ell \neq 0)$ 拉马努金和误差 $O_\varepsilon(N^{1-\alpha_2+\varepsilon})$）。
   - **零测度边界不变性：** $h = 0$ 是 $\Delta_2 \times \Delta_2$ 中的余维 1 超平面（4 维 Lebesgue 测度严格为 $0$），故修正边界判据为严格 $h < 0$ 并保留 $h = 0$ 上 $K \asymp 1$ 非零频带后，内部覆盖体积（如 `95/96`）严格不变。
3. **四路分支零频/单频闭合：** $(k=0, \ell=0)$ 给出 §1.1c 之精确零频表示 $\mathcal M_0(N)$；$(k=0, \ell \neq 0)$ 给出 $O_\varepsilon(N^{1-\alpha_2+\varepsilon})$；$(k \neq 0, \ell = 0)$ 于阶段 II 之前利用 $(N_3, q)=1$ 给出 $O_\varepsilon(N^{1-\alpha_1+\varepsilon})$（均保留真耦合 $W_b$）。
4. **一致 $L^1$ Fourier 平移 + 精确外层整数 $X_0(v^*, q_A^*)$ + 显式光滑平台 $\eta$ Mellin 分离（闭合 `CATCH-R2-4-1` & `CATCH-R3-4-3`）：** 在 $k\ell \neq 0$ 的有限二进盒 $|k| \in [K_0/2, 2 K_0]$（$K_0 \le K N^\varepsilon$）、$|\ell| \in [L_0/2, 2 L_0]$（$L_0 \le L N^\varepsilon$）上，以有限和 Fubini 外提 $\iint_{[1/2,2]^2} W_a(x) W_u(y)\,dx\,dy$。令 $t := q^*_B / Q^*_B$（平滑权重 $\Phi_{\mathrm{raw}} \in C_c^\infty([1/2, 2])$），$u = 1/t$，$\alpha_k := \frac{k A'' x}{q^*_A Q^*_B}$（$|\alpha_k| \ll N^\varepsilon$），$\beta_\ell := \frac{\ell U'' y}{q^*_A Q^*_B}$（$|\beta_\ell| \ll N^\varepsilon$）。对 $\chi \in C_c^\infty([1/4, 4])$ 使 $\chi|_{[1/2,2]}\equiv 1$，有精确恒等式 $e(-\alpha_k u) = \int \widehat\chi(\xi_1 + \alpha_k) e(\xi_1 u)\,d\xi_1$，其 $L^1$ 范数 $\|\widehat\chi(\cdot + \alpha_k)\|_1 = \|\widehat\chi\|_1 = O(1)$ 与 $\alpha_k, N$ 严格无关。定义**依赖精确固定外层整数 $(v^*, q^*_A)$ 的 Bessel 基准**：
   $$X_0(v^*, q^*_A) \;:=\; \frac{4\pi\sqrt{K_0 L_0 N_3}}{q^*_A Q^*_B \sqrt{v^*}}, \qquad s_k := \sqrt{\frac{|k|}{K_0}} \in \left[2^{-1/2}, 2^{1/2}\right],\quad s_\ell := \sqrt{\frac{|\ell|}{L_0}} \in \left[2^{-1/2}, 2^{1/2}\right],$$
   则真实 Kuznetsov Bessel 宗量 $X := \frac{4\pi\sqrt{|k\ell| N_3}}{q^*_A q^*_B \sqrt{v^*}}$ 满足**零误差精确恒等式**：
   $$\boxed{X \;=\; X_0(v^*, q^*_A) \cdot \frac{s_k s_\ell}{t}, \qquad \frac{X_0(v^*, q^*_A)}{X_0^{\mathrm{box}}} \;=\; \frac{Q^*_A}{q^*_A}\sqrt{\frac{V^*}{v^*}} \;\in\; \left[2^{-3/2},\, 2^{3/2}\right]}$$
   （其中 $X_0^{\mathrm{box}} := \frac{4\pi\sqrt{K_0 L_0 N_3}}{Q'' \sqrt{V^*}}$）。
   **显式光滑平台截断 $\eta$（闭合 `CATCH-R3-4-3`）：** 固定一条仅依赖常数区间的光滑紧支撑平台函数
   $$\eta \in C_c^\infty\!\left(\left[\frac{1}{16},\, 16\right]\right), \qquad 0 \le \eta \le 1, \qquad \eta(y) \equiv 1 \quad \text{对一切 } y \in \left[\frac{1}{8},\, 8\right].$$
   在二进支撑盒 $|k|/K_0, |\ell|/L_0 \in [1/2, 2]$ 与 $t \in \operatorname{supp}\Phi_{\mathrm{raw}} \subseteq [1/2, 2]$ 上，真实宗量比率严格落入
   $$\frac{X}{X_0(v^*, q^*_A)} \;=\; \frac{s_k s_\ell}{t} \;\in\; \left[\frac{1/2}{2},\, \frac{2}{1/2}\right] \;=\; \left[\frac{1}{4},\, 4\right] \;\subset\; \left[\frac{1}{8},\, 8\right] \quad\Longrightarrow\quad \eta\!\left(\frac{X}{X_0(v^*, q^*_A)}\right) \;=\; \eta\!\left(\frac{s_k s_\ell}{t}\right) \;\equiv\; 1,$$
   且当 $t \notin [1/2, 2]$ 时，因 $\Phi_{\mathrm{raw}}(t) = 0$，标准 1D Mellin 反演积分本身为零，乘 $\eta(X/X_0)$ 后仍为零。由此对**一切 $t > 0$** 精确成立：
   $$\Phi_{\mathrm{raw}}(t) \;=\; \eta\!\left(\frac{X}{X_0(v^*, q^*_A)}\right)\frac{1}{2\pi}\int_{-\infty}^\infty \widetilde\Phi_{\mathrm{raw}}(iu)\left(\frac{X}{X_0(v^*, q^*_A)}\right)^{iu}\left(\frac{|k|}{K_0}\right)^{-iu/2}\left(\frac{|\ell|}{L_0}\right)^{-iu/2}du,$$
   且由此分离出的 Kuznetsov 测试函数 $\phi_u(X) := \eta\!\left(\frac{X}{X_0(v^*, q^*_A)}\right)\left(\frac{X}{X_0(v^*, q^*_A)}\right)^{iu}$ 严格属于 $C_c^\infty([X_0(v^*, q^*_A)/16,\, 16 X_0(v^*, q^*_A)])$ 并满足 $X^j \phi_u^{(j)}(X) \ll_j (1+|u|)^j$。在 Codex 合法 6 元组 $(a,u,v^*,b,q_A^*,q_B^*)=(4,7,2,3,3,5), N_3=101$、尺度 $(4,7,3,3,2,4)$ 上，Suite 1A 实测旧 $X_0^{\mathrm{box}}/t = 7.2913832049$ 偏差为 $\sqrt{2/3}$，新定义误差 **`0.0e+00`**，显式 $C_c^\infty([1/16,16])$ 平台 $\eta$ 在全支撑盒 $[1/2,2]^3$ 上恒为 `1.0`、在盒外为 `0.0`，带 $\eta$ 的 1D Mellin 反演在 Gaussian 测试权上误差 **`2.3e-16`**，在真紧支撑 $C_c^\infty([1/2,2])$ 权（同时覆盖内点、近外点及远外点）上最大误差 **`4.8e-12`**！因 $(v^*, q^*_A)$ 在 $(q^*_B, k, \ell)$-和之外固定，$(q^*_B, k, \ell)$ 仍完全解耦，且顶盒 $X_{\max}(v^*, q^*_A) \in [2^{-3/2}, 2^{3/2}] \cdot 4\pi\sqrt{\frac{N}{A U_1 V_1}} \asymp 1$ 对全部 $(g_1,g_2,g_3,e,c,v^*,q^*_A)$ 严格一致同阶于常数。

#### 定理 2A-A3（精确 Hecke 平方恒等式与初等 $L^2$ 范数 — 闭合 `CATCH-R2-4-7`） `[PROVED UNCONDITIONAL]`
对任意平凡中心特征新形式 $f \in \mathcal B^{\mathrm{new}}(R_1)$（含坏素数 $p \mid R_1$ 处 $U_p$ 算子完全乘性），对一切正整数 $\ell_1, \ell_2$ 精确成立：
$$\lambda_f(\ell_1)\,\lambda_f(\ell_2) \;=\; \sum_{\substack{e \mid \gcd(\ell_1, \ell_2) \\ (e, R_1) = 1}} \lambda_f\!\left(\frac{\ell_1 \ell_2}{e^2}\right).$$
从而 $\bigl(\sum_{\ell' \sim L'} a_{\ell'} \lambda_f(\ell')\bigr)^2 = \sum_{m \le 4(L')^2} c_m^{(2)} \lambda_f(m)$，其中**精确修正系数**为
$$c_m^{(2)} \;:=\; \sum_{\substack{\ell'_1, \ell'_2 \sim L' \\ e \mid \gcd(\ell'_1, \ell'_2),\; (e, R_1) = 1 \\ \ell'_1 \ell'_2 / e^2 = m}} a_{\ell'_1} a_{\ell'_2}.$$
- **Codex 反例回归（Suite 1C）：** 取 $R_1 = 1, \ell_1 = 4, \ell_2 = 3$，因 $\gcd(4, 3) = 1$，唯一合法除数是 $e = 1$，严格排除非法 $e = 2$（$\lambda_f(4)\lambda_f(3) = \lambda_f(12)$，零 $\lambda_f(3)$ 项）；对一般 Satake 参数与坏素数 $U_p$ 特征值，Suite 1C 在 $R_1 \in \{1, 6, 12, 30\}$ 上全称验证全部 $1 \le \ell_1, \ell_2 \le 40$ 精确误差 `3.6e-15`。
- **初等 $L^2$ 界：** 写 $\ell'_1 = e d_1, \ell'_2 = e d_2$（$d_1 d_2 = m$）。由 $\ell'_1, \ell'_2 \le 2 L'$ 得 $e \le \min(2L'/d_1, 2L'/d_2) \le 2L'/\sqrt m$，故 $|a_{\ell'}| \le 1$ 推出
  $$|c_m^{(2)}| \;\le\; \frac{2 L'\,\tau(m)}{\sqrt{m}} \quad\Longrightarrow\quad \|c^{(2)}\|_2^2 \;\le\; 4 (L')^2 \sum_{m \le 4 (L')^2} \frac{\tau(m)^2}{m} \;\ll\; (L')^2 (\log 2L')^4.$$

#### 定理 2A-A4（Atkin–Lehner 零相位、旧形式矩阵、修正分段良素 Gram $G_{f,p}$ 及 Toeplitz 一致谱下界 — 精准响应 `CATCH-R2-4-3`） `[PROVED UNCONDITIONAL]`
1. **准确文献对应（纠错 Round 2 误引）：**
   - **Kıral–Young (2017, arXiv:1710.00914) Theorem 2.7**：尖点缩放矩阵 $W_{v^*}$ 对应的 **Kloosterman 和公式** $S_{\infty, 1/q^*_A}^{(W_{v^*})}(m, n; q^*_A q^*_B \sqrt{v^*}) = S(m, n\overline{v^*}; q^*_A q^*_B)$（零相位误差，Suite 2A 跨非无平方与 $(n, q^*_A)>1$ 实测 `<1e-11`），以及 **Lemma 2.5** 旧形式作用 $(f|_d)(W_{v^*}z) = \eta_{R_{1,v}}(f) f(d_q d'_v z)$（$\beta/\delta \in \mathbb Z$，Suite 2A 验 510 组非无平方矩阵）。
   - **Deshouillers–Iwaniec (1982) Theorem 1 / Motohashi (1997) / Iwaniec (2002) Theorems 9.4–9.5**：同号与异号 Kuznetsov 迹公式（异号零全纯谱，Maass 反射宇称 $\epsilon_f \in \{\pm 1\}$）。
   - **Young (2019, arXiv:1710.03624) Proposition 4.1**：Eisenstein 级数 Fourier 展开（Suite 2A 验 $1 \le R \le 200$ 尖点维数恒等）；而任意水平 $R$ 的**正交 Hecke–Eisenstein 连续谱基与精确归一化**须援引 **Young (2019) §§8–9**（移入 Tier B `SB-2`）。
2. **修正良素 Gram 矩阵 $G_{f,p}$ 对角公式及精确 Toeplitz 谱密度下界（$p \nmid R_1$）：**
   对良素 $p \nmid R_1$，记 $u_i(z) = p^{i/2} f(p^i z)$（$0 \le i \le a$，$\|u_i\|_2 = 1$），内积 $g_p(|i-j|) = \langle u_i, u_j \rangle$ 满足 $g_p(0) = 1$、$g_p(1) = \frac{p^{-1/2}}{1+p^{-1}}\lambda_f(p)$ 及二阶递推 $g_p(m+1) - p^{-1/2}\lambda_f(p) g_p(m) + p^{-1} g_p(m-1) = 0$（$m \ge 1$），精确分段公式为（**修正原稿 $i=j$ 误给 $p/(p+1)$ 之笔误**）：
   $$(G_{f,p})_{i,j} \;=\; g_p(|i-j|) \;=\; \begin{cases} 1, & i = j, \\ \dfrac{p^{-|i-j|/2}}{1 + p^{-1}}\bigl(\lambda_f(p^{|i-j|}) - p^{-1}\lambda_f(p^{|i-j|-2})\bigr), & |i-j| \ge 1 \quad (\lambda_f(p^{-1}) := 0). \end{cases}$$
   其单边生成函数为 $G(z) = \sum_{m=0}^\infty g_p(m) z^m = \frac{1 - \frac{p^{-3/2}\lambda_f(p)}{1+p^{-1}} z}{1 - p^{-1/2}\lambda_f(p) z + p^{-1} z^2}$，对应的 Toeplitz 实值谱密度 $S_{f,p}(\theta) = 2\operatorname{Re}G(e^{i\theta}) - 1$ 分子中 $\cos\theta, \cos 2\theta$ 精确抵消，化为纯常数分子之有理函数：
   $$S_{f,p}(\theta) \;=\; \frac{\frac{p-1}{p+1}\bigl((1+p^{-1})^2 - p^{-1}\lambda_f(p)^2\bigr)}{\left|1 - p^{-1/2}\lambda_f(p) e^{i\theta} + p^{-1} e^{2i\theta}\right|^2}.$$
   在 Selberg 界 $|\lambda_f(p)| \le p^{1/4} + p^{-1/4}$ 下，$(1+p^{-1})^2 - p^{-1}\lambda_f(p)^2 \ge (1 - p^{-1/2})(1 - p^{-3/2}) > 0$ 对**一切素数 $p \ge 2$** 严格成立，故由 Toeplitz Rayleigh 商恒等式，对**任意幂次 $a \ge 1$（包括 $p = 2, 3$ 高次幂）** 一致有：
   $$\lambda_{\min}\bigl(G_{f,p}^{(a)}\bigr) \;\ge\; \min_{\theta \in [0, 2\pi]} S_{f,p}(\theta) \;\ge\; \frac{\frac{p-1}{p+1}(1 - p^{-1/2})(1 - p^{-3/2})}{(1 + p^{-1/4})^4} \;>\; 0,$$
   且作为 AR(2) 精度矩阵，$G_{f,p}^{-1}$ 严格五对角（Suite 1D 验证 $p \in \{2, 3, 5, 11\}$ 至 $a = 30$，即 $2^{30}, 3^{30}$：符号误差 `3.1e-14`，五对角误差 `<2.6e-12`，全部元素 $\le 1/S_{\min}$）。*（注：坏素数 $p \mid R_1$ 的非无平方旧形式 Gram 与实谱 Petersson 归一化仍明确保留于 Tier B `SB-1`！）*
3. **严格正的纯 Maass 测试函数 $\widetilde h_T(t) = (t^2 + 1/4) e^{-t^2/T^2}$：** 修复旧 $h_T$ 在 $T=8, t = i\frac{7}{64}$ 变负漏洞；对一切 $T \ge 1$，实谱 $|t| \le T$ 上 $\widetilde h_T(t) \ge 1/4$，Selberg 例外谱 $t = i\vartheta$（$0 \le \vartheta \le 1/4$）上 $\widetilde h_T(i\vartheta) \ge 3/16$（Suite 2A 复验）。

#### 定理 2A-A5（无硬编码 `1/g_d` 的 15 变量精确 GCD/旧形式吸收账本 — 彻底闭合 `CATCH-R2-4-4`） `[PROVED UNCONDITIONAL]`
由定理 2A-A1，$e, c, \tilde v_1, q''_A$ 两两互素且 $R = e c \tilde v_1 q''_A$。对任意新形式层 $R_1 \mid R$（$L_{\mathrm{old}} = R/R_1$）、旧形式除数 $d_1, d'_2 \mid L_{\mathrm{old}}$ 及 $g_d := \gcd(d'_2, N_3)$，$g_d \mid R$ 唯一分解为三个两两互素因子：
$$g_d \;=\; g_{d,e} \cdot g_{d,c} \cdot g_{d,\mathrm{out}}, \qquad g_{d,e} := (g_d, e) \mid e,\quad g_{d,c} := (g_d, c) \mid c,\quad g_{d,\mathrm{out}} := \frac{g_d}{(g_d, ec)} \;\Big|\; \tilde v_1 q''_A.$$
同时定义正整数 $\tilde e := e / g_{d,e}$、$\tilde c := c / g_{d,c}$、$\tilde L_{\mathrm{old}} := L_{\mathrm{old}} / g_d$（因 $g_d \mid d'_2 \mid L_{\mathrm{old}}$）及 $d''_2 := d'_2 / g_d$。固定外层 $g_{d,\mathrm{out}} = g_{d,v} g_{d,q}$ 后，外层 $(\tilde v_1, q''_A)$ 整点计数**仅获得合法的 $1 / g_{d,\mathrm{out}}$ 缩减**（绝不假定 $1/g_d$！），记入旧形式因子 $\frac{\sqrt{d_1 d'_2}}{\nu(L_{\mathrm{old}})} \cdot d_1^{-1/2} (d''_2 h)^{-1/2} \le g_d^{1/2} L_{\mathrm{old}}^{-1} h^{-1/2}$ 后，前因子为：
$$\frac{g_d^{1/2}}{g_{d,\mathrm{out}} L_{\mathrm{old}} h^{1/2}} \;=\; g_{d,e}^{-1/2} \cdot g_{d,c}^{-1/2} \cdot g_{d,\mathrm{out}}^{-3/2} \cdot \tilde L_{\mathrm{old}}^{-1} \cdot h^{-1/2}.$$
在 $(2, 4, 4)$ Hölder 三因子的全部 $2^3 = 8$ 个角点 $(d_N, d_L, d_K) \in \{0, 1\}^3$ 中（其中 $d_N=1$ 乘 $(N_3/(g_d h))^{1/4} L_{\mathrm{old}}^{1/2} R^{-1/2}$，$d_L=1$ 乘 $L^{1/2} L_{\mathrm{old}}^{1/4} d_1^{-1/2} R^{-1/4}$，$d_K=1$ 乘 $K^{1/2} L_{\mathrm{old}}^{1/4} (d''_2 h)^{-1/2} R^{-1/4}$），15 个独立整数变量的精确指数满足：
- $\operatorname{exp}(g_{d,c}) = -\frac{1}{2} - \frac{1}{4} d_N \le -\frac{1}{2} < 0$；$\operatorname{exp}(g_{d,\mathrm{out}}) = -\frac{3}{2} + \frac{1}{4}(d_N + d_L + d_K) \le -\frac{3}{4} < 0$；$\operatorname{exp}(\tilde L_{\mathrm{old}}) = -1 + \frac{1}{2} d_N + \frac{1}{4} d_L + \frac{1}{4} d_K \le 0$；
- $\operatorname{exp}(g_{d,e}) = -\frac{1}{2} - \frac{1}{4} d_N + \frac{1}{2} d_L \le 0$（**在全部 8 个角点均非正**！）；
- 仅在单一角点 $(0, 1, 0)$ 处 $\operatorname{exp}(\tilde e) = +\frac{1}{4} > 0$，利用 $\tilde e \mid e \mid g_3 = g_{3A} g_{3B}$ 将 $\tilde e^{1/4} \le (g_{3A} g_{3B})^{1/4}$ 吸收进 $(g_{3A}, g_{3B})$（从 $(-\frac{7}{4}, -1)$ 变为 $(-\frac{3}{2}, -\frac{3}{4})$，仍严格 $< 0$！）；
- **临界角点 $(1, 1, 1)$ 全 15 变量精确指数（Suite 1E 独立 `Fraction` 输出）：**
  $$g_{1A}^{-\frac{7}{4}}\, g_{1B}^{-\frac{7}{4}}\, g_{2A}^{-\frac{5}{4}}\, g_{2B}^{-\frac{5}{4}}\, g_{3A}^{-\frac{5}{4}}\, g_{3B}^{-\frac{5}{4}}\, \tilde e^{-\frac{1}{2}}\, \tilde c^{-1}\, g_{d,e}^{-\frac{1}{4}}\, g_{d,c}^{-\frac{3}{4}}\, g_{d,\mathrm{out}}^{-\frac{3}{4}}\, \tilde L_{\mathrm{old}}^{0}\, h^{-\frac{5}{4}}\, d_1^{-\frac{1}{2}}\, (d''_2)^{-\frac{1}{2}}$$
  （14 个变量严格负指数，仅 $\tilde L_{\mathrm{old}}$ 指数为 $0$，乘除数个数 $\tau(R)^3 \tau(N)^4 \ll_\varepsilon N^\varepsilon$ 完全受控！）。
- **联合 $(K_0, L_0)$ 小盒单调性：** 若例外谱核满足 $X_0(v^*, q_A^*)^{-2\vartheta_j} \ll (KL/(K_0 L_0))^{1/4}$（Selberg $\vartheta_j \le 1/4$），则乘以 $(K_0 L_0)^{1/2} (1 + L_0^2/(d_1^2 R_1))^{1/4} (1 + K_0^2/((d''_2 h)^2 R_1))^{1/4}$ 后，$K_0$ 与 $L_0$ 的净指数在全部 $(d_L, d_K) \in \{0, 1\}^2$ 中均属 $\{\frac{1}{4}, \frac{3}{4}\} \ge +\frac{1}{4} > 0$，故对偶盒极大值均在顶盒 $K_0 = K, L_0 = L$ 处取得。

#### 定理 2A-A6（定向反对称恒等式与精确有理单纯形体积） `[PROVED UNCONDITIONAL]`
排序 $\alpha_1 \ge \alpha_2 \ge \alpha_3 > 0$、$\beta_1 \ge \beta_3 \ge \beta_2 > 0$，记 $R_{\min} := \alpha_3 + \beta_2$、$L_1 = (\beta_2+\beta_3)-\alpha_2$、$K_1 = (\beta_2+\beta_3)-\alpha_1$ 及对称定向 $L_2 = (\alpha_2+\alpha_3)-\beta_3$、$K_2 = (\alpha_2+\alpha_3)-\beta_1$：
1. **精确代数恒等式：** $(2 L_1 - R_{\min}) + (2 L_2 - R_{\min}) \equiv 0$ 且 $2 K_1 - R_{\min} \le \alpha_2 - \alpha_1 \le 0$（$2 K_2 - R_{\min} \le \beta_3 - \beta_1 \le 0$）。故对 $\Delta_2 \times \Delta_2$ 上每一点均存在合法定向同时满足 $2 L - R_{\min} \le 0$ 与 $2 K - R_{\min} \le 0$（Suite 2B 在 $M=36$ 全部 `11,664` 对有序有理三元组上零例外验证，并显式验证边界 $h = 0$ 处 $(1/3,1/3,1/3; 2/3,1/6,1/6)$ 在保留 $K=L=1$ 频带后给出 $1$ 而非误删后的 $2/3$）。
2. **精确有理单纯形体积：**
   - $\operatorname{Vol}_{\Delta_2\times\Delta_2}(\{R_{\min} < 1/2\}) = \mathbf{95/96} = 98.9583\%$（未覆盖核 `1/96`）；
   - $\operatorname{Vol}_{\Delta_2\times\Delta_2}(\{R_{\min} < 25/64\}) = \mathbf{92772815/100663296} = 92.1615\%$；
   - $\operatorname{Vol}_{\Delta_2\times\Delta_2}(\{R_{\min} < 25/64 \text{ 或 } h < 0\}) = \mathbf{94995455/100663296} = 94.3695\%$（独立三角剖分求积误差 `1.2e-6`）。

---

### 1.3 Tier B `[CONDITIONAL SPECTRAL REDUCTION]`：Route `(2, 4, 4)` 谱归约、4 项显式验证义务与基准对照

在 Tier A 定理 2A-A1 至 2A-A6 的基础上，将 $(k\ell \neq 0)$ 同异号 Kuznetsov 谱和投入 `(2, 4, 4)` Hölder（逆 Kuznetsov 单 $N'$ 二阶矩 + 初等 Hecke 平方 $c_m^{(2)}$ 配 DI82 Thm 2 四阶大筛），给出相对于精确零频分支 $\mathcal M_0(N)$ 的条件性谱归约：
$$\Sigma_{\mathrm{preCS}}(N) \;=\; \mathcal M_0(N) \;+\; O_\varepsilon\!\left(N^{E_{(2,4,4)}(\alpha, \beta) + \varepsilon}\right), \qquad E_{(2,4,4)}(\alpha, \beta) = \begin{cases} 1 - \alpha_2, & h < 0, \\ \max\!\left(\frac{1}{2} + R_{\min},\; \frac{3}{4} + \frac{R_{\min}}{2},\; 1 - \alpha_2^*\right), & h \ge 0. \end{cases}$$
*(注：若进一步将精确零频分支 $\mathcal M_0(N)$ 替换为 $\mathfrak S_{\tau_3 \times \tau_3}(N) I(W) N$，须叠加 §1.1c 所列的独立零频渐近求值。)*

**本谱归约升级为 `[PROVED UNCONDITIONAL]` 前须逐行核验的 4 项显式谱桥梁义务（严格响应 `CATCH-R2-4-3`）：**
- **`(SB-1)` 非无平方水平 $R$ 之坏素数 $p \mid R_1$ 旧形式 Gram 与跨素数 Petersson 归一化：** 定理 2A-A4 已证全部良素 $p \nmid R_1$（含 $p=2,3$ 高次幂 $p^a$）之 Gram 谱下界与五对角一致性；若限制在**无平方水平 $R$**，不存在任何 $p^a$（$a \ge 2$）旧形式链且仅涉 $2 \times 2$ 良素矩阵，可直接闭合此义务。但对一般非无平方水平 $R$，仍须从 $\Gamma_0(R)$ 上实际 Petersson 内积逐行验证坏素数 $p \mid R_1$ 的旧形式 Gram 逆（含 $p \| R_1$ 与 $p^2 \mid R_1$）以及跨素数常数乘积 $\prod_{p \mid L_{\mathrm{old}}} C_p \ll_\varepsilon R^\varepsilon$。*（跨轮注记：后续独立成果 `r4_2`（`wave9_round4/r4_2_precs_b22_sb1_and_polytope`）已无条件闭合 `SB-1`；本补丁包 `r3_4_patched` 保持 100% 自包含、不依赖 `r4_2`。）*
- **`(SB-2)` 任意水平正交 Eisenstein 连续谱四阶大筛：** 不能仅凭 $|\lambda_{\chi, t}(n)| \le \tau(n)$ 跳步；须显式追踪 **Young (2019) §§8–9** 任意水平 $R$ 正交 Hecke–Eisenstein 连续谱基的精确归一化（含 $\chi_v, \chi_q$ 在 $W_{v^*}$ 下之坏素数局域因子）进入 DI82 定理 2 以导出对 $c_m^{(2)}$ 的连续谱四阶大筛界。
- **`(SB-3)` 对一切 $T \ge 1$ 一致的单 $N'$ 纯 Maass 逆 Kuznetsov 二阶矩：** 须逐尖点、逐水平 $R_1$ 从 **Iwaniec (2002) Theorem 9.3** 显式验证 $\widetilde h_T(t) = (t^2+1/4)e^{-t^2/T^2}$ 对应的变换核对**全部 $T \ge 1$** 一致满足 $|H_+(x)| \ll T^2 x^2$（$x \le 1$）与 $|H_+(x)| \ll T^5 x^{-1/2}$（$x \ge 1$），并确认无额外残余谱、全纯谱或尖点归一化漏项。
- **`(SB-4)` 对 $X_0(v^*, q_A^*) \in [N^{-10}, N^\varepsilon]$ 一致的 Bessel 积分变换尾项与例外谱界：** 须对由显式平台 $\eta \in C_c^\infty([1/16, 16])$ 构造的紧支撑测试函数 $\phi_u(X)$（$X^j \phi_u^{(j)}(X) \ll_j N^{2j\varepsilon}$）显式验证实谱 $|t_f| > N^{3\varepsilon}$ 尾项的快速衰减（不随小 $X_0$ 失控）及例外谱 $|\hat\phi_\pm(i\vartheta_j)| \ll (1+|\log X_0|) X_0^{-2\vartheta_j}$ 的精确常数，从而严格落实定理 2A-A5 之联合 $(K_0, L_0)$ 单调性。

**表 1-1：光滑 $\tau_3 \times \tau_3$ Pre-CS 五大谱体制精确对照（诚实标签版，Suite 2B 精确 `Fraction` 核验）**

| 谱体制 | 严格状态标签 | $(1/3)^6$ 中心指数 | 相对双 $\mathrm{GL}_3$ `5/4`（注：`7/6 > 1` 劣于平凡除数界 `1`！） | 击败 $N^1$ 区域（$h \ge 0$） | $\Delta_2 \times \Delta_2$ 精确有理体积 |
|---|---|---:|---:|---|---|
| **直接稀疏 DI82**（$n = k N_3$ 无 Hecke 提取） | `[OBSTRUCTION]` | **`3/2`** | `+1/4` | **空集** | 仅 $h < 0$ |
| **Route `(2, 2, \infty)`**（DI82 + KS `7/64`） | **`[CONDITIONAL SPECTRAL REDUCTION]`** | **`245/192 = 490/384`** | `+5/192`（纠错 `493/384`） | $R_{\min} < \frac{25}{64}$ | 不含 $h<0$：`92772815/100663296`<br>含 $h<0$：`94995455/100663296` |
| **Route `(2, 4, 4)`**（DI82 + $\|c^{(2)}\|_2^2$ + 逆 Kuz + Selberg `1/4` + 反对称） | **`[CONDITIONAL SPECTRAL REDUCTION]`**（待闭合 `SB-1..4`） | **`7/6`** | **`-1/12`（相对 `5/4` 净省；仍 $> 1$）** | $R_{\min} < \frac{1}{2}$ | **`95/96` (`98.9583%`)** |
| **Route `(2, 2, \infty)` + $\theta = 0$**（假设 Ramanujan） | `[CONDITIONAL]` | `7/6` | `-1/12` | $R_{\min} < \frac{1}{2}$ | `95/96` |
| **旧版 `M_4(R) << R^\varepsilon`** | `[OBSTRUCTION — RETIRED]` | `7/6` | `-1/12` | $R_{\min} < \frac{1}{2}$ | `95/96`（已退役） |

**保留的严格障碍 `[OBSTRUCTION]`：** 未覆盖 `1/96` 核（$R_{\min} \ge 1/2$，在 $(1/3)^6$ 仍有 `+1/6` 距 $N^1$ 亏空）；Conductor-Lowering $E_{\mathrm{CL}}(\theta) = \frac{5}{2} - \frac{5}{2}\theta \ge \frac{5}{4}$；$(1/3)^6$ 处 Blomer–Khan / $\mathrm{GL}_2$ Voronoi 对合 $c = N^{1/3}, m^* = N^{2/3}$；任意系数 `B22Separated` `5/4` 锁；以及全路线 100% 奇偶透明。

---

## 二、Part II（`Candidate 2C` — 独立可拆分 `IP-4x` 候选）：`W25-5` 精确划分、完整无条件双线性 `BV(1/2)` 与精确 `d = 1` 质量平移

本节与 Part I 完全数学独立（无任何谱理论或 $\tau_3 \times \tau_3$ 依赖），可直接单独拆分为 `IP-4x` 候选入库；且严格保证**所有 `[PROVED UNCONDITIONAL]` 定理与引理 100% 脱离未证 Hardy–Littlewood 渐近假设**。

### 2.1 定理 2C-1（精确非循环 ZFC 划分、点态 Gate ①② 与 $w_+$ 判据） `[PROVED UNCONDITIONAL]`

设偶数 $N \ge 4$，$z_3 = \lceil N^{1/3} \rceil$，$2 \le z_0 \le z_3$。记 $\mathbb P_2^{(1/3)}(N) := \{b = p_1 p_2 < N : z_3 \le p_1 \le p_2,\; p_1, p_2 \in \mathbb P\}$，严格限定 $N - b \ge 2$（显式排除 $N - 1 \in \mathbb P_2^{(1/3)}(N)$ 之边界项，如 $N = 9984$ 时 $9983 = 67 \cdot 149$）：
$$S(\mathcal A_H, z_0) := \#\bigl\{b \in \mathbb P_2^{(1/3)}(N) : N - b \ge 2,\; P^-(N-b) \ge z_0\bigr\}, \qquad C_{z_0}(N) := \#\bigl\{b \in \mathbb P_2^{(1/3)}(N) : N - b \ge 2 \text{ 合数},\; P^-(N-b) \ge z_0\bigr\},$$
$$P_{\mathrm{low}}(N; z_0, z_3) := \#\bigl\{b \in \mathbb P_2^{(1/3)}(N) : N - b \in \mathbb P \cap [z_0, z_3)\bigr\}, \qquad R_{1,2}(N) := \#\bigl\{b \in \mathbb P_2^{(1/3)}(N) : N - b \in \mathbb P \cap [z_3, N)\bigr\}.$$

**定理 2C-1 `[PROVED UNCONDITIONAL]`：** 对一切偶数 $N \ge 4$ 与 $2 \le z_0 \le z_3$，精确成立
$$\boxed{R_{1,2}(N) \;=\; S(\mathcal A_H, z_0) \;-\; C_{z_0}(N) \;-\; P_{\mathrm{low}}(N; z_0, z_3), \qquad 0 \;\le\; P_{\mathrm{low}}(N; z_0, z_3) \;\le\; \pi(z_3 - 1).}$$
同时，由 $\mathcal R_{1/3}(N) = \mathbb P_{1/3}(N) \sqcup \mathbb P_2^{(1/3)}(N)$，任何满足 Gate ①（$f \in \{0, 1\}$）与 Gate ②（$\operatorname{supp} f \subseteq \mathcal R_{1/3}(N)$）之函数均逐点满足 $R_{1,2}(f) \le R_{1,2}(N) + R_{2,2}(N)$；而 $w_+(a,b) = 1 + \lambda(a)\lambda(b)$ 在半素数带满足 $R_{1,2}^{w_+} = 0$（并不违背上界），其真正违背 Gate ① 布尔性之处在于它在全部偶-$\Omega$ 格点取 **`2 > 1`**（$R_{1,1}^{w_+} = 2 R_{1,1} > 0,\; R_{2,2}^{w_+} = 2 R_{2,2} > 0$）。

**表 2-1：四路独立非循环实整数核验（Suite 3A，$z_0 = z_6 = \lceil N^{1/6}\rceil$）**

| $N$ | $z_3$ | $z_6$ | $R_{1,2}$ | $S(\mathcal A_H, z_6)$ | $C_{z_6}$ | $P_{\mathrm{low}}$ | $S - C - P_{\mathrm{low}}$ | $R_{2,2}$ | 边界与反例回归 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `420` | `8` | `3` | `16` | `18` | `2` | `0` | `16` | `2` | 素数阶乘倍 |
| `2310` | `14` | `4` | `80` | `105` | `25` | `0` | `80` | `18` | $11\#$ |
| `9984` | `22` | `5` | `195` | `487` | `292` | `0` | `195` | `48` | 触发 $N-1 = 9983 = 67\cdot 149 \in \mathbb P_2$（`hit1=1`） |
| **`10000`** | `22` | `5` | **`117`** | **`242`** | **`124`** | **`1`** | **`117`** | `34` | 复现 Codex 反例 $P_{\mathrm{low}} = [(17, 9983)]$ |
| **`30030`** | `32` | `6` | **`753`** | **`1352`** | **`597`** | **`2`** | **`753`** | `298` | $P_{\mathrm{low}} = [(23, 30007), (31, 29999)]$ |
| `100000` | `47` | `7` | `809` | `2300` | `1491` | `0` | `809` | `336` | 大偶数对照 |

---

### 2.2 定理 2C-2（完整自包含 PR-Ready 无条件双线性 Bombieri–Vinogradov 定理 $\theta(\mathcal A_H) = 1/2$） `[PROVED UNCONDITIONAL]`

**定理 2C-2 `[PROVED UNCONDITIONAL]`：** 设 $g(d)$ 为无平方 $d$ 上的乘性函数 $g(p) = 0$（$p \mid N$）、$g(p) = \frac{p}{p-1}$（$p \nmid N$），$X_H(N) := |\mathbb P_2^{(1/3)}(N)| = (1 + O(1/\log N))(\log 2)\frac{N}{\log N}$（经典素数定理 + Mertens 定理，无条件）。对任意固定 $A > 0$，取 $B := 5A + 20$ 与 $Q := N^{1/2}(\log N)^{-B}$，则对一切偶数 $N \ge 4$ 一致成立：
$$\sum_{\substack{d \le Q \\ \mu(d)^2 = 1}} \left|\,\#\bigl\{b \in \mathbb P_2^{(1/3)}(N) : N - b \equiv 0 \pmod d\bigr\} \;-\; \frac{g(d)}{d} X_H(N)\,\right| \;\ll_A\; \frac{N}{(\log N)^A}.$$

**完整逐引理证明（补齐 Codex Round-2 要求的全部 5 个误差细项）：**
1. **$\gcd(d, N) > 1$ 层（此处 $g(d) = 0$）：** 若 $d$ 含素因子 $p \mid (d, N)$ 且 $p < z_3$，因 $p_1, p_2 \ge z_3 > p$ 故 $p \nmid p_1 p_2$，同余式 $p_1 p_2 \equiv N \equiv 0 \pmod p$ 严格无解。因 $Q < z_3^2$ 且 $z_3^3 \ge N$，唯一可能贡献的 $(d, N)$ 必为单个素数 $P \mid N$（$z_3 \le P \le Q$），且 $N$ 至多有 **2 个**此类素因子。对固定此类 $P$ 及 $d = P d'$（$d' \le Q/P,\; (d', P)=1$），方程 $p_1 p_2 \equiv N \pmod{P d'}$ 迫使 $P \in \{p_1, p_2\}$ 且另一素数 $q < N/P$ 满足 $q \equiv N/P \pmod{d'}$，解数至多 $\frac{N}{P d'} + 1$。对 $d' \le Q/P$ 及至多 2 个 $P$ 求和：
   $$\sum_{\substack{d \le Q,\, \mu(d)^2=1 \\ (d, N) > 1}} |\mathcal A_H(N; d)| \;\le\; 2 \max_{P \ge z_3} \sum_{d' \le Q/P} \left(\frac{N}{P d'} + 1\right) \;\ll\; \frac{N \log Q}{z_3} + \frac{Q}{z_3} \;\ll\; N^{2/3} \log N + N^{1/6} \;\ll_A\; \frac{N}{(\log N)^A}.$$
2. **$p_1 = p_2$ 对角项剥离：** 素数平方 $b = p^2 < N$（$z_3 \le p < N^{1/2}$）总数 $\le \pi(N^{1/2}) \le N^{1/2}$，其主项贡献 $\sum_{d \le Q} \frac{g(d)}{d} \pi(N^{1/2}) \ll N^{1/2}\log N$。对真实 AP 计数，因 $N - p^2 \in [1, N]$ 互异，由 Cauchy–Schwarz 与 $\sum_{n \le N} \tau(n)^2 \ll N(\log N)^3$：
   $$\sum_{d \le Q} \#\bigl\{z_3 \le p < N^{1/2} : d \mid (N - p^2)\bigr\} \;\le\; \sum_{p < N^{1/2}} \tau(N - p^2) \;\le\; \pi(N^{1/2})^{1/2} \bigl(N (\log N)^3\bigr)^{1/2} \;\ll\; N^{3/4} (\log N)^{3/2} \;\ll_A\; \frac{N}{(\log N)^A}$$
   （用 $\tau(n) \ll_\varepsilon n^\varepsilon$ 亦可直接得 $O_\varepsilon(N^{1/2+\varepsilon})$）。以下只需处理严格非对角区域 $\mathcal D' := \{(p_1, p_2) \in \mathbb P^2 : z_3 \le p_1 < p_2,\; p_1 p_2 < N\}$ 及 $(d, N) = 1$。
3. **几何窄盒剖分与 Brun–Titchmarsh + Mertens 边界界（彻底修复 $O(\Delta N \log N)$ 对数损失）：** 取 $\Delta := (\log N)^{-2A - 5}$，将 $[z_3, N^{2/3}]$ 划分为几何小段 $I_r = [z_3(1+\Delta)^r, z_3(1+\Delta)^{r+1})$（段数 $\ll \Delta^{-1}\log N$）。收录所有满足 $r_1 < r_2$ 且 $\sup(I_{r_1})\sup(I_{r_2}) \le N$ 的内矩形 $I_j \times J_j = [M_j, (1+\Delta)M_j) \times [K_j, (1+\Delta)K_j)$（总数 $J \ll \Delta^{-2}(\log N)^2 = (\log N)^{4A+12}$）。剩余边界点 $\partial\mathcal D' := \mathcal D' \setminus \bigsqcup_{j=1}^J (I_j \times J_j)$ 仅含两类窄条：
   - **对角窄条（$r_1 = r_2$，$z_3 \le p_1 < p_2 < (1+\Delta)p_1$）：** 区间长度 $\Delta p_1 \ge \Delta N^{1/3} \gg N^{1/4}$。对第二坐标 $p_2$ 用 **Brun–Titchmarsh 不等式**得至多 $\frac{2\Delta p_1}{\log(\Delta p_1)} \ll \frac{\Delta p_1}{\log N}$ 个素数；对 $p_1 < N^{1/2}$ 求和得 $|\partial\mathcal D'_{\mathrm{diag}}| \ll \frac{\Delta}{\log N} \sum_{p_1 < N^{1/2}} p_1 \ll \frac{\Delta N}{(\log N)^2}$。
   - **双曲上边界窄条（$N/(1+\Delta)^2 < p_1 p_2 < N$，$z_3 \le p_1 < N^{1/2}$）：** 对每个固定素数 $p_1$，$p_2$ 落入长度 $h(p_1) \asymp \frac{\Delta N}{p_1} \ge \Delta N^{1/2} \gg N^{1/3}$ 的区间。对 $p_2$ 用 **Brun–Titchmarsh** 得 $\ll \frac{\Delta N}{p_1 \log N}$ 个素数，再由 **Mertens 定理** $\sum_{z_3 \le p_1 < N^{1/2}} \frac{1}{p_1} = \log(3/2) + O(1/\log N) = O(1)$ 求和得 $|\partial\mathcal D'_{\mathrm{hyp}}| \ll \frac{\Delta N}{\log N}$！
   合得 $|\partial\mathcal D'| \ll \frac{\Delta N}{\log N}$。因 $(p_1, p_2) \mapsto p_1 p_2$ 在 $p_1 < p_2$ 上严格单射，$N - p_1 p_2$ 互异，故由 Cauchy–Schwarz：
   $$\sum_{d \le Q} |\partial\mathcal D'(d)| \;\le\; \sum_{b \in \partial\mathcal D'} \tau(N - b) \;\le\; |\partial\mathcal D'|^{1/2}\bigl(N (\log N)^3\bigr)^{1/2} \;\ll\; \Delta^{1/2} N \log N \;=\; N (\log N)^{-A - 3/2} \;\ll_A\; \frac{N}{(\log N)^A},$$
   相应主项误差 $\sum_{d \le Q} \frac{|\partial\mathcal D'|}{\varphi(d)} \ll \frac{\Delta N}{\log N} \cdot \log N = \Delta N \ll_A N (\log N)^{-A}$。
4. **精确 $P \ge z_3$ 诱导导子归约与主特征互素移除：** 对 $(d, N) = 1$ 的每个无平方 $d \le Q < z_3^2$，$d$ **至多含一个**满足 $P \ge z_3$ 的素因子（Suite 3B 在 $N = 10^5$ 穷举全部无平方 $d \le 316$ 复验）。对每个内矩形 $I_j \times J_j$ 展开 $\mathbf 1_{p_1 p_2 \equiv N \pmod d} - \frac{1}{\varphi(d)}\mathbf 1_{(p_1 p_2, d)=1} = \frac{1}{\varphi(d)} \sum_{\chi \neq \chi_0 \bmod d} \overline{\chi}(N) \chi(p_1 p_2)$，将每个非主特征 $\chi \bmod d$ 换为其本原诱导特征 $\chi^* \bmod r$（$1 < r \mid d$）：
   - 唯一可能出现 $\chi(p_1 p_2) \neq \chi^*(p_1 p_2)$ 的情形是 $d = P d'$（$P \ge z_3$，$P \nmid r$，$r \mid d'$）且 $P \in \{p_1, p_2\}$。固定 $d = P d'$ 时，此类非主特征恰有 $\varphi(d') - 1$ 个，乘特征展开权重 $\frac{1}{\varphi(d)} = \frac{1}{(P-1)\varphi(d')}$ 精确消去 $\varphi(d')$ 后得 $\le \frac{1}{P - 1}$。先对两两不交的 $J$ 个内矩形 $I_j \times J_j \subset \mathcal D'$ 求和（$\sum_{j=1}^J \#\{(p_1,p_2) \in I_j\times J_j : P \in \{p_1,p_2\}\} \le \frac{N}{P}$），再对 $P \in [z_3, Q]$ 与 $d' \le Q/P$ 求和：
     $$\mathcal E_{\mathrm{ind}} \;\le\; \sum_{z_3 \le P \le Q} \sum_{d' \le Q/P} \frac{1}{P - 1} \cdot \frac{N}{P} \;\le\; 2 N Q \sum_{P \ge z_3} \frac{1}{P^3} \;\ll\; \frac{N Q}{z_3^2} \;\le\; N^{5/6} \;\ll_A\; \frac{N}{(\log N)^A}.$$
   - 主特征移除 $(p_1 p_2, d) > 1$ 之差额同样满足 $\sum_{z_3 \le P \le Q} \sum_{d' \le Q/P} \frac{1}{(P-1)\varphi(d')} \frac{N}{P} \ll N \log Q \sum_{P \ge z_3} P^{-2} \ll N^{2/3}\log N \ll_A N(\log N)^{-A}$。
5. **单矩形本原特征和（Siegel–Walfisz + 乘性大筛法）：** 由 $\varphi(r d') \ge \varphi(r)\varphi(d')$ 对 $d = r d' \le Q$ 求和得 $\sum_{d \le Q, r \mid d} \frac{1}{\varphi(d)} \ll \frac{\log N}{\varphi(r)}$。取 $R_0 := (\log N)^{5A + 20}$：
   - **$1 < r \le R_0$：** 因 $K_j \ge N^{1/3}$ 且 $|J_j| = \Delta K_j$，经典 Siegel–Walfisz 给 $|\sum_{p_2 \in J_j} \chi^*(p_2)| \ll_A K_j \exp(-c_A \sqrt{\log N})$，乘 $M_j$、$R_0$、$\log N$ 并对 $J = O((\log N)^{4A+12})$ 个矩形求和得 $\ll_A N \exp(-\frac{1}{2} c_A \sqrt{\log N}) \ll_A N (\log N)^{-A}$。
   - **$R_0 < r \le Q$：** 按 $O(\log N)$ 个二进段 $R_1 < r \le 2 R_1$ 施 Cauchy–Schwarz 与 **乘性大筛法**（Iwaniec–Kowalski 2004 Thm 7.13，注意 $\frac{1}{\varphi(r)} < \frac{1}{R_1}\frac{r}{\varphi(r)}$ 且 $\|\alpha\|_2\|\beta\|_2 \le (M_j K_j)^{1/2} \le N^{1/2}$）：
     $$\sum_{R_1 < r \le 2 R_1} \frac{1}{\varphi(r)} \sum_{\chi^* \bmod r}^* \left|\sum_{p_1 \in I_j} \chi^*(p_1)\right|\left|\sum_{p_2 \in J_j} \chi^*(p_2)\right| \;\ll\; N^{1/2}\!\left(R_1 + \frac{N^{1/2}}{R_1} + M_j^{1/2} + K_j^{1/2}\right) \;\ll\; \frac{N}{(\log N)^B} + N^{5/6}.$$
     乘 $(\log N)^2$ 并对 $J = O((\log N)^{4A+12})$ 个矩形求和，由 $B = 5A + 20$ 得总误差 $\ll N(\log N)^{-A - 6} + N^{5/6+\varepsilon} \ll_A N(\log N)^{-A}$。$\square$

**推论 2C-2b（对无权真实序列 $\mathcal A_H$ 的 100% 无条件上筛与归约） `[PROVED UNCONDITIONAL]`：**
将定理 2C-2 代入经典一维线性上筛（Friedlander–Iwaniec *Opera de Cribro* Thm 11.12，取 $z_0 = N^{1/6}, D = N^{1/2-\delta}, s \uparrow 3, F(3) = \frac{2 e^\gamma}{3}$）并令 $\delta \downarrow 0$，联立定理 2C-1 精确得（零 HL 假设）：
$$S(\mathcal A_H, N^{1/6}) \;\le\; (4 + o(1))(\log 2)\frac{H_N}{\log N} \quad\Longrightarrow\quad R_{1,2}(N) \;\le\; (4 + o(1))(\log 2)\frac{H_N}{\log N} \;-\; C_{N^{1/6}}(N).$$

---

### 2.3 定理 2C-3（纯无条件 $d = 1$ 质量平移恒等式）、引理 2C-3a（全区间解析证 $B(u) < \frac{2}{3}u$）与推论 2C-3b（条件 HL 比较）

#### 定理 2C-3（$w_{\mathrm{evil}}$ 的纯无条件 $d = 1$ 质量平移恒等式 — 闭合 `CATCH-R2-4-5`） `[PROVED UNCONDITIONAL]`
在纯半素数带 $b \in \mathbb P_2^{(1/3)}(N)$ 上，$w_{\mathrm{evil}}(N - b, b) = 1 + \mathbf 1_{\mathbb P}(N - b)$。记 $R_{1,2}^{\mathrm{all}}(N) := \#\{b \in \mathbb P_2^{(1/3)}(N) : N - b \in \mathbb P\} = R_{1,2}(N) + P_{\mathrm{low}}(N; 2, z_3)$。则对一切偶数 $N \ge 4$ 与一切模 $d \ge 1$，**不依赖任何 HL 渐近**，精确成立：
1. **逐模差额恒等式：**
   $$|\mathcal A_H^{w_{\mathrm{evil}}}(N; d)| - |\mathcal A_H(N; d)| \;=\; \begin{cases} R_{1,2}^{\mathrm{all}}(N) \;=\; R_{1,2}(N) + P_{\mathrm{low}}(N; 2, z_3), & d = 1, \\ \mathbf 1_{d \in \mathbb P,\; N - d \in \mathbb P_2^{(1/3)}(N)} \in \{0, 1\}, & d \ge 2. \end{cases}$$
   从而对一切 $Q \ge 2$，全部非平凡模 $2 \le d \le Q$ 的差额总和严格受控于 $\sum_{2 \le d \le Q} |\mathcal A_H^{w_{\mathrm{evil}}}(N; d) - \mathcal A_H(N; d)| \le \pi(Q)$。
2. **线性上筛权精确平移恒等式：**
   - 对任意满足 $\lambda_1^+ = 1$ 且 $|\lambda_d^+| \le 1$ 的一般上筛权，$\sum_{d \le D} \lambda_d^+ |\mathcal A_H^{w_{\mathrm{evil}}}(N; d)| = \sum_{d \le D} \lambda_d^+ |\mathcal A_H(N; d)| + R_{1,2}(N) + O(\pi(D) + \pi(z_3))$；
   - 特别地，对任意支撑于 $P^+(d) < z_0$（$z_0 \le D$）且满足 $\lambda_1^+ = 1$、$\lambda_p^+ = -1$（$\forall\, p < z_0$）的 Rosser–Iwaniec / 组合上筛权，因每个素数 $p < z_0$ 恰由 $\lambda_1^+ + \lambda_p^+ = 1 - 1 = 0$ 抵消，**无任何误差项**精确成立：
     $$\boxed{\sum_{d \le D} \lambda_d^+ |\mathcal A_H^{w_{\mathrm{evil}}}(N; d)| \;-\; \sum_{d \le D} \lambda_d^+ |\mathcal A_H(N; d)| \;=\; R_{1,2}(N) + P_{\mathrm{low}}(N; z_0, z_3)!}$$
   *（Suite 3C 实测表：`N=10000` 得 `d1=118, sum_d>=2=4<=25, RI_shift=118`；`N=10100` 触发 $p=3<z_6=5$，精确验出 `d1=117` 而 `RI_shift=116 = d1-1`；`N=30030` 得 `755, 11<=40, 755`；`N=100000` 得 `809, 6<=65, 809`！）*

#### 引理 2C-3a（全区间 $u \ge 3$ 的 4 行纯解析证明：$B(u) \le \frac{2}{3} u - (1 - \log 2)$） `[PROVED UNCONDITIONAL]`
记 $B(u) := u\,\omega(u)$（$u \ge 1$），其中 $\omega(u)$ 为经典 Buchstab 函数（$B(u) = 1$ 于 $[1, 2]$，$B'(u) = \omega(u - 1) = \frac{B(u-1)}{u-1}$ 于 $u > 2$）。则对**一切 $u \ge 3$**（即一切 $\theta = 3/u \in (0, 1]$）恒成立：
$$\boxed{\frac{2}{3} u - B(u) \;\ge\; 1 - \log 2 \;\approx\; 0.3068528 \;>\; 0 \qquad (\forall\, u \ge 3).}$$

**完整 4 行解析证明（零有限网格依赖！）：**
1. 由泰勒级数 $e^{3/5} > 1 + \frac{3}{5} + \frac{9}{50} + \frac{27}{750} = \frac{227}{125} = 1.816 > \frac{7}{4}$，得 $\log(7/4) < \frac{3}{5}$。由 $\log t$ 之凹性在 $t_0 = 7/4$ 处作切线：$\log t \le \log(7/4) + \frac{4}{7}(t - 7/4) < \frac{4}{7} t - \frac{2}{5}$（$\forall\, t > 0$）。
2. 对一切 $u \in [2, 3]$，因 $B(u) = 1 + \log(u - 1)$，代入 $t = u - 1$ 得 $B(u) < 1 + \frac{4}{7}(u - 1) - \frac{2}{5} = \frac{4}{7} u + \frac{1}{35}$，故
   $$\omega(u) \;=\; \frac{B(u)}{u} \;<\; \frac{4}{7} + \frac{1}{35 u} \;\le\; \frac{4}{7} + \frac{1}{70} \;=\; \frac{41}{70} \;<\; \frac{2}{3} \qquad (\forall\, u \in [2, 3]).$$
3. **对整数 $n \ge 3$ 施数学归纳：** 若 $\omega(t) \le \frac{41}{70}$ 于 $[2, n]$ 成立，则对一切 $u \in [n, n+1]$，因 $t - 1 \in [n - 1, n] \subseteq [2, n]$，有 $B(u) = B(n) + \int_n^u \omega(t - 1)\,dt \le \frac{41}{70} n + \frac{41}{70}(u - n) = \frac{41}{70} u \implies \omega(u) \le \frac{41}{70}$。从而 $\omega(u) \le \frac{41}{70}$ 对**一切 $u \ge 2$** 成立！
4. 因此对**一切 $u > 3$**，函数 $f(u) := \frac{2}{3} u - B(u)$ 之导数严格有正下界：
   $$f'(u) \;=\; \frac{2}{3} - \omega(u - 1) \;\ge\; \frac{2}{3} - \frac{41}{70} \;=\; \frac{17}{210} \;>\; 0 \qquad (\forall\, u > 3)!$$
   故 $f(u)$ 在整个半直线 $[3, \infty)$ 上严格单调递增，在左端点 $u = 3$ 取得全局精确最小值 $f(3) = 2 - (1 + \log 2) = 1 - \log 2 \approx 0.3068528 > 0$。$\square$
*(Suite 3C 在 $u \in [2, 30]$ 交叉复验：`max(omega) = 0.567143 < 41/70 = 0.585714`，`min_deriv = 0.099524 >= 17/210 = 0.080952`，`min_gap = 0.306853 == 1 - log 2`!)*

#### 推论 2C-3b（条件 HL 归一化 `IP-41` 障碍与 Buchstab–Dickman 门槛） `[CONDITIONAL ON HL-1, HL-2 & HL-C]`
以下结论**严格条件依赖于**未证固定-$N$ Hardy–Littlewood 渐近 **(HL-1)** $R_{1,2}(N) = (1+o(1))(\log 2)\frac{H_N}{\log N}$、**(HL-2)** $R_{2,2}(N) = (1+o(1))(\log 2)^2\frac{H_N}{\log N}$ 及 **(HL-C)** $S(\mathcal A_H, N^{\theta/3}) = (1+o(1)) B(3/\theta) (\log 2)\frac{H_N}{\log N}$：
1. **全区间 $\theta \in (0, 1]$ 的 `IP-41` 线性上筛存活定理 `[CONDITIONAL ON HL-1 & HL-C]`：** 在归一化尺度 $(\log 2)\frac{H_N}{\log N}$ 下，由定理 2C-3（$d=1$ 精确平移 $+R_{1,2}(N)$）联立水平 $\theta$ 线性上筛，作用于 $w_{\mathrm{evil}}$ 的合法上界为 $\frac{2}{\theta} + 1$（于 $\theta = 1/2$ 处为 **`5.0000`**，而非 `4.0000`），而 $w_{\mathrm{evil}}$ 自身筛值为 $B(3/\theta) + 1$（于 $\theta = 1/2$ 处为 `4.3688`）。由无条件引理 2C-3a，对**一切 $\theta \in (0, 1]$**（令 $u = 3/\theta \ge 3$）严格有
   $$\left(\frac{2}{\theta} + 1\right) - \left(B\!\left(\frac{3}{\theta}\right) + 1\right) \;=\; \frac{2}{3} u - B(u) \;\ge\; 1 - \log 2 \;\approx\; 0.306853 \;>\; 0,$$
   故在 HL-1 & HL-C 下，任何水平 $\theta \in (0, 1]$ 的一维线性上筛均无法单独杀死 $w_{\mathrm{evil}}$（必须施加 Gate ① 布尔性 $w \le 1$ 或将 $d=1$ 总质量精度约束至 $o(N/\log^2 N)$）。
2. **条件性数值门槛汇总 `[CONDITIONAL ON HL-1 & HL-2]`：** $K_H^{\mathrm{bool\text{-}rough}} = (1+\log 2)^2 \approx 2.866747 < 3.20 < 4$；无合数扣除下门槛 $\theta > 0.742626$（对 $4$）与 $\theta \ge 0.805801$（对 $3.20$）；在 $\theta = 1/2$ 处 $B(6) \approx 3.3688$，破 $K_H < 4$ 需扣除 $\gamma_{\mathrm{req}}(1/2) \approx 84.43\%$ 合数，而奇偶障碍 $w_-$ 上限仅 $\gamma_{w_-}(1/2) \approx 57.80\%$。同时明确区分：全局一阶和界可直接替换 `SV-90` 式 (1) 中的纯半素数带 $\mathcal C_H$，但**不自动推出** `SV-90` 式 (12) 所需的逐 B3 窄矩形 $U_k \times V_k$ 局部四阶矩 $q_k \le C^*$。

---

## 三、最终 PR-Ready 边界与不可宣称清单（Sealed Handoff Checklist — `PASS_PR_READY`）

| 可直接入库（PR-Ready，`[PROVED UNCONDITIONAL]`） | 严禁标为“无条件已证”（须保留现行限定标签） |
|---|---|
| 1. **Part I Tier A（§1.1a–c & 定理 2A-A1..A6）**：耦合 $W_b$ 二维 Poisson 精确恒等式与精确零频分支表示 $\mathcal M_0(N)$、精确阿基米德重叠积分 $I(W)$（修正 Jacobian $\kappa_1/(rs)$）与正重叠支撑充要条件、精确局部 $p$-adic 密度 $\sigma_p(N) = 1 - 4p^{-2} + 4p^{-3} - p^{-4}$（$p \nmid N$，如 $p=3$ 得 `56/81`）与 $p^k \parallel N$ 完整 Hensel 极限 $\sigma_p(N)$（显式区分素模 $\sigma_p^{(1)}(0)$）及 $\mathfrak S_{\tau_3\times\tau_3}(N) \ge c_0 \approx 0.217779 > 0$、全公因子双射、一致 $L^1$ Fourier 平移、精确外层整数 $X_0(v^*, q_A^*)$ + 显式 $C_c^\infty([1/16, 16])$ 平台 $\eta$（$\eta|_{[1/8,8]} \equiv 1$）Mellin 反演、严格 $K \le N^{-\delta}$ vs $K \asymp 1$ 频带截断、精确 Hecke 平方 $e \mid (\ell_1,\ell_2)$ & $(e,R_1)=1$、Atkin–Lehner 零相位、510 组 Kıral–Young Lemma 2.5 矩阵、修复对角的良素 $G_{f,p}$ 及精确 Toeplitz 谱下界、无硬编码 `1/g_d` 的 15 变量精确吸收账本、定向反对称与精确有理体积。 | 1. **Part I 主项渐近桥梁（严格剥离出 Tier A）**：$\mathcal M_0(N) = \mathfrak S_{\tau_3 \times \tau_3}(N)\, I(W)\, N + O_\varepsilon(N^{1-\delta+\varepsilon})$ 或 $\Sigma_{\mathrm{preCS}}(N) = \mathfrak S_{\tau_3 \times \tau_3}(N)\, I(W)\, N + O_\varepsilon(N^{1-\delta+\varepsilon})$ 须另行独立完成多变量光滑除数和 / 圆法 / Euler–Maclaurin 零频渐近证明，且全和渐近须叠加 Tier B `SB-1..SB-4`（严禁并入 Tier A！）。 |
| 2. **Part II（独立 `IP-4x` 候选，与 Part I 完全解耦）定理 2C-1**：精确非循环 $R_{1,2} = S - C - P_{\mathrm{low}}$、ZFC Gate ①②、修正 $w_+$ 判据。 | 2. **Part I Tier B 谱归约**：完整 Route `(2, 4, 4)` `7/6` / `95/96` 与 Route `(2, 2, \infty)` 须标 **`[CONDITIONAL SPECTRAL REDUCTION]`**，直到 `SB-1..SB-4` 在本框架内逐行闭合（`r4_2` 独立解决 `SB-1` 不改变本包自包含标签）；且须声明 **`7/6 > 1`** 仅系相对 `5/4` 之基准，劣于平凡除数界 `1`。 |
| 3. **Part II（独立 `IP-4x` 候选）定理 2C-2 & 推论 2C-2b**：完整自包含无条件双线性 `BV(1/2)` 及 $R_{1,2}(N) \le (4+o(1))(\log 2)\frac{H_N}{\log N} - C_{N^{1/6}}(N)$。 | 3. **Part II 推论 2C-3b 及全部 HL 归一化门槛**（`2/\theta+1 > B(3/\theta)+1`、`2.866747`、`84.43%`、`57.80%`）：须标 **`[CONDITIONAL ON HL]`**。 |
| 4. **Part II（独立 `IP-4x` 候选）定理 2C-3 & 引理 2C-3a**：无条件 $d=1$ 质量平移与 Rosser–Iwaniec 精确恒等式、全区间 $u \ge 3$ 纯解析证明 $B(u) \le \frac{2}{3}u - (1 - \log 2)$。 | 4. 任何宣称打破奇偶壁垒、打破 `B22Separated` `5/4` 锁、穿透 `1/96` 核或导出 `SV-90` 局部矩形 $q_k$ 一致性的外推。本补丁包全部 3 条 R3 + 7 条 R2 回归测试（`verify_r3_4_patched.py`，实测 **`1.09 s`**，`EXIT 0`）应随 PR 同步归档防回退。 |
