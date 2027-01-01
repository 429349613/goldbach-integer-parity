# 巴拿赫空间哥德巴赫几何核查与七类反模板固定偶数微探针界

2027-01-02 · 作者 `nap` · [独立复算脚本](verify.py) · [Hu–Liu `arXiv:2612.50095v1` 原文核查文献卡](../../references/20270102-nap-HuLiu巴拿赫空间哥德巴赫几何261250095原文核查.md)

**逐偶数整数二元哥德巴赫猜想（$1+1$）仍未证明（`0/1`）。** 本专题完成两项互相印证的离线核查工作：（一）对新近预印本 `arXiv:2612.50095v1`（Tingting Hu & Qi Liu，2026-12-31，*What Can Banach Space Geometry Tell Us about the Goldbach Problem?*）执行原文源码级审读与奇偶锁审计；（二）跨加乘组合、谱图论、分圆乘法阶、椭圆曲线 2-Selmer 下降、布尔超立方体噪声、素对数单形信息论与自乘法 4-圈设计**七类反模板固定偶数微探针**。全部结论均经过独立敌对反审并逐项吸收修补、撤回全部被证伪断言：**`0/7` 项机制同时穿透主动动态重优化（`Reopt`）与第二道解析可估锁**，揭示出固定偶数上普适的**奇偶—素性鸿沟**，并确立 **6 条精确结构定理（`[T]`）**。

**2026 学术基线与证据标签：** 经典黎曼猜想（RH）与狄利克雷广义黎曼猜想（GRH）已由 Levent Alpöge 于 2026-11-20 给出形式化证明并完成机械验真（传统期刊同行评审仍在进行中）；整数 $\mathbb{Z}$ 上平均意义的两点及固定移位任意阶普通 Chowla 猜想亦已有公开预印本与形式化验证。以下结论均聚焦**逐固定偶数 $N$ 的二元哥德巴赫 $1+1$**；证据标签：`[T]` = 严格定理或精确有理（`Fraction`）恒等式，`[C]` = 精确有限尺度原/对偶单纯形证书（残差 `< 1e-10`），`[X]` = 已证伪路径或精确结构障碍。

---

## 1. 符号与约定总表（参照 `arXiv:1402.0811`）

全文每个符号单一语义，严禁跨节复用冲突：

| 符号 | 含义与约定 | 节次 |
| :--- | :--- | :---: |
| $N, \mathbb{P}_N$ | 固定目标整数（偶数主中心 $\{2038, 2310, 4096, 8192, 16384\}$；五组奇数对照 $\{95, 121, 1001, 1019, 105\}$），$\mathbb{P}_N := \{p \in \mathbb{P} : p < N\}$ | §§2–10 |
| $\mathbb{P}_N^{(>1/2)}, S_N^+$ | 上半素数集 $\mathbb{P} \cap (N/2, N)$ 与上半反射素数集 $S_N^+ := \{N - p : p \in \mathbb{P},\; 2 < p < N/2\} \subset (N/2, N)$ | §§4, 10 |
| $r_1(N), r_k(N)$ | 上半素数对计数 $\#\{p \in \mathbb{P}_N^{(>1/2)} : N - p \in \mathbb{P}\}$ 与斜率 $k$ 计数 $\#\{(p, q) \in \mathbb{P}_N^2 : kp + q = N\}$ | §4 |
| $w_-, w_{\mathrm{evil}}, w_{a_D}$ | 配对敌手权：$w_- = 1 - \lambda(m)\lambda(n)$，$w_{\mathrm{evil}} = (1 + \mathbf{1}_{\mathbb{P}}(m)\lambda(n))(1 + \lambda(m)\mathbf{1}_{\mathbb{P}}(n))$，Siegel 仿冒 $w_{a_D} = (1 - \mathbf{1}_{\mathbb{P}}(m)\chi_D(m))(1 - \mathbf{1}_{\mathbb{P}}(n)\chi_D(n))$ | §§3–10 |
| $\mathcal{P}_{\mathrm{zero}}(N)$ | 主动动态 `Reopt` 零哥猜多胞体 $\{w \ge 0 : w(\mathbb{P},\mathbb{P}) = 0,\; \mathrm{DIV}(\le \sqrt{N}),\; \mathrm{PM}\}$（含 `FULL` 与 `PURE_SQF` 两种空间） | §§4–10 |
| $E^\times_{\mathrm{off}}, \mathcal{I}_T$ | 非对角交叉乘法能量 $\sum_{p_1 \neq p_3,\, p_1 a_2 = p_3 a_4} \nu_w(a_2)\nu_w(a_4)$ 与高斯 Mellin 四阶矩 $\frac{1}{T\sqrt{\pi}}\int e^{-(t/T)^2}|P(it)|^2|Q_w(it)|^2\,dt$ | §4 |
| $G_N(w), \widetilde{G}_N(w)$ | 除数-反射 Gram 阵 $G_{q_1, q_2} = \sum_{p \in \mathbb{P}_N^*} w(p, N-p)\mathbf{1}_{\mathrm{lcm}(q_1, q_2) \mid (N-p)}$（$3 \le q_i \le \sqrt{N}, q_i \nmid N$）及归一化相关阵 $D^{-1/2} G_N D^{-1/2}$ | §5 |
| $\rho_a(n), \bar{\rho}(n)$ | 归一化乘法阶 $\mathrm{ord}_n(a)/n \in (0, 1)$ 及对互素基 $a \in \{2, 3, 5\}$ 的平均 | §6 |
| $E_{m,N}, w(E_{m,N}), s_2$ | Goldbach–Frey 椭圆曲线 $y^2 = x(x - m)(x + N - m)$、全局根数 $w(E_{m,N}) \in \{\pm 1\}$ 与精确 2-同源 Selmer 秩 $s_2 = d_\phi + d_{\hat\phi} - 2$ | §7 |
| $F_\rho(N; w), \omega_{\le \sqrt{N}}(n)$ | 布尔超立方体噪声算子 $\sum_{p \in \mathbb{P}_N^*} w(p, N-p)\,\rho^{\omega_{\le \sqrt{N}}(N-p)}$（$\rho \in [0, 1]$），统计 $3 \le q \le \sqrt{N}, q \nmid N$ 的不同素因子个数 | §8 |
| $U_q(n), H_{\mathrm{simp}}(n)$ | Type-I（$d \le \sqrt{n}$）Rényi-$q$ 矩曲线 $(\log n)^{-q}\sum_{d \mid n,\, d \le \sqrt{n}} \Lambda(d)(\log d)^{q-1}$ 与素对数单形 Shannon 熵 $-\sum (a x_p)\log(a x_p)$ | §9 |
| $E^\times_{\mathrm{nt}}(S_N^+; w)$ | 上半反射集四次自乘法 4-圈能量 $\sum_{a_1 a_2 = a_3 a_4,\, \{a_1, a_2\} \neq \{a_3, a_4\}} \prod_{i=1}^4 w(N - a_i, a_i)$（显式含对角平方圈 $a^2 = a_3 a_4$） | §10 |

---

## 2. 总览判定表（文献核查 + 七类反模板微探针）

| 对象 | 核心机制与精确结构定理（`[T]`） | $w_-$ | $w_{\mathrm{evil}}$ | $w_{a_D}$ | 主动动态 `Reopt` | 5 奇对照 | 第二道锁（解析可估）与反审修补后终裁 |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **文献核查** (`arXiv:2612.50095v1`) | Thm 1.1 / Cor 2.9 为 $R(N)$ 同义重述；Thm 2.10 被 $w_-$ 锁死于 $d_+/\rho_N \in [0.62343, 0.66050] > 0.62$（$C_J = 1.117427$） | 失守 | 失守 | 失守 | 失守 | 不适用 | **`PARITY_BLIND` / 同义重述。** 反审修补：$w_-$ 须吸收进 $\widetilde{Y}$ 以保 Davenport 界，且奇偶锁条件依赖于 $\mathcal{K}_N(1) = o(M_N^\circ)$。 |
| **探针 1**（交叉乘法能量 & Mellin） | 限制 $p > N/2$ 精确分离 $k=1$：$E^\times_{\mathrm{off}} = r_1(r_1 - 1)$，无 $k \ge 2$ 泄露；正性当且仅当 $r_1 \ge 2$ | **通过** | **通过** | **通过**（注：$(1019,1019)$ 对角泄露） | **通过**（$\mathcal{P}_{\mathrm{zero}}$ 恒为 `0`） | **通过**（`r_1(105)=1`） | **`TAUTOLOGICAL_PRIMALITY` / 精确 $T \asymp N^2$ 连续谱壁垒。** 修补分母 $r_1(r_1-1)=992$（非 $r_1^2=1024$）与宽截断 `7.2/T`。 |
| **探针 2**（除数-反射图 $H_N$） | **零列放缩不变性定理**：删零列并放缩合数列保持 $\widetilde{G}_N$ 全谱精确不变（`< 1e-12`），且在 $\mathcal{P}_{\mathrm{zero}}(N)$ 内精确可实现 | 通过（尺度翻转） | 通过 | 通过 | **失守**（精确 `ZeroCol` 落于 $\mathcal{P}_{\mathrm{zero}}$ 内） | **通过** | **`DEAD_BY_REOPT`。** 修补 Gram 对角笔误为 $\mathbf{1}_{\mathrm{lcm}(q_1,q_2)\mid(N-p)}$（原 $q^2$ 对角破坏半正定性）。 |
| **探针 3**（Artin–Carmichael 乘法阶） | 奇无平方因子 $\rho_a(n) > 1/2 \iff n \in \mathbb{P}$ 且 $a$ 为原根；$\le 4200$ 精确 `20` 个奇合数 = `10` 个 $p^2$ + `10` 个 $p^e$（$e \ge 3$） | 通过 | 通过 | 通过 | $s=1$、$K=N/4$ 及 **`FULL` 无界 $s=8$ 均失守**；仅 `SQF` $s=8$ 突破 | **通过** | **`DEAD_BY_REOPT`（`FULL` 含 $s=8$） / `TAUTOLOGICAL_PRIMALITY`（`SQF` $s=8$）。** 撤回原 `FULL` $s=8$ 突破宣称（实为 `0.3199 < 1.8559`）。 |
| **探针 4**（Goldbach–Frey 2-Selmer） | 精确奇偶律 $(-1)^{s_2} = w(E_{m,N}) = \psi_N(m)\lambda(m)\lambda(n)$；完备偶 $N \bmod 32$ 局部根数 $w_2$ 表与 `PP`/`CC` 对偶反转 | 根数等价；$s_2$ 失守 | 弱 | 失守 | **失守**（$s_2, \mathbf{1}_{s_2=0}$ 落入 $M=3$ `Reopt` 内） | **通过** | **`PARITY_BLIND` + `DEAD_BY_REOPT`。** 撤回朴素 $16 \mid N$ 公式，确立修补后 **$32 \mid N$ 律**（$16 \parallel N, m \equiv 1 \pmod 8$ 为 $p=2$ 良约化）。 |
| **探针 5**（布尔超立方体噪声 $F_\rho$） | `DIV+PM*` 下精确达到天花板 $\rho|\mathbb{P}_N^*|$；$\rho=0.30$ 于 $N=16384$ 回落；非素数阶乘上 Type-I 恒严格低于天花板 | 仅小 $N$ | 仅小 $N$ | 通过 | 固定 $\rho > 0$ **失守**（`16384` 已回落）；需 $\rho \ll 1/\log N$ | **通过** | **`DEAD_BY_REOPT`（固定 $\rho$） / `TAUTOLOGICAL_PRIMALITY`（$\rho \ll 1/\log N$）。** 附全局 `DIV+PM` 上移至 $\rho\pi(N-1)$ 说明。 |
| **探针 6**（素对数单形熵与 $U_q$） | **Thm 6A**：`w_evil` 在 $U_q U_q$ 上精确 `0.000` 湮灭；Neyman–Pearson 排除 $P_2$ 单侧有界核；`DIV` 恢复后 `8192 SQF` 不可行、`16384 SQF` 与 `FULL` 重开 | 部分 | **失守**（`0.000`） | 部分 | `2038/4096 FULL+DIV` 与 `16384 SQF+DIV` **重开**；$e^{-5H}$ 突破 | **通过** | **`DEAD_BY_REOPT`（高尺度重开） / `TAUTOLOGICAL_PRIMALITY`（$e^{-5H}$）。** 撤回非负 Thm 6B（实测 $\min w = -5640.4$）并修补漏掉 `DIV` 导致的 `8192 SQF` 误判。 |
| **探针 7**（$S_N^+$ 自乘法 4-圈） | **唯一分解孤立定理**：每个哥德巴赫素数在含对角平方圈 $a^2 = a_3 a_4$ 的 4-圈超图中精确为 `0` 度 | **失守**（`4096` 反向） | **失守**（`4096`） | 通过 | **失守**（$\mathcal{P}_{\mathrm{zero}}$ 精确零化全部 4-圈） | **通过** | **`DEAD_BY_REOPT`。** 修补漏计对角平方圈 $a^2 = a_3 a_4$（`2310` 含 `2` 个、`4096` 含 `3` 个）。 |

---

## 3. Hu–Liu（`arXiv:2612.50095v1`）巴拿赫空间几何原文核查摘要

完整逐定理核查与反审修补见[独立文献核查卡](../../references/20270102-nap-HuLiu巴拿赫空间哥德巴赫几何261250095原文核查.md)，此处汇总核心结论（由 `verify.py` 模块 0 独立验真）：

1. **同义重述部分（`[T]`/`[X]`）：** Theorem 1.1（$\ell_4$ 四次平面 James 常数 $J(X_N)^4 = 2 + 6\sqrt{(2 - t_N)/(2 + 7 t_N)}$，在 `N = 10` 上 $t_{10} = 3/4, \lambda^2 = 5/29$）、$\mathbb{Q}_2$ 坐标交维数与 Corollary 2.9 的 $W^{1,3}$ 变分宽度算子（显式构造模 `N = 10, 30, 100` 全部 $\varphi(N)/2$ 个真实奇 Dirichlet 特征验证 Eq. (2.4)，误差 `< 1e-12`）均严格精确，但本质是对集合重叠 $R(N)$ 的同义重写；Theorem 2.4 止于 $q \le N^{13/15-\varepsilon}$（GRH 下 $c_w N/\log^2 N$）远低于 $N/3$；Theorems 2.11–2.13 仅打包 `hexagon:2612.01454v1` 的二进平均例外集界 $O(X^{7/8+\varepsilon})$。
2. **Theorem 2.10 的 $w_-$ 奇偶锁与两项反审前提修补（`[T]`/`[X]`）：**
   - 直接计算 Euler 乘积得精确常数 **$C_J = 1.117427$**（落于原文 $(1.11742, 1.12)$ 内）。因 $A_1, A_2$ 支撑于奇-$\Omega$ 整数，故 $w_-(m,n)\lambda(n) \equiv w_-(m,n)$ 迫使 $\mathcal{K}_N(w_-) \equiv S(w_-)$，在 $S(w_-) \ge (0.3718 - o(1))M_N^\circ$ 下给出
     $$\frac{d_+(w_-)}{\rho_N} \;\in\; [0.62343,\, 0.66050] \;>\; 0.62 \qquad (\text{最坏 } C_J = 1.12 \text{ 仍为 } 0.62295 > 0.62).$$
   - **前提修补 1（Davenport 界）：** 若将 $w_-$ 直接注入 $x$，则 $(J_4 x^{w_-})_1$ 在 $k = 0$ 处产生宏观傅里叶零模态（$5$-粗糙玩具模型中 $X = 8192$ 时 $|\widehat{J_4 x}_1(0)|$ 由 `0.00514` 暴涨至 `0.06152`，趋向 $1/15$），破坏三次距离律前提；故 **$w_-$ 必须吸收至伴随向量 $\widetilde{Y}$ 而保持 $x$ 不变**。
   - **前提修补 2（条件性口径）：** 由 $S(w_-) = S(1) + \mathcal{K}_N(1)$，上述奇偶锁等价性**显式条件依赖于 $\mathcal{K}_N(1) = o(M_N^\circ)$**（或 Bombieri–Vinogradov 奇偶模型），而非真整数上的无条件推论。

---

## 4. 探针 1：交叉乘法能量 $E^\times_{\mathrm{off}}$ 与无噪声高斯 Mellin 四阶矩相变（`[T]`/`[C]`）

对 $A \subseteq \mathbb{P}_N$ 与反射素数测度 $\nu_w(a) := w(N - a, a)\mathbf{1}_{\mathbb{P}}(N - a)$，定义非对角交叉乘法能量
$$E^\times_{\mathrm{off}}(A, \nu_w) \;:=\; \sum_{\substack{p_1, p_3 \in A,\; p_1 \neq p_3 \\ a_2, a_4 \in [1, N-1],\; p_1 a_2 = p_3 a_4}} \nu_w(a_2)\,\nu_w(a_4).$$

**定理 1（`[T]` 精确斜率分解与上半孤立律）：** 由互异素数互素性，$p_1(N - q_2) = p_3(N - q_4)$ 唯一确定正整数斜率 $k := (N - q_4)/p_1 = (N - q_2)/p_3$，故 $E^\times_{\mathrm{off}}(A, \nu_w) = \sum_{k \ge 1}(R_k(A; w)^2 - Q_k(A; w))$。当限制至上半素数 $A = \mathbb{P}_N^{(>1/2)} = \mathbb{P} \cap (N/2, N)$ 时，必有 $k = (N - q)/p < 2 \implies k = 1$，从而对全部偶数与奇数均精确成立
$$E^\times_{\mathrm{off}}\bigl(\mathbb{P}_N^{(>1/2)}, \nu_w\bigr) \;=\; R_1\bigl(\mathbb{P}_N^{(>1/2)}; w\bigr)^2 - Q_1\bigl(\mathbb{P}_N^{(>1/2)}; w\bigr),$$
特例 $w \equiv 1$ 时 $E^\times_{\mathrm{off}} = r_1(r_1 - 1)$。

**敌对反审修补与核验结果（`verify.py` 探针 1）：**
- **暴力零泄露验证：** 暴力枚举乘积 $p(N - q)$ 确认 `{2038, 2310, 4096}`（$E^\times_{\mathrm{off}} = 992, 12882, 2756$；`16384` 上为 `22650`）与全部 5 组奇数对照 `{95, 121, 1001, 1019, 105}` 均**零 $k \ge 2$ 泄露**（四组零哥猜奇数 $r_1 = 0, E^\times_{\mathrm{off}} = 0$；`105 = 2 + 103` 精确给出 $r_1 = 1, E^\times_{\mathrm{off}} = 0$）；全部零哥猜敌手（$w_-, w_{\mathrm{evil}}$, $\mathcal{P}_{\mathrm{zero}}$）在上半切片上精确为 `0`。
- **正性精确边界与敌手细节修补：** $E^\times_{\mathrm{off}}(\mathbb{P}_N^{(>1/2)}) > 0 \iff r_1 \ge 2$（而非 $R(N) > 0$），在 $N \in \{4, 6, 8, 10, 12, 14, 38\}$ 上虽 $R(N) > 0$ 但 $r_1 \le 1$ 致 $E^\times_{\mathrm{off}} = 0$。此外，在 `N = 2038`（$D = -1019$）上因 $1019 \mid D \implies \chi_{-1019}(1019) = 0$，**$w_{a_D}(1019, 1019) = 1 \neq 0$**（对角哥德巴赫对未被 $w_{a_D}$ 消零，仅因 $1019 \notin \mathbb{P}_{>1019}$ 而未进入上半能量）；`2309` 为素数，构造 `2310` 的 $m \ge 2$ 约束时须注意 $(1, 2309)$ 边界。
- **高斯 Mellin 四阶矩相变与分母/截断修补：** 考虑无噪声高斯 Mellin 四阶矩
  $$\mathcal{I}_T(A; w) \;:=\; \frac{1}{T\sqrt{\pi}}\int_{-\infty}^{\infty} e^{-(t/T)^2}\bigl|P_A(it)\bigr|^2\bigl|Q_{N, w}(it)\bigr|^2\,dt \;=\; \sum_{m_1, m_2} c_w(m_1)c_w(m_2)\exp\!\left(-\frac{T^2}{4}\left(\log\frac{m_1}{m_2}\right)^2\right).$$
  经反审修补两项误差：（1）归一化分母严格为 **$E^\times_{\mathrm{off}} = r_1(r_1 - 1) = 992$**（而非 $r_1^2 = 1024$；若除以 $r_1^2$，则 $\alpha = 2.25$ 极限为 `992/1024 = 0.96875` 而非 `1.00000`）；（2）高斯截断扩宽至 `7.2/T`（消去原先 `4.6/T` 在 $\alpha = 1.00$ 处 `0.115%` 尾截断误差，`1336.223` $\to$ 精确 `1337.763`）。在 `N = 2038` 上（$w_- = w_{\mathrm{evil}}$ 在反射素数对上恒等）：

| $\alpha$（$T = N^\alpha$） | $(\mathcal{I}_T - \mathrm{diag}) / (r_1(r_1 - 1))$（`true`） | `w_-`（$= w_{\mathrm{evil}}$） | `w_{a_D}` | `Reopt0` | 物理/解析状态诊断 |
| :---: | ---: | ---: | ---: | ---: | :--- |
| `1.00` | `1337.763` | `1364.010` | `972.423` | `1394.996` | 连续谱 $\Theta(N^{2-\alpha})$ 淹没信号逾 `1300` 倍（`Reopt0 > true`） |
| `1.25` | `198.612` | `200.992` | `143.823` | `206.001` | 精确 $N^{-1/4}$ 衰减（`Reopt0 > true`） |
| `1.50` | `29.848` | `29.231` | `20.717` | `29.581` | 从 $\alpha=1.00$ 精确衰减 **`44.82` 倍**（理论 $\sqrt{2038} = 45.14$） |
| `1.75` | **`4.460`** | `3.413` | `2.347` | `3.336` | 信号开始浮出连续谱（`true - Reopt0 = +1.124`） |
| `2.00` | **`1.055`** | `0.046` | `0.027` | `0.052` | **`T = N^2` 乘积间距尺度**：`20` 倍净分离 |
| `2.25` | **`1.000`** | **`0.000`** | **`0.000`** | **`0.000`** | 渐近极限：除以 `992` 为 `1.00000`，除以 `1024` 为 `0.96875` |

**裁决：** **`TAUTOLOGICAL_PRIMALITY` / 精确 $T \asymp N^2$ 解析墙。** 该算子虽然完全免疫 `Reopt` 与全部奇偶敌手，但因不同乘积 $p(N-q) \sim N^2$ 的对数间距低至 $N^{-2}$，在 $T \ll N^2$ 前信号被近碰撞连续谱完全掩埋；它是七类探针中最干净的非筛法解析改写，同时精确标明了偏移素数 Dirichlet 多项式四阶矩的真实前沿高度（$T \asymp N^2$）。

---

## 5. 探针 2：除数-反射二部图 $H_N$ 与零列放缩不变性定理（`DEAD_BY_REOPT`, `[T]`/`[C]`）

取 $Q_N = \{3 \le q \le \sqrt{N} : q \nmid N\}$ 与反射素数片 $\mathbb{P}_N^* = \{p \in (\sqrt{N}, N - \sqrt{N}) : \gcd(p, N) = 1,\; 2 \nmid (N - p)\}$，定义加权除数关联 Gram 阵（**已修补对角记号**）：
$$G_N(w)_{q_1, q_2} \;:=\; \sum_{p \in \mathbb{P}_N^*} w(p, N - p)\,\mathbf{1}_{q_1 \mid (N - p)}\,\mathbf{1}_{q_2 \mid (N - p)} \;=\; \sum_{p \in \mathbb{P}_N^*} w(p, N - p)\,\mathbf{1}_{\mathrm{lcm}(q_1, q_2) \mid (N - p)},$$
以及归一化相关阵 $\widetilde{G}_N(w) = D^{-1/2} G_N(w) D^{-1/2}$。

**反审记号修补（非半正定陷阱）：** 若误将对角元写作字面上的 $\mathbf{1}_{q_1 q_2 \mid (N - p)}$（即对角元变为 $\mathbf{1}_{q^2 \mid (N - p)}$），则矩阵丧失半正定性——`verify.py` 探针 2 实测最小特征值在 `2038, 2310, 4096` 上跌至 **`-0.964, -0.739, -1.455`**！正确形式必须为 $\mathbf{1}_{\mathrm{lcm}(q_1, q_2) \mid (N - p)}$。

**定理 2（`[T]`/`[C]` 零列放缩不变性定理与 $\mathcal{P}_{\mathrm{zero}}$ 内部实现）：** 每个哥德巴赫素数 $N - p > \sqrt{N}$ 不含 $Q_N$ 内素因子，在关联矩阵中对应全零列；因此任意在合数反射对上取常数 $\alpha > 0$ 且在素素对上取 `0` 的权满足 $G_N(w) = \alpha G_N(1)$，故 $\widetilde{G}_N(w) \equiv \widetilde{G}_N(1)$（在 `{2038, 2310, 4096, 16384}` 上全特征值及 $-\log\det$ 差异 `< 1e-15`）。更关键的是，精确修正单纯形证明**该精确 `ZeroCol`（$\alpha = 1$）见证确实存在于 $\mathcal{P}_{\mathrm{zero}}(N)$（`DIV + PM`）内部**（`2038`: `err = 3.4e-13`，`2310`: `1.1e-13`，`4096`: `9.1e-13`），彻底封死归一化谱图不变量。尽管 $w_-$ 在 Regime II（$N^{1/2} < q_1 q_2 \le N^{2/3}$）压低、Regime III（$q_1 q_2 > N^{2/3}$）抬高非对角 Frobenius 能量（如 `16384` 上 `0.77/0.54` $\to$ `0.66/0.70`），动态 `Reopt` 仍能无损克隆真谱。5 组奇数对照的奇-奇反射切片全空。

---

## 6. 探针 3：Artin–Carmichael 乘法阶耦合与素数幂漏洞（`[T]`/`[C]`/`[X]`）

定义归一化乘法阶 $\rho_a(n) := \mathrm{ord}_n(a)/n$ 及多基均值 $\bar{\rho}(n)$（对 $a \in \{2, 3, 5\}$ 中与 $n$ 互素者取平均）。

**定理 3（`[T]` 奇无平方因子原根刚性与素数幂计数）：**
1. 对一切奇无平方因子数 $n \ge 3$ 与 $(a, n) = 1$，$\rho_a(n) > 1/2$ **当且仅当** $n \in \mathbb{P}$ 且 $a$ 是模 $n$ 原根（若 $n = p_1\cdots p_k$ 含 $k \ge 2$ 个奇素因子，则 $\mathrm{ord}_n(a) \mid \mathrm{lcm}(p_i - 1) \le \prod(p_i - 1)/2^{k-1} < n/2$）。对一切偶无平方因子数恒有 $\rho_a(n) \le 1/2$，且 $\mathrm{ord}_4(3)/4 = 1/2$（`verify.py` 探针 3 在 $n \le 4200$ 全量验真）。
2. 在非无平方因子奇合数 $n \le 4200$ 中，满足 $\rho_2(n) > 1/2$ 的整数**精确有 `20` 个**：恰好分解为 **`10` 个素数平方 $p^2$ + `10` 个高次素数幂 $p^e$（$e \ge 3$）**，以及 **`0` 个** $\omega(n) \ge 2$ 的合数。

**反审撤回与精确无界单纯形裁决（`N = 2038`）：**
- **撤回 `FULL` 无界 $s = 8$ 突破断言：** 精确两阶段修正单纯形在 `N = 2038` 上给出明确二分：
  - 在 **`SQF` 无界 `Reopt`** 中，$s = 8$ 确实超过多胞体上界（`true = 0.2968 > max = 0.0698`），但这仅因为 $\bar{\rho}^8$ 指数坍缩到原根素数指示函数（评估它需 $\mathrm{lcm}_{p \mid n}\mathrm{ord}_p(a)$，属 `TAUTOLOGICAL_PRIMALITY`）；
  - 而在 **`FULL` 无界 `Reopt`** 中，借助素数幂 + 素数对 `(9, 2029), (27, 2011), ...`，**无界 `Reopt` 依然以 `5.8` 倍绝对优势压制真值（`true = 0.3199 < max = 1.8559`）**！
- 低阶矩（$s = 1$）与解析可及的有界阶分圆截断 $\mathbf{1}(\mathrm{ord}_2(m) > K)\mathbf{1}(\mathrm{ord}_2(n) > K)$（即使推至 $K = N/4 = 509$，`true = 11.0 <= max = 124.0`）全部落入 `Reopt` 包络内部（`DEAD_BY_REOPT`）。5 组奇数对照不存在奇-奇对。

---

## 7. 探针 4：Goldbach–Frey 椭圆曲线 2-Selmer 奇偶律与 `$32 \mid N$` 修补（`[T]`/`[C]`/`[X]`）

对每个奇无平方因子互素对 $m + n = N$（$N$ 为偶数），赋予 **Goldbach–Frey 椭圆曲线**
$$E_{m,N} \;:\; y^2 \;=\; x(x - m)(x + n), \qquad \Delta(E_{m,N}) \;=\; 16(mnN)^2,$$
及其 2-同源对偶 $E'_{m,N} : Y^2 = X^3 - 2(n - m)X^2 + N^2 X$，定义精确 2-同源 Selmer 秩 $s_2(E_{m,N}) := \dim_{\mathbb{F}_2}\mathrm{Sel}^\phi(E_{m,N}) + \dim_{\mathbb{F}_2}\mathrm{Sel}^{\hat\phi}(E'_{m,N}) - 2$。

**定理 4（`[T]`/`[C]` 经反审修补的精确根数奇偶律、完备 $w_2$ 表与素数平方边界）：**
1. **全局根数分解与 100% 奇偶一致：** 在一切奇素数 $p \mid m, n, N$ 处 $E_{m,N}$ 具乘法约化，局部根数分别为 $-\left(\frac{N}{p}\right)$、$-\left(\frac{-N}{p}\right)$ 与 $-\left(\frac{m}{p}\right)$；配 $w_\infty = -1$ 与精确 $2$-进局部根数 $w_2(N, m)$，恒有
   $$(-1)^{s_2(E_{m,N})} \;=\; w(E_{m,N}) \;=\; \psi_N(m)\,\lambda(m)\,\lambda(n),$$
   其中 $\psi_N(m) \in \{\pm 1\}$ 仅依赖于 $m \bmod 8\,\mathrm{rad}(N_{\mathrm{odd}})$。独立 1D-Hensel 精确 $p$-进/$2$-进求解器在 `{2038, 2310, 4096}` 抽样 `123` 对与覆盖全部偶 $N \bmod 32$ 剩余类的 `142` 对上验证 100% 奇偶一致。
2. **撤回朴素 `$16 \mid N$` 公式并确立完备 `$32 \mid N$` 局部根数律：**
   当 **$16 \parallel N$**（$v_2(N) = 4$）且 $m \equiv 1 \pmod 4$ 时，$v_2(\Delta) = 4 + 2 \cdot 4 = 12$ 经最小模型消去后降为 **$v_2(\Delta_{\min}) = 0$**，曲线在 $p = 2$ 处具有**良约化（good reduction）**，故 $w_2 = \left(\frac{-1}{m}\right)$（在 $m \equiv 1, 5 \pmod 8$ 上均为 $+1$）！朴素公式“$16 \mid N \implies (w_2 = +1 \iff m \equiv 5 \pmod 8)$”在 **$16 \parallel N, m \equiv 1 \pmod 8$ 上 100% 失败**（`verify.py` 探针 4 实测：`N = 48` 上 `3/3` 失败于 $m \in \{1, 17, 41\}$；`N = 2032 = 16 \cdot 127` 上 `9/9` 失败）。完整的经全剩余类验真的 $w_2(N, m)$ 分类如下：

| 偶数 $N \bmod 32$ 剩余类 | $p = 2$ 局部根数 $w_2(N, m)$ 精确律 | 备注 |
| :--- | :--- | :--- |
| $N \equiv 2 \pmod 8$ | $+1$ 当且仅当 $m \equiv 5, 7 \pmod 8$ | 加性约化 |
| $N \equiv 6 \pmod 8$ | $-\left(\frac{2}{m}\right)$（$+1$ 当且仅当 $m \equiv 3, 5 \pmod 8$） | 加性约化 |
| $N \equiv 4, 8 \pmod{16}$ | $-1$ 当且仅当 $m \equiv 1 \pmod 8$ | 加性约化 |
| $N \equiv 12 \pmod{16}$ | $-1$ 当且仅当 $m \equiv 5 \pmod 8$ | 加性约化 |
| **$N \equiv 16 \pmod{32}$（$16 \parallel N$）** | **$\left(\frac{-1}{m}\right)$（$+1$ 当且仅当 $m \equiv 1, 5 \pmod 8$）** | **$m \equiv 1 \pmod 4$ 处为良约化（证伪朴素 $16 \mid N$ 律）** |
| **$N \equiv 0 \pmod{32}$（$32 \mid N$）** | **$+1$ 当且仅当 $m \equiv 5 \pmod 8$** | **$m \equiv 1 \pmod 8$ 裂乘法、$m \equiv 5 \pmod 8$ 非裂乘法** |

3. **素数平方边界与 `PP`/`CC` 对偶反转：** 若允许 $p^2 \parallel m$，则精确比值 $w(E_{m,N}) / (\psi_N(m)\lambda(m)\lambda(n)) = -\left(\frac{N}{p}\right)$——在 `N = 32, (9, 23)` 上因 $-\left(\frac{32}{3}\right) = +1$ 偶然抵消，而在 `N = 64, (9, 55)` 上因 $-\left(\frac{64}{3}\right) = -1$ **精确反号**。同时，`N = 4096`（$2^k$，无奇素因子）上 `PP` 平均 2-Selmer 秩低于 `CC`（抽样 `0.79 < 2.39`，全量 `0.79 < 2.28`），而素数阶乘 `N = 2310` 上则完全反转（`1.65 > 1.45`）。
4. **对抗裁决：** Helfgott 根数均值 $\mathbb{E}[\psi_N(m)w(E_{m,N})]$ 恒等于哥德巴赫–Chowla 关联 $\mathbb{E}[\lambda(m)\lambda(n)]$（$w_-$ 锁死为 `-1.000`，`PARITY_BLIND`）；而高阶非线性统计量 $s_2$ 与 $\mathbf{1}_{s_2 = 0}$ 均被 $M = 3$ 盒约束 `Reopt` 完全吞没（`DEAD_BY_REOPT`）。奇数对照 `{95, 105, 121}` 上因 $2 \mid mn$ 改变 $2$-进模型，Selmer 群阶均为合法 2 次幂。

---

## 8. 探针 5：布尔超立方体噪声算子 $F_\rho(N; w)$ 精确相图（`[T]`/`[C]`）

在 $\pi^*(\sqrt{N})$ 维可除性超立方体 $\{0, 1\}^{Q_N}$ 上，每个 $N - p$（$p \in \mathbb{P}_N^*$）为素数当且仅当其 Hamming 权 $\omega_{\le \sqrt{N}}(N - p) = 0$。原点处的 Bonami–Beckner 噪声算子
$$F_\rho(N; w) \;:=\; \sum_{p \in \mathbb{P}_N^*} w(p, N - p)\,\rho^{\omega_{\le \sqrt{N}}(N - p)} \;=\; \sum_{\substack{d \mid P(\sqrt{N}) \\ \gcd(d, N) = 1}} (\rho - 1)^{\omega(d)} \sum_{\substack{p \in \mathbb{P}_N^* \\ d \mid (N - p)}} w(p, N - p)$$
在 $\rho = 1$（平凡 `PM`）与 $\rho = 0$（精确 $1+1$）之间连续插值。

**定理 5（`[T]`/`[C]` 精确天花板、`16384` 回落与 Type-I 锁定）：**
1. **精确天花板与全局 `PM` 口径说明：** 在保持切片素数边缘的 `DIV + PM*` 多胞体中，任何零哥猜权满足 $F_\rho(N; w) \le \rho|\mathbb{P}_N^*|$，且该上界被精确达到（`verify.py` 探针 5：在 `N = 2038` 上对 $\rho \in \{0.50, 0.30, 0.10\}$ 精确单纯形上界误差 `< 1e-9`；在 `N = 4096, \rho = 0.30` 上精确原问题见证达到 `161.70`，`err = 9.1e-13`）。若仅施加全局 `DIV + PM` 而不锁 $\mathbb{P}_N^*$ 边缘，则最大值进一步上移至 $\rho\pi(N - 1)$（`2038, \rho = 0.30` 上 `92.40 > 85.50`）。
2. **固定 $\rho > 0$ 的渐近坍塌与 `16384` 回落：** 对任意固定 $\rho \in (0, 1)$，渐近上有 $F_\rho(N; 1) \asymp \pi(N)(\log N)^{\rho - 1} = o(\rho\pi(N))$。在 $\rho = 0.30$ 处，真值虽在 `2038`（`99.85 > 85.50`）与 `4096`（`173.83 > 161.70`）短暂高于天花板，但在 **`N = 16384` 已明确回落至天花板以下（`true = 550.33 < 557.40 = \rho|\mathbb{P}_N^*|`）**！
3. **Type-I 锁定：** 在全部非素数阶乘中心（`2038, 4096, 16384`）上，Type-I（$d \le \sqrt{N}$）部分在每个 $\rho > 0$ 处均严格低于 $\rho|\mathbb{P}_N^*|$（例如 `16384, \rho = 0.30` 上 `TypeI = 297.32 < 557.40`）；若强行压低至 $\rho \ll 1/\log N$，非 Type-I 尾项 $|d > \sqrt{N}|/\mathrm{true}$ 飙升至 `89%–132%`（退化为 Eratosthenes 素性筛）。5 组奇数对照上 $F_\rho \equiv 0$。

---

## 9. 探针 6：素对数单形 Rényi-$q$ / Shannon 熵与 `DIV` 恢复悬崖（`[T]`/`[C]`/`[X]`）

考虑 100% Type-I（$d \le \sqrt{n}$）素对数单形 Rényi-$q$ 矩曲线 $U_q(n) := (\log n)^{-q}\sum_{d \mid n,\, d \le \sqrt{n}} \Lambda(d)(\log d)^{q-1}$ 与素对数单形 Shannon 熵 $H_{\mathrm{simp}}(n) := -\sum_{p^a \parallel n} (a x_p)\log(a x_p)$（$x_p = \log p / \log n$）。

### 9.1 已证定理与被反审撤回的非负 Vandermonde 断言
- **定理 6A（`[T]` `w_evil` 双合数精确湮灭，全量确证）：** 对任意两个在素数 $p > \sqrt{N}$ 上取常数的函数 $f, g$（含全部 $U_q$ 与无号筛权），令 $\tilde{f}(n) := f(n) - f(\mathbb{P})$，因 $\mathrm{supp}(w_{\mathrm{evil}} - 1) \cap \mathrm{supp}(\tilde{f} \otimes \tilde{g}) = \varnothing$，恒有 $\sum_{m + n = N,\, m, n > \sqrt{N}}(w_{\mathrm{evil}}(m, n) - 1)\tilde{f}(m)\tilde{g}(n) \equiv 0$（`verify.py` 探针 6 在 `{2038, 2310, 4096}` 上对 `U_2*U_2, U_3*U_3, U_4*U_4` 逐项验真 `< 1e-12`）。
- **撤回原非负 `Thm 6B` 宣称（`[X]` 反审证伪）：** 虽然 5 点 $P_2$ 带号 Vandermonde 方程在 $\mathbb{Q}$ 上精确消去 $\{1, \mu, Z_0, \tilde{\mu}, U_2, U_3, U_4\}$ 的全部 7 条矩方程（`max |v_j| = 75.11`），但其诱导的秩-1 配对权 $w = 1 - v(m)v(n)$ **严重违背非负性 $w \ge 0$**：在 $P_3^{\mathrm{unbal}} \times P_3^{\mathrm{unbal}}$ 上取 **`-1.25`**，在 $P_2 \times P_2$ 上跌至 **`-5640.4`**！进一步地，在真实连续 Buchstab 单形（$M(P_3^{\mathrm{bal}}) = \pi^2/12$，$\rho(P_2, dx) = \frac{dx}{x(1-x)}$）上，**Neyman–Pearson 引理**证明：在 $Z_0 = 0$ 约束（$\int_0^{1/2} v_2(x)\frac{dx}{1-x} = +\frac{1}{2}$）下，任何满足 $|v_2(x)| \le 1$ 的有界函数在 $P_2$ 上的极小 $U_2$ 矩严格为正（截断点 $a = 1 - e^{-(\ln 2 + 1/2)/2} = 0.44930$ 处达到 **`+0.10139 > 0`**），**不可能单靠 $P_2$ 抵消 $-\int_{P_3^{\mathrm{bal}}} v U_2\,d\rho < 0$**；同时加入 $U_1$ 后，$(Z_0 + U_1)$ 在 $P_1 \cup P_2$ 上恒为 `0`、在 $P_3^{\mathrm{bal}}$ 上为 `+2`，迫使单点 $P_3^{\mathrm{unbal}}$ 满足 $x_1 + x_2 = 2/3 > 1/2$（矛盾，5 点有理解的 $U_1$ 残差精确为 `7/10`）。

### 9.2 恢复 `DIV(<=sqrt(N))` 约束后的精确双线性可行性悬崖（`[C]`）
反审发现早期双线性检验遗漏了全部 $\mathrm{DIV}(\le \sqrt{N})$ 约束。在完整恢复 `DIV(<=sqrt(N)) + PM` 后，高精度两阶段修正单纯形（`verify.py` 探针 6）给出修补后的精确相图：

| 中心 $N$ | 空间与约束 | 双线性基 | 精确判定 | 精确原/对偶证书 | 结论解读 |
| :---: | :--- | :--- | :---: | :--- | :--- |
| `2038` | `FULL + DIV + PM` | `ALL3 + U2..U4` | **`FEASIBLE`** | `err = 2.3e-13, maxw = 74.4` | 全空间连 `2038` 都开放（非无平方因子通道） |
| `4096` | `FULL + DIV + PM` | `ALL3 + U2..U4` | **`FEASIBLE`** | `err = 4.5e-13, maxw = 108.9` | 全空间保持开放 |
| `8192` | `SQF + DIV + PM` | `ALL3 + U2 + U3` | **`FEASIBLE`** | `err = 2.9e-13, maxw = 323.9` | 仅加到 `U3` 在 `8192 SQF+DIV` 重开 |
| **`8192`** | **`SQF + DIV + PM`** | **`ALL3 + U2..U4`** | **`INFEASIBLE`** | **Farkas `ub = -0.0106`（$\|u\|_\infty=1$），`min_uA = -7.3e-17`** *(未缩放 Phase-I `ub = -0.1192`)* | **推翻漏 `DIV` 时的假重开：恢复 `DIV` 后 `8192 SQF` 仍不可行！** |
| `4096` | `SQF + DIV + PM` | `ALL3 + U1..U4` | **`INFEASIBLE`** | Farkas `ub = -0.0872`（$\|u\|_\infty=1$），`min_uA = -3.2e-17` *(未缩放 `ub = -68.5312`)* | 加入 $U_1$ 后强不可行 |
| **`16384`** | **`SQF + DIV + PM`** | **`ALL3 + U2..U4`** | **`FEASIBLE`** | **`err = 9.1e-13, maxw = 591.3`** | **`16384 SQF+DIV` 真正重开**（确认有限尺度悬崖随 $N$ 增大仍会打开） |

同时，完整 Shannon 指数核 $e^{-5(H_{\mathrm{simp}}(m) + H_{\mathrm{simp}}(n))}$ 在 `2038 SQF` 上虽超过无界 `Reopt`（`true = 82.24 > max = 48.12`），但原因仅是 $H_{\mathrm{simp}}(n) = 0 \iff n = p^a$（退化素性指标，`TAUTOLOGICAL_PRIMALITY`）。

---

## 10. 探针 7：上半反射集 $S_N^+$ 自乘法 4-圈孤立能量（含对角平方圈）（`DEAD_BY_REOPT`, `[T]`/`[C]`）

在上半反射集 $S_N^+ = \{N - p : 2 < p < N/2\} \subset (N/2, N)$ 上考虑全部非平凡乘法 4-圈 $a_1 a_2 = a_3 a_4$（$\{a_1, a_2\} \neq \{a_3, a_4\}$），**反审修补显式纳入对角平方圈 $a^2 = a_3 a_4$**（有序重数：对角对 $(a, a)$ 计 `1`，互异对 $(a, b)$ 计 `2`）。

**定理 7（`[T]` 唯一分解孤立定理）与两重否决（`[C]`/`[X]`）：**
1. **唯一分解孤立：** 每个哥德巴赫素数 $a \in S_N^+ \cap \mathbb{P}$ 满足 $2a > N$，无法整除 $S_N^+$ 中任何其他元素，从而在包含全部对角平方圈的 4-圈超图中精确保持 **`0` 度**。
2. **对角平方圈计数与 `4096` 上 $w_-$ 反向：** `verify.py` 探针 7 确认漏计对角平方圈数量为：`2038` 为 `0` 个（`true = 2.010` vs `w_- = 4.146`）、**`2310` 为 `2` 个**（`true = 0.743` vs `w_- = 34.087`）、**`4096` 为 `3` 个**（`true = 0.465 > w_- = 0.385`，因 $w_-$ 删去主导多因子 4-圈的 $\Omega = 3$ 合数，导致 $w_-$ 反而低于真值）。
3. **主动 `Reopt` 精确零化：** 因为 $S_N^+$ 中大量合数本身亦乘法孤立，精确修正单纯形在 $\mathcal{P}_{\mathrm{zero}}(N)$ 内直接将全部 4-圈活跃顶点（含全部对角平方圈）置零，精确达到 **$E^\times_{\mathrm{nt}}(S_N^+; w) \equiv 0.000$**（`2038`: `err = 2.3e-13`，`2310`: `4.5e-13`，`4096`: `9.1e-13`）。5 组奇数对照的奇-奇反射集全空。

---

## 11. 离线复算与战略总结

在当前目录运行独立纯标准库脚本（确定性、零网络、无耗时断言，常规环境下耗时约 `10–13s`）：

```powershell
py -3 -E -S -B -X utf8 verify.py
```

**三项高杠杆战略结论：**
1. **明确止损：** 彻底排除 `arXiv:2612.50095v1`（`PARITY_BLIND`，Theorem 2.10 锁死在经典 Selberg 奇偶壁垒）以及在 `SV-124`/`Reopt` 上叠加有限阶光滑 Type-I 单形矩曲线 $U_2, \dots, U_K$ 的方向（恢复 `DIV` 后 `FULL` 在 `2038/4096`、`SQF` 在 `16384` 仍重开）。
2. **反审方法论红线：** 任何声称突破 `Reopt` 的候选机制必须同时经受四项硬检验：（a）真实无界/盒约束 `Reopt`（绝不遗漏 `DIV(<=sqrt(N))`）；（b）跨过 `N = 8192/16384` 与 `FULL` 空间检验（直接抓出 `U2..U4` 悬崖、素数幂 $p^2$ 漏洞与 `16384` 布尔噪声回落）；（c）全剩余类与小 $N$ 边界检查（直接抓出 $16 \parallel N$ 良约化反例与 $r_1 \le 1$ 边界）；（d）第二道解析可估锁。
3. **最干净的非筛法前沿标的（诚实定位：硬前沿难题，非捷径）：** 探针 1 的高斯 Mellin 四阶矩 $\mathcal{I}_T(N) = \frac{1}{T\sqrt{\pi}}\int e^{-(t/T)^2}|P_{>N/2}(it)|^2|Q_N(it)|^2\,dt$ 是七类机制中唯一彻底免疫 `Reopt` 与全部奇偶敌手的非筛法改写，将固定偶数 $1+1$ 的解析障碍精准锁定在移位素数 Dirichlet 多项式 $Q_N(it) = \sum_{p < N}(N - p)^{-it}$ 直至 $T \asymp N^2$ 的四阶矩非对角抵消上。
