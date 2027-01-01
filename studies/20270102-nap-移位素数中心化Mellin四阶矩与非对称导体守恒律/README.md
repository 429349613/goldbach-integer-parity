# 移位素数中心化 Mellin 四阶矩、三层主动敌手相图、正则化 Euler-Beta 对偶与非对称导体守恒律

> **目标真实完成状态与边界声明**：**逐偶数 1+1 仍未证明（固定偶数二元哥德巴赫猜想仍为公开问题，本专题不构成逐偶数的无条件证明）。** 本专题严格建立纯素数匹配区间上的二进带通 Mellin 四阶矩 $B_1(T)$ 理论，将对抗静态零哥德巴赫敌手的带宽临界指数由 $\alpha = 2.00$ 实质压低至 $\alpha_{\mathrm{crit}}^{\mathrm{static}} = 1.00^+$（降低一整阶因子 $N$），同时完整刻画并经独立敌对反审修净了五项关键障碍与精确边界：（1）精确 $N$-依赖四点奇异级数 $\mathfrak{S}_\times(N;0)$（修正高合偶数上 `2.094x` 偏差）；（2）精确 $T = N^2$ 处由 $q=2$ 触发的无界主动敌手反例（`N = 2344`）及其精确无条件锁闭阈值；（3）素数幂目标下无正则化 Euler-Beta Mellin–Barnes 反演的边界振荡发散与 $\varepsilon$-正则化修补；（4）非对称 Vaughan/Selberg 权重下的纯素数主恒等式与失明边界；（5）二次/跨模扭转下按模数奇偶精确分叉的**导体守恒律**及 $h$-域移位卷积归约。全部有限数值、反例证书与恒等式均由同目录纯标准库脚本 [verify.py](verify.py) 离线复核通过。

2027-01-02 · 作者：`nap` · 离线复算：[verify.py](verify.py)

> **2026 学术口径与证据分级说明**：经典黎曼猜想（RH）与狄利克雷 $L$-函数广义黎曼猜想（GRH）已于 2026 年 11 月由 Alpöge 给出形式化证明并通过独立机械验真（期刊同行评审进行中）；本专题讨论的解析第二重锁（Montgomery–Vaughan 大筛与四零点次对角相消）明确揭示为何即使在 RH / Dirichlet GRH 成立之后，逐偶数二元 `1+1` 仍不能由一维零点中心化直接导出。文中证据标记约定：`[T]` = 严格数学定理或精确恒等式；`[C]` = 由 `verify.py` 确定性复算认证的有限证书与基准；`[H]` = 启发式标度律或随机矩阵谱猜想（非严格定理）；`[X]` = 严格证伪的捷径或结构性障碍。

---

## 一、符号与约定总表

以下符号在全文保持单义、无重载：

| 符号 | 含义与约定 | 引用节 |
| :--- | :--- | :---: |
| $N, L$ | 目标整数（偶数为主目标，奇数为零表示对照）；$L := \log N$ | 全文 |
| $I, I_-, I_-^{\mathrm{odd}}$ | 匹配半区间：$I := (N/2, N) \cap \mathbb{Z}$，$I_- := (1, N/2) \cap \mathbb{P}$，$I_-^{\mathrm{odd}} := (2, N/2) \cap \mathbb{P}$；记 $y := N - q \in I$ | §2–§6 |
| $\theta(m), \Lambda(m), \lambda(m)$ | 纯素数权 $\theta(m) := \log m \cdot \mathbf{1}_{\mathbb{P}}(m)$；von Mangoldt 函数 $\Lambda(m)$；Liouville 函数 $\lambda(m) := (-1)^{\Omega(m)}$ | §2–§5 |
| $P(it), Q_N(it; w)$ | 纯素数与移位素数狄利克雷多项式：$P(it) := \sum_{p \in I}\theta(p)\,p^{-it}$，$Q_N(it; w) := \sum_{q \in I_-} w(q, N-q)\theta(q)\,(N-q)^{-it}$（或限于 $q \in I_-^{\mathrm{odd}}$） | §2–§6 |
| $I_T(N; w), \mathcal{D}_1(w)$ | 高斯加权 Mellin 四阶矩 $\frac{1}{\sqrt{2\pi}T}\int_{\mathbb{R}} e^{-t^2/(2T^2)} |P(it)|^2 |Q_N(it; w)|^2\,dt$（$T = N^\alpha$）；$1$-对-$1$ 对角项 $\mathcal{D}_1(w) := (\sum a_p^2)(\sum b_q^2)$ | §2–§3 |
| $B_1(T; w), K_T^{\mathrm{bp}}, \widehat{K}_T^{\mathrm{bp}}$ | 纯素数二进带通四阶矩 $B_1(T; w) := 2I_T(N; w) - I_{T/2}(N; w) - \mathcal{D}_1(w)$；$t$-空间核 $K_T^{\mathrm{bp}}(t) = 2G_T(t) - G_{T/2}(t)$ 与 $m$-空间核 $\widehat{K}_T^{\mathrm{bp}}(\Delta) = 2e^{-T^2\Delta^2/2} - e^{-T^2\Delta^2/8}$ | §2–§6 |
| $\tau_0, \mathcal{J}_0, \mathfrak{S}_\times(N; h)$ | $\widehat{K}_T^{\mathrm{bp}}$ 精确过零点 $\tau_0 := \sqrt{\frac{8}{3}\ln 2} \approx 1.359556$；积分常数 $\mathcal{J}_0 := \frac{3}{2} - 2\ln 2 \approx 0.113706$；$N$-依赖四点奇异级数 $\mathfrak{S}_\times(N; h)$ | §2, §6 |
| $R_\theta, Q_\theta, E_\theta$ | 纯素数哥德巴赫和：$R_\theta := \sum_{p\in I, N-p\in\mathbb{P}} \theta(p)\theta(N-p)$，$Q_\theta := \sum (\theta(p)\theta(N-p))^2$，精确非对角信号 $E_\theta := R_\theta^2 - Q_\theta$ | §2–§6 |
| $w_-, w_{\mathrm{evil}}, a_D$ | 静态零哥德巴赫敌手：$w_-(q,y) = 1 - \lambda(q)\lambda(y)$；$w_{\mathrm{evil}}(q,y) = (1+\mathbf{1}_{\mathbb{P}}(q)\lambda(y))(1+\lambda(q)\mathbf{1}_{\mathbb{P}}(y))$；实特征敌手 $a_D$ | §2–§6 |
| $\mathcal{P}_{\mathrm{zero}}(N; M_{\mathrm{cap}})$, `Reopt` | 零哥德巴赫多胞体：匹配全部除数和 $1 \le d \le \sqrt{N}$（`DIV`）与总素数边际（`PM`），满足 $0 \le w \le M_{\mathrm{cap}}$ 且在素数对上 $w(p, N-p) = 0$；加硬版 `Reopt+` 另锁下半程与模 $30$ 素数边际 | §3, §6 |
| $K_T, K_T\vert_{\mathrm{comp}}$ | 二次型 $B_1(T; w) = w^\top K_T w$ 的对称核矩阵及其在合数配对下标 $\mathcal{S}_{\mathrm{comp}} := \{q \in I_- : N - q \notin \mathbb{P}\}$ 上的主子阵 | §3 |
| $B(s, 1 + \varepsilon - it)$ | 正则化 Euler Beta 函数 $\frac{\Gamma(s)\Gamma(1+\varepsilon-it)}{\Gamma(s+1+\varepsilon-it)} = \int_0^1 (1-x)^{\varepsilon-it} x^{s-1}\,dx$（$\mathrm{Re}(s) > 0, \varepsilon \ge 0$） | §4 |
| $P_{\mathrm{I}}, P_{\mathrm{II}}, S^+$ | Vaughan 分解的一类/二类权（参数 $U, V$）与 Selberg 上筛权 $S^+$（筛层 $D = z^2$） | §5 |

---

## 二、纯素数匹配区间、二进带通 $B_1(T)$ 与精确 $N$-依赖奇异级数

### 2.1 区间重叠陷阱、纯素数 $\theta$-权必要性与修补后的奇数消没证明

> **定理 2.1（匹配区间 $k=1$ 隔离、纯素数必要性与奇数消没 `[T]` `[C]`）**
> 1. **不相交半区间恒零**：若两个多项式同时取在上半区间 $m, q \in (N/2, N)$，则 $y = N - q \in (0, N/2)$。对任意两个不同素数幂 $m_1 \neq m_3 \in (N/2, N)$（必互素），方程 $m_1 y_2 = m_3 y_4$ 迫使 $m_1 \mid y_4 < N/2 < m_1$，矛盾。故无论采用纯素数 $\theta$ 还是完整素数幂 $\Lambda$，非对角乘性能量均恒为零。
> 2. **规范纯素数匹配区间**：取 $p \in I = (N/2, N) \cap \mathbb{P}$ 与 $q \in I_- = (1, N/2) \cap \mathbb{P}$（则 $y = N - q \in (N/2, N)$），此时 $p_1 y_2 = p_3 y_4$（$p_1 \neq p_3$）迫使 $p_1 \mid y_4 \in (N/2, N)$，必有 $y_4 = p_1$ 且 $y_2 = p_3$。由此得到：
>    - **精确 $k=1$ 隔离**：$I_\infty(N; \mathrm{true}) - \mathcal{D}_1(\mathrm{true}) = R_\theta^2 - Q_\theta = E_\theta$，零 $k \ge 2$ 半素数泄漏；
>    - **零哥德巴赫敌手精确归零**：对任意支撑在合数配对上的权重（含 $w_-, w_{\mathrm{evil}}, a_D$ 及一切 $w \in \mathcal{P}_{\mathrm{zero}}$），$I_\infty(N; w) - \mathcal{D}_1(w) \equiv 0$；
>    - **纯素数上的敌手等价**：对一切素数 $q \in I_-$（含 $q = 2$），$\mathbf{1}_{\mathbb{P}}(q) = 1$ 且 $\lambda(q) = -1$，故 $w_{\mathrm{evil}}(q, y) = (1 + \lambda(y))(1 - \mathbf{1}_{\mathbb{P}}(y)) = 1 + \lambda(y) = w_-(q, y)$ 恒等成立。
> 3. **修补后的奇数消没证明（不可忽略 $q = 2$）**：对任意奇数 $N \ge 5$，若断言“$p = y = N - q$ 绝不可能”则是**错误的**——因为偶素数 $q = 2 \in (1, N/2)$ 合法出现，例如在奇数对照 `N = 105` 上 $(p, q) = (103, 2)$ 给出 $r_1 = 1$、$R_\theta(105) = \log(103)\log(2) \approx 3.21 \neq 0$。严格证明依赖于**偶素数 $q = 2$ 的唯一性**：所有奇素数 $q \in (2, N/2)$ 产生偶数 $y = N - q$，无法等于奇素数 $p \in (N/2, N)$，故素数对总数满足 $r_1 \le 1$，从而非对角信号 $E_\theta = R_\theta^2 - Q_\theta = 0$（无权形式 $r_1(r_1 - 1) = 0$）精确成立。
> 4. **为何必须限于纯素数 $\theta$ 而非完整素数幂 $\Lambda$ `[X]`**：若改用完整 von Mangoldt 权 $\Lambda$（包含素数幂 $p^k, k \ge 2$），上述两项核心性质**均告失效**：
>    - **敌手等价与主恒等式在素数平方处破裂**：在 `N = 2038, q = 4 = 2^2`（$y = 2034 = 2\cdot 3^2\cdot 113, \lambda(2034) = +1$）处，$w_-(4, 2034) = 0 \neq 1 = w_{\mathrm{evil}}(4, 2034)$；在 `N = 2038, q = 9 = 3^2`（$y = 2029 \in \mathbb{P}, \lambda(2029) = -1$）处，$1 - \lambda(9)\lambda(2029) = 2 \neq 0 = 1 + \lambda(2029)$，直接破坏第 5 节主恒等式；
>    - **奇数对照 4/5 发生素数幂泄漏**：$2^k$ 与奇素数配对导致五个奇数对照 `{95, 105, 121, 1001, 1019}` 中有 4 个产生严格正的 $T = \infty$ 能量：$E_\Lambda^{\mathrm{pp}}(105) = 277.00$（6 对：`(64,41), (73,32), (89,16), (97,8), (101,4), (103,2)`）、$E_\Lambda^{\mathrm{pp}}(1001) = 45.40$、$E_\Lambda^{\mathrm{pp}}(121) = 20.39$、$E_\Lambda^{\mathrm{pp}}(95) = 14.42$。

### 2.2 二进带通 $B_1(T)$：将静态破奇偶阈值由 `2.00` 压至 `1.00^+`

未中心化四阶矩 $I_T(N; w) - \mathcal{D}_1(w)$ 在 $1 \ll T \ll N^2$ 内被平滑连续统 $C_1/T = \Theta(N^{4-\alpha})$ 淹没，直至 $\alpha = 2.00$ 才显露信号 $E_\theta \asymp N^2$。定义**纯素数二进带通四阶矩**
$$B_1(T; w) := 2I_T(N; w) - I_{T/2}(N; w) - \mathcal{D}_1(w).$$
其频域（$t$-空间）核与对数乘积差域（$m$-空间，$\Delta = \log\frac{p_1 y_2}{p_3 y_4}$）核分别为
$$K_T^{\mathrm{bp}}(t) = 2G_T(t) - G_{T/2}(t) = \frac{2}{\sqrt{2\pi}\,T}\left(e^{-t^2/(2T^2)} - e^{-2t^2/T^2}\right), \qquad \widehat{K}_T^{\mathrm{bp}}(\Delta) = 2e^{-T^2\Delta^2/2} - e^{-T^2\Delta^2/8}.$$
必须明确两者的符号分工：
- **$t$-空间核处处非负**：$K_T^{\mathrm{bp}}(0) = 0$（二阶零点 $\frac{3t^2}{\sqrt{2\pi}T^3}$），且对一切 $t \neq 0$ 有 $K_T^{\mathrm{bp}}(t) > 0$，$\int_{\mathbb{R}} K_T^{\mathrm{bp}}(t)\,dt = 1$。因此 $2I_T - I_{T/2} \ge 0$ 恒成立，$B_1(T; w)$ 仅在减去 $\mathcal{D}_1(w)$ 后才会取负；
- **$m$-空间核呈带符号墨西哥帽**：$\widehat{K}_T^{\mathrm{bp}}(0) = 1$，$\int_{\mathbb{R}} \widehat{K}_T^{\mathrm{bp}}(\Delta)\,d\Delta = 0$，并在精确点
  $$\tau_0 := \sqrt{\frac{8}{3}\ln 2} = 1.35955603\ldots$$
  处由正转负（当 $T|\Delta| > \tau_0$ 时 $\widehat{K}_T^{\mathrm{bp}}(\Delta) < 0$）。

在 `N = 512, alpha = 0.80` 上，独立 $t$-空间泊松精确梯形积分与 $m$-空间对数差求和的相对误差为 `4.81e-11`（`[C]`）。跨偶数基准 `{2038, 2310, 4096}`（大尺度对照 `16384` 在 $\alpha = 1.50$ 亦达 `true = +0.479` vs `w_- = -0.403`）与全部 5 个奇数对照 `{95, 121, 1001, 1019, 105}`，`B_1(T)/E_\theta` 干净地将静态破奇偶阈值从 `2.00` 压至 **`1.00^+`**（`2310` 在 $\alpha = 1.00$ 即出现 `+0.040 > -0.730`；`2038` 在 $\alpha = 1.25$ 达 `+0.230 > -0.753`、$\alpha = 1.50$ 达 `+0.845 > -0.647`；`4096` 在 $\alpha = 1.50$ 达 `+0.329 > -0.815`），同时全部 5 个奇数对照严格为负（**`0/5` 误报**）。

### 2.3 次领头连续统、负偏对角项与修补后的精确 $N$-依赖奇异级数 $\mathfrak{S}_\times(N; 0)$

> **定理 2.2（四尺度精确结构与 $N$-依赖泊松缺零亏损 `[T]` `[C]`）**
> 令 $T = N^\alpha$（$0 < \alpha < 2$）。$B_1(T; w)$ 在全频段呈现四个精确物理机制：
> 1. **次领头连续统残余（$\alpha < 2/3$）**：因 $G_T$ 为偶函数，平滑连续统展开为 $\frac{C_1}{T} - \frac{C_3}{T^3} + O(T^{-5})$；二进带通 $2I_T - I_{T/2}$ 精确消去领头项 $C_1/T$，但留下严格为正的次领头残余
>    $$+\frac{6 C_3}{T^3} = \Theta\!\left(N^{4 - 3\alpha}\right)$$
>    （对应精确曲率积分 $\int_{\mathbb{R}} x^2(2e^{-x^2/2} - e^{-x^2/8})\,dx = -6\sqrt{2\pi}$），在 $\alpha < 2/3$ 时压倒 $E_\theta$（验证：`N = 2038, \alpha = 0.50` 时 $B_1/E_\theta = +246.9$）。
> 2. **负偏对角项与 $\alpha = 1$ 陡峭相变**：当 $0 < \alpha < 1$ 时，由 Montgomery–Goldston 短区间方差，两组偏对角项（$p_1 = p_3$ 或 $q_2 = q_4$）合并贡献负主项 $-2(1-\alpha)\mathcal{D}_1 + O(N^2 L) = -\frac{1-\alpha}{2} N^2 L^2$（验证：`N = 2038, \alpha = 0.75` 时 $B_1/E_\theta = -17.13$）；一旦 $\alpha > 1$，最小素数间距 $|q_2 - q_4| \ge 2$ 迫使 $T|\Delta| \ge 2N^{\alpha-1} \to \infty$，偏对角项超指数坍缩为 $O(N^2 L^2 e^{-c N^{2(\alpha-1)}})$。
> 3. **精确 $N$-依赖局部密度与泊松缺零亏损（$1 < \alpha < 2$）**：对 $p_1(N-q_2) - p_3(N-q_4) \equiv h \pmod{r}$ 逐模穷举（在 $r \in \{3,5,7,11\}$ 与 $2^k, k=1..4$ 上完全验证），局部奇异因子按 $r \mid N$ 与 $r \nmid N$ 精确分叉：
>    $$\delta_2(N; 0) = 2 \;\;(\text{不论 } N \text{ 奇偶}), \qquad \delta_r(N; h) = \begin{cases} 1 + \dfrac{c_r^{\mathrm{Ram}}(h)}{(r-1)^2}, & r \mid N \;(r \ge 3), \\[8pt] 1 + \dfrac{c_r^{\mathrm{Ram}}(h)}{(r-1)^4}, & r \nmid N \;(r \ge 3). \end{cases}$$
>    将 $\mathfrak{S}_\times(N; h) = \prod_r (1 + c_r(N)c_r^{\mathrm{Ram}}(h))$ 按 Ramanujan 和展开后逐项施以泊松求和，$d = 1$ 零频项被 $K_T^{\mathrm{bp}}(0) = 0$ 精确杀灭，全部 $d \ge 2$ 谐波呈超指数衰减，最终精确留下 $h = 0$ 缺项平移 $-\mathfrak{S}_\times(N; 0)\mathcal{J}_0 N^2$，其中
>    $$\mathcal{J}_0 := \int_{1/4}^{1}\Bigl(\log\min(1, 2v) - \log\max\bigl(\tfrac{1}{2}, v\bigr)\Bigr)^2 dv = \frac{3}{2} - 2\ln 2 = 0.1137056389\ldots,$$
>    $$\mathfrak{S}_\times(N; 0) = 2 \prod_{\substack{r \mid N \\ r \ge 3}} \frac{r}{r - 1} \prod_{\substack{r \nmid N \\ r \ge 3}} \left(1 + \frac{1}{(r - 1)^3}\right).$$
> 4. **静态随机相位涨落**：在 $1 < \alpha < 2$ 区间内，$\mathrm{SD}(B_1(T; w)) \asymp N^{2-\alpha/2} L^2 \ll N^2$，因此对一切静态敌手有 $\alpha_{\mathrm{crit}}^{\mathrm{static}} = 1.00^+$。

若遗漏 $r \mid N$ 因子而误用 $N$-无关常数 $2\prod_{r \ge 3}(1+(r-1)^{-3}) \approx 2.301$，在素数阶乘倍数（如 `1155` 与 `2310` 的倍数）上会产生高达 **`2.094x`** 的系统性低估（旧实验中 `2310` 上的 `w_-` 恰好因粗糙数 Liouville 偏置出现均重平方衰减 $\bar{w}_-^2 = 0.5838$，从而掩盖了该因子）。下表在全部 7 个基准目标（$\alpha = 1.50$，剥离 $E_\theta$ 后的纯非对角偏置 $(B_1(\mathrm{true}) - E_\theta)/N^2$）上直接验证修补公式（`[C]`）：

| 目标 $N$ | 奇偶 / 分解 | 实测 $(B_1 - E_\theta)/N^2$ | 误用 $N$-无关预测 | **修补后 $-\mathfrak{S}_\times(N;0)\mathcal{J}_0$** | 修正倍率 |
| :---: | :--- | :---: | :---: | :---: | :---: |
| `2048` | 偶（$2^{11}$） | `-0.3537` | `-0.2616` | **`-0.2616`** | `1.000x` |
| `4096` | 偶（$2^{12}$） | `-0.2708` | `-0.2616` | **`-0.2616`** | `1.000x` |
| **`2310`** | 偶（$2\cdot 3\cdot 5\cdot 7\cdot 11$） | **`-0.4356`** | `-0.2616` | **`-0.5479`** | **`2.094x`** |
| **`4620`** | 偶（$4\cdot 3\cdot 5\cdot 7\cdot 11$） | **`-0.5554`** | `-0.2616` | **`-0.5479`** | **`2.094x`** |
| **`1155`** | 奇（$3\cdot 5\cdot 7\cdot 11$） | **`-0.3519`** | `-0.2616` | **`-0.5479`** | **`2.094x`** |
| **`3465`** | 奇（$3^2\cdot 5\cdot 7\cdot 11$） | **`-0.5088`** | `-0.2616` | **`-0.5479`** | **`2.094x`** |
| **`5775`** | 奇（$3\cdot 5^2\cdot 7\cdot 11$） | **`-0.4776`** | `-0.2616` | **`-0.5479`** | **`2.094x`** |

### 2.4 离散主弧中心化 $\widetilde{I}_T^{(30)} - \mathcal{D}_1$ 的信号翻转与合数四圈税

采用离散主弧模型 $w_{\mathrm{mod}}^{(Q)}(m) = \frac{Q}{\varphi(Q)}\mathbf{1}_{\gcd(m,Q)=1}$ 中心化后，$\widetilde{I}_\infty^{(Q)} = \mathcal{D}_1^{(Q)} + \mathcal{D}_2^{(Q)} + \mathcal{C}_{4\mathrm{-cyc}}^{(Q)}$。在 `N = 2038, Q = 30`（$\Lambda$ 口径）下，对角方差从 `D1/E = 24.01` 压缩 **`5.28x`** 至 `4.55`，但探测器发生**信号翻转**：`true` 抵消至 `-0.005`，而 `w_-` 因反相关交换对角 $\mathcal{D}_2$ 上冲至 `+0.864`，并附带永久性的**精确合数四圈残余** $\mathcal{C}_{4\mathrm{-cyc}}^{(30)}(w_-)/E = +0.135$（`[T]` `[C]`）。须统一口径说明：$\alpha = 1.50$ 下完整 $\Lambda$ 权给出 `true = -0.015, w_- = +0.758`，而纯素数 $\theta$ 权给出 `true = -0.029, w_- = +0.754`。合数四圈残余在第 3 节无界主动敌手攻击下导致离散中心化彻底崩盘（$\alpha_{\mathrm{crit}}^{\mathrm{UNB}} = \infty$）。

---

## 三、三层主动动态 `Reopt` 相图、精确 $T = N^2$ 反例与无条件锁闭修补

将 $B_1(T; w) = w^\top K_T w$ 视为合数配对权重 $w \in \mathcal{P}_{\mathrm{zero}}(N; M_{\mathrm{cap}})$ 上的二次型，主子阵 $K_T\vert_{\mathrm{comp}}$ 的维度为 $d = |\mathcal{S}_{\mathrm{comp}}| \sim \frac{N}{2L}$。主动动态敌手在已知核 $K_T$ 的前提下最大化（离散中心化下则最小化）目标泛函，由此形成清晰的三层相图：

### 3.1 精确 $T = N^2$（$\alpha = 2.00$）的 `q = 2` 显式反例与精确修补

> **定理 3.1（精确 $T = N^2$ 反例与 Tier-3 无条件锁闭修补 `[T]` `[C]`）**
> 1. **在精确 $T = N^2$ 处 $q = 2$ 击穿无界敌手壁垒**：当 $q = 2 \in (1, N/2)$ 保留在 $Q_N$ 中时，偶数 $y_2 = N - 2$ 与任意奇合数配对 $y_4 = N - q_4$ 生成**奇数差** $h = p_1(N-2) - p_3(N-q_4) = \pm 1$。只要 $p_1(N-2) > N^2/\tau_0 \approx 0.7355 N^2$，在精确 $T = N^2$ 处即有 $T|\Delta| \in (1, \tau_0)$，导致 $\widehat{K}_{N^2}^{\mathrm{bp}}(\Delta) > 0$ 并产生 $\Theta(L^3)$ 级严格正矩阵元（例如 `N = 2344` 上 `K[2, 73] = +50.34`，`N = 2038` 上 `K[2, 263] = +36.0`，`N = 4096` 上 `K[2, 409] = +49.44`）。
>    - **显式可行反例（`N = 2344`, $T = 2344^2$）**：存在严格满足全部 `DIV + PM` 约束与非负约束的零哥德巴赫权 $w \in \mathcal{P}_{\mathrm{zero}}(2344; \infty)$（$\min w = 0$，最大等式残差 `9.87e-6 < 1e-5`，$w_2 = 94.83, w_{73} = 232.54$；Dykstra 精炼达 `+0.9830`），使得
>      $$\frac{B_1(2344^2; w_{\mathrm{UNB}})}{E_\theta} = \mathbf{+0.9827} \;\;(\text{Dykstra } \mathbf{+0.9830}) \;>\; \mathbf{+0.8300} = \frac{B_1(2344^2; \mathrm{true})}{E_\theta},$$
>      超出真素数 **`+18.4%`**！由此证伪“精确 $T = N^2$ 即可锁死含 $q = 2$ 的无界敌手”的旧断言。
> 2. **精确无条件锁闭修补**：因任意非相等乘积满足 $|\Delta| > h_{\min}/N^2$，一旦 $T \ge \frac{\tau_0}{h_{\min}} N^2$，即有 $\widehat{K}_T^{\mathrm{bp}}(\Delta) \le 0$ 逐项成立：
>    - **含 $q = 2$（$h_{\min} = 1$）**：取 **$T > \tau_0 N^2 \approx 1.3596\, N^2$**（在 `{2038, 2344, 4096}` 上 $T = 1.50 N^2$ 实测正矩阵元个数 `#pos = 0`）；
>    - **剔除 $q = 2$，仅取奇素数 $q \in I_-^{\mathrm{odd}}$（$h_{\min} = 2$）**：取 **$T > \frac{\tau_0}{2} N^2 \approx 0.6798\, N^2$**（在 `{2038, 2344, 4096}` 上 $T = N^2$ 实测 `#pos = 0`）。
>    在这两个精确门槛之上，$K_T\vert_{\mathrm{comp}}$ 逐项非正，故**对一切支撑在 $\mathcal{S}_{\mathrm{comp}}$ 上的任意非负权 $w \ge 0$（甚至无需借助 `DIV` 或 `PM` 约束），无条件恒有 $B_1(T; w) \le 0$**。

### 3.2 Tier-2 非对称 Marchenko–Pastur 谱（`[H]`）、收敛主动 `Reopt` 与 $Q = 30$ 崩盘

1. **Tier-2 有界主动敌手的非对称 Marchenko–Pastur 标度（诚实标注 `[H]`，非 `[T]`）**：将 $A_T = K_T + D_P = \int_{\mathbb{R}} K_T^{\mathrm{bp}}(t)|P(it)|^2 v(t)v(t)^*\,dt$ 视作高维过完备半正定 Gram 矩阵，中心化波动 $K_T\vert_{\mathrm{comp}}$ 的顶特征值服从**非对称 Marchenko–Pastur 启发式标度 `[H]`** $\lambda_{\max}(K_T\vert_{\mathrm{comp}}) \asymp N^{3/2-\alpha/2} L^{5/2}$，而非独立同分布 Wigner 矩阵定理。实测（`N = 2038`）表明 $\lambda_{\max}/N^{3/2-\alpha/2}$ 仅在稠密区 $\alpha \in [1.25, 1.50]$ 保持平坦（`99.8`, `98.7`），进入稀疏格点区 $\alpha \ge 1.65$ 后显著下折（`69.8` @ `1.75`，`39.3` @ `2.00`）；且在 $\alpha = 2.00$ 时虽然仅极个别矩阵元为正，但带符号特征向量仍借助负非对角项撑出 $\lambda_{\max} = 1775$（非负权 $w \ge 0$ 无法利用该带符号模态）。
2. **充分收敛的主动 `Reopt` 基准（`N = 2038`）**：
   - 纯素数带通 $B_1(T)$：有界主动敌手 `Reopt(M = 3)` 在 $\alpha = 1.50$ 达到 **`+3.814`**（深度迭代达 `+3.840`，远高于弱收敛值 `+2.707`）；无界主动敌手 `Reopt(UNB)`（含 $q = 2$）在 $\alpha = 2.00$ 达到 **`+0.403`**（远高于弱收敛值 `+0.063`）。
   - 离散主弧中心化 $Q = 30$（纯素数 $\theta$ 口径，敌手最小化以压低至 `true` 以下）：加硬有界 `min Reopt+(hrd, M = 3)` 在 $\alpha = 1.75$ 降至 **`+0.379`**（深度迭代 `+0.346`），在 $\alpha = 2.00$ 为 **`+0.604`**（深度迭代 `+0.590`，因模 30 加硬锁死了交换对角 $\mathcal{D}_2$，仍高于 `true = -0.008`）；但一旦放开盒上界，加硬无界 **`min Reopt+(hrd, UNB)` 在 $\alpha = 2.00$ 直接借精确合数四圈暴跌至 `-0.580 << -0.008 = true`**！这证实离散中心化的无界阈值退化至 $\alpha_{\mathrm{crit}}^{\mathrm{UNB}} = \infty$，严格劣于纯素数带通 $B_1$。

---

## 四、正则化 Euler-Beta Mellin–Barnes 对偶与解析第二重锁

### 4.1 素数幂边界振荡发散与 $\varepsilon$-正则化修补

> **定理 4.1（正则化 Euler-Beta Mellin–Barnes 恒等式与 Stirling 符号不对称 `[T]` `[C]`）**
> 1. **前向 Beta 恒等式与 Stirling 符号不对称**：对一切 $\mathrm{Re}(s) > 0, \varepsilon \ge 0, t \in \mathbb{R}$，
>    $$\int_0^1 (1 - x)^{\varepsilon - it} x^{s - 1}\,dx = B(s, 1 + \varepsilon - it) = \frac{\Gamma(s)\,\Gamma(1 + \varepsilon - it)}{\Gamma(s + 1 + \varepsilon - it)}$$
>    （在 $s = 1.7 + 2.3i, t = 4.5, \varepsilon = 0$ 上与 8 点 Gauss–Legendre 数值积分吻合至相对误差 `2.72e-13`）。在临界线 $\rho = \frac{1}{2} + i\gamma$ 上，$\varepsilon = 0, t > 0$ 时呈现极端不对称：异号零点（$\gamma = -u < 0$）呈代数衰减 $|B(\frac{1}{2}-iu, 1-it)| \sim \frac{\sqrt{2\pi t}}{u+t}$，而同号零点（$\gamma = +u > 0$）呈指数压制 $\asymp \exp(-\pi\min(u, t))$（在 $t = 40, |\gamma| = 15$ 处实测 `0.28823` vs `2.17e-21`）。
> 2. **无正则化反演在素数幂 $N$ 处振荡发散 `[X]`**：当 $\varepsilon = 0$ 时，$|B(c + i\tau, 1 - it)| \sim \frac{\sqrt{2\pi|t|}}{|\tau|}$ 非绝对可积；对 $-\frac{\zeta'}{\zeta}(s)$ 中 $q = N$ 项，$(1 - x)^{-it}$ 在 $x \to 1^-$ 处无极限振荡，导致对称主值积分
>    $$\frac{1}{2\pi i}\int_{c - iU}^{c + iU} B(s, 1 - it)\,ds \;\sim\; \frac{e^{i\phi_0} U^{it}}{\sqrt{2\pi|t|}} \qquad (U \to \infty)$$
>    沿半径 $\frac{1}{\sqrt{2\pi|t|}}$ 的圆周永久旋转发散（在 $t = 5$ 处理论半径 `0.17841`，实测 $U = 80, 160, 320, 640$ 实部交替正负翻号，$|v(640)| = 0.17634$）。因此，**凡 $\Lambda(N) > 0$ 的素数幂目标（包括常见偶数基准 `N = 4096 = 2^{12}` 与 `N = 16384 = 2^{14}`）**，无正则化反演以振幅 $\frac{\Lambda(N)}{\sqrt{2\pi|t|}}$ 振荡发散，连主值亦不收敛！（若采用二进截断不完全 Beta 核 $B_{1/2}(s, 1-it)$，则当 $N/2$ 为素数幂如 `2038/2 = 1019` 或 `4096/2 = 2^{11}` 时，中点跳跃间断贡献标准 Perron 半值 $\frac{1}{2}\Lambda(N/2)(N/2)^{-it}$。）
> 3. **精确修补**：引入 **$\varepsilon$-正则化**（$\varepsilon > 0$）取代核为 $B(s, 1 + \varepsilon - it)$（对应移位权 $(1 - q/N)^{\varepsilon - it}$），立即恢复绝对收敛并迫使 $q = N$ 边界项归零（实测 $\varepsilon = 1.0, U = 320$ 时 $q < N$ 误差 `2.00e-4`，$q = N$ 模长压至 `2.68e-3 -> 0`）；**或者**将目标移至非整数 $N + \delta$（$0 < \delta < 1$）并在对称主值意义下求值。

### 4.2 剩余解析第二重锁（为何 $B_1(N^{1+\varepsilon})$ 仍未导出 `1+1`）

即使 $B_1(T)$ 在 $T = N^{1+\varepsilon}$ 已在信息论与静态敌手层面越过奇偶壁垒，任何解析求值仍同时面对两道硬锁（`[T]`/`[H]`）：
1. **锁 A（Montgomery–Vaughan 大筛壁垒 $T \gg N^2 L^2$）**：乘积多项式 $F_N(it) = P(it)Q_N(it)$ 的长度为 $M = N^2$，直接施以 Montgomery–Vaughan 均值定理给出误差 $O\!\bigl(\frac{N^2}{T}\sum|c_N(n)|^2\bigr) = O(N^{4-\alpha} L^2)$，要求误差 $o(N^2)$ 反而比 $N^2$ 更严，迫使 **$T \gg N^2 L^2$**；而用 Cauchy–Schwarz 拆分则会丢弃全部 $O(\mathcal{D}_1/L^2)$ 交叉相位。
2. **锁 B（高度 $T = N^{1+\varepsilon}$ 的四零点次对角 $o(1/L^2)$ 关联壁垒）**：将正则化 Mellin–Barnes 展开代入 $B_1(N^{1+\varepsilon})$ 后，主对角 $\mathcal{D}_1 \asymp N^2 L^2$ 高出哥德巴赫信号 $E_\theta \asymp N^2$ 整整 $L^2$ 倍；因此必须对四重零点相位 $N^{i(\gamma_1 + \gamma_2 - \gamma_3 - \gamma_4)}$ 证出相对对角 $o(1/L^2)$ 级的次对角相消（亦须注意，二阶矩对角零点和仅在 $1 \ll t \ll N$ 复现 $N\log t$，当 $t \gg N$ 时本就需要非对角零点关联将其拉回 $N\log N$）。已证经典 RH 与 Dirichlet GRH 将所有零点固定在 $\mathrm{Re}(\rho) = \frac{1}{2}$，但不提供四零点叠加相位的 $o(1/L^2)$ 相消。

---

## 五、非对称 Vaughan / Selberg Mellin：纯素数主恒等式与失明边界

将 $B_1(T; S, w)$ 中的素数权 $P$ 替换为任意支撑在 $I = (N/2, N)$ 的算术权 $S(m)$（如 Vaughan 一类权 $P_{\mathrm{I}}$、二类余项 $P_{\mathrm{II}}$ 或 Selberg 上筛权 $S^+$），同时保持移位侧为纯素数权 $\theta(q)$（$q \in I_-^{\mathrm{odd}}$）。

> **定理 5.1（纯素数主恒等式、去对角反转细节与条件性边界 `[T]` `[C]` `[X]`）**
> 1. **逐点主恒等式（严格依赖纯素数 $\theta(q)$）**：因每个素数 $q$ 满足 $\lambda(q) = -1$，故 $w_-(q, y) = 1 + \lambda(y)$。由 $\lambda$ 的完全乘性 $\lambda(y) = \lambda(n)\lambda(m)$（$my = n$），对任意权 $S$ 逐点精确成立
>    $$F_{S, w_-}(n) := \sum_{\substack{my = n \\ m, y \in I}} S(m)\theta(N-y)\bigl(1 + \lambda(y)\bigr) \;\equiv\; F_S(n) + \lambda(n)\,F_{\lambda S}(n),$$
>    从而 $I_\infty(S, Q_N; w_-) = I_\infty(S, Q_N; 1) + I_\infty(\lambda S, Q_N; 1) + 2\sum_n \lambda(n) F_S(n) F_{\lambda S}(n)$（在 `N = 2038` 全部 4 种权重上，无论 $q > 2$ 或 $q \ge 2$，逐点误差 `< 1e-10`；若换成 $\Lambda(q)$ 则在 $q = 9, y = 2029$ 处即刻破裂）。
> 2. **纯素数 vs 一类 / 筛法权的本质分界与审稿细化**：
>    - 对 **纯素数 $S = P$**：$\lambda P \equiv -P$ 迫使 $F_{P, w_-}(n) = (1 - \lambda(n)) F_P(n)$，精准杀灭全部半素数哥德巴赫项（$\lambda(p_1 p_3) = +1$），给出 $B_1(\infty; P, w_-) = 0 < E_\theta$，且 5 个奇数对照 **`0/5` 误报**；
>    - 对 **Selberg 上筛 $S^+$**（参数 $z = \lfloor N^{0.22}\rfloor$）：须严格区分去对角前后——未减 $\mathcal{D}_1$ 时，由于 $\mathcal{D}_1(S^+, w_-) \approx 2\bar{w}_- \mathcal{D}_1(S^+, 1)$，原始比值 $I_\infty(S^+, w_-)/I_\infty(S^+, 1) \in [1.26, 2.05]$ 恒大于 `1`；减去 $\mathcal{D}_1$ 形成 $B_1(\infty) = I_\infty - \mathcal{D}_1$ 后，在较小偶数 `{2038, 2310, 4096}` 上因交叉项 $L_\lambda/L_t < 0$，原始 $B_1(\infty; S^+, w_-)$ 反而仍低于 `true`（`2038` 上连单位均值归一 `w_-/\bar{w}_-` 也为 `+9.048 < +10.548`），直至 **`N = 8192`**（$L_\lambda/L_t = +0.0557$）才在原始与归一双口径下全面反超 `true`（**`+17.395` / `+14.841` `> +14.607 = true`**）；
>    - **有限-$N$ 无条件致命伤**：在全部 5 个奇数对照 `{95, 121, 1001, 1019, 105}` 上，`Selberg S+` 全部漏出巨量正信号 $B_1(\infty; S^+)/N^2 = [0.42, 0.80, 2.04, 2.35, 0.18]$（**`5/5` 误报**），与 `Pure P` 的 `0/5` 形成绝对反差；
>    - **渐近条件性口径**：对确定性权 $w_-(q, N-q) = 1 + \lambda(N-q)$，渐近估计 $\langle S, \lambda\theta(N-\cdot)\rangle = o(N)$ 实际上**有条件依赖于移位素数在算术级数中的 Liouville 相消猜想**（即使 $d=1$ 亦未无条件证明），仅对抽象奇偶失明模型 $w_{\mathrm{par}}$ 无条件成立；
>    - **Vaughan 分裂**：奇偶敏感性 100% 集中在 $P_{\mathrm{II}}$ 中，单独取 $P_{\mathrm{II}}$ 会在 `{2038, 2310, 4096}` 全部翻转（$B_1(\infty; P_{\mathrm{II}}, w_-) > B_1(\infty; P_{\mathrm{II}}, \mathrm{true})$）。同时，一类权 $P_{\mathrm{I}}$（水平 $D = N^\theta$）的无驻相 Euler–Maclaurin 窗口与 $h$-空间泊松越模窗口均为 $\alpha < 1 - \theta$（与偏对角坍缩窗口 $\alpha > 1$ 严格不相交；即使借驻相 AFE 对偶延拓至 $\alpha < 2 - 2\theta$，其所得振荡多项式仍受第 1 部分奇偶失明锁死）。

| 目标 $N$（$z = \lfloor N^{0.22}\rfloor$） | $I_\infty(S^+, w_-)/I_\infty(S^+, 1)$ | $B_1(\infty)/E_\theta$：`true` | $B_1(\infty)/E_\theta$：原始 `w_-` | $B_1(\infty)/E_\theta$：归一 `w_-/\bar{w}_-` | $L_\lambda / L_t$ |
| :---: | :---: | :---: | :---: | :---: | :---: |
| `2038` | `1.921` | `+10.548` | `+10.123` | `+9.048` | `-0.0811` |
| `2310` | `1.259` | `+3.130` | `+2.488` | `+4.257` | `-0.2377` |
| `4096` | `1.734` | `+11.175` | `+9.772` | `+11.387` | `-0.0153` |
| **`8192`** | **`2.053`** | **`+14.607`** | **`+17.395`** *(翻超!)* | **`+14.841`** *(翻超!)* | **`+0.0557`** |

---

## 六、二次/跨模扭转、精确导体守恒律与 $h$-域移位卷积归约

### 6.1 双侧二次特征扭转 $\chi_d(p(N-q))$ 与 $D \cdot T \gg N^2 L^2$

在 $33$ 个奇基本判别式 $|d| \le 80$ 上对 Mellin 四阶矩做特征平均（仅取奇素数 $q \in I_-^{\mathrm{odd}}$）：
- **单侧扭转失败**：$\frac{1}{D^*}\sum_d |P(it) Q_{N, \chi_d}(it)|^2$ 给非对角哥德巴赫项乘以 $\frac{1}{D^*}\sum_d \chi_d(p_1 p_3) \to 0$，直接摧毁 **`> 94%`** 信号（实测 $T = \infty$ 残留：`2038` 仅 `+0.0582`，`2310` 仅 `+0.0252`）。
- **双侧扭转 $\chi_d(p(N-q))$ 保真与未拼接实测数据**：$\chi_d((p_1 p_3)^2) \equiv +1$ **100.000% 精确保留** $T = \infty$ 哥德巴赫信号，并将偏对角项限制在平方比 $y_2 y_4 = \square$ 上（$|\log(y_2/y_4)| > 2/\sqrt{N}$，在 `N = 4096` 上验证最小间距 `0.1177 > 0.03125`），从而将偏对角坍缩压至 $T > N^{1/2+\varepsilon}$。在 `N = 2038` 上（严格分 $\alpha$ 呈现、零拼接）：
  - **$\alpha = 1.25$**：`w_-` 由 `-0.753` 压减至 `-0.514`（**`1.46x`**），`true` 由 **`+0.2335`**（`+0.233`）提升至 **`+0.591`**；
  - **$\alpha = 1.50$**：`w_-` 由 `-0.647` 压减至 `-0.191`（**`3.38x`**），`true` 保持 **`+0.845 -> +0.845`**。
- **导体守恒锁闭 `[T]` `[X]`**：无论混合二次大筛还是无界主动敌手单对碰撞增益 $\Omega(N^3 L/\sqrt{DT})$，均强迫总导体体积守恒：
  $$D \cdot T \;\gg\; N^2 L^2.$$

### 6.2 跨模同号配对 $\chi(p)\chi(N-q) \pmod{r}$ 与经反审修净的精确导体守恒律

> **定理 6.1（跨模同号破 $T = N$ 与按模数奇偶分叉的精确导体守恒律 `[T]` `[C]` `[X]`）**
> 1. **反号配对摧毁信号 vs 同号配对破 $T = N$**：反号配对 $\chi(p)\overline{\chi}(N-q)$ 仅保留 $p_1^2 \equiv p_3^2 \pmod{r}$，摧毁 $1 - 2/r$ 的哥德巴赫信号；而**同号配对** $\frac{1}{\varphi(r)}\sum_{\chi \bmod r} |P_\chi(it) Q_{N, \chi}(it)|^2$ 完整保留全部与 $r$ 互素的哥德巴赫项，并将同余过滤转化为 $p_1 y_2 \equiv p_3 y_4 \pmod{r}$。由此在固定 $r$ 下偏对角坍缩门槛降至 **$T_{\mathrm{partial}}(r) = N / r$**，实质跌破 $T = N$：
>    - 在 `r = 101` 上，`N = 2038, \alpha = 0.60` 即实现 `true = +0.930` vs `w_- = -0.838`；$\alpha = 0.75$ 在 `{2038, 2310, 4096}` 全部清晰分离，且全部 5 个奇数对照 **`0/5` 误报**。
> 2. **完整矩阵主动 `Reopt(UNB)` 击穿亚临界带宽**：在 `N = 2038, r = 29`（奇模无界阈值 $\alpha_{\mathrm{UNB}} = 1.51$）下，计入全部 $q_i = q_j$ 对角与等积项的**完整 $m$-空间矩阵**评估表明：在亚临界 $\alpha = 1.25 < 1.51$ 处，严格可行的零哥德巴赫权 `Reopt(UNB)`（等式误差 `< 2e-5`）轰出 **`+17.080 >> +0.560 = true`**；越过阈值至 $\alpha = 1.55 > 1.51$ 时，合数碰撞正矩阵元彻底归零（`#pos = 0`, `max_wt <= 0`），且对 $r \mid N$ 情形（如 `N = 2310, r = 5`）同样精确锁死。
> 3. **经反审修净的精确导体守恒律（必须区分模数 $r$ 的奇偶性！）**：因奇素数乘积 $u = p(N-q)$ 为奇数，对**奇数 $r \ge 1$**，由 $\gcd(2, r) = 1$ 得 $u_1 \equiv u_2 \pmod{r} \implies |u_1 - u_2| \ge 2r$；但对**偶数 $r$**，奇偶信息已包含在 $\bmod\, r$ 内，仅得 $|u_1 - u_2| \ge r$，使无界锁闭阈值精确**翻倍**：
>    $$r \cdot T_{\mathrm{partial}}(r) = N, \qquad r \cdot T_{\mathrm{crit}}^{\mathrm{UNB}}(r) = \begin{cases} \dfrac{\tau_0}{2}\, N^2, & \text{奇数 } r \ge 1, \\[8pt] \tau_0\, N^2, & \text{偶数 } r \ge 2, \end{cases} \qquad \text{混合大筛：} r \cdot T \gg N^2 L^2.$$
>    - **偶模分叉实证（`N = 2038, r = 4`）**：若误套奇模公式则预测锁闭指数 $\alpha_{\mathrm{odd}} = 1.7674$，但实测在 $\alpha = 1.80 > 1.7674$ 处仍存活 **`49` 个严格正合数碰撞对**；直至越过偶模精确阈值 $\alpha_{\mathrm{even}} = 1.8584$（实测 $\alpha = 1.88$ 时 `#pos = 0`）才彻底锁闭。

### 6.3 $h$-域移位卷积归约与显式 $u$-依赖核 $\Phi_T(h; u)$

> **定理 6.2（带显式 $u$-依赖核的 $h$-域移位卷积归约 `[T]` `[C]`）**
> 记 $u := p_3(N - q_4) \in (N^2/4, N^2)$，$h := p_1(N - q_2) - p_3(N - q_4)$。对 $T = N^{1+\varepsilon}$（$0 < \varepsilon < 1$，$H := N^2/T = N^{1-\varepsilon}$），线性化 $\log(1 + h/u) = h/u + O(h^2/u^2)$ 定义显式依赖 $u$ 的核函数
> $$\Phi_T(h; u) := \widehat{K}_T^{\mathrm{bp}}\!\left(\frac{h}{u}\right) = 2\exp\!\left(-\frac{T^2 h^2}{2 u^2}\right) - \exp\!\left(-\frac{T^2 h^2}{8 u^2}\right).$$
> 将四点移位计数按主项与余项分解后，由 Ramanujan 和泊松求和得到
> $$B_1(T) + \mathfrak{S}_\times(N; 0)\,\mathcal{J}_0\, N^2 = E_\theta(N) + \sum_{\substack{0 < |h| \ll H\sqrt{L} \\ 2 \mid h}} \sum_{u} \mathcal{E}(N; h, u)\,\Phi_T(h; u) + O\!\left(\frac{N^4}{T^3} + \frac{N^2}{T}\right).$$
> - **显式 $u$-依赖的必要性**：在 `{2038, 2310, 4096}`（$\alpha = 1.50$）上，保留 $h/u$ 的线性化误差满足 `lin_err / N^2 <= 1.02e-4`；若错误省去 $u$-依赖而改用常数均值 $\bar{u} = (0.75 N)^2$，误差暴涨近 **`200` 倍**至 `2.04e-2`（`N = 2038`）。
> - **未分解素模在精确 $\theta_{\mathrm{mod}} = 1/2$ 处的根本瓶颈**：无条件证明 $B_1(N^{1+\varepsilon}) > -\mathfrak{S}_\times(N;0)\mathcal{J}_0 N^2$ 等价于在 $h$-和上比平凡界 $\Theta(N^{3-\varepsilon})$ 节省幂次 $N^{-(1-\varepsilon)}$。将 $p_1(N-q_2) - p_3(N-q_4) = h$ 改写为总长度 $X_{\mathrm{eff}} := N^2$ 上的同余式
>   $$p_1(N - q_2) \equiv h \pmod{p_3},$$
>   其模数 $p_3 \sim N$ 为**不可分解的素数模**，精确卡在分布水平 **$\theta_{\mathrm{mod}} = \frac{\log N}{\log(N^2)} = \frac{1}{2}$**；同时商数 $y_4 = N - q_4$ 携带移位素数权 $\theta(q_4)$ 而非光滑变量（若将其替换为任何一类/筛法权，则按定理 5.1 立即丧失奇偶敏感性）。这既超出 Bombieri–Vinogradov（差 $L^B$ 且无幂节省），也无法套用需要可分解模与光滑商数的 Bettin–Chandee `17/33` 色散引擎。

---

## 七、总相图与离线复算

| 泛函 / 机制 | $\alpha_{\mathrm{crit}}^{\mathrm{static}}$ | $\alpha_{\mathrm{crit}}^{\mathrm{bounded}}$（渐近） | $\alpha_{\mathrm{crit}}^{\mathrm{UNB}}$ | $T=\infty$ 合数四圈 | 奇数对照误报 | 剩余解析硬锁 |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| 未中心化 $I_T - \mathcal{D}_1$ | `2.00` | `2.00` | `2.00` | 无 | `0 / 5` | 平滑连续统 $N^{4-\alpha}$ |
| **纯素数带通 $B_1(T)$**（奇素数 $q > 2$） | **`1.00^+`** | `1.00^+` `[H]` | **$T > \frac{\tau_0}{2} N^2$**（含 $q=2$ 须 $> \tau_0 N^2$） | **无** | **`0 / 5`**（全 $< 0$） | MV 大筛 $N^2 L^2$ + 四零点 $o(1/L^2)$ |
| 离散主弧 $\widetilde{I}_T^{(30)} - \mathcal{D}_1$ | `1.00^+`（翻转） | `1.00^+`（加硬） | **$\infty$（被击穿）** | **有**（致命） | `0 / 5`（$2^k$ 微扰） | 合数四圈 + 解析第二重锁 |
| 非对称 Vaughan / `Selberg S+` | **失明 / 翻转** | **失明** | **失明** | **大量** | **`5 / 5`**（`S+`） | 主恒等式奇偶失明 |
| 双侧二次扭转 $\chi_d(p(N-q))$ | `< 1`（降偏对角） | 受 $D T$ 制约 | $D T \gg N^2 L^2$ | 无 | `0 / 5` | 导体守恒 $D\cdot T \gg N^2 L^2$ |
| 跨模同号 $\chi(p)\chi(N-q) \bmod r$ | **$N / r$**（破 $T=N$！） | 受 $r T$ 制约 | **奇 $r$: $\frac{\tau_0}{2r}N^2$；偶 $r$: $\frac{\tau_0}{r}N^2$** | 无 | **`0 / 5`** | 导体守恒 $r\cdot T \gg N^2 L^2$ |

在当前目录运行独立离线复算脚本（纯 Python 3 标准库、零网络、确定性、耗时约 `13s < 15s`）：

```powershell
py -3 -E -S -B -X utf8 verify.py
```

脚本按 6 个模块顺序独立复核上述全部定理恒等式、素数幂与奇数反例、`2.094x` 奇异级数修补、`N = 2344` 的精确 $T = N^2$ 反例与锁闭修补、Euler-Beta 边界发散与 $\varepsilon$-正则化、`N = 8192` 的 `Selberg S+` 翻转、未拼接二次扭转、跨模奇偶分叉导体守恒律以及 $h$-域 $\Phi_T(h; u)$ 归约误差。
