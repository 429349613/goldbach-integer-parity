# `SV-91` §3.3 的 $\mathrm{GL}(1)$-GRH 锐相变可见壳定理与 `IP-41` $(q, 2q)$ 双生精准秩-1 投影及受限重排剖析

> **未编号补充稿** · lXiaoSel1 · 2026-12-27　可见壳只在条带冻结与所列假设下讨论。另见总账 SV-101 的高导子结论。
>
> 正文的审稿批次、结论标签与旧版耗时沿用作者记录。[有限复算](../tools/spectral/check_lxiaosel1_w10_2_conductor_shell_wall.py)只覆盖脚本列明的检查，逐偶数 1+1 和筛法奇偶障碍仍未解决。
>
> 在仓库根执行 `python -E -S -B -X utf8 tools/spectral/check_lxiaosel1_w10_2_conductor_shell_wall.py`。

> **奇偶与证据边界声明（Brutal Honesty Declaration）**：
> 1. **未证明固定偶数二元哥德巴赫猜想（`1+1`）**；
> 2. **未打破 Selberg 逐偶数筛法奇偶壁垒 $w_- = 1 - \lambda \otimes \lambda$**（奇偶消除率仍为 `0%`）；
> 3. **未无条件、也未在 $\mathrm{GL}(1)$-GRH 下消去超顶层高导子暗物质相位和**（$q_\chi > N\exp(-C(\log\log N)^2/\log\log\log N)$，或更简 $O(1)$-矩门槛 $q_\chi > N\exp(-A(\log\log N)^2)$，或有界除数目标上的 $q_\chi > N/(\log N)^B$）；
> 4. **已彻底撤回原稿中“对一切单条纵向零点谱泛函的普遍不可能定理”**（`CATCH-W10-2-1`）：在 GRH 下，单条 $L(s,\chi)$ 的完整零点纵坐标多重集 $\{\gamma_\chi\}$（计重数）通过 Hadamard 公式实际上**可以恢复**特征奇偶 $\mathfrak a \in \{0,1\}$；本文第二部分仅证明严格受限的 **1-点对角假阳性定理** 与 **独立奇偶盲重排 / 等奇偶条件均值与等标量核分解定理**；
> 5. 本报告全部结论严格区分证据级别：`[PROVED UNCONDITIONAL]`、`[CONDITIONAL ON RH]`、`[CONDITIONAL ON GL(1)-GRH]`、`[CONDITIONAL ON HARDY-LITTLEWOOD]`、`[CONDITIONAL ON GL(1)-GRH + HARDY-LITTLEWOOD]` 或 `[EMPIRICAL]`。

> **状态与继承基线界定（Candidate Package · Inherited Foundations vs Incremental Delta）**：
> - **状态**：**Candidate package prepared for independent Codex sign-off**（候选归档包，待独立 Codex 复核签收；未自授最终签收结论）。
> - **继承的上游基线（`429349613/goldbach-integer-parity`，固定提交 `a1f9df0dd8c649b667e6598d215b0635cfedf872`，主库账本记录 365–366）**：
>   - 继承自 `SV-91`（含 `FRONTIER.md` 归一化 $H_N = C(N)N/\log^2 N$ 及已形式化 RH / Dirichlet GRH 零点位置输入 `LFunction_ne_zero_of_half_lt_re`）：依赖 $\gamma = \log p_1/\log N$ 的筛权与筛水平定义、$U_1$ 的特征展开、$\log^8$ 逐点估计，以及 `SV-91/README.md` 援引的采样基准 $477/800 \implies 1123/1600$（纯 Tier I 在 $u = 2/5$ 采样）与 $213/352 \implies 491/704$（可选 `SV-86` $\mathcal M_6$ 采样）；而在锁定 `SV-91/verify.py`（L305–323, 329–334）的连续曲线上，真实连续最大值分别为纯 Tier I 的 $153/256$（取于 $u = 103/256$，未含裕度可见天花板 $359/512$，较采样点 $477/800$ 高 $9/6400$）与条件 $\mathcal M_6$ 的 $313/512$（取于 $u = 199/512$，未含裕度可见天花板 $711/1024$，较采样点 $213/352$ 高 $35/5632$）；
>   - 继承自 `IP-41`（及其配套谱脚本）：$(q, 2q)$ 能量恒等式、偶/奇均值比较、非主特征恒等式以及特殊值公式 $C_{\mathrm{odd}}(\chi) = (1 - 2\chi(2))L(0, \chi)$。
> - **本工作（Wave10-W2 v5）的增量贡献**：
>   - **Part I 增量**：条带冻结对象 $U_1^{\mathrm{strip}}(N)$ 及其合格素数二进条带划分；Cauchy–Schwarz + Parseval + 初等 $\tau_4$ 解耦非主壳对 $\theta_{\max}$ 的依赖；单 Perron 矩形/半方格拆分与精确半整数截断（省 $(\log N)^5$）；精确余导子测度 $\mathbb P_N(D=d)=\varphi^*(d)/\varphi(N)$ 的 $O(1)$-矩界与锐相变开侧临界常数 $C_* = K = 15$（严分对数矩 $\log\mathbb E_N[M^{t_N}]$ 与未取对数矩）；$N=2^k, D=N-1$ 锐边界反例（无条件 $X=1$ 障碍 + $\mathrm{GL}(1)$-GRH 下延伸至三个增长截断）及 $D=\lfloor N/\log^{12} N\rfloor$ 非必要性例（含取整余项 $O(\log^{11} N/N)$ 与 $N=2^{68}$ 见证）；修正 `SV-91/verify.py` 奇数步 `p^2` 为标准线性筛 `d_prev * p^3 <= D`；确立素数阶乘奇异级数亏空精确常数 $e^{\gamma_E} N/\log N$；
>   - **Part II 增量**：显式 $(S_\Lambda^{\mathrm{odd}}, D_\Lambda^{\mathrm{odd}}, E_2)$ 支撑分解与完整 $q$ 上的 $E_2$ 修正 $\langle E_2, C_{\mathrm{odd}}\rangle_{\mathrm{odd}} = -\frac{1}{2}E_0$（含 $q=11, k=1$ 素幂项检验）；$\mathcal H_{\mathrm{odd}}$ 中的秩-1 $C_{\mathrm{odd}}$ 显式正交投影与加权互素正性门槛 $\rho_\perp(q) < \Theta_{\mathrm{cop}}(q)$（严格分离无条件恒等式与 RH/HL 渐近）；Hadamard 奇偶可恢复观察（撤回普遍谱禁令）；严格限定的 1-点对角和（$-(\log 2)\alpha q + O(\log^2 q)$、平方总体误差 $O(q^{1/2}\log^4 q)$、精确区分 $2\mathop{\mathrm{Re}}\nolimits(L'/L)$ 与 $\mathop{\mathrm{Re}}\nolimits(L'/L)$ 以及 GRH 下精确无号均值 $\log(q/\pi)+\frac{1}{2}(\psi(1/2)+\psi(1))+O(\log^2 q/q)$ 与双侧 $|s/u|=\Theta(1/\log q)$ 比值）与无条件奇偶盲重排 / 等奇偶条件均值线性分解定理（明确 $K\neq 0$ 商条件与随机 $\mathbb E[s]/\mathbb E[u]$ vs $\mathbb E[s/u]$ 区分）。
> - **离线复算**：纯 Python 3.12 标准库脚本 [check_lxiaosel1_w10_2_conductor_shell_wall.py](../tools/spectral/check_lxiaosel1_w10_2_conductor_shell_wall.py)（`python -E -S -B -X utf8 tools/spectral/check_lxiaosel1_w10_2_conductor_shell_wall.py`，实测 wall `< 2.0 s`，stdout `< 10 KB`，stderr `0 bytes`，`EXIT 0`）。本版已逐条关闭 Codex 原始全部 13 条审查捕获（`CATCH-W10-2-1..13`）、Batch-1 Sign-Off 全部 6 条（`M1..M6`）、Batch-3 Sign-Off 全部 4 条（`B3-1..B3-4`，其中 `B3-3` 经 `B5-1` 100% 补齐）、Batch-5 Sign-Off 全部 4 条 MINOR（`B5-1..B5-4`）、Batch-8 Sign-Off 全部 3 条 MINOR（`B8-1..B8-3`，其中 `B8-2` 经 `B10-2` 100% 补齐）及 Batch-10 Sign-Off 全部 2 条 MINOR（`B10-1`, `B10-2`）。

---

## `SKILL.md` 三问准入门槛（3-Question Gate）

1. **① 要越过哪一步？**
   - **Part I（升级 `SV-91` §3.3）**：对按二进条带冻结参数的审计对象 $U_1^{\mathrm{strip}}(N)$，在**一致筛水平间隙 $D_{1,j} \le N^{1-\eta}$（固定常数 $\eta > 0$ 与 $N$ 无关，足以令式 (1.1) 给出一致幂次节省）**下——对锁定 `SV-91/verify.py` 的**连续曲线**而言，纯 Tier I 上包络 $\min(1-u, 2/3, 57/160 + 3u/5)$ 的真实连续峰值为 $\theta_{\max} = 153/256$（取于 $u = 103/256$，一致间隙 $\eta = 103/256$，未含裕度可见天花板 $N^{359/512 - \delta} = N^{0.701171875 - \delta}$），可选条件 `SV-86` $\mathcal M_6$ 曲线的真实连续峰值为 $\theta_{\max} = 313/512$（取于 $u = 199/512$，一致间隙 $\eta = 199/512$，未含裕度可见天花板 $N^{711/1024 - \delta} = N^{0.6943359375 - \delta}$）；而 `SV-91/README.md` 援引的两处较小**采样基准**分别为 $477/800$（$u = 2/5$，间隙 $323/800$，天花板 $N^{1123/1600 - \delta} = N^{0.701875 - \delta}$，低于连续峰值 $9/6400$）与 $213/352$（间隙 $139/352$，天花板 $N^{491/704 - \delta} = N^{0.697443 - \delta}$，低于连续峰值 $35/5632$）——越过 `SV-91` 式 (56) 在已形式化 $\mathrm{GL}(1)$-GRH 下仅覆盖至 $q_\chi \le N^{1 - \theta_1(\gamma)/2 - \delta}$ 的可见导子门槛，将全部灰色地带压至 $o(H_N)$，把 $U_1^{\mathrm{strip}}(N)$ 的全部质量（**模 $o(H_N)$**）钉死在超顶层余导子壳：
     - 简明 $O(1)$-矩门槛：$X_{\mathrm{univ}}(N) = N\exp(-A(\log\log N)^2)$（任意 $A > 15$）；
     - **精确计数相变门槛**：$X_{\mathrm{sharp}}(N) = N\exp\!\bigl(-C\frac{(\log\log N)^2}{\log\log\log N}\bigr)$（基础证明 $C > 30$，经初等对称和开侧临界定理优化后任意 $C > 15$），并配以素数阶乘上匹配量级的下界，锁定全部计数/Cauchy–Schwarz 上界的精确相变尺度与临界常数 $C_* = K$；
     - 有界除数目标 $\tau(N) \le (\log N)^C$：直达纯多对数门槛 $X = N/(\log N)^B$（任意 $B > 15 + C$）。
   - **Part II（升级 `IP-41` §一）**：越过 `IP-41` 对 $(q, 2q)$ 双生仅做定性相位瓦解描述的阶段，建立精确代数分解（含全 $q$ 的 $E_2$ 修正与 $q = 11$ 的 $k=1$ 素幂项检验）、$\mathcal H_{\mathrm{odd}}$ 中的秩-1 $C_{\mathrm{odd}}(\chi)$ 精确正交投影定理（严格剥离无条件恒等式与条件于 RH/HL 的渐近式），以及严格限定的 **1-点对角和假阳性定理** 与 **独立奇偶盲重排 / 等奇偶条件均值与等标量核分解定理**（同时明确记录 Hadamard 奇偶可恢复反例及同一核公式 $1/(\frac{1}{4}+\gamma^2)$ 在 GRH 下具精确无号均值 $\log(q/\pi)+\frac{1}{2}(\psi(1/2)+\psi(1))+O(\log^2 q/q)$ 与双侧 $|s/u| = \Theta(1/\log q)$ 压制比而非 $O(1/q)$ 的对照，不越界声称普遍纵向谱不可能）。

2. **② 靠什么改变？**
   - **Part I 的三项结构性工具**：
     1. 诊断 `SV-91` 式 (56) 的 $X N^{\theta_1/2+\varepsilon}$ 项源于对非主特征滥用 $L^\infty \times L^\infty$ 逐点界，改用 **Cauchy–Schwarz + $(\mathbb Z/N\mathbb Z)^\times$ 精确 Parseval + 3 行初等 $\tau_4$ 上界**，彻底消除非主壳对 $\theta_1(\gamma)$ 的依赖，得到 $N \sqrt{M_N(X)/\varphi(N)}(\log N)^{11/2}$；同时精确界定固定一致间隙 $\eta > 0$ 的作用——它**足以令式 (1.1) 产生一致幂次节省**（而仅靠逐点 $\theta_{\max}(N) < 1$ 不足以推出一致 $o(H_N)$，以 $N = 2^k, D = N-1$ 锐边界反例无条件证伪 $X=1$ 处的一致 $o(H_N)$、并在 $\mathrm{GL}(1)$-GRH 下延伸至定理 1(B) 的三个增长截断；同时以 $D = \lfloor N/\log^{12} N\rfloor$ 说明固定 $\eta > 0$ 对个别族并非严格必要）；
     2. 用**矩形 + 对称半方格分解**配**精确半整数 Perron 截断** $X_+ = \lfloor N_+\rfloor + \frac{1}{2}$、$X_- = \lceil N_-\rceil - \frac{1}{2}$ 与零点/原点双避让高度 $U \in [N^2 + \frac{1}{2}, N^2 + 1]$，将双 Perron 简化为单 Perron 解耦，在 $\mathrm{GL}(1)$-GRH 下一致证出 $|\widetilde g_{\mathrm{semi},j}(\bar\chi)| \ll N^{1/2}(\log N)^3$（净省 $(\log N)^5$）；
     3. 在精确余导子概率测度 $\mathbb P_N(D=d) := \varphi^*(d)/\varphi(N)$ 下利用素幂赋值 $E_p = v_p(M)$ 相互独立性：在 $\sigma_N = \min(1/4, 1/\ell)$（$\ell = \log\log N$）处证出 $\mathbb E_N[M^{\sigma_N}] = O(1)$，在 $t_N = \frac{\log\ell}{2\ell}$ 处对**对数矩**借割线不等式证出 $\log\mathbb E_N[M^{t_N}] \le \sqrt{\ell} + O(1)$（且在 $\log p = (1-\delta)\ell$ 处拆分得 $\log\mathbb E_N[M^{t_N}] = o(\sqrt{\ell})$；注意未取对数的期望 $\mathbb E_N[M^{t_N}]$ 在素数阶乘上对 $\sqrt y < p \le y$ 记 $u_p = (p^{t_N}-1)/(p-1) \to 0$，因 $p^{t_N} \gg \ell^{1/4}$ 且 $\sum_{\sqrt y < p \le y}\frac{1}{p-1}\to\log 2$，故 $\log\mathbb E_N[M^{t_N}] \ge \sum_{\sqrt y < p \le y}\log(1+u_p) \gg \ell^{1/4}$，从而 $\mathbb E_N[M^{t_N}]$ 本身终以 $\exp(\Omega(\ell^{1/4}))$ 速度远超 $\sqrt{\ell}$），并配合素数阶乘上 $\mathop{\mathrm{Bin}}\nolimits(m, 1/y)$ 随机占优与 3 行**初等对称和下界** $\frac{\mu^k}{k!}(1 - \binom{k}{2}b/\mu)\mathbb P(Z=0)$（限定于非空子集 $S \neq \varnothing$；空集时 $\mathbb P(Z_\varnothing = k) = 0$），同时严证顶二进区间的 $\frac{\log 2}{\ell}$ 系数与 $(y^{1-\delta}, y]$ 上的精确开侧临界常数 $C_* = K$。
   - **Part II 的三项结构性工具**：
     1. 将 $(q, 2q)$ 特征和精确拆为 $S_\Lambda^{\mathrm{odd}}$、$D_\Lambda^{\mathrm{odd}}$、$E_2$，证出全部三个对角项及 $E_2\text{--}D_\Lambda^{\mathrm{odd}}$ 交叉项恒等为零，从而 $R_\Lambda^{\mathrm{cop}(2q)}(2q) \equiv -4\mathop{\mathrm{Re}}\nolimits\langle S_\Lambda^{\mathrm{odd}}, D_\Lambda^{\mathrm{odd}}\rangle_{\mathrm{odd}}$；
     2. 在 $\mathcal H_{\mathrm{odd}}$ 中对单向量 $C_{\mathrm{odd}}(\chi)$ 做精确正交投影（同时显式计入 $E_2$ 对完整 $S_\Lambda^{\mathrm{cop}(q)}$ 的修正 $\langle E_2, C_{\mathrm{odd}}\rangle_{\mathrm{odd}} = -\frac{1}{2}E_0$），刻画 $S_\Lambda^{\mathrm{odd}}$ 与 $D_\Lambda^{\mathrm{odd}}$ 的精确反号注入、余项能量恒等式 $\|S_\Lambda^{\perp}\|_{\mathrm{odd}}^2 \equiv \mathcal E_{+,\neq\chi_0}^{\mathrm{lo}}$ 及精确加权互素正性门槛 $\rho_\perp(q) < \Theta_{\mathrm{cop}}(q)$；
     3. 按零点出现次数（计重数、零单纯性假设）展开截断显式公式，通过 $Y = q^2$ 以外的分部求和把 $2\mathop{\mathrm{Re}}\nolimits\frac{L'}{L}(1,\chi)$ 的带号与无号均值误差均严控在 $O(q^{-1}\log^2 q)$，在 $\mathrm{GL}(1)$-GRH 下精确得到 1-点对角和 $-(\log 2)\alpha q + O(\log^2 q)$、无号均值 $\log(q/\pi)+\frac{1}{2}(\psi(1/2)+\psi(1))+O(\log^2 q/q)$（确立双侧 $|s/u| = \Theta(1/\log q)$ 压制比，带号主阶 $-(\log 2)/\log q$）及含平方交叉项的总体 $O(q^{1/2}\log^4 q)$ 误差，同时无条件给出精确奇偶盲重排期望 $B - (V - A_0^2/(q-1))/(q-2)$ 及两奇偶条件均值相等 $\mu_+ = \mu_- = K$ 推出线性恒等式 $s = -K/(q-1),\; (q-2)s = -u$、严格在 $K \neq 0$ 时成立商 $s/u = -1/(q-2)$ 及随机统计量区分 $\mathbb E[s]/\mathbb E[u]$ 与 $\mathbb E[s/u]$ 的精确界限。

3. **③ 怎样判失败？**
   - **Part I 判败标准**：① 若 $f_{1,j}$ 的 $L^2$ 范数含正幂 $D_{1,j}^\alpha$ 致 Parseval 失效；② 若扭转显式公式在 $|t|\le N^2$ 或半整数截断边界（如 $N=124, A_0=2, b=119$）出现错含/漏含或合格素数二进条带划分漏点/重算；③ 若全 25 组实例上的 $\mathbb E_N[M^{\sigma_N}]$ 或 $\log\mathbb E_N[M^{t_N}]/\sqrt{\ell}$ 随 $P_r\#$ 发散、初等对称和下界在 $(y/2,y]$ 或 $(y^{1-\delta},y]$ 违背、$N=2^k$ 移动 $\theta$ 反例偏离精确主项见证值、或 $N=2^{68}$ 取整水平指数见证偏离 $\theta = 1/68$；④ 若标准 Rosser–Iwaniec `d_prev * p^3 <= D` 支撑在证人 `(N=75052, D=537, z=8, n=105)` 上违背上界筛基本不等式；⑤ 若有限尺度变换校验（5 个目标 $N \in \{210, 1000, 2310, 4096, 30030\}$）中 Parseval 相对误差 $> 10^{-8}$ 或三项 Plancherel 绝对误差 `max(err_u1, err_u1wm, err_rlam)` 超出容差（$U_1, U_1^{(w_-)} < 10^{-7}$、$R_\Lambda^{\mathrm{cop}} < 10^{-6}$），或 $U_0$ 主/非主实测分裂偏离精确值（如 $N=4096$ 的 $110 = 151.185546875 - 41.185546875$）。**全部判败条件均未触发。**
   - **Part II 判败标准**：① 若任一代数/投影恒等式（含 $q=11$ 的 $k=1$ 素幂项与全 $q$ 的 $(S_0\mp E_0)^2/(q-1)$ 能量检验）在 $q \in \{11, 101, 251, 509, 1019, 2333, 4001\}$ 上超出断言容差（对角项 $< 10^{-9}$，主恒等式 $< 10^{-8}$，暴力 DFT 及 $L(0,\chi)$ 交叉验证 $< 10^{-10}$）；② 若 $J_0 \neq \log 2$（容差 $10^{-12}$）、Hadamard 奇偶恢复极限偏离 $\mathfrak a$、无条件等奇偶条件均值分解偏离线性恒等式 $s = -K/(q-1),\; (q-2)s = -u$（含 $q=5, K=0$ 零除保护与随机 $(X,Y,Y)$ 见证 $\mathbb E[s]/\mathbb E[u] = -1/3 \neq -31/105 = \mathbb E[s/u]$）、GRH 截断 Hadamard 核 $1/(\frac{1}{4}+\gamma^2)$ 无号均值偏离 $\log(q/\pi)+\frac{1}{2}(\psi(1/2)+\psi(1))$ 超过 $5\log^2 q/q$ 或均值比未能显著超越 $1/(q-2)$，或实际/模型双基线重排公式与 $q=101$ 精确值偏差 $> 10^{-8}$。**全部判败条件均未触发。**

---

## 第一部分：升级 `SV-91` §3.3——$\mathrm{GL}(1)$-GRH 下的锐相变可见壳定理

### 1.1 明确审计对象（条带冻结 $U_1^{\mathrm{strip}}(N)$）与 `SV-91` 诊断

**定义（条带冻结上界双线性对象 $U_1^{\mathrm{strip}}(N)$）**（关闭 `CATCH-W10-2-6`、`M1`、`M5`、`B3-2`、`B5-3`）：
对任意偶数 $N \ge 16$，先注意**两端点 $N^{1/3}$ 与 $N^{1/2}$ 均不可能是素数**（若 $N^{1/3}$ 或 $N^{1/2}$ 为整数，因 $N$ 为偶数且 $N \ge 16$，该整数必为 $\ge 4$ 的偶数，故必为合数；$2^3 = 8 < 16$ 且 $2^2 = 4 < 16$）。因此实区间 $(N^{1/3}, N^{1/2}]$ 与 $[N^{1/3}, N^{1/2})$ 包含**完全相同的合格素数集合**：
$$(N^{1/3}, N^{1/2}] \cap \mathbb P \;=\; [N^{1/3}, N^{1/2}) \cap \mathbb P.$$
令 $J := \lceil \frac{1}{6}\log_2 N\rceil \ll \log N$，递推取实端点 $P_1 := N^{1/3}$、$P_{j+1} := \min(2 P_j, N^{1/2})$（$1 \le j \le J$），则 $J$ 个左开右闭二进条带 $I_j := (P_j, P_{j+1}]$（恒满足 $P_{j+1} \le 2 P_j$）精确无交划分 $(N^{1/3}, N^{1/2}]$，从而**精确无交划分全部合格素数** $\{p \in \mathbb P : N^{1/3} \le p < N^{1/2}\}$。本部分所审计的对象是在每条固定二进条带 $I_j$ 上冻结筛参数 $(D_{1,j}, z_{1,j}, \lambda_{d,j}^+)$ 的双线性之和
$$U_1^{\mathrm{strip}}(N) := \sum_{j=1}^J U_{1,j}(N), \qquad U_{1,j}(N) := \sum_{\substack{b \in [N_-, N_+] \\ (b, N)=1}} g_{\mathrm{semi}, j}(b)\, f_{1,j}(N - b),$$
其中 $[N_-, N_+] = [N L^{-A_0}, N(1 - L^{-A_0})]$（$L = \log N$），且在条带 $j$ 上：
$$f_{1,j}(n) := \mathbf 1_{z_{1,j} < n < N,\, (n,N)=1}\,\lambda(n)\beta_{1,j}^+(n), \qquad \beta_{1,j}^+(n) := \sum_{\substack{d \mid n \\ d \le D_{1,j}}}\lambda_{d,j}^+, \qquad g_{\mathrm{semi}, j}(b) := \mathbf 1_{(b,N)=1,\, b\in[N_-, N_+]}\sum_{\substack{p_1 \in I_j,\, p_2 \ge p_1 \\ p_1 p_2 = b}} 1.$$
这里筛权满足 $\lambda_{d,j}^+$ 支撑在无平方因子整数 $d \le D_{1,j}$ 上且 $|\lambda_{d,j}^+| \le 1$（例如标准线性筛 Rosser–Iwaniec 上界支撑 $\mathcal D_1^+$，或 Iwaniec 可分解筛权的 $O_\varepsilon(1)$ 块之一），记逐点水平指数 $\theta_{\max}(N) := \max_{1\le j\le J} \frac{\log D_{1,j}}{\log N} \in (0, 1)$。
- **一致筛水平间隙条件——充分性而非普遍必要性（关闭 `M1`、`B3-2` & `B5-3`）**：逐点两项估计（定理 1 式 (1.1)）对任意 $D_{1,j} \le N^{\theta_{\max}(N)}$（逐点 $\theta_{\max}(N) < 1$）与任意固定 $\varepsilon > 0$ 均成立。存在**与 $N$ 无关的固定常数 $\eta > 0$** 使族内一切 $N$ 与全部条带 $j$ 一致满足
  $$D_{1,j} \;\le\; N^{1 - \eta} \qquad \bigl(\text{即 } \sup_N \theta_{\max}(N) \le 1 - \eta < 1\bigr),$$
  是**足以令式 (1.1) 通过选定固定 $\varepsilon \in (0, \eta/2)$ 给出一致幂次节省（进而推出全部 $o(H_N)$ 渐近推论）的充分条件**。本文所涉两条具名上游筛水平**连续曲线**均满足该充分条件：锁定 `SV-91/verify.py` 的纯 Tier I 上包络 $\min(1-u, 2/3, 57/160 + 3u/5)$ 连续最大值为 $\theta_{\max} = 153/256 = 0.59765625$（取于 $u = 103/256$，一致间隙 $\eta = 103/256 = 0.40234375 > 0$，未含裕度可见天花板 $359/512$；其 `SV-91/README.md` 在 $u = 2/5$ 的采样基准 $477/800 = 0.59625$ 仅给出较小采样帽及间隙 $323/800$，比连续峰值低 $9/6400$）；可选条件 `SV-86` $\mathcal M_6$ 曲线的连续最大值为 $\theta_{\max} = 313/512 = 0.611328125$（由有效上升支 $153/352 + 5u/11$ 与 $1 - u$ 交于 $u = 199/512$ 取得，一致间隙 $\eta = 199/512 = 0.388671875 > 0$，未含裕度可见天花板 $711/1024$；其 `SV-91/README.md` 采样基准 $213/352 \approx 0.60511$ 仅给出较小采样帽及间隙 $139/352$，比连续峰值低 $35/5632$）。相比之下，**仅凭逐点条件 $\theta_{\max}(N) < 1$ 不足以保证一致 $o(H_N)$**（见 §1.3 注 1 的 $N=2^k, D=N-1$ 反例）。另一方面，固定 $\eta > 0$ **并非对每个具体族都严格必要**：例如在 $N = 2^k$ 上对充分大 $N$ 与各条带一致取 $D = \lfloor N/(\log N)^{12}\rfloor$，其精确水平指数满足大-$N$ 渐近式（关闭 `B5-3`）：
  $$\theta \;=\; \frac{\log\lfloor N/\log^{12} N\rfloor}{\log N} \;=\; 1 - \frac{12\log\log N}{\log N} + O\!\left(\frac{\log^{11} N}{N}\right) \;\longrightarrow\; 1$$
  （注意有限 $N$ 处向下取整引入 $O(\log^{11} N / N)$ 偏移，例如在 $N = 2^{68}$ 处 $N/\log^{12} N \approx 2.4548627735$、$D = 2$，精确指数为 $\theta = 1/68 \approx 0.0147058824 \neq 1 - \frac{12\log\log N}{\log N} \approx 0.0190535644$；而极限 $\theta \to 1$ 与使用 $D \le N/\log^{12} N$ 的主项上界均不受影响）。在同样 RH 输入下，奇整数 Liouville 和满足 $\sum_{m\le x,\, 2\nmid m}\lambda(m) = L(x) + L(x/2) \ll x^{3/4}$，故每条带均有 $|\widetilde f_{1,j}(\chi_0)| \ll N^{3/4}\sum_{d\le D} d^{-3/4} \ll N^{3/4} D^{1/4} \ll N/(\log N)^3$；结合无交条带和 $\sum_{j=1}^J \widetilde g_{\mathrm{semi},j}(\chi_0) \le N$ 与 $\varphi(N) = N/2$，主特征贡献已为 $O(N/(\log N)^3) = o(N/\log^2 N) = o(H_N)$，而非主壳仍由式 (1.1) 在 $\mathrm{GL}(1)$-GRH 下控制。
- **与 `SV-91` §3.2 连续 $\gamma$ 参数的显式衔接边界**：`SV-91` §3.2 给出的是依赖 $\gamma = \log p_1 / \log N$ 的筛水平 $D_1(\gamma)$，并未自行证明 $(D_1, z_1, \lambda_d^+)$ 在整个二进条带内恒定。若上游公式中 $\gamma = \log p_1/\log N$ 在二进条带内部连续变化，则须先通过一项额外上游归约（例如将 $D_1(\gamma)$ 在每个条带内向下取下确界，或进一步细分为 $O((\log N)^{O(1)})$ 条分段冻结子条带并核对条带数对对数幂次的影响）转化为分段冻结对象 $U_1^{\mathrm{strip}}(N)$ 后再套用定理 1。
- **非互素余项保留**：因 $(b, N) = 1 \iff (N - b, N) = 1$，对 $U_{1,j}(N)$ 在 $(\mathbb Z/N\mathbb Z)^\times$ 上的特征展开严格无漏项：
  $$U_{1,j}(N) \;=\; \frac{1}{\varphi(N)}\sum_{\chi \bmod N}\chi(-1)\,\widetilde f_{1,j}(\chi)\,\widetilde g_{\mathrm{semi}, j}(\bar\chi).$$
  对于原始未过滤互素条件的和（允许 $p_1 \mid N$ 或 $p_2 \mid N$），因 $p_1, p_2 \ge N^{1/3}$ 且整除 $N$ 的素因子至多 $\omega(N) \ll \log N$ 个，另一素因子至多 $N^{2/3}$ 个，再乘 $|\beta_{1,j}^+(n)| \le \tau(n) \ll_\varepsilon N^\varepsilon$，该非单位余项保留为 $O_\varepsilon(N^{2/3 + \varepsilon}) = o(H_N)$。

**诊断与主特征项的严格 RH 上界**（关闭 `CATCH-W10-2-5`、`M1`、`B3-2`）：
- **主特征项（$q_\chi = 1$）的纯上界证明** `[CONDITIONAL ON RH]`：
  不作任何关于 $s = 1/2$ 极点留数的逐点双侧渐近、恒定符号或有限 $N$ 交叉点猜测（临界线 $\Re s = 1/2$ 上全部非平凡零点 $\rho = \frac{1}{2} + i\gamma$ 同样产生 $x^{1/2}$ 量级振荡）。仅证明严格上界：由恒等式 $\lambda = \mathbf 1_{\square} * \mu$（素幂处直接核对）得 $L(x) := \sum_{m\le x}\lambda(m) = \sum_{r \le \sqrt x} M(x/r^2)$；在 RH 下对任意固定 $\varepsilon > 0$ 一致有 $M(u) \ll_\varepsilon u^{1/2+\varepsilon}$，故 $|L(x)| \ll_\varepsilon x^{1/2+\varepsilon}$。加入互素约束 $(m, N) = 1$ 等价于 Dirichlet 级数乘以互素修正因子 $\prod_{p\mid N}(1 + p^{-s}) = \sum_{k\mid N}\mu^2(k) k^{-s}$，即
  $$\sum_{\substack{m \le x \\ (m, N)=1}}\lambda(m) \;=\; \sum_{k \mid N}\mu^2(k)\,L(x/k), \qquad \left|\sum_{\substack{m \le x \\ (m, N)=1}}\lambda(m)\right| \;\ll_\varepsilon\; \sum_{k\mid N}\mu^2(k)\left(\frac{x}{k}\right)^{1/2+\varepsilon} \;\le\; \tau(N)\,x^{1/2+\varepsilon} \;\ll_\varepsilon\; N^\varepsilon x^{1/2+\varepsilon}$$
  （利用 $\tau(N) = N^{o(1)}$）。代入条带冻结的 $\widetilde f_{1,j}(\chi_0) = \sum_{d \le D_{1,j},\, (d,N)=1}\lambda_{d,j}^+\lambda(d)\sum_{z_{1,j}/d < m < N/d,\, (m,N)=1}\lambda(m)$ 并对 $d \le D_{1,j} \le N^{\theta_{\max}(N)}$ 求和 $\sum_{d\le D_{1,j}} d^{-1/2} \ll D_{1,j}^{1/2}$，得 $|\widetilde f_{1,j}(\chi_0)| \ll_\varepsilon N^{(1+\theta_{\max}(N))/2 + 2\varepsilon}$。乘以 $|\widetilde g_{\mathrm{semi},j}(\chi_0)| \le N$、除以 $\varphi(N) \gg N/\log\log N$ 并对 $J \ll \log N$ 条带求和（吸收全部对数因子入 $N^\varepsilon$），得**逐点上界**（对任意固定 $\varepsilon > 0$ 成立，隐含常数依赖于 $\varepsilon$、不依赖于 $N$）：
  $$\bigl|U_1^{\mathrm{strip},\,(q_\chi = 1)}(N)\bigr| \;\ll_\varepsilon\; N^{\frac{1+\theta_{\max}(N)}{2}+\varepsilon}.$$
  **一致幂次节省的量词界定（`M1` & `B3-2`）**：因 $\ll_\varepsilon$ 中的常数依赖 $\varepsilon$，绝不允许令 $\varepsilon$ 随 $N$ 变动去追赶 $\theta_{\max}(N) \to 1$。施加固定一致间隙 $D_{1,j} \le N^{1-\eta}$（$\eta > 0$ 固定与 $N$ 无关）**足以**令式 (1.1) 通过选取**固定** $\varepsilon \in (0, \eta/2)$（例如 $\varepsilon = \eta/4$）给出一致幂次节省
  $$\bigl|U_1^{\mathrm{strip},\,(q_\chi = 1)}(N)\bigr| \;\ll_\eta\; N^{1 - \eta/4} \;=\; o(H_N)$$
  （如前所述，固定 $\eta > 0$ 是式 (1.1) 产生一致幂次节省的充分条件，而非每个具体族的必要条件，见 §1.1 的 $D = \lfloor N/(\log N)^{12}\rfloor$ 例）。
  注：对锁定 `SV-91` 连续曲线而言，纯 Tier I 连续峰值 $\theta_{\max} = 153/256 = 0.59765625 < 3/5$（$\eta = 103/256$；README 在 $u = 2/5$ 的采样基准为 $477/800 = 0.59625 < 3/5$，$\eta = 323/800$）；可选条件 `SV-86` $\mathcal M_6$ 连续峰值 $\theta_{\max} = 313/512 = 0.611328125 > 3/5$（$\eta = 199/512$；README 采样基准为 $213/352 \approx 0.60511 > 3/5$，$\eta = 139/352$，均已更正原稿误写为 $\le 3/5$）；两者（无论连续曲线峰值或 README 采样帽）均满足固定 $\eta > 0$，故主特征项在 RH 下恒一致为 $o(H_N)$。
- **非主特征项（$1 < q_\chi \le X$）**：`SV-91` 式 (56) 对全部 $M_N(X)$ 个非主特征套用逐点 $L^\infty \times L^\infty$ 界，丢弃了 $(\mathbb Z/N\mathbb Z)^\times$ 上的精确 Parseval 正交性，从而人为产生 $X N^{\theta_1/2+\varepsilon}$ 项。

---

### 1.2 四个基础引理（含精确锐相变与临界常数证明）

#### 引理 1.1（初等 3 行 $L^2$ Parseval 界）`[PROVED UNCONDITIONAL]`
对任意整数 $N \ge 2$ 及任意支撑在无平方因子上且 $|\lambda_{d,j}^+| \le 1$ 的筛权 $\beta_{1,j}^+(n) = \sum_{d\mid n,\, d\le D_{1,j}}\lambda_{d,j}^+$，独立于 $D_{1,j}$ 成立：
$$\frac{1}{\varphi(N)}\sum_{\chi \bmod N}\bigl|\widetilde f_{1,j}(\chi)\bigr|^2 \;=\; \sum_{\substack{1\le n < N \\ (n, N)=1}}\bigl|f_{1,j}(n)\bigr|^2 \;\le\; \sum_{n=1}^N 4^{\omega(n)} \;\le\; \sum_{n=1}^N \tau_4(n) \;\le\; N\,(1 + \log N)^3.$$
（Iwaniec 可分解筛权分 $R(\varepsilon) = O_\varepsilon(1)$ 块，仅多常数因子 $R(\varepsilon)^2$。）

**证明**：第一式为 $(\mathbb Z/N\mathbb Z)^\times$ 精确 Parseval。对每个 $n \ge 1$，至多 $2^{\omega(n)}$ 个无平方因子除数贡献，故 $|f_{1,j}(n)|^2 \le 4^{\omega(n)}$。逐素幂比较 $4^{\omega(p^a)} = 4 \le \binom{a+3}{3} = \tau_4(p^a)$（$a=1$ 等号，$a\ge 2$ 严格大于 4）。对 $k$ 归纳得 $\sum_{n\le N}\tau_k(n) \le N(1+\log N)^{k-1}$，取 $k=4$ 即毕。 $\square$

---

#### 引理 1.2（单 Perron 解耦与非主特征一致界）`[CONDITIONAL ON GL(1)-GRH]`
假设已形式化 $\mathrm{GL}(1)$-GRH（`LFunction_ne_zero_of_half_lt_re`）。对任意偶数 $N \ge 16$、任意非主特征 $\chi \bmod N$（导子 $1 < q_\chi \mid N$）及任意二进条带 $I_j = (P_1, P_2] \subset (N^{1/3}, N^{1/2}]$（$P_2 \le 2 P_1$；因两端点均非素数，$(N^{1/3}, N^{1/2}] \cap \mathbb P = [N^{1/3}, N^{1/2}) \cap \mathbb P$），一致成立：
$$\bigl|\widetilde g_{\mathrm{semi}, j}(\bar\chi)\bigr| \;\ll\; N^{1/2}(\log N)^3.$$

**证明**（关闭 `CATCH-W10-2-7` 与 `M5`）：
1. **无耦合几何拆分**：条件 $p_1 \in (P_1, P_2],\, p_2 \ge p_1$ 无交拆为矩形 $(P_1, P_2]\times(P_2, N_+/P_1]$ 与三角形 $P_1 < p_1 \le p_2 \le P_2$；后者由对称性精确等于 $\frac{1}{2}$ 倍正方形 $(P_1, P_2]^2$ 之和加 $\frac{1}{2}$ 倍对角线 $\sum_{P_1 < p \le P_2,\, p^2 \in [N_-, N_+]} \bar\chi(p^2)$（模长 $\le \frac{1}{2}\pi(\sqrt N) \ll N^{1/2}/\log N$）。
2. **扭转显式公式的一致 GRH 界与零点/原点双避让高度**：设 $\bar\chi^* \bmod q_\chi$ 诱导 $\bar\chi$（$1 < q_\chi \mid N$）。对任意实数 $|t| \le N^2$ 与半整数 $x \in [2, N]$，对 $-\frac{L'}{L}(w + it, \bar\chi^*)$ 在 $\Re w = c_0 = 1 + 1/\log x$ 上取截断高度 **$U \in [N^2 + \frac{1}{2}, N^2 + 1]$** 并左移围道至 $\Re w = -1/4$：
   - **双避让性质**：因 $|t| \le N^2$ 且 $U \ge N^2 + \frac{1}{2}$，上下两条水平边均满足 $|\Im s| = |t \pm U| \ge \frac{1}{2}$，严格避开 $s = 0$ 处的平凡零点/极点；同时由 Riemann–von Mangoldt 局部密度，$L(s, \bar\chi^*)$ 在 $\gamma \in [t+N^2+\frac{1}{2}, t+N^2+1] \cup [t-N^2-1, t-N^2-\frac{1}{2}]$ 内的非平凡零点总数为 $O(\log N)$，故由鸽巢原理存在 $U \in [N^2+\frac{1}{2}, N^2+1]$ 使**上下两条水平边 $t \pm U$ 同时距全部非平凡零点 $\gg 1/\log N$**。
   - 于是 Perron 截断误差 $O(x(\log x)^2/U) = O((\log N)^2/N)$；水平边由 $|\frac{L'}{L}(\sigma+i(t\pm U),\bar\chi^*)| \ll (\log N)^2$ 贡献 $O((\log N)^2/N)$；左竖直线 $\Re w = -1/4$ 距 $\Re s = 1/2$ 至少 $3/4$、距 $s = 0$ 至少 $1/4$，贡献 $O(x^{-1/4}(\log N)^2)$；$w = 0$ 与（偶特征时）$w = -it$ 极点合并残数在 $|t| \ge 1/8$ 与 $|t| < 1/8$ 均一致为 $O(\log N)$；非平凡零点留数和在 GRH 下由单位区间计数 $O(\log(q_\chi(|T|+2)))$ 给出 $O(x^{1/2}(\log N)^2)$；非本原删素因子 $p\mid N, p\nmid q_\chi$ 为加性误差，至多 $\omega(N)\log x \ll (\log N)^2$。
   - 故 $A(x;t) := \sum_{n < x}\Lambda(n)\bar\chi(n)n^{-it}$ 一致满足 $|A(x;t)| \ll x^{1/2}(\log N)^2$（$|t|\le N^2,\, 2\le x\le N$）。以**实值单调权** $x^{-c}/\log x$（$c = 1/\log N$）在 $[A_r, B_r] \subset [N^{1/3}, N]$ 上分部求和并扣除高次素幂 $O(B_r^{1/2}/\log N)$，得 $|P_r(c+it;\bar\chi)| := |\sum_{A_r < p \le B_r}\bar\chi(p)p^{-c-it}| \ll B_r^{1/2}\log N$。
3. **精确半整数单重 Perron 积分**：对实数端点 $N_-, N_+$，定义**精确半整数截断**
   $$X_+ := \lfloor N_+ \rfloor + \frac{1}{2}, \qquad X_- := \lceil N_- \rceil - \frac{1}{2}.$$
   则任意整数 $b \in [1, N]$ 严格满足 $b \in [N_-, N_+] \iff X_- < b < X_+$（彻底消除原稿 $N_+ + \frac{1}{2}$ 在 $N=124, A_0=2$ 上错纳 $b = 119 = 7\cdot 17 > 118.663\ldots$ 的边界缺陷），且对一切整数 $b \in [1, N]$ 恒有 $|X_\pm - b| \ge \frac{1}{2} \implies |\log(X_\pm/b)| \ge (3N)^{-1}$（对矩形内越界乘积 $b \in (N, 2N]$，因 $b \ge N+1$ 且 $X_+ \le N + \frac{1}{2}$，同样满足 $|X_+ - b| \ge \frac{1}{2}$）。取 $c = 1/\log N,\, T = N^2$，单重 Perron 截断误差逐对为 $O(N/T) = O(N^{-1})$，求和为 $O(1)$；矩形与正方形情形均有 $B_1^{1/2} B_2^{1/2} \le \sqrt{2}\,N^{1/2}$，故
   $$\left|\frac{1}{2\pi i}\int_{c-iT}^{c+iT} X_\pm^s P_1(s;\bar\chi) P_2(s;\bar\chi)\frac{ds}{s}\right| \;\ll\; \int_{-N^2}^{N^2} N^{1/2}(\log N)^2 \frac{dt}{\sqrt{c^2+t^2}} \;\ll\; N^{1/2}(\log N)^3. \qquad \square$$

---

#### 引理 1.3（精确余导子测度、$O(1)$-矩界与 $\exp(\Theta(\ell^2/\log\ell))$ 锐计数相变及临界常数 $C_* = K$ 定理）`[PROVED UNCONDITIONAL]`
对任意正整数 $N \ge 16$，记 $\ell := \log\log N > 1$，在 $N$ 的正因子集上定义精确概率测度 $\mathbb P_N(D=d) := \frac{\varphi^*(d)}{\varphi(N)}$，令余导子随机变量 $M := N/D$，并记 $M_N(X) := \sum_{d\mid N,\, 1 < d \le X}\varphi^*(d) = \varphi(N)\bigl(\mathbb P_N(M \ge N/X) - \frac{1}{\varphi(N)}\bigr)$。则：

1. **素幂独立与逐点上界**：各素幂赋值 $E_p := v_p(M)$ 在 $\mathbb P_N$ 下相互独立，且对一切 $m \mid N$ 恒有 $\frac{\varphi^*(N/m)}{\varphi(N)} \le \frac{1}{\varphi(m)}$。
2. **简明 $O(1)$-矩界（关闭 `CATCH-W10-2-9`）**：令 $\sigma_N := \min\!\bigl(\frac{1}{4}, \frac{1}{\ell}\bigr)$（当且仅当 **$N \ge \exp(\exp 4) \approx 5.1484 \times 10^{23}$** 时切换至 $1/\ell$）。存在绝对有限常数 $C_0 < \infty$，使对一切整数 $N \ge 16$ 一致成立 $\mathbb E_N[M^{\sigma_N}] \le C_0$，故对一切 $X \in [1, N]$：
   $$\frac{M_N(X)}{\varphi(N)} \;\le\; \mathbb P_N\!\left(M \ge \frac{N}{X}\right) \;\le\; C_0\left(\frac{X}{N}\right)^{\sigma_N}.$$
   （特殊族：① 若 $\tau(N) \le (\log N)^C$，则 $\frac{M_N(X)}{\varphi(N)} \le \frac{X\tau(N)}{\varphi(N)} \ll \frac{X}{N}(\log N)^C\log\log N$；② 若 $N = 2^k$，直接有 $\frac{M_{2^k}(X)}{\varphi(2^k)} \le \frac{X}{N}$。）
3. **锐计数相变上界（关闭 `CATCH-W10-2-8`、`M4` 与 `B5-4`）**：
   - **基础全 $N$ 指数 $t_N := \frac{\log\ell}{2\ell}$**（恒有 $0 < t_N \le \frac{1}{2e} < \frac{1}{4}$）：对一切 $N \ge 16$ 一致成立 $\log\mathbb E_N[M^{t_N}] \le \sqrt{\ell} + O(1)$，且实际为 **$o(\sqrt{\ell})$**（$\ell \to \infty$）。由此对任意目标衰减指数 $K > 0$ 与任意 **$C > 2K$**，在 $X = N\exp\!\bigl(-C\frac{\ell^2}{\log\ell}\bigr)$ 处有
     $$\frac{M_N(X)}{\varphi(N)} \;\le\; \exp\!\left(-\frac{C}{2}\ell + o(\sqrt{\ell})\right) \;=\; o\!\bigl((\log N)^{-K}\bigr).$$
   - **开侧最优上界（任意 $C > K$）**：对任意固定 $\delta \in (0, 1)$ 与充分大 $N$（使 $t_\delta := (1-\delta)\frac{\log\ell}{\ell} \le \frac{1}{4}$），成立 $\log\mathbb E_N[M^{t_\delta}] \le \ell^{1-\delta} + O(1)$；取足够小的 $\delta > 0$ 使 $(1-\delta)C > K$，即得对**任意 $C > K$** 均有 $\frac{M_N(X)}{\varphi(N)} = o((\log N)^{-K})$。
4. **素数阶乘匹配下界与精确临界常数 $C_* = K$——全部计数/Cauchy–Schwarz 界的精确相变障碍（关闭 `CATCH-W10-2-8` 与 `M4`）**：
   *作用域声明*：本项刻画的是对非主可见壳密度 $\frac{M_N(X)}{\varphi(N)}$ 的任何**计数 / Cauchy–Schwarz 上界**之精确极限；带号特征和在超顶壳以下的相消仍然开放。
   在素数阶乘 $N = P_r\# = \prod_{p\le y} p$（$y \sim \log N = e^\ell$）上，对任意奇素数子集 $S \subseteq \{p \le y : p \ge 3\}$，记 $Z_S := \sum_{p\in S}\mathbf 1_{p\mid M}$（独立 Bernoulli($q_p$)，$q_p = \frac{1}{p-1}$），$\mu_S := \sum_{p\in S} q_p$；当 $S \neq \varnothing$ 时记 $b_S := \max_{p\in S} q_p > 0$（从而 $\mu_S > 0$）。
   - **通用初等对称和下界（按 $S = \varnothing$ 与 $S \neq \varnothing$ 严格分列，关闭 `B8-1`）**：对任意整数 $k \ge 1$，
     - 若 **$S = \varnothing$**（例如 $N = 30,\, y = 5,\, k = 2$ 时取空子集 $S = \varnothing$，此时 $Z_\varnothing \equiv 0,\, \mu_\varnothing = 0$ 且 $b_\varnothing = \max\varnothing$ 无定义，若强行取 $0$ 则 $b_\varnothing/\mu_\varnothing = 0/0$ 无意义），则精确成立 **$\mathbb P_N(Z_\varnothing = k) = 0$**；
     - 若 **$S \neq \varnothing$**（从而 $\mu_S > 0$ 且 $b_S > 0$），则成立
       $$\mathbb P_N(Z_S = k) \;\ge\; \mathbb P_N(Z_S = 0)\,\frac{\mu_S^k}{k!}\!\left(1 - \binom{k}{2}\frac{b_S}{\mu_S}\right).$$
   - **顶二进区间 $S = (y/2, y]$**：既可由简单二项随机占优 $Z_S \succeq \mathop{\mathrm{Bin}}\nolimits(m, 1/y)$（$m = \pi(y)-\pi(y/2) = \frac{y}{2\ell}(1+o(1))$）立得固定 $k$ 的 $\frac{1}{k!}(\frac{1}{2\ell})^k$ 与增长 $k = \lceil c\ell/\log\ell\rceil$（$0 < c < K/2$）的 $\exp(-(2c+o(1))\ell)$ 下界；亦可由上述初等对称和（配 $\mu_S = \sum_{y/2 < p \le y}\frac{1}{p-1} = \frac{\log 2}{\ell}(1+o(1))$、$b_S = O(y^{-1})$、$\mathbb P_N(Z_S=0) = 1 - o(1)$）严证更紧的固定 $k$ 系数：
     $$\mathbb P_N\bigl(M \ge (y/2)^k\bigr) \;\ge\; (1 - o(1))\frac{1}{k!}\!\left(\frac{\log 2}{\ell}\right)^k,$$
     扣除 $\frac{1}{\varphi(N)}$ 后立即排除一切固定 $C > 0$ 的多对数计数界 $X = N/(\log N)^C$。
   - **开侧最优下界（任意 $0 < c' < K$，确立精确临界常数 $C_* = K$）**：对任意固定 $\delta \in (0, 1)$，取 $S_\delta := \{p \in \mathbb P : y^{1-\delta} < p \le y\}$，则 $\mu_\delta \sim -\log(1-\delta) > 0$、$b_\delta = O(y^{\delta-1})$ 且 $\mathbb P_N(Z_{S_\delta} = 0) \sim 1 - \delta > 0$。对任意 $0 < c' < K$，选定 $c \in (c', K)$ 与 $\delta \in (0, 1 - c'/c)$，令 $k = \lceil c\ell/\log\ell\rceil$，则 $\binom{k}{2}b_\delta/\mu_\delta = o(1)$，于是
     $$\mathbb P_N(Z_{S_\delta} = k) \;\ge\; \exp\bigl(-(c + o(1))\ell\bigr) \;=\; (\log N)^{-(c+o(1))}, \qquad \log M \;\ge\; k\log(y^{1-\delta}) \;=\; \bigl(c(1-\delta)+o(1)\bigr)\frac{\ell^2}{\log\ell}.$$
     因 $c(1-\delta) > c'$ 且 $\frac{1}{\varphi(N)} = \exp(-(1+o(1))e^\ell)$ 双指数级可忽略，在 $X = N\exp\!\bigl(-c'\frac{\ell^2}{\log\ell}\bigr)$ 处恒有 $\frac{M_N(X)}{\varphi(N)} \gg (\log N)^{-K}$。结合 (3)，使 $\frac{M_N(X)}{\varphi(N)} = o((\log N)^{-K})$ 普适成立的精确开侧临界常数为 **$C_* = K$**。

**证明**：
- **(1)** 由 $\varphi^*, \varphi$ 积性立得独立性；逐素幂验证 $e=0, 1\le e < a, e=a$ 三情形得 $\frac{\varphi^*(p^{a-e})}{\varphi(p^a)} \le \frac{1}{\varphi(p^e)}$。
- **(2)–(3) 统一矩估计与 $o(\sqrt{\ell})$ 拆分（关闭 `CATCH-W10-2-9` 与 `M4`）**：对任意 $0 < t \le 1/4$，$p = 2$ 时 $\mathbb E_N[2^{t E_2}] \le 1 + 2\sum_{e\ge 1}2^{-3e/4} < 4$；奇素数 $p^a\| N$ 时，$e = 1$ 概率 $\le \frac{1}{p-1}$，$e \ge 2$ 尾和至多 $\frac{3}{2}\sum_{e\ge 2} p^{-3e/4} \le \frac{3/2}{1-3^{-3/4}}p^{-3/2} < 3 p^{-3/2} < 5 p^{-3/2}$。取对数并用 $\log(1+u) \le u$ 得：
  $$\log\mathbb E_N[M^t] \;\le\; K_1 \;+\; \sum_{3 \le p \le \log N}\frac{p^t - 1}{p - 1} \;+\; \sum_{\substack{p \mid N \\ p > \log N}}\frac{p^t}{p - 1},$$
  其中 $K_1 := \log 4 + 3\sum_{p\ge 3}p^{-3/2} < \infty$ 为绝对有限常数（更正原稿误写的 $\log 4 + 5\sum_{p\ge 3}p^{-3/2} < 3.5$；实际仅 $3\le p\le 100$ 部分和就达 $3.7069$，而绝对有限性完全不变）。
  - 取 $t = \sigma_N = \min(1/4, 1/\ell)$：$p \le \log N \implies t\log p \le 1 \implies p^t - 1 \le (e-1)t\log p$，由 Mertens 第一定理第三项 $= O(1)$；大于 $\log N$ 的 $N$ 素因子至多 $\frac{\log N}{\ell}$ 个，每个贡献 $\le \frac{2e}{\log N}$，第四项 $\le \frac{2e}{\ell} = O(1)$，故 $\mathbb E_N[M^{\sigma_N}] \le C_0 = O(1)$。
  - 取 $t = t_N = \frac{\log\ell}{2\ell} < \frac{1}{4}$：对 $p \le \log N$（$u = \log p \in [0, \ell]$），由凸函数 $u \mapsto e^{tu}-1$ 的割线不等式得 $p^t - 1 \le \frac{\sqrt{\ell}-1}{\ell}\log p$，乘以 Mertens 第一定理 $\sum_{3\le p\le\log N}\frac{\log p}{p-1} = \ell + O(1)$ 得第三项 **$\le \sqrt{\ell} + O(1)$**（仅为上界而非等式）。进一步，任取固定 $\delta \in (0, 1)$ 并在 $\log p = (1-\delta)\ell$ 处拆分：下段 $\log p \le (1-\delta)\ell$ 由同割线界给 $\le \frac{\ell^{(1-\delta)/2}}{(1-\delta)\ell}\cdot((1-\delta)\ell + O(1)) = O(\ell^{(1-\delta)/2})$；上段 $(1-\delta)\ell < \log p \le \ell$ 用 $p^{t_N}-1 \le \sqrt{\ell}$ 与 Mertens 第二定理 $\sum_{e^{(1-\delta)\ell} < p \le e^\ell}\frac{1}{p-1} = -\log(1-\delta) + o(1)$ 给 $\le \sqrt{\ell}(-\log(1-\delta) + o(1))$；令 $\delta \to 0^+$ 即得第三项为 **$o(\sqrt{\ell})$**。对 $p > \log N$，每个因子满足 $\frac{p^{t_N}}{p-1} \le \frac{2\sqrt{\ell}}{\log N}$，乘以至多 $\frac{\log N}{\ell}$ 个素因子得第四项 $\le \frac{2}{\sqrt{\ell}} = O(1)$。合计 $\log\mathbb E_N[M^{t_N}] \le \sqrt{\ell} + O(1)$（渐近 $o(\sqrt{\ell})$）；代入 Markov 不等式并用 $t_N \cdot C\frac{\ell^2}{\log\ell} = \frac{C}{2}\ell$ 即证基础 $C > 2K$。同理，取 $t_\delta = (1-\delta)\frac{\log\ell}{\ell}$ 得 $\sum_{3\le p\le\log N}\frac{p^{t_\delta}-1}{p-1} \le \ell^{1-\delta} + O(1)$ 与第四项 $\le 2\ell^{-\delta} = o(1)$，立得任意 $C > K$ 的开侧上界。
- **(4) 初等对称和与二项比较（关闭 `M4` 与 `B8-1`）**：
  若 $S = \varnothing$，则 $Z_\varnothing \equiv 0$，故对一切 $k \ge 1$ 显然有 $\mathbb P_N(Z_\varnothing = k) = 0$。下设 **$S \neq \varnothing$**（故 $\mu_S > 0$ 且 $b_S = \max_{p\in S} q_p > 0$，商 $b_S/\mu_S$ 良定义）：展开 $\mu_S^k = (\sum_{p\in S} q_p)^k$，互异 $k$-元组贡献精确等于 $k!\,e_k(\{q_p\})$；任一含重复下标的元组至少在 $\binom{k}{2}$ 对位置 $(i,j)$ 之一取等，其总和至多 $\binom{k}{2}(\sum_{p\in S} q_p^2)\mu_S^{k-2} \le \binom{k}{2}b_S\mu_S^{k-1}$。相减除以 $k!$ 得 $e_k(\{q_p\}) \ge \frac{\mu_S^k}{k!}(1 - \binom{k}{2}\frac{b_S}{\mu_S})$。由 $\frac{q_p}{1-q_p} \ge q_p$ 乘以 $\mathbb P_N(Z_S = 0) = \prod_{p\in S}(1-q_p) = \exp(-\mu_S + O(b_S\mu_S))$，立得非空子集 $S \neq \varnothing$ 的通用下界
  $$\mathbb P_N(Z_S = k) \;=\; \mathbb P_N(Z_S = 0)\sum_{\substack{T\subset S \\ |T|=k}}\prod_{p\in T}\frac{q_p}{1-q_p} \;\ge\; \mathbb P_N(Z_S = 0)\,\frac{\mu_S^k}{k!}\!\left(1 - \binom{k}{2}\frac{b_S}{\mu_S}\right) \qquad (S \neq \varnothing).$$
  （下述两渐近子集 $S = (y/2, y]$ 与 $S_\delta = (y^{1-\delta}, y]$ 在充分大 $y$ 时均非空。）
  - 代入 $S = (y/2, y]$ 与固定 $k$：由素数定理 $\mu_S = \log\frac{\log y}{\log(y/2)} + o(\ell^{-1}) = \frac{\log 2}{\ell}(1+o(1))$、$b_S = O(y^{-1})$、$\mathbb P_N(Z_S=0) = 1 - o(1)$，立得 $(1-o(1))\frac{1}{k!}(\frac{\log 2}{\ell})^k$。若改用更简单的 $Z_S \succeq W \sim \mathop{\mathrm{Bin}}\nolimits(m, 1/y)$，则 Stirling 公式给出固定 $k$ 的 $\frac{1}{k!}(\frac{1}{2\ell})^k$ 及 $k = \lceil c\ell/\log\ell\rceil$ 时的 $\mathbb P(W = k) = \exp(-(2c+o(1))\ell)$（对应基础 $c < K/2$）。
  - 代入 $S_\delta = (y^{1-\delta}, y]$ 与 $k = \lceil c\ell/\log\ell\rceil$：$\mu_\delta = \log\frac{\log y}{(1-\delta)\log y} + o(1) = -\log(1-\delta) + o(1)$、$b_\delta = O(y^{\delta-1})$、$\mathbb P_N(Z_{S_\delta} = 0) = (1-\delta)(1+o(1))$ 且 $\binom{k}{2}b_\delta/\mu_\delta = O_\delta(\ell^2 y^{\delta-1}) = o(1)$；由 Stirling 公式 $\frac{\mu_\delta^k}{k!} = \exp(-k\log k + O_\delta(k)) = \exp(-(c+o(1))\ell)$，同时 $\log M \ge k\log(y^{1-\delta}) = (c(1-\delta)+o(1))\ell^2/\log\ell$。 $\square$

---

### 1.3 主定理 1、锐边界反例（关闭 `M1`、`B3-1`、`B3-2`）与推论 1B

#### 定理 1（锐相变与亚多项式余导子可见壳定理——升级 `SV-91` §3.3）`[CONDITIONAL ON GL(1)-GRH]`
在已形式化 $\mathrm{GL}(1)$-GRH（`LFunction_ne_zero_of_half_lt_re`）下：

- **（A）逐点两项估计（无需一致 $\eta$）**：对任意充分大偶数 $N$、任意条带冻结参数对象 $U_1^{\mathrm{strip}}(N)$（记逐点水平 $\theta_{\max}(N) := \max_j \frac{\log D_{1,j}}{\log N} < 1$）、任意截断 $X \in [1, N]$ 及任意**固定** $\varepsilon > 0$，成立：
  $$\bigl|U_1^{\mathrm{strip},\,(q_\chi \le X)}(N)\bigr| \;\ll_\varepsilon\; N^{\frac{1+\theta_{\max}(N)}{2}+\varepsilon} \;+\; N \left(\frac{M_N(X)}{\varphi(N)}\right)^{1/2}(\log N)^{11/2}. \tag{1.1}$$
  （注：第二项即非主壳层完全独立于 $\theta_{\max}(N)$、Tier I 谱理论或 `SV-86` $\mathcal M_6$，但其证明仍通过引理 1.2 依赖 $\mathrm{GL}(1)$-GRH。）
- **（B）一致 $o(H_N)$ 推论（施加充分的固定一致筛水平间隙 $\eta > 0$，关闭 `M1`、`B3-2` & `B10-1`）**：进一步假定存在**与 $N$ 无关的固定常数 $\eta > 0$**，使族内全部 $N$ 与全部条带 $j$ 一致满足 **$D_{1,j} \le N^{1-\eta}$**（这足以先于 $N$ 选定固定 $\varepsilon \in (0, \eta/2)$，使式 (1.1) 主特征项一致得到幂次节省 $O_\eta(N^{1 - \eta/4}) = o(H_N)$；对连续 `SV-91` 曲线而言，纯 Tier I 峰值 $153/256$ 满足 $\eta = 103/256$、可选条件 `SV-86` $\mathcal M_6$ 峰值 $313/512$ 满足 $\eta = 199/512$；对较小的 README 采样帽 $477/800$ 与 $213/352$ 则分别对应 $\eta = 323/800$ 与 $\eta = 139/352$）。则：
  1. **普适锐相变门槛（全部充分大偶数 $N$）**：对任意常数 **$C > 30$**（由引理 1.3(3) 开侧优化后任意 **$C > 15$**）与
     $$X_{\mathrm{sharp}}(N) \;:=\; N\cdot\exp\!\left(-C\,\frac{(\log\log N)^2}{\log\log\log N}\right),$$
     成立 $\bigl|U_1^{\mathrm{strip},\,(q_\chi \le X_{\mathrm{sharp}}(N))}(N)\bigr| = o(H_N)$。
  2. **普适简明 $O(1)$-矩门槛（无 $\exp(o(\sqrt\ell))$ 前置因子）**：对任意常数 **$A > 15$** 与 $X_{\mathrm{univ}}(N) := N\exp(-A(\log\log N)^2)$，成立 $\bigl|U_1^{\mathrm{strip},\,(q_\chi \le X_{\mathrm{univ}}(N))}(N)\bigr| \ll_\eta N^{1-\eta/4} + N(\log N)^{-(A-11)/2} = o(H_N)$。
  3. **有界除数目标 $\tau(N) \le (\log N)^C$**：对任意 $B > 15 + C$，可见壳直达纯多对数门槛 $X = N/(\log N)^B$（$N = 2^k$ 仅需 $B > 15$；$N = 2q$ 时全部 $1 < q_\chi < N/2$ 严格为空）。
  4. **模 $o(H_N)$ 的暗物质等价**：在 $\mathrm{GL}(1)$-GRH 及固定间隙 $D_{1,j} \le N^{1-\eta}$ 下，$U_1^{\mathrm{strip}}(N)$ 精确等于超顶层余导子壳 $q_\chi > X_{\mathrm{sharp}}(N)$（亦即 $q_\chi > X_{\mathrm{univ}}(N)$）上的单条高导子相位和**模 $o(H_N)$**（原始未滤互素和另保留 $O_\varepsilon(N^{2/3+\varepsilon}) = o(H_N)$ 的非单位余项）。

**证明**：主特征项 $q_\chi = 1$ 由 §1.1 的 RH 上界给出式 (1.1) 第一项（且当 $D_{1,j} \le N^{1-\eta}$ 时取固定 $\varepsilon = \eta/4 < \eta/2$ 得一致幂次节省 $O_\eta(N^{1-\eta/4}) = o(H_N)$）。对每条二进条带 $I_j$（共 $J \ll \log N$ 条）上的非主可见壳 $\mathcal C_N(X) = \{\chi\bmod N : 1 < q_\chi \le X\}$ 应用 Cauchy–Schwarz，放宽第一因子至全部 $\chi\bmod N$ 并代入引理 1.1 与引理 1.2：
$$\bigl|U_{1,j}^{(1 < q_\chi \le X)}(N)\bigr| \;\le\; \frac{1}{\varphi(N)}\Bigl(\sum_{\chi\bmod N}|\widetilde f_{1,j}(\chi)|^2\Bigr)^{1/2}\Bigl(\sum_{\chi\in\mathcal C_N(X)}|\widetilde g_{\mathrm{semi},j}(\bar\chi)|^2\Bigr)^{1/2} \;\ll\; N\left(\frac{M_N(X)}{\varphi(N)}\right)^{1/2}(\log N)^{9/2}.$$
对 $J \ll \log N$ 条带求和得 $N\sqrt{M_N(X)/\varphi(N)}(\log N)^{11/2}$，证毕 (1.1)。使该非主项 $= o(N/(\log N)^2) = o(H_N)$ 只需 $\frac{M_N(X)}{\varphi(N)} = o((\log N)^{-15})$（即 $K = 15$）。代入引理 1.3(3)（基础 $C > 2K = 30$，开侧优化 $C > K = 15$）、引理 1.3(2)（$N \ge \exp(\exp 4) \implies \sigma_N = 1/\ell$，$A > 15$）及有界 $\tau(N)$ 界即证 (B)(1)–(4)。 $\square$

> **注 1（锐边界反例——证伪仅凭逐点 $\theta_{\max}(N) < 1$ 推出一致 $o(H_N)$，关闭 `M1`、`B3-1`、`B3-2`）**：
> **证据分级严格拆分为两层**：**构造与 $X = 1$ 主项障碍 `[PROVED UNCONDITIONAL]`**；**排除非主壳抵消并延伸至定理 1(B) 三个增长截断 `[CONDITIONAL ON GL(1)-GRH]`**。
> 仅假定逐点条件 $\theta_{\max}(N) < 1$（而不附带一致水平控制）不足以保证一致 $o(H_N)$ 成立（注：固定间隙 $\eta > 0$ 足以令式 (1.1) 产生一致幂次节省，而对某些慢逼近个别族并非严格必要，见 §1.1 的 $D = \lfloor N/(\log N)^{12}\rfloor$ 例）。如下构造满足 §1.1 全部无平方因子支撑、$|\lambda_d^+| \le 1$ 乃至**上界筛基本不等式**（在 $z$-粗糙数上精确取等）：
> 取 $N = 2^k$、$A_0 = 2$、每条带统一取 $D = N - 1$（逐点 $\theta_{\max}(N) = \frac{\log(N-1)}{\log N} < 1$，但 $1 - \theta_{\max}(N) \sim \frac{1}{N\log N} \to 0$）与 $z = \lfloor N/\log^2 N\rfloor$。令 $\lambda_1^+ = 1$，并对全部满足 $d \in (N/2, N)$、$2 \nmid d$、$\mu(d) = +1$ 且最大素因子 $P^+(d) < z$ 的奇无平方因子整数 $d$ 取 $\lambda_d^+ = 1$，其余 $\lambda_d^+ = 0$。则：
> 1. **上界筛不等式成立且粗糙数取等 `[PROVED UNCONDITIONAL]`**：因 $\lambda_d^+ \in \{0, 1\}$ 且每条提升除数 $d > N/2$ 满足 $d \mid n \iff d = n$（对 $1 \le n < N$），有 $\beta^+(n) \in \{1, 2\} \ge \mathbf 1_{(n, P(z))=1}$；若 $(n, P(z)) = 1$，则 $n = 1$ 或 $P^+(n) \ge z$，均不在提升集中，故 $\beta^+(n) = 1$ 精确取等；
> 2. **提升个数与主特征变换 `[PROVED UNCONDITIONAL]`**：仅用素数定理与初等算术——奇无平方因子整数密度为 $4/\pi^2$，在 $(N/2, N)$ 中两 Möbius 符号各占一半，故有 $\frac{N}{\pi^2} + o(N)$ 个 $\mu(d) = +1$ 奇无平方因子数；扣除含素因子 $p \ge z$ 者至多耗 $N\sum_{z \le p < N}\frac{1}{p} = O(N\frac{\log\log N}{\log N}) = o(N)$。每个提升 $d$ 仅在 $n = d > z$ 处贡献 $\lambda(d)\lambda_d^+ = +1$，而基线 $\lambda_1^+ = 1$ 贡献 $\sum_{z < n < N,\, 2\nmid n}\lambda(n) = o(N)$，故主特征变换 $\widetilde f_1(\chi_0) = \frac{N}{\pi^2} + o(N)$；
> 3. **$X = 1$ 主特征项障碍 `[PROVED UNCONDITIONAL]`**：取 $N^{0.34} < p_1 < N^{0.40}$ 与 $\frac{N}{3 p_1} < p_2 < \frac{N}{2 p_1}$，乘积 $b = p_1 p_2 \in (N/3, N/2) \subset [N_-, N_+]$ 均与 $2^k$ 互素且落入二进条带中，由素数定理与 $\sum_{N^{0.34} < p_1 < N^{0.40}} \frac{1}{p_1} \to \log\frac{40}{34} > 0$ 得 $G_0 := \sum_j \widetilde g_{\mathrm{semi}, j}(\chi_0) \gg \frac{N}{\log N}$。因 $\varphi(2^k) = N/2$，主特征贡献满足
>    $$U_1^{\mathrm{strip},\,(q_\chi = 1)}(N) \;=\; \frac{\widetilde f_1(\chi_0) G_0}{N/2} \;\gg\; \frac{N}{\log N} \;\gg\; (\log N)\,H_N.$$
>    这**无条件**在 $X = 1$ 处反驳了逐点 $\theta_{\max}(N) < 1$ 下的一致 $o(H_N)$（§1.4 Suite 2A 仅检验这一无条件主项见证）。
> 4. **延伸至定理 1(B) 三个增长截断 `[CONDITIONAL ON GL(1)-GRH]`**：在 $X \in \{X_{\mathrm{sharp}}(N), X_{\mathrm{univ}}(N), N/(\log N)^B\}$ 等增长截断处，为排除非主壳 $1 < q_\chi \le X$ 与上述 $\gg N/\log N$ 主特征项发生相消，须调用式 (1.1) 的非主壳估计 $o(N/\log^2 N) = o(H_N)$；该估计的第二因子通过引理 1.2 显式依赖 **$\mathrm{GL}(1)$-GRH** 零点位置（式 (1.1) 非主项与筛水平 $\theta_{\max}(N)$ 无关这一事实并不消除其 $\mathrm{GL}(1)$-GRH 前提）。特别指出：若试图改用无条件的直接双边 Parseval 估计非主壳，则因本例两函数的完整物理 $L^2$ 范数分别为 $\|f_1\|_2 \asymp \sqrt{N}$ 与 $\|g_{\mathrm{semi}}\|_2 = \sqrt{G_0} \gg \sqrt{N/\log N}$，直接 Parseval 至多给出 $\sqrt{N \cdot G_0} \gg N/\sqrt{\log N}$，严格大于 $N/\log N$，无法无条件排除 $N/\log N$ 尺度上的非主相消。因此，本反例对定理 1(B) 三个增长截断的延伸结论**条件于 $\mathrm{GL}(1)$-GRH**（与主定理 1 本身的前提一致）。

> **注 2（与 `SV-91` 交叉点的非空壳前提、稀疏因子限定与精确比值，关闭 `CATCH-W10-2-10`、`M5` 与 `B8-2`）**：仅当非主可见壳非空（**$M_N(X) > 0$**）时，`SV-91` 逐点界 $\frac{M_N(X)}{\varphi(N)} N^{1+\theta_1/2+\varepsilon}$ 与定理 1 界 $\sqrt{\frac{M_N(X)}{\varphi(N)}} N(\log N)^{11/2}$ 均为正，二者的精确比值方有定义并等于
> $$\sqrt{\frac{M_N(X)}{\varphi(N)}}\,\frac{N^{\theta_1/2+\varepsilon}}{(\log N)^{11/2}} \qquad \bigl(M_N(X) > 0\bigr),$$
> 其胜出与否取决于**实际密度 $M_N(X)/\varphi(N)$**，而非仅取决于 $X$。当该壳为空（**$M_N(X) = 0$**，例如 $X = 1$，或下述 $N = 2p$ 与 $X = N^{0.8} < p$，其中唯一落入 $(1, X]$ 的 $N$ 因子为 $2$ 且 $\varphi^*(2) = 0$）时，两侧贡献对一切 $\varepsilon$ **同时为零**，**其商 $0/0$ 无定义**（上式在 $M_N(X) = 0$ 处求值为 $0$ 仅为连续延拓，而非实际商值）。例如对 $N = 8p$（大奇素数 $p > 4096$）与 $X = N^{0.8} < p$，仅导子 $4, 8$ 落入壳内，故 $M_N(X) = 3 > 0$、$\varphi(8p) = 4(p-1) \asymp N$，完整比值良定义且满足
> $$\sqrt{\frac{3}{\varphi(8p)}}\,\frac{N^{\theta_1/2+\varepsilon}}{(\log N)^{11/2}} \;\asymp\; \frac{N^{-(1-\theta_1)/2 + \varepsilon}}{(\log N)^{11/2}} \;\longrightarrow\; 0$$
> （对任意固定 $\varepsilon < (1-\theta_1)/2$）；而对 $N = 2p$（如 $p = 10007$、$X = N^{0.8} < 10007$，唯一落入 $(1, X]$ 的因子为 $2$ 且 $\varphi^*(2) = 0$），该壳为空（$M_{2p}(X) = 0$），两侧贡献均消失且比值无定义。

#### 推论 1B（$R_\Lambda^{\mathrm{cop}}(N)$ 主项偏差的局部化与素数阶乘精确亏空常数，关闭 `CATCH-W10-2-4`）
1. **精确奇异级数比值与素数阶乘亏空常数** `[PROVED UNCONDITIONAL]`：对任意偶数 $N \ge 4$，
   $$\frac{\mathfrak S(N)}{N/\varphi(N)} \;=\; \prod_{\substack{p > 2 \\ p \nmid N}}\left(1 - \frac{1}{(p-1)^2}\right) \;<\; 1.$$
   特别地，在最极端的素数阶乘 $N = P_r\# = \prod_{p\le y} p$（$y \sim \log N$）上，由素数定理得 $1 - \prod_{p > y}(1-(p-1)^{-2}) = \sum_{p > y} p^{-2} + O(y^{-2}\log^{-1} y) \sim \frac{1}{y\log y}$，配 Mertens 乘积定理 $\frac{N}{\varphi(N)} \sim e^{\gamma_E}\log y$，预测奇异级数负亏空的精确量级为
   $$\left(\frac{N}{\varphi(N)} - \mathfrak S(N)\right) N \;\sim\; \frac{e^{\gamma_E}\,N}{\log N}$$
   （更正原稿误写 2 倍为 $2 e^{\gamma_E} N/\log N$）。
2. **主项偏差的 GRH 超顶壳局部化** `[CONDITIONAL ON GL(1)-GRH]`：对任意 $A > 5$（$X = N\exp(-A\ell^2)$）或任意 $C > 10$（基础）/ $C > 5$（开侧优化，$X = N\exp(-C\ell^2/\log\ell)$），在 $\mathrm{GL}(1)$-GRH 下（因 $|S_\Lambda^{\mathrm{cop}(N)}(N;\chi)| \ll N^{1/2}(\log N)^2$ 对全部非主 $\chi$ 一致成立）：
   $$\left|\frac{1}{\varphi(N)}\sum_{1 < q_\chi \le X}\chi(-1)\bigl|S_\Lambda^{\mathrm{cop}(N)}(N;\chi)\bigr|^2\right| \;\ll\; \frac{M_N(X)}{\varphi(N)} N(\log N)^4 \;=\; o\!\left(\frac{N}{\log N}\right).$$
   因此，仅凭 $\mathrm{GL}(1)$-GRH 即证明**实际主项偏差** $R_\Lambda^{\mathrm{cop}(N)}(N) - \frac{|S_\Lambda^{\mathrm{cop}(N)}(N;\chi_0)|^2}{\varphi(N)}$ 模 $o(N/\log N)$ 全部来自超顶壳 $q_\chi > X$。
3. **与预测奇异级数亏空的条件等同** `[CONDITIONAL ON GL(1)-GRH + HARDY-LITTLEWOOD (误差 o(N/log N))]`：将上述实际主项偏差等同于预测的负奇异级数亏空 $\bigl(\mathfrak S(N) - \frac{N}{\varphi(N)}\bigr) N$，需要额外假定 $R_\Lambda^{\mathrm{cop}(N)}(N) = \mathfrak S(N) N + o(N/\log N)$（主项 $\frac{|S_\Lambda^{\mathrm{cop}(N)}(N;\chi_0)|^2}{\varphi(N)} = \frac{N^2}{\varphi(N)} + O(N^{1/2}\log^2 N\log\log N)$ 在 RH 下已满足 $o(N/\log N)$ 精度）。

---

### 1.4 数值验证（Suites 1 & 2）`[EMPIRICAL]`

1. **Suite 1（精确余导子测度、全 25 组实例双矩极值、`M4`/`B5-4` 割线/初等对称和、素数阶乘亏空、$\tau_4$、半整数 Perron 与 `M5` 合格素数条带划分，关闭 `CATCH-W10-2-7/8/9/13` 及 `M4/M5/M6/B3-4/B5-4`）**：
   - **全 25 组实例域与精确对数极值范围（关闭 `M6` & `B3-4`）**：双矩全局极值 `max_E_sig` 与 `max_sharp_logE` 现均严格汇总于**全部 `25` 组已计算实例**（涵盖 23 个互异整数，因 $P_5\#=2310$ 与 $2^{12}=4096$ 跨族重合）：`7` 个小合数 `{210, 1000, 2310, 4096, 30030, 510510, 720720}`（同步校验 $\sigma_N$ 与 $t_N$ 处的精确概率归一、逐点界与局部乘积分解）、`7` 个未平方素数阶乘 $P_r\#$ 与 `7` 个平方素数阶乘 $(P_r\#)^2$（$r \in \{5, 10, 20, 50, 100, 250, 500\}$，共 14 组，最高至 $\log(P_{500}\#) = \mathbf{3499.3}$ 与 $\log((P_{500}\#)^2) = \mathbf{6998.7}$）以及 `4` 个 2 的幂 $2^k$（$k \in \{12, 100, 1000, 10000\}$，最高 $\log(2^{10000}) = \mathbf{6931.5}$）；另含 `30,030` 个逐点 $4^{\omega(n)} \le \tau_4(n)$ 校验与 `5` 个和式校验（$N \in \{210, 1000, 2310, 4096, 30030\}$）。
   - **常数、全 25 组双矩极值与 `M4` 割线拆分实测**：$\log 4 + 5\sum_{3\le p\le 100}p^{-3/2} = \mathbf{3.706889}$（全尾 $< 4.707$；更紧的 3-系数全尾 $< 3.379$），切换点 $N \ge \exp(\exp 4) = \mathbf{5.1484\times 10^{23}}$；跨**全部 25 组已测实例**（7 小合数 + 14 素数阶乘/平方 + 4 个 2 的幂）实测 `max_E_sig` $= \max \mathbb E_N[M^{\sigma_N}] = \mathbf{3.4171}$（严格 $O(1)$），锐相变指数 $t_N = \frac{\log\ell}{2\ell}$ 上实测 `max_sharp_logE` $= \max \frac{\log\mathbb E_N[M^{t_N}]}{\sqrt{\ell}} = \mathbf{0.4584}$。在 $P_{500}\#$ 上实测素数和 `1.2243 <= 1.5709`（割线上界包络；$\sqrt{\ell} = 2.8566$），且 $\delta = 0.25$ 拆分为下段 `0.8014` + 上段 `0.4229`。
   - **素数阶乘计数下界与 `M4` 初等对称和校验**：在 $P_{50}\#, P_{200}\#, P_{500}\#$ 上，顶二进区间均值 $\mu_{\mathrm{dy}}\ell$ 依次为 `0.6308, 0.7203, 0.7113`（印证 $\mu_{\mathrm{dy}} \sim \frac{\log 2}{\ell} \approx 0.6931/\ell$）；在 $P_{500}\#$（$y=3571, m=224$）上，$\mathbb P(Z \ge 2) = 3.570\times 10^{-3} = \mathbf{12.5\times/\log N}$，增长 $k=4$ 处顶二进区间 $\mathbb P(Z \ge 4) = 2.18\times 10^{-6} \ge \mathop{\mathrm{Bin}}\nolimits(224, 1/3571) = 5.90\times 10^{-7}$（$\log M \ge 0.94\,\ell^2/\log\ell$），而在开侧区间 $S_{0.25} = (y^{0.75}, y]$ 上精确 DP 概率 $\mathbb P(Z_{S_{0.25}} = 4) = 1.94\times 10^{-4} \ge e_4\text{-下界 } 1.88\times 10^{-4}$（$\log M \ge 0.77\,\ell^2/\log\ell$）。
   - **素数阶乘奇异级数亏空常数**：$(N/\varphi(N)-\mathfrak S(N))\cdot\log N / e^{\gamma_E}$ 在 $P_{50}\#, P_{200}\#, P_{500}\#$ 上依次为 `0.7745 -> 0.8489 -> 0.8774`，清晰趋向 **`1.0000`**（而非 `2.0`）。
   - **半整数 Perron 截断与 `M5` 合格素数条带划分**：在 `(108, 1, 85)`、`(124, 2, 119)`、`(116, 3, 115)` 三例上验证朴素 $N_+ + \frac{1}{2}$ 均错纳超界半素数，而 $X_+ = \lfloor N_+\rfloor + \frac{1}{2},\, X_- = \lceil N_-\rceil - \frac{1}{2}$ 零误差等价于 $b\in[N_-, N_+]$；并在 $N \in \{16, 62, 64, 124, 210, 1000, 2310, 4096, 30030\}$ 上验证 $N^{1/3}, N^{1/2}$ 均非素数且 $J = \lceil \frac{1}{6}\log_2 N\rceil$ 个左开右闭条带 $I_j = (P_j, P_{j+1}]$ 精确无交划分 $[N^{1/3}, N^{1/2})\cap\mathbb P$。

2. **Suite 2（`M1`/`B3-1` 移动 $\theta$ 无条件主项见证、`B5-3` 取整水平指数见证、标准 RI `p^3` 回归、稀疏因子交叉、有限尺度三项变换残差与 `M3` $U_0$ 精确分裂，关闭 `CATCH-W10-2-10/11/13` 及 `M1/M3/M5/M6/B3-1/B5-3`）**：
   - **`M1`/`B3-1` 锐边界反例无条件 $X=1$ 主项见证（$N = 2^k, A_0 = 2, D = N-1, z = \lfloor N/\log^2 N\rfloor$）**：在 $N = 4096$ 上逐一验证全部奇数的上界筛不等式及 $z$-粗糙数精确取等，三档尺度实测精确匹配解析增长（此处仅计算无条件主特征贡献 $U_{\mathrm{prin}}$；向增长截断的延伸依赖注 1 第 4 项的 $\mathrm{GL}(1)$-GRH 非主壳估计）：
     - `N = 4096`（$D = 4095, z = 59, 1-\theta = 2.94\times 10^{-5}$）：`lifts = 15`，$\widetilde f_1(\chi_0) = -65$，$G_0 = 224$，$U_{\mathrm{prin}}/(N/\log^2 N) = \mathbf{-0.1201}$；
     - `N = 65536`（$D = 65535, z = 532, 1-\theta = 1.38\times 10^{-6}$）：`lifts = 1611`，$\widetilde f_1(\chi_0) = +1371$，$G_0 = 3201$，$U_{\mathrm{prin}}/(N/\log^2 N) = \mathbf{+0.2514}$；
     - `N = 262144`（$D = 262143, z = 1684, 1-\theta = 3.06\times 10^{-7}$）：`lifts = 8428`，$\widetilde f_1(\chi_0) = +7944$，$G_0 = 11509$，$U_{\mathrm{prin}}/(N/\log^2 N) = \mathbf{+0.4142}$。
   - **`B5-3` 取整水平指数见证（$N = 2^{68}, D = \lfloor N/\log^{12} N\rfloor$）**：实测 $N/\log^{12} N = \mathbf{2.4548627735}$、$D = \mathbf{2}$，精确水平指数 $\theta = 1/68 = \mathbf{0.0147058824}$ 严格异于未取整项 $1 - \frac{12\log\log N}{\log N} = \mathbf{0.0190535644}$（偏移 $\approx 0.0043476820 = O(\log^{11} N / N)$），印证大-$N$ 渐近余项。
   - **标准 RI `d_prev * p^3 <= D` 回归证人**：原 `SV-91/verify.py:361-384` 在奇数步误用 `d_prev * p^2 <= D`。在 Codex 证人 `N = 75052, D = 537, z = 8, n = 105 = N - 149*503`（$\gcd(105, N)=1$）上，因 $7\cdot 5\cdot 3^2 = 315 \le 537 < 945 = 7\cdot 5\cdot 3^3$，旧 `p^2` 错纳三素数因子给 $\beta^+ = 0$，本脚本采用标准线性筛 RI 支撑 `d_prev * p^3 <= D` 给 $\beta^+ = \mathbf{1}$，并在 $1\le n\le 1000$ 上完整验证上界筛不等式 $\beta^+(n) \ge \mathbf 1_{(n, P(z))=1}$。
   - **稀疏因子、连续曲线峰值校准与空壳边界校验（含完整对数因子，`B8-2` / `B10-1` / `B10-2`）**：取 $p = 10007 > 8^4 = 4096$ 与 $X = N^{0.8} < p$，实测 $M_{8p}(X) = \mathbf{3} > 0$（仅导子 $4, 8$；按 `SV-91` README $u = 2/5$ 采样基准 $477/800$ 计算含 $(\log N)^{-11/2}$ 的完整比值在 $\varepsilon = 0$ 处仅 **`4.07e-07`**，按连续 Tier I 曲线峰值 $153/256$ 亦 $< 10^{-6}$），而对 $N = 2 \cdot 10007$ 唯一落入 $(1, N^{0.8}]$ 的因子为 $2$ 且 $\varphi^*(2) = 0$，故 $M_{2p}(N^{0.8}) = \mathbf{0}$（同样在 $X = 1$ 处 $M_N(1) = 0$），两侧贡献同时为零，交叉商无定义；Suite 2C 同步以纯 `Fraction` 精确验证连续曲线峰值与 README 采样之差（$153/256 - 477/800 = 9/6400$、$313/512 - 213/352 = 35/5632$，未含裕度可见天花板 $359/512$ 与 $711/1024$）。在 Suite 2D 中，共享行执行与格式化函数 `format_power_only_ratio` 在格式化前**不设阻断性 `assert n_vis > 0`**，使 `undef` 分支在默认断言开启下真实可达：下表 5 个具名非空样本（`n_vis = 32, 159, 344, 511, 4274`）在格式化后单独断言非空，同时在**同一 Suite 2D 变换与格式化路径**上额外实测空壳见证 **`N = 214 = 2 * 107`**（$X = N/4 = 53.5 < 107$，唯一因子 $2 \le X$ 满足 $\varphi^*(2) = 0$，实测 `shells = [1, 0, 0, 0, 105]`、`n_vis = 0`，真实进入并断言打印 **`pwr=undef`**，并另附 `N = 20014, n_vis = 0` 直接格式化单测）。
   - **有限尺度精确 $(\mathbb Z/N\mathbb Z)^\times$ 变换校验（`M5` 精确列标、`M6` 全部三项残差最大值与 `B10-1` 采样校准说明）**：按单一筛水平 $D_1 = \lfloor N^{0.56}\rfloor$、标准 RI `p^3` 支撑、无 `R2` 截断构造的有限尺度变换/Parseval/CS 校验；断言容差：Parseval 相对 `< 1e-8`，Plancherel 绝对 $U_1, U_1^{(w_-)} < 10^{-7}$、$R_\Lambda^{\mathrm{cop}} < 10^{-6}$；下表最后一列实测 `err3 = max(err_u1, err_u1wm, err_rlam)` 包含**全部三项** Plancherel 残差（`2.3e-13` 至 `5.8e-11`），而第 3 列 $N^{1123/1600}$ 壳边界与第 8 列**略去对数与 $\varepsilon$ 的纯幂指数比** $\sqrt{M/\varphi}\,N^{477/1600}$ 明确对应继承自 `SV-91/README.md` 的 $u = 2/5$ **采样基准** $477/800$（注：连续 Tier I 曲线峰值为 $153/256$，对应 $N^{153/512}$ 与未含裕度壳界 $N^{359/512}$）：

| $N$ | $\varphi(N)$ | 壳层特征计数 $[q=1,\, \le\sqrt N,\, \le N^{1123/1600},\, \text{灰区}\le N/4,\, >N/4]$ | $U_1$ ($q=1$ 项) | $\lvert U_1^{(1<q\le N/4)}\rvert$ | 精确 CS 界 | Parseval+pt$G$ 界 | 纯幂指数比 $\sqrt{M/\varphi}\,N^{477/1600}$（`SV-91` README 采样基准；略去对数与 $\varepsilon$） | $R_\Lambda^{\mathrm{cop}}$ 主项偏差 ($q>N/4$ 占比) | 实测三项最大误差 `max(u1, u1wm, rlam)` |
|---:|---:|---|---:|---:|---:|---:|---:|---|---:|
| `210` | `48` | `[1, 9, 23, 0, 15]` | `-4.0` (`-3.9`) | `0.13` | `5.91` | `24.18` | `4.02x` | `+23.4` (`69.3%`) | `2.3e-13` |
| `1000` | `400` | `[1, 25, 102, 32, 240]` | `-9.0` (`-12.1`) | `5.17` | `38.79` | `148.46` | `4.94x` | `-540.6` (`69.1%`) | `8.6e-12` |
| `2310` | `480` | `[1, 50, 114, 180, 135]` | `-55.0` (`-43.5`) | `20.63` | `130.76` | `498.53` | `8.52x` | `-434.9` (`-69.0%`) | `1.8e-12` |
| `4096` | `2048` | `[1, 31, 96, 384, 1536]` | `-16.0` (`-13.7`) | `3.76` | `125.64` | `680.51` | `5.96x` | `-2905.4` (`78.2%`) | `4.7e-11` |
| `30030` | `5760` | `[1, 373, 1624, 2277, 1485]` | `-208.0` (`-232.1`) | `61.84` | `1777.63` | `7951.03` | `18.62x` | `+784.8` (`340.8%`) | `5.8e-11` |

*经验注记与 `M3` 精确 $U_0$ 主/非主分裂（撤回“$-U_0$ 仅支撑于主特征”的误述）*：上述 5 个有限目标上观测到的 $U_1^{(q_\chi=1)} < 0$ 仅作为有限尺度实测记录，不据此推断任何渐近固定符号或交叉尺度。在 $w_-$ 模型（$U_1^{(w_-)} = U_1 - U_0$）中，因 $f_0(n) = \mathbf 1_{z_1 < n < N,\,(n,N)=1}\beta^+(n)$ 既截除了 $1 \le n \le z_1$、又在存在合格素数 $p \le z_1$（$p \nmid N$）时随模 $p$ 变化，**$-U_0$ 在有限计算中并非仅支撑于主特征 $q_\chi = 1$**。Suite 2E 在 5 个目标上对实际合格素数集合实测 $U_0 = U_0^{(q_\chi=1)} + U_0^{(q_\chi > 1)}$ 精确如下：
- `N = 210`（$z_1=3$，合格素数 $\varnothing$）：$U_0 = 4$，主特征 `235/48 = 4.8958`，非主总和 `-0.8958`；
- `N = 1000`（$z_1=3$，合格素数 $\{3\}$）：$U_0 = 29$，主特征 `16695/400 = 41.7375`，非主总和 `-12.7375`；
- `N = 2310`（$z_1=4$，合格素数 $\varnothing$）：$U_0 = 105$，主特征 `50295/480 = 104.78125`，非主总和 `+0.21875`；
- **`N = 4096`**（$z_1=4$，合格素数 $\{3\}$）：直接 $U_0 = \mathbf{110}$，主特征贡献 **`1364 * 227 / 2048 = 151.185546875`**，非主特征总和 **`-41.185546875`**；
- `N = 30030`（$z_1=6$，合格素数 $\varnothing$）：$U_0 = 1352$，主特征 `7786168/5760 = 1351.7653`，非主总和 `+0.2347`。

---

## 第二部分：`IP-41` $(q, 2q)$ 双生的精确秩-1 $C_{\mathrm{odd}}(\chi)$ 投影与受限 1-点/重排定理

### 2.1 精确代数分解与纯奇特征哥德巴赫恒等式

设 $q \ge 5$ 为奇素数，$K_q := \lfloor \log_2(q-1)\rfloor$。在 $(\mathbb Z/2q\mathbb Z)^\times \cong (\mathbb Z/q\mathbb Z)^\times$ 下定义：
$$S_\Lambda^{\mathrm{odd}}(q;\chi) := \sum_{\substack{1 \le n < q \\ 2\nmid n}}\Lambda(n)\chi(n), \qquad D_\Lambda^{\mathrm{odd}}((q,2q);\chi) := \sum_{\substack{q < n < 2q \\ 2\nmid n}}\Lambda(n)\chi(n), \qquad E_2(q;\chi) := (\log 2)\sum_{k=1}^{K_q}\chi(2)^k.$$
则逐点精确有 $S_\Lambda^{\mathrm{cop}(q)}(q;\chi) = S_\Lambda^{\mathrm{odd}}(q;\chi) + E_2(q;\chi)$ 与 $S_\Lambda^{\mathrm{cop}(2q)}(2q;\chi_{2q}) = S_\Lambda^{\mathrm{odd}}(q;\chi) + D_\Lambda^{\mathrm{odd}}((q,2q);\chi)$。

#### 定理 2.1（$(q, 2q)$ 全对角零化与纯奇特征交叉恒等式）`[PROVED UNCONDITIONAL]`
对一切奇素数 $q \ge 5$，恒等成立：
1. **三对角项与 $E_2\text{--}D$ 交叉项恒等为零**：
   $$\frac{1}{q-1}\sum_{\chi\bmod q}\chi(-1)\bigl|S_\Lambda^{\mathrm{odd}}(q;\chi)\bigr|^2 = \frac{1}{q-1}\sum_{\chi\bmod q}\chi(-1)\bigl|D_\Lambda^{\mathrm{odd}}((q,2q);\chi)\bigr|^2 = \frac{1}{q-1}\sum_{\chi\bmod q}\chi(-1)\bigl|E_2(q;\chi)\bigr|^2 = 0,$$
   $$\frac{2}{q-1}\sum_{\chi\bmod q}\chi(-1)\mathop{\mathrm{Re}}\nolimits\!\Bigl(E_2(q;\chi)\,\overline{D_\Lambda^{\mathrm{odd}}((q,2q);\chi)}\Bigr) = 0.$$
2. **$N_0 = q$ 的精确 $2^k$ 素幂公式（关闭 `CATCH-W10-2-3` $q=11$ 细节）**：
   $$R_\Lambda^{\mathrm{cop}(q)}(q) \;=\; 2(\log 2)\sum_{k=1}^{K_q}\Lambda(q - 2^k) \;=\; \frac{2}{q-1}\sum_{\chi\bmod q}\chi(-1)\mathop{\mathrm{Re}}\nolimits\!\Bigl(S_\Lambda^{\mathrm{odd}}(q;\chi)\,\overline{E_2(q;\chi)}\Bigr).$$
   注：当 $q - 2$ 为合数时 $r_{\mathbb P}(q) = 0$，但 $R_\Lambda^{\mathrm{cop}(q)}(q)$ 仍可含一切 $k \ge 1$ 的素幂项 $2^k + p^j = q$——**包括 $k = 1$ 且 $q - 2 = p^j$（$j \ge 2$）的情形**（例如 $q = 11$ 时 $q - 2 = 9 = 3^2$，$k=1$ 项即贡献 $2\log 2\log 3 \approx 1.523000$）；其总体量级恒为 $O((\log q)^3)$。
3. **纯奇特征哥德巴赫恒等式**：记 $\mathcal H_{\mathrm{odd}} := L^2(\{\chi\bmod q : \chi(-1)=-1\})$ 及其内积 $\langle u, v\rangle_{\mathrm{odd}} := \frac{1}{q-1}\sum_{\chi(-1)=-1} u(\chi)\overline{v(\chi)}$。则
   $$R_\Lambda^{\mathrm{cop}(2q)}(2q) \;=\; \frac{2}{q-1}\sum_{\chi\bmod q}\chi(-1)\mathop{\mathrm{Re}}\nolimits\!\Bigl(S_\Lambda^{\mathrm{odd}}\,\overline{D_\Lambda^{\mathrm{odd}}}\Bigr) \;=\; \frac{2}{q-1}\sum_{\chi\bmod q}\chi(-1)\mathop{\mathrm{Re}}\nolimits\!\Bigl(S_\Lambda^{\mathrm{cop}(q)}\,\overline{D_\Lambda^{\mathrm{odd}}}\Bigr) \;=\; -4\mathop{\mathrm{Re}}\nolimits\bigl\langle S_\Lambda^{\mathrm{odd}},\, D_\Lambda^{\mathrm{odd}}\bigr\rangle_{\mathrm{odd}}.$$

**证明**：由特征正交性及模 $q$ 奇偶性直接验证全部四个物理匹配集合为空（两奇数和为偶 $\neq q, 3q$；$2^a+2^b$ 为偶 $\neq q$；$2^k + n = 2q \implies n$ 为偶矛盾；以及 $n - m$ 为偶 $\neq q$ 使无号配对 $\frac{2}{q-1}\sum_{\text{all }\chi}S_\Lambda^{\mathrm{odd}}\overline{D_\Lambda^{\mathrm{odd}}} \equiv 0$，与有号和相减即得 $-4\mathop{\mathrm{Re}}\nolimits\langle S_\Lambda^{\mathrm{odd}}, D_\Lambda^{\mathrm{odd}}\rangle_{\mathrm{odd}}$）。 $\square$

---

### 2.2 秩-1 $C_{\mathrm{odd}}(\chi)$ 正交投影定理（严格分离无条件恒等式与条件渐近，关闭 `CATCH-W10-2-3`）

记 $C_{\mathrm{odd}}(\chi) := \sum_{1 \le n < q,\, 2\nmid n}\chi(n)$（非主偶特征上 $C_{\mathrm{odd}} \equiv 0$，奇特征上 $C_{\mathrm{odd}}(\chi) = (1-2\chi(2))L(0,\chi)$），并记 $S_0 := S_\Lambda^{\mathrm{odd}}(q;\chi_0)$、$D_0 := D_\Lambda^{\mathrm{odd}}((q,2q);\chi_0)$、$E_0 := E_2(q;\chi_0) = K_q\log 2$。记非主偶特征能量为 $\mathcal E_{+,\neq\chi_0}^{\mathrm{lo}} := \frac{1}{q-1}\sum_{\chi\neq\chi_0,\, \chi(-1)=+1}|S_\Lambda^{\mathrm{odd}}(q;\chi)|^2$（$\mathcal E_{+,\neq\chi_0}^{\mathrm{hi}}$ 同理定义于 $D_\Lambda^{\mathrm{odd}}$）。

#### 定理 2.2（$\mathcal H_{\mathrm{odd}}$ 中的精确秩-1 $C_{\mathrm{odd}}$ 正交分解）`[PROVED UNCONDITIONAL]`
对一切奇素数 $q \ge 5$，在 $(q-1)/2$ 维空间 $\mathcal H_{\mathrm{odd}}$ 中无条件成立以下精确 ZFC 恒等式：
1. **精确范数与内积（含 $E_2$ 项）**：
   $$\|C_{\mathrm{odd}}\|_{\mathrm{odd}}^2 = \frac{q-1}{4}, \qquad \langle S_\Lambda^{\mathrm{odd}}, C_{\mathrm{odd}}\rangle_{\mathrm{odd}} = +\frac{1}{2}S_0, \qquad \langle D_\Lambda^{\mathrm{odd}}, C_{\mathrm{odd}}\rangle_{\mathrm{odd}} = -\frac{1}{2}D_0, \qquad \langle E_2, C_{\mathrm{odd}}\rangle_{\mathrm{odd}} = -\frac{1}{2}E_0.$$
2. **精确正交分解**：
   $$S_\Lambda^{\mathrm{odd}} = \frac{2 S_0}{q-1} C_{\mathrm{odd}} + S_\Lambda^{\perp}, \qquad D_\Lambda^{\mathrm{odd}} = -\frac{2 D_0}{q-1} C_{\mathrm{odd}} + D_\Lambda^{\perp}, \qquad S_\Lambda^{\mathrm{cop}(q)} = \frac{2(S_0 - E_0)}{q-1} C_{\mathrm{odd}} + S_\Lambda^{\mathrm{cop}(q),\,\perp},$$
   其中 $S_\Lambda^{\perp}, D_\Lambda^{\perp}, S_\Lambda^{\mathrm{cop}(q),\,\perp}$ 均正交于 $C_{\mathrm{odd}}$。
3. **低半段 $E_2$ 能量修正与严格余项平衡**：
   - 仅取纯奇低半段 $S_\Lambda^{\mathrm{odd}}$（不含 $E_2$）时，秩-1 投影能量 $\frac{S_0^2}{q-1}$ 精确等于其主特征能量，故余项精确满足非主偶-奇平衡：
     $$\|S_\Lambda^{\perp}\|_{\mathrm{odd}}^2 \;\equiv\; \mathcal E_{+,\neq\chi_0}^{\mathrm{lo}}, \qquad \|D_\Lambda^{\perp}\|_{\mathrm{odd}}^2 \;\equiv\; \mathcal E_{+,\neq\chi_0}^{\mathrm{hi}}.$$
   - 对**完整 $N_0 = q$ 和** $S_\Lambda^{\mathrm{cop}(q)} = S_\Lambda^{\mathrm{odd}} + E_2$，因 $\langle E_2, C_{\mathrm{odd}}\rangle_{\mathrm{odd}} = -\frac{1}{2}E_0$，其 $\mathcal H_{\mathrm{odd}}$ 秩-1 投影能量为 $\frac{(S_0 - E_0)^2}{q-1}$，而其主特征能量为 $\frac{(S_0 + E_0)^2}{q-1}$（两者相差 $\frac{4 S_0 E_0}{q-1}$）。
   - 切至 $N_0 = 2q$ 时，$S_\Lambda^{\mathrm{cop}(2q)} = S_\Lambda^{\mathrm{odd}} + D_\Lambda^{\mathrm{odd}}$ 的秩-1 系数相消为 $\frac{2(S_0 - D_0)}{q-1}$，能量为 $\frac{(S_0 - D_0)^2}{q-1}$；而在交叉项中两反号秩-1 分量相乘给出精确分解：
     $$R_\Lambda^{\mathrm{cop}(2q)}(2q) \;=\; \frac{4 S_0 D_0}{q-1} \;-\; 4\mathop{\mathrm{Re}}\nolimits\bigl\langle S_\Lambda^{\perp}, D_\Lambda^{\perp}\bigr\rangle_{\mathrm{odd}}, \qquad \mathop{\mathrm{Re}}\nolimits\bigl\langle S_\Lambda^{\perp}, D_\Lambda^{\perp}\bigr\rangle_{\mathrm{odd}} \;\equiv\; -\mathop{\mathrm{Re}}\nolimits\bigl\langle S_\Lambda^{\mathrm{odd}}, D_\Lambda^{\mathrm{odd}}\bigr\rangle_{\mathrm{even},\,\chi\neq\chi_0}.$$
4. **精确加权互素正性门槛（区分素数对正性）**：
   加权互素正性 $R_\Lambda^{\mathrm{cop}(2q)}(2q) > 0$（注意：它含奇素幂对 $p^a + r^b = 2q$，与纯素数对正性 $r_{\mathbb P}(2q) > 0$ 是不同的判定）严格等价于归一化余弦相关满足精确商门槛
   $$\rho_\perp(q) \;:=\; \frac{\mathop{\mathrm{Re}}\nolimits\langle S_\Lambda^{\perp}, D_\Lambda^{\perp}\rangle_{\mathrm{odd}}}{\|S_\Lambda^{\perp}\|_{\mathrm{odd}}\|D_\Lambda^{\perp}\|_{\mathrm{odd}}} \;<\; \Theta_{\mathrm{cop}}(q) \;:=\; \frac{S_0 D_0/(q-1)}{\|S_\Lambda^{\perp}\|_{\mathrm{odd}}\|D_\Lambda^{\perp}\|_{\mathrm{odd}}}.$$
   由素数定理（`[PROVED UNCONDITIONAL]`），$S_0 \sim q,\, D_0 \sim q$ 且 $2\|S_\Lambda^{\perp}\|_{\mathrm{odd}}^2 = \sum_{n<q, 2\nmid n}\Lambda(n)^2 - \frac{2 S_0^2}{q-1} \sim q\log q$，故 $\Theta_{\mathrm{cop}}(q) \sim \frac{2}{\log q}$。

#### 推论 2.2A（严格分级的条件渐近）
- **`[CONDITIONAL ON RH]`**：$S_0 - D_0 = O(q^{1/2}\log^2 q)$，故 $S_\Lambda^{\mathrm{cop}(2q)}$ 中的秩-1 $C_{\mathrm{odd}}$ 能量由 $\sim q$ 骤降至 $\frac{(S_0 - D_0)^2}{q-1} = O((\log q)^4)$（无条件由 PNT 仅为 $o(q)$）。
- **`[CONDITIONAL ON HARDY-LITTLEWOOD]`**：在 Hardy–Littlewood 渐近 $R_\Lambda^{\mathrm{cop}(2q)}(2q) \sim 4 C_2 q$ 下，$\mathop{\mathrm{Re}}\nolimits\langle S_\Lambda^{\perp}, D_\Lambda^{\perp}\rangle_{\mathrm{odd}} \sim (1 - C_2) q$ 且 $\rho_\perp(q) \sim \frac{2(1 - C_2)}{\log q} \approx \frac{0.6797}{\log q}$。
- **关于二元奇偶模型 $w_-$ 的注记**：Selberg 奇偶模型 $w_-(m, n) = 1 - \lambda(m)\lambda(n)$ 是双变量权（需将 $\lambda\Lambda$ 与 $\Lambda$ 并列做独立向量分解），不能直接等同于上述单向量 $\Lambda$ 的 $\rho_\perp(q)$ 商。

**定理 2.2 证明**：由 Parseval 分别计算全 $\chi$ 之和并扣除 $\chi_0$（注意非主偶特征上 $C_{\mathrm{odd}} \equiv 0$）：物理空间中 $E_2$ 支撑在偶数 $2^k \in (0,q)$ 而 $C_{\mathrm{odd}}$ 支撑在奇数 $\in (0,q)$，支撑完全无交，故全 $\chi$ 内积为 $0$，扣除 $\chi_0$ 项 $\frac{1}{2}E_0$ 即得 $\langle E_2, C_{\mathrm{odd}}\rangle_{\mathrm{odd}} = -\frac{1}{2}E_0$。其余各项直接由勾股定理及定理 2.1(1),(3) 推出。 $\square$

---

### 2.3 Hadamard 奇偶可恢复反例、精确 1-点对角和与受限奇偶盲重排定理（关闭 `CATCH-W10-2-1/2/12`、`M2`、`B3-3`、`B5-1`、`B5-2`）

#### 命题 2.3A（撤回普遍纵向谱禁令：GRH 下完整纵坐标多重集恢复特征奇偶）`[CONDITIONAL ON GL(1)-GRH]`
原稿声称“任何仅依赖各单条 $L(s,\chi)$ 自身纵向零点谱 $\{\gamma_\chi\}$ 的泛函均无法区分奇偶/哥德巴赫信号”是**错误的**，现予以彻底撤回。事实如下：
对任意本原特征 $\chi \bmod q$（奇偶指标 $\mathfrak a \in \{0, 1\}$），记 $H_\chi(x) := \sum_{j}\frac{x - 1/2}{(x - 1/2)^2 + \gamma_j^2}$（按零点出现次数**计重数**求和，其中 $\rho_j = \frac{1}{2} + i\gamma_j$）。由 completed $L$-函数 $\xi(s,\chi) = (q/\pi)^{(s+\mathfrak a)/2}\Gamma((s+\mathfrak a)/2)L(s,\chi)$ 的 Hadamard 对数微分及函数方程 $\mathop{\mathrm{Re}}\nolimits B(\chi) = -\sum_j \mathop{\mathrm{Re}}\nolimits(1/\rho_j)$，对一切实数 $x > 1/2$ 精确成立：
$$2 H_\chi(x) \;=\; \log\frac{q}{\pi} \;+\; \psi\!\left(\frac{x + \mathfrak a}{2}\right) \;+\; 2\mathop{\mathrm{Re}}\nolimits\frac{L'}{L}(x, \chi).$$
当 $x \to +\infty$ 时，$\bigl|2\mathop{\mathrm{Re}}\nolimits\frac{L'}{L}(x,\chi)\bigr| \le 2\sum_{n\ge 2}\Lambda(n)n^{-x} = 2\bigl|\frac{\zeta'}{\zeta}(x)\bigr| = O(2^{-x})$，而由 Stirling 展开 $\psi((x+\mathfrak a)/2) - \psi(x/2) = \frac{\mathfrak a}{x} + O(x^{-2})$，故
$$x\Bigl[2 H_\chi(x) - \log\frac{q}{\pi} - \psi\!\left(\frac{x}{2}\right)\Bigr] \;\longrightarrow\; \mathfrak a \in \{0, 1\} \qquad (x \to +\infty).$$
由此可见，在 GRH 下每条 $L(s,\chi)$ 的完整纵坐标多重集 $\{\gamma_j\}$ **唯一决定了其奇偶 $\mathfrak a$**（进而决定了全部实 $x > 1$ 上的 $2\mathop{\mathrm{Re}}\nolimits\frac{L'}{L}(x,\chi)$）。随意把奇偶标签 $\chi(-1)$ 重新贴到另一条特征的零点谱上会破坏上述必要 Hadamard 恒等式。因此，下文定理 2.3 严格限定于以下三类明确操作：(a) 截断显式公式的 **1-点对角和**；(b) 忽略 Hadamard 奇偶约束的**独立均匀奇偶盲重排**；(c) 记非主特征上量 $f(\chi)$ 的归一化带号与无号均值为 $s := \frac{1}{q-1}\sum_{\chi\neq\chi_0}\chi(-1)f(\chi)$ 与 $u := \frac{1}{q-1}\sum_{\chi\neq\chi_0} f(\chi)$——当两奇偶条件均值相等（$\mu_+ = \mu_- = K \in \mathbb R$，特别涵盖赋予相同已求值标量 $K$）时，对一切 $K \in \mathbb R$ 无条件成立线性恒等式 $s = -\frac{K}{q-1}$ 与 $(q-2)s = -u$，且**严格在附加条件 $K \neq 0$（从而 $u \neq 0$）下**成立商 $s/u = -\frac{1}{q-2}$；对于期望意义下两奇偶条件均值相等的随机统计量，线性恒等式在期望意义下成立，于 $\mathbb E[u] \neq 0$ 时确定**期望之比** $\mathbb E[s]/\mathbb E[u] = -\frac{1}{q-2}$，而非**比值之期望** $\mathbb E[s/u]$。**仅共享同一数学公式而分别求值于各特征零点谱并无此分解**（例如下文定理 2.3(1) 中的同一核 $F(\chi) = \sum_{|\gamma_j|\le T} (\frac{1}{4}+\gamma_j^2)^{-1}$，在 $\mathrm{GL}(1)$-GRH 下其无号归一化均值为 $\log\frac{q}{\pi}+\frac{1}{2}(\psi(1/2)+\psi(1))+O(\frac{\log^2 q}{q}) = \log q + O(1)$，带号归一化均值为 $-\log 2 + O(\frac{\log^2 q}{q})$，其比值绝对值 $|s/u|$ 具双侧量级 $\Theta(1/\log q)$、带号比值主阶 $-\frac{\log 2}{\log q}$，绝非 $O(1/q)$）。

---

现对非主（即本原）特征 $\chi \bmod q$ 与半整数截断 $X_\alpha := \alpha q - \frac{1}{2}$（$\alpha \in \{1, 2\}$），取零点避让高度 $T \in [q, q+1]$。令 $j$ 指标遍历 $L(s,\chi)$ 全部非平凡零点的**不同出现（计重数，不作任何零点单纯性假设）**。因 $\alpha = 1$ 时 $S_\Lambda^{\mathrm{cop}(q)}(q;\chi) = \psi(X_1, \chi)$，$\alpha = 2$ 时扣除 $2^k < 2q$ 仅差 $O(\log q)$，截断显式公式在 `GL(1)`-GRH 下给出：
$$S_\Lambda^{\mathrm{cop}(\alpha q)}(\alpha q;\chi) \;=\; M(\alpha q;\chi) + E(\alpha q;\chi), \qquad M(\alpha q;\chi) := -X_\alpha^{1/2}\sum_{|\gamma_j|\le T}\frac{X_\alpha^{i\gamma_j}}{\frac{1}{2}+i\gamma_j}, \qquad |E(\alpha q;\chi)| \ll (\log q)^2.$$
在 GRH 下 $|M(\alpha q;\chi)| \ll q^{1/2}(\log q)^2$。展开模平方 $|S|^2 = |M|^2 + 2\mathop{\mathrm{Re}}\nolimits(M\bar E) + |E|^2$（**必须保留平方交叉项 $2\mathop{\mathrm{Re}}\nolimits(M\bar E) = O(q^{1/2}\log^4 q)$**！），并按零点出现指标 $j_1 = j_2$ 与 $j_1 \neq j_2$（而非 $\gamma_1 \neq \gamma_2$！）精确拆分 $|M|^2$：
$$\bigl|S_\Lambda^{\mathrm{cop}(\alpha q)}(\alpha q;\chi)\bigr|^2 \;=\; \underbrace{X_\alpha\sum_{|\gamma_j|\le T}\frac{1}{\frac{1}{4}+\gamma_j^2}}_{D_{\mathrm{diag}}(\alpha q;\chi)} \;+\; \underbrace{X_\alpha\sum_{\substack{|\gamma_{j_1}|,|\gamma_{j_2}|\le T \\ j_1 \neq j_2}}\frac{X_\alpha^{i(\gamma_{j_1}-\gamma_{j_2})}}{(\frac{1}{2}+i\gamma_{j_1})(\frac{1}{2}-i\gamma_{j_2})}}_{O_{\mathrm{off}}(\alpha q;\chi)} \;+\; O\bigl(q^{1/2}(\log q)^4\bigr).$$

#### 定理 2.3（精确 1-点对角和、独立奇偶盲重排期望与非对角相位和变号）
设 $q \ge 5$ 为奇素数，记实际主特征和 $A_0(\alpha q) := S_\Lambda^{\mathrm{cop}(\alpha q)}(\alpha q;\chi_0)$、精确物理平方范数 $V(\alpha q) := \sum_{1\le n < \alpha q,\, (n,\alpha q)=1}\Lambda(n)^2$，记 $B \in \bigl\{\frac{A_0(\alpha q)^2}{q-1},\, \frac{X_\alpha^2}{q-1}\bigr\}$ 为实际主基线或模型主基线。

1. **精确 1-点对角奇偶和（带号与无号均值）及 $N_0 = q$ 假阳性** `[CONDITIONAL ON GL(1)-GRH]`：
   按零点出现计重数，记 $F(\chi) := \sum_{|\gamma_j|\le T}(\frac{1}{4}+\gamma_j^2)^{-1}$，则：
   $$\frac{1}{q-1}\sum_{\chi\neq\chi_0}\chi(-1)\,D_{\mathrm{diag}}(\alpha q;\chi) \;=\; -(\log 2)\,\alpha q \;+\; O\bigl((\log q)^2\bigr),$$
   且同一纵坐标核的无号归一化均值精确满足
   $$\frac{1}{q-1}\sum_{\chi\neq\chi_0} F(\chi) \;=\; \log\frac{q}{\pi} \;+\; \frac{\psi(1/2) + \psi(1)}{2} \;+\; O\!\left(\frac{\log^2 q}{q}\right) \;=\; \log q \;+\; O(1).$$
   - 配模型主基线 $B_{\mathrm{mod}} = \frac{X_\alpha^2}{q-1} = \alpha^2 q + O(1)$，1-点预测为 $\widehat R_{\mathrm{1pt}}^{\mathrm{mod}}(\alpha q) = (\alpha^2 - \alpha\log 2)q + O((\log q)^2)$，在零哥猜奇素数 $N_0 = q$（$q-2$ 合数）处给出 **`+(1 - \log 2)q \approx +0.306853\,q > 0`** 宏观假阳性（配实际主基线 $B_{\mathrm{act}} = \frac{A_0^2}{q-1}$ 时在 RH 下相差 $O(q^{1/2}\log^2 q)$，主阶仍为 $+(1-\log 2)q$）。
   - 与精确显式公式平方合并不失一般性地保留交叉项与主基线替换误差 $O(q^{1/2}\log^4 q)$：
     $$R_\Lambda^{\mathrm{cop}(\alpha q)}(\alpha q) \;=\; (\alpha^2 - \alpha\log 2)q \;+\; \mathcal O_{\mathrm{off}}(\alpha q) \;+\; O\bigl(q^{1/2}(\log q)^4\bigr), \qquad \mathcal O_{\mathrm{off}}(\alpha q) := \frac{1}{q-1}\sum_{\chi\neq\chi_0}\chi(-1)\,O_{\mathrm{off}}(\alpha q;\chi).$$
2. **精确独立奇偶盲重排期望与等标量 / 等奇偶条件均值分解（关闭 `CATCH-W10-2-1/12`、`M2`、`B3-3`、`B5-1`、`B5-2`）**：
   - **重排恒等式与等奇偶条件均值分解 `[PROVED UNCONDITIONAL]`**：对 $(q-2)$ 个非主特征作独立均匀随机重排 $\pi \in S_{q-2}$（忽略命题 2.3A 的 Hadamard 奇偶约束），无论采用实际基线 $B = A_0^2/(q-1)$ 还是模型基线 $B = X_\alpha^2/(q-1)$，精确重排期望恒为：
     $$\mathbb E_\pi\!\left[B \;+\; \frac{1}{q-1}\sum_{\chi\neq\chi_0}\chi(-1)\bigl|S_\Lambda^{\mathrm{cop}(\alpha q)}(\alpha q;\pi(\chi))\bigr|^2\right] \;=\; B \;-\; \frac{V - A_0^2/(q-1)}{q - 2}.$$
     （由 PNT 知 $V \sim \alpha q\log q$，故第二项为 $-\alpha\log q + O(1)$：对 $B_{\mathrm{mod}}$ 给出 $\alpha^2 q - \alpha\log q + O(1)$，在 $N_0 = q$ 产生 `+q` 假阳性、在 $N_0 = 2q$ 产生 `+4q` 丢失奇异级数亏空。）
     一般地，对任意赋于非主特征的量 $f(\chi)$，记归一化带号和与无号和 $s := \frac{1}{q-1}\sum_{\chi\neq\chi_0}\chi(-1) f(\chi)$、$u := \frac{1}{q-1}\sum_{\chi\neq\chi_0} f(\chi)$ 以及两奇偶条件均值 $\mu_+ := \frac{2}{q-3}\sum_{\chi\neq\chi_0,\chi(-1)=+1} f(\chi)$ 与 $\mu_- := \frac{2}{q-1}\sum_{\chi(-1)=-1} f(\chi)$。当两奇偶条件均值相等（$\mu_+ = \mu_- =: K \in \mathbb R$，特别涵盖对所有非主特征赋予同一已求值标量常数 $K$）时，对**一切** $K \in \mathbb R$ 无条件成立线性恒等式：
     $$s \;=\; -\frac{K}{q-1}, \qquad (q-2)\,s \;=\; -u \qquad \Bigl(\text{其中 } u = \frac{q-2}{q-1}K\Bigr),$$
     且**严格在附加假设 $K \neq 0$（等价于 $u \neq 0$）下**成立商恒等式：
     $$\frac{s}{u} \;=\; \frac{\sum_{\chi\neq\chi_0}\chi(-1) f(\chi)}{\sum_{\chi\neq\chi_0} f(\chi)} \;=\; -\frac{1}{q-2} \qquad (K \neq 0).$$
     （$K = 0$ 边界见证：在 $q = 5$ 对唯一非主偶特征赋值 $0$、两奇特征赋值 $1, -1$，则 $\mu_+ = \mu_- = K = 0$，无条件满足 $s = -K/4 = 0$ 与 $3s = -u = 0$，但商 $s/u = 0/0$ 无定义。）
     对于在期望意义下满足 $\mathbb E[\mu_+] = \mathbb E[\mu_-] = K$（例如期望独立于特征奇偶 $\chi(-1)$）的**随机统计量**，线性恒等式在期望意义下成立：$\mathbb E[s] = -\frac{K}{q-1}$ 且 $(q-2)\mathbb E[s] = -\mathbb E[u]$；从而在 $\mathbb E[u] \neq 0$ 时断言的是**期望之比** $\frac{\mathbb E[s]}{\mathbb E[u]} = -\frac{1}{q-2}$，必须与**比值之期望** $\mathbb E[s/u]$ 严格区分（例如在 $q = 5$ 取独立均匀 $X, Y \in \{1, 3\}$ 并对非主偶与两奇特征依次赋值 $(X, Y, Y)$，则 $\mathbb E[\mu_+] = \mathbb E[\mu_-] = 2$、$\mathbb E[s]/\mathbb E[u] = -\frac{1}{3}$，而 $\mathbb E[s/u] = \frac{1}{4}\bigl(-\frac{1}{3}-\frac{5}{7}+\frac{1}{5}-\frac{1}{3}\bigr) = -\frac{31}{105} \neq -\frac{1}{3}$）。**仅共享同一公式本身不提供任何此类分解**。
   - **纵坐标核反照例 `[CONDITIONAL ON GL(1)-GRH]`**：将同一核公式 $F(\chi) = \sum_{|\gamma_j|\le T}(\frac{1}{4}+\gamma_j^2)^{-1}$ 分别求值于各特征自身零点谱 $\{\gamma_j(\chi)\}$ 时，由本定理 (1)（依赖 $\mathrm{GL}(1)$-GRH）：其带号归一化均值为 $s = -\log 2 + O(\frac{\log^2 q}{q})$，而其无号归一化均值为 $u = \log\frac{q}{\pi} + \frac{1}{2}(\psi(1/2) + \psi(1)) + O(\frac{\log^2 q}{q}) = \log q + O(1)$（既有上界亦有匹配下界），因此带号与无号均值之比的**绝对值** $|s/u|$ 具有精确双侧量级 **$\Theta(1/\log q)$**（$|s/u|$ 的正主阶为 $\frac{\log 2}{\log q}$，而带号比值 $s/u$ 本身主阶为 $-\frac{\log 2}{\log q}$），绝非 $O(1/q)$。
3. **非对角零点对相位和的条件渐近**：
   - 在 $N_0 = q$（$q-2$ 合数，故 $R_\Lambda^{\mathrm{cop}(q)}(q) = O(\log^3 q)$）：**`[CONDITIONAL ON GL(1)-GRH]`** 下即成立
     $$\mathcal O_{\mathrm{off}}(q) \;=\; -(1 - \log 2)q \;+\; O\bigl(q^{1/2}(\log q)^4\bigr) \;\approx\; -0.306853\,q \;<\; 0.$$
   - 在 $N_0 = 2q$：**`[CONDITIONAL ON GL(1)-GRH + HARDY-LITTLEWOOD]`**（$R_\Lambda^{\mathrm{cop}(2q)}(2q) \sim 4 C_2 q$）下成立
     $$\mathcal O_{\mathrm{off}}(2q) \;\sim\; (4 C_2 - 4 + 2\log 2)q \;\approx\; +0.026942\,q \;>\; 0.$$

> **关于 $q$-方向对关联（$q$-aspect pair correlation）的诚实注记（关闭 `CATCH-W10-2-1`）**：原稿声称“平坦极限 GUE 形态因子 $b(\tau)\equiv 1$（$\tau \ge 1$）导致连通对关联在 $\alpha = 1, 2$ 精确相消”已被撤回。一方面，在实际半整数截断 $X_1 = q - \frac{1}{2}$ 处，归一化频率 $\frac{\log X_1}{\log q} = \frac{\log(q - 1/2)}{\log q} < 1$（严格小于 $1$）；另一方面，即便在极限形态因子变平的区域，它也不控制式中的高度衰减权 $\bigl((\frac{1}{2}+i\gamma_1)(\frac{1}{2}-i\gamma_2)\bigr)^{-1}$ 或按奇偶条件化的低阶误差项（参见 $q$-aspect pair correlation，arXiv:2108.10238 §§1.1–1.3）。

**定理 2.3 证明要点（关闭 `CATCH-W10-2-2`、`B3-3`、`B5-1`、`B5-2` 全部细节）**：
- **(1)** 在命题 2.3A 中取 $x = 1$ 得 $\sum_j (\frac{1}{4}+\gamma_j^2)^{-1} = \log\frac{q}{\pi} + \psi(\frac{1+\mathfrak a}{2}) + 2\mathop{\mathrm{Re}}\nolimits\frac{L'}{L}(1,\chi)$。
  - *对角截断尾*：由 Riemann–von Mangoldt 局部密度，$|\gamma_j| > T$（$T \in [q, q+1]$）的尾和为 $\sum_{|\gamma_j| > T}(\frac{1}{4}+\gamma_j^2)^{-1} \ll \sum_{m \ge q}\frac{\log(qm)}{m^2} \ll \frac{\log q}{q}$，乘以 $X_\alpha$ 后仅耗 $O(\log q)$。
  - *奇偶计数与双伽马差*：$(q-3)/2$ 个非主偶特征与 $(q-1)/2$ 个奇特征配 $\psi(1/2)-\psi(1) = -2\log 2$，给出带号平均 $\frac{1}{2}(\psi(1/2)-\psi(1)) - \frac{1}{q-1}(\log\frac{q}{\pi}+\psi(1/2)) = -\log 2 + O(\frac{\log q}{q})$。独立积分核对：将 $\frac{1}{\cosh(\pi\gamma)} = \frac{2}{\pi}\sum_{m=0}^\infty \bigl(\frac{2m+1/2}{(2m+1/2)^2+\gamma^2} - \frac{2m+3/2}{(2m+3/2)^2+\gamma^2}\bigr)$ 两两配对使其绝对控制收敛，逐项积分得 $J_0 = \frac{1}{4}\int_{-\infty}^\infty \frac{d\gamma}{(1/4+\gamma^2)\cosh(\pi\gamma)} = \sum_{n=0}^\infty \frac{(-1)^n}{n+1} = \log 2$。
  - *$2\mathop{\mathrm{Re}}\nolimits\frac{L'}{L}(1,\chi)$ 带号均值经 $Y = q^2$ 分部求和达到 $O(q^{-1}\log^2 q)$*：对本原 $\chi\bmod q$，记 $\psi_\chi(t) = \sum_{n\le t}\Lambda(n)\chi(n)$。在 GRH 下 $|\psi_\chi(t)| \ll t^{1/2}\log^2(qt)$。对 $Y = q^2$ 分部求和：
    $$-\frac{L'}{L}(1,\chi) = \sum_{n\le q^2}\frac{\Lambda(n)\chi(n)}{n} - \frac{\psi_\chi(q^2)}{q^2} + \int_{q^2}^\infty \frac{\psi_\chi(t)}{t^2}\,dt,$$
    尾项边界与积分由 $|\psi_\chi(t)|/t^2 \ll t^{-3/2}\log^2(qt)$ 精确界为 $O(q^{-1}\log^2 q)$（更正原稿误写 $O(q^{-1/2}\log^2 q)$）。主和按 $\chi(-1)$ 平均后由正交性化为 $\sum_{n\le q^2,\, n\equiv -1\pmod q}\frac{\Lambda(n)}{n} - \frac{1}{q-1}\sum_{n\le q^2,\, q\nmid n}\frac{\Lambda(n)}{n} = O(\frac{\log^2 q}{q})$（代入 Hadamard 公式时乘系数 $2$ 仍为 $O(\frac{\log^2 q}{q})$）。乘以 $X_\alpha$ 得总对角和误差 $O((\log q)^2)$。
  - *无号均值的匹配渐近与下界（关闭 `B3-3`）*：将上述 $Y = q^2$ 分部求和平均步骤中的权 $\chi(-1)$ 替换为 $+1$（无号平均）：主和由正交性化为 $\sum_{n\le q^2,\, n\equiv 1\pmod q}\frac{\Lambda(n)}{n} - \frac{1}{q-1}\sum_{n\le q^2,\, q\nmid n}\frac{\Lambda(n)}{n}$，其中 **$n = 1$ 项因 $\Lambda(1) = 0$ 严格消去**，余下同余列 $n = mq + 1$（$1 \le m \le q-1$）贡献 $\le \sum_{m=1}^{q-1}\frac{\log(q^2)}{mq} = O(\frac{\log^2 q}{q})$，扣除项为 $O(\frac{\log q}{q})$，尾项仍为 $O(\frac{\log^2 q}{q})$。结合 $\frac{q-2}{q-1}\log\frac{q}{\pi} + \frac{\frac{q-3}{2}\psi(1/2) + \frac{q-1}{2}\psi(1)}{q-1} = \log\frac{q}{\pi} + \frac{1}{2}(\psi(1/2)+\psi(1)) - \frac{\log(q/\pi)+\psi(1/2)}{q-1}$ 与 $O(\frac{\log q}{q})$ 截断尾，即得
    $$\frac{1}{q-1}\sum_{\chi\neq\chi_0} F(\chi) \;=\; \log\frac{q}{\pi} \;+\; \frac{\psi(1/2)+\psi(1)}{2} \;+\; O\!\left(\frac{\log^2 q}{q}\right) \;=\; \log q + O(1),$$
    从而严格确立了带号/无号均值比绝对值 $|s/u|$ 的双侧量级 $\Theta(1/\log q)$（带号主阶 $-\frac{\log 2}{\log q}$）。
  - *平方交叉与基线替换*：$|2\mathop{\mathrm{Re}}\nolimits(M\bar E)| + |E|^2 \ll q^{1/2}(\log q)^4$，且在 RH 下 $A_0 = X_\alpha + O(q^{1/2}\log^2 q) \implies \frac{A_0^2}{q-1} = \frac{X_\alpha^2}{q-1} + O(q^{1/2}\log^2 q)$，合并总误差为 $O(q^{1/2}(\log q)^4)$。
- **(2)** 重排期望由精确 Parseval $\frac{1}{q-1}\sum_{\chi\neq\chi_0}|S_\Lambda^{\mathrm{cop}}(\chi)|^2 = V - \frac{A_0^2}{q-1}$ 与 $\mathbb E_\pi[\pi^{-1}(\psi)(-1)] = \frac{(q-3)/2 - (q-1)/2}{q-2} = -\frac{1}{q-2}$ 即毕；等奇偶条件均值分解由 $s = \frac{1}{q-1}\bigl(\frac{q-3}{2}\mu_+ - \frac{q-1}{2}\mu_-\bigr) = -\frac{K}{q-1}$ 与 $u = \frac{1}{q-1}\bigl(\frac{q-3}{2}\mu_+ + \frac{q-1}{2}\mu_-\bigr) = \frac{q-2}{q-1}K$（当 $\mu_+ = \mu_- = K \in \mathbb R$）对一切 $K$ 无条件证得 $(q-2)s = -u$，仅当 $K \neq 0$（从而 $u \neq 0$）时两式相除得 $s/u = -\frac{1}{q-2}$；对随机统计量取线性期望得 $\mathbb E[s] = -\frac{K}{q-1}$、$(q-2)\mathbb E[s] = -\mathbb E[u]$ 及 $\mathbb E[s]/\mathbb E[u] = -\frac{1}{q-2}$（$\mathbb E[u]\neq 0$），而 $q=5$ 的确定性 $K = 0$ 见证 $(0, 1, -1)$ 与随机见证（自 $\{1, 3\}^2$ 等概率独立抽取 $(X, Y)$ 并映射为三元组 $(X, Y, Y)$ 赋给非主偶与两奇特征）两见证直接验证了 $K \neq 0$ 条件及 $\mathbb E[s]/\mathbb E[u]$ 与 $\mathbb E[s/u]$ 之别；纵坐标核反照例即由 (1) 的带号与无号渐近式直接相除得到。
- **(3)** 直接由 (1) 的关系式解出 $\mathcal O_{\mathrm{off}}(\alpha q)$。 $\square$

---

### 2.4 Bluestein 精确特征 FFT 与双基线代理数值解剖（Suites 3 & 4）`[EMPIRICAL]`

1. **Suite 3（`q = 11` $E_2$/$k=1$ 专项核验 + 6 个 $q-2$ 合数奇素数 $q \in \{101, 251, 509, 1019, 2333, 4001\}$，关闭 `CATCH-W10-2-3/13`）**：
   - **`q = 11` 专项检验**：$q - 2 = 9 = 3^2$（合数，故 $r_{\mathbb P}(11) = 0$），$k = 1$ 项精确贡献 $2\log 2\log 3 = \mathbf{1.523000}$，总 $R_\Lambda^{\mathrm{cop}(11)}(11) = 5.7436$；完整 $q$ 的秩-1 $C_{\mathrm{odd}}$ 能量 $(S_0-E_0)^2/10 = \mathbf{1.3492}$ 严格区别于主特征能量 $(S_0+E_0)^2/10 = \mathbf{6.1340}$（纯奇 $S_0^2/10 = 3.3092$）。
   - **断言容差与实测浮点残差（零硬编码 `0.0e+00`）**：$q = 101$ 处 Bluestein vs 暴力 DFT 与 $C_{\mathrm{odd}}=(1-2\chi(2))L(0,\chi)$ 均 `< 1e-10`；四项对角/交叉零化实测最大残差 `1.4e-13` 至 `7.4e-11`（容差 `< 1e-9`）；全部投影/余额/内积恒等式误差 `< 1e-8`：

| $q$ | $R_\Lambda^{\mathrm{cop}}(q)$ | $R_\Lambda^{\mathrm{cop}}(2q)$ (HL / $r_{\mathbb P}$) | 实测最大对角残差 | 纯奇秩-1 能量 $q\to 2q$ (衰减倍数) | 全 $q$ 秩-1 vs 主项 $(S_0\mp E_0)^2/(q-1)$ | $\rho_\perp(q) < \Theta_{\mathrm{cop}}(q)$ | `std / mean_gap` $[q]$ (偶/奇) ; $[2q]$ (偶/奇) |
|---:|---:|---:|---:|---:|---:|---|---|
| `101` | `11.35` | `261.6` (`269.4` / `17`) | `1.4e-13` | `80.8 → 2.86` (**`28.3x`**) | `73.5` / `88.4` | `+0.2867 < 0.8998` | `1.27 / 1.68` ; `1.22 / 1.68` |
| `251` | `1.52` | `696.9` (`665.5` / `29`) | `4.5e-12` | `231.2 → 0.38` (**`609.7x`**) | `222.0` / `240.6` | `+0.1748 < 0.6339` | `1.36 / 1.51` ; `1.79 / 3.20` |
| `509` | `0.00` | `1317.8` (`1346.7` / `39`) | `7.0e-12` | `496.7 → 0.09` (**`5,780x`**) | `485.8` / `507.7` | `+0.1689 < 0.5150` | `1.50 / 1.92` ; `2.27 / 2.65` |
| `1019` | `0.00` | `2756.6` (`2693.5` / `65`) | `1.5e-11` | `990.7 → 0.10` (**`9,924x`**) | `978.5` / `1003.1` | `+0.1368 < 0.4393` | `1.78 / 2.19` ; `3.04 / 3.52` |
| `2333` | `10.71` | `5900.4` (`6163.3` / `111`) | `6.3e-11` | `2287.8 → 0.59` (**`3,890x`**) | `2272.7` / `2302.9` | `+0.1364 < 0.3733` | `2.13 / 2.80` ; `2.96 / 3.52` |
| `4001` | `0.00` | `10041.8` (`10567.9` / `159`) | `7.4e-11` | `3964.2 → 0.01` (**`367,617x`**) | `3949.0` / `3979.4` | `+0.1241 < 0.3375` | `2.37 / 3.04` ; `3.16 / 3.99` |

（可见 `std / mean_gap` 在 $q=101$ 处为 `1.27`（$[q]$ 偶）与 `1.22`（$[2q]$ 偶），至 $q=4001$ 增长至 `2.37–3.04`（$[q]$）与 `3.16–3.99`（$[2q]$），更正原稿笼统的 `4–6` 范围。）

2. **Suite 4（Hadamard 奇偶恢复、`M2`/`B3-3`/`B5-1`/`B5-2` 无条件等奇偶条件均值保护与随机见证 vs GRH 纵坐标核 $2\mathop{\mathrm{Re}}\nolimits(L'/L)$ 与精确无号均值对照、$J_0 = \log 2$、双基线精确重排期望与推断 1-点非对角代理，关闭 `CATCH-W10-2-1/12`、`M2`、`B3-3`、`B5-1`、`B5-2`）**：
   - **Hadamard 奇偶恢复**：$x[\psi((x+1)/2)-\psi(x/2)]$ 在 $x=10^4$ 处为 `1.0000500`（$\to 1$）；$|-\zeta'/\zeta(40)|/(\log 2 \cdot 2^{-40}) = 1.00000014$（$\to 1$）；
   - **双伽马积分、无条件等奇偶条件均值保护检验（`B5-1` / `B8-3`）与 GRH 纵坐标核 $2\mathop{\mathrm{Re}}\nolimits(L'/L)$ 及精确无号均值对照（`B5-2`）**：$J_0 = \log 2$ 误差 `2.22e-16`（容差 `< 1e-12`）。在精确有理数 `Fraction` 下分别验证三项 `B5-1` 见证：两项确定性等均值例经 `u != 0` 守卫辅助函数 `check_equal_means` 核验——(i) 在 $q \in \{101, 251, 443\}$ 上，非常数序列于 $K = 3.25 \neq 0$ 精确满足 $s = -K/(q-1),\; (q-2)s = -u$ 且验证 $s/u = -1/(q-2)$；(ii) 在 $q = 5, K = 0$ 见证 `(0, 1, -1)` 上精确验证 $s = 0,\; u = 0,\; 3s = -u$ 且守卫跳过 `0/0` 除法；而 (iii) 在 $q = 5$ 随机见证（自 $\{1, 3\}^2$ 等概率独立抽取 $(X, Y)$ 并映射为三元组 $(X, Y, Y)$ 赋给非主偶与两奇特征）上，因 $X \neq Y$ 时逐样本等均值前提不成立，由独立的精确 `Fraction` 代码段验证（显式检查 $X + 2Y \ge 3$ 与 $\mathbb E[u] \neq 0$），精确得 $\mathbb E[s]/\mathbb E[u] = \mathbf{-1/3}$ 而 $\mathbb E[s/u] = \mathbf{-31/105} \neq -1/3$。再按 $X = q^2$ 截断 Hadamard 恒等式（显式验证 $\Lambda(1)=0$，并保留 §2.3 证明中系数 `2`）对比 GRH 核 $1/(\frac{1}{4}+\gamma^2)$ 的带号与无号归一化均值：
     - $q = 101$：加倍项 **$2\mathop{\mathrm{Re}}\nolimits(L'/L)$** 截断带号均值 `+0.12482`（`0.59b`，其中 $b = \log^2 q / q$；对应未加倍 $\mathop{\mathrm{Re}}\nolimits(L'/L)$ 截断带号均值为 `+0.062407582` 即 `0.2959325b`）；GRH 核带号均值 `s = -0.5834`，无号均值 `u = 2.2772` vs 理论渐近 $\log(q/\pi)+\frac{1}{2}(\psi(1/2)+\psi(1)) = \mathbf{2.2000}$（差 `0.37b`），实测 $s/u < 0$ 且 `|s/u| = 0.2562 >> 1/(q-2) = 0.0101`；
     - $q = 251$：加倍项 **$2\mathop{\mathrm{Re}}\nolimits(L'/L)$** 截断带号均值 `+0.04934`（`0.41b`；未加倍 `Re = +0.02467`）；带号均值 `s = -0.6535`，无号均值 `u = 3.1347` vs 理论渐近 **`3.1104`**（差 `0.20b`），实测 `|s/u| = 0.2085 >> 1/(q-2) = 0.0040`；
     - $q = 443$：加倍项 **$2\mathop{\mathrm{Re}}\nolimits(L'/L)$** 截断带号均值 `+0.03533`（`0.42b`；未加倍 `Re = +0.01766`）；带号均值 `s = -0.6646`，无号均值 `u = 3.6840` vs 理论渐近 **`3.6785`**（差 `0.07b`），实测 `|s/u| = 0.1804 >> 1/(q-2) = 0.0023`。
   - **实际基线（`act`, $B=A_0^2/(q-1)$）vs 模型基线（`mod`, $B=X_\alpha^2/(q-1)$）完整对照**（注：表中 `proxy_off` 均明确标注为由 $R - (B - \alpha q\log 2)$ 反推的**推断 1-点非对角代理**，本脚本未直接计算任何 $L$-函数零点对和；$q=101,\alpha=1$ 精确核对 `shuf_act = 86.0912` vs `shuf_mod = 98.6485`、`1pt_act = 18.4373` vs `1pt_mod = 30.9946` 误差 `< 1e-8`）：

| $q$ | 真实 $R(q)$ | 重排期望 `act / mod` ($q$) | 1-点代理 `act / mod` ($q$) | 推断非对角代理 `/q` (`act / mod`, $q$) | 真实 $R(2q)$ | 重排期望 `act / mod` ($2q$) | 1-点代理 `act / mod` ($2q$) | 推断非对角代理 `/q` (`act / mod`, $2q$) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `101` | `11.3` | `86.1 / 98.6` | `18.4 / 31.0` | `-0.0702 / -0.1945` | `261.6` | `382.3 / 401.5` | `246.8 / 266.0` | `+0.1467 / -0.0433` |
| `251` | `1.5` | `237.3 / 247.7` | `66.7 / 77.0` | `-0.2595 / -0.3008` | `696.9` | `956.4 / 999.7` | `614.7 / 658.0` | `+0.3274 / +0.1548` |
| `509` | `0.0` | `503.6 / 504.9` | `154.9 / 156.2` | `-0.3044 / -0.3069` | `1317.8` | `1953.2 / 2030.4` | `1255.2 / 1332.4` | `+0.1230 / -0.0287` |
| `1019` | `0.0` | `998.3 / 1014.2` | `296.8 / 312.7` | `-0.2912 / -0.3069` | `2756.6` | `3993.8 / 4068.9` | `2590.2 / 2665.4` | `+0.1632 / +0.0895` |
| `2333` | `10.7` | `2297.3 / 2327.4` | `685.8 / 715.9` | `-0.2894 / -0.3023` | `5900.4` | `9287.6 / 9323.2` | `6064.2 / 6099.8` | `-0.0702 / -0.0855` |
| `4001` | `0.0` | `3973.2 / 3994.8` | `1206.1 / 1227.7` | `-0.3015 / -0.3069` | `10041.8` | `15871.1 / 15994.2` | `10336.4 / 10459.4` | `-0.0736 / -0.1044` |
| $\infty$ | $O(\log^3 q)$ | `1.000q` | `0.3069q` | `-0.3069` | `2.6406q` (HL) | `4.000q` | `2.6137q` | `+0.0269` (HL) |

*诚实注记*：在 $q \in \{2333, 4001\}$ 上，实测 $R_\Lambda^{\mathrm{cop}(2q)}(2q)$ 较 $4 C_2 q$ 偏低约 $4.3\%$–$5.0\%$，超过了渐近正余量 $4 C_2 - (4 - 2\log 2) = +0.026942$，故这两点处 $[2q]$ 的推断非对角代理呈小负值（此处不再作未证的 $O(\sqrt q)$ 涨落规律假设）；而在 $N_0 = q$ 处，无论实际基线还是模型基线，全部 6 个零哥猜奇素数均稳定呈现宏观假阳性。

---

## 第三部分：全量审查捕获封口总表（Batch-8 `B8-1..B8-3` + Batch-5 `B5-1..B5-4` + Batch-3 `B3-1..B3-4` + Batch-1 `M1..M6` + 原始 13 条）与总汇结论

### 3.0A Batch-10 Sign-Off 全部 2 条 MINOR 补丁封口清单（`B10-1`、`B10-2` 补齐 `B8-2`——候选包待独立复核）

Batch-10 独立审查确认 `0 FATAL / 0 MAJOR / 2 MINOR`（`B10-1` 及完成 `B8-2` 剩余实现细节的 `B10-2`，累计 `29/30` 历史捕获 `CLOSED`、`1 PARTIAL` 为 `B8-2`）。本 `v5` 候选版仅对以下 2 条 MINOR 做零回退精准封口（候选包待独立 Codex 复核签收）：

| 编号 | 级别 | 定位 | 精确修复与脚本见证 |
|---|---|---|---|
| `B10-1` | MINOR | 文首基线、三问 ①、§1.1、§1.3 定理 1(B)、§1.4 表格与注记、§3.3 `M1`、§3.5、脚本头与 Suite 2C/2D | 严格区分 `SV-91/README.md` 援引的两处较小**采样基准**（$u = 2/5$ 的纯 Tier I 采样 $477/800 \implies$ 间隙 $323/800$、天花板 $1123/1600$；可选条件 $\mathcal M_6$ 采样 $213/352 \implies$ 间隙 $139/352$、天花板 $491/704$）与锁定 `SV-91/verify.py`（L305–323, 329–334）的**真实连续曲线最大值**：纯 Tier I $\min(1-u, 2/3, 57/160 + 3u/5)$ 在 $u = 103/256$ 取峰 **$153/256$**（一致间隙 $\eta = 103/256$，未含裕度可见天花板 $359/512$，较 $477/800$ 高 $9/6400$）；条件 $\mathcal M_6$ 在 $u = 199/512$（$153/352 + 5u/11 = 1 - u$）取峰 **$313/512$**（一致间隙 $\eta = 199/512$，未含裕度可见天花板 $711/1024$，较 $213/352$ 高 $35/5632$）；显式注明 Suite 2D 表格比较列沿用 README $477/800$ 采样基准并在 Suite 2C 以纯 `Fraction` 认证全部精确差值、间隙与未含裕度天花板 |
| `B10-2`（补齐 `B8-2`） | MINOR | §1.4 Suite 2D 说明、§3.0 `B8-2`、§3.3 `M5`、Suite 2D | 移除 Suite 2D 格式化前阻断 `undef` 分支的无条件 `assert n_vis > 0`；抽取共享函数 `format_power_only_ratio` 与 `run_suite2d_row`，将非空断言严格限定于 5 个具名非空样本（`n_vis = 32, 159, 344, 511, 4274`），并在同一 Suite 2D 变换与格式化路径上直接运行、断言并打印空壳见证 **`N = 214 = 2 * 107`**（$X = N/4 = 53.5 < 107$，唯一因子 $2$ 具 $\varphi^*(2) = 0$，`shells = [1, 0, 0, 0, 105]`，`n_vis = 0`，真实输出 `pwr=undef`），外加 `format_power_only_ratio(0, 10006, 20014) == "undef"` 单测，使 `undef` 分支在默认 `-E -S -B -X utf8` 断言下真实可达并 100% 闭合 `B8-2` |

### 3.0 Batch-8 Sign-Off 全部 3 条 MINOR 补丁封口清单（`B8-1` 至 `B8-3`——`B8-1`/`B8-3` 已由 Batch-10 复核 CLOSED，`B8-2` 经上表 `B10-2` 100% 补齐）

Batch-8 独立审查确认 `0 FATAL / 0 MAJOR / 3 MINOR`（`B8-1..B8-3`），且全部 `27/27` 条历史捕获 `CLOSED`（`0 PARTIAL / 0 OPEN`）；Batch-10 复核确认 `B8-1` 与 `B8-3` `CLOSED`，并将 `B8-2` 剩余的 Suite 2D `undef` 可达性问题记为 `B10-2`（已于本 `v5` 候选版 §3.0A 完整修复）：

| 编号 | 级别 | 定位 | 精确修复与脚本见证 |
|---|---|---|---|
| `B8-1` | MINOR | §1.2 引理 1.3(4) 及证明、§3.3 `M4`、Suite 1C | 将初等对称和下界 $b_S/\mu_S$ 显式限定于**非空**奇素数子集 $S \neq \varnothing$，并将空集情形单独陈述为：对一切 $k \ge 1$ 精确有 $\mathbb P_N(Z_\varnothing = k) = 0$（注明 $N = 30,\, y = 5,\, k = 2$ 时 $S = \varnothing,\, \mu_\varnothing = 0$ 处 $b_\varnothing/\mu_\varnothing$ 为 $0/0$）；Suite 1C 增补 $S = \varnothing$（$N = 30,\, y = 5,\, k = 2$）精确断言并确认全部实测窗口均非空 |
| `B8-2` | MINOR | §1.3 注 2、§1.4 稀疏因子与 2D 表格、§3.3 `M5`、§3.4 `CATCH-W10-2-10`、Suite 2C/2D | 在交叉比值相除前显式要求非空壳前提 **$M_N(X) > 0$**；当 $M_N(X) = 0$（如 $N = 2\cdot 10007,\, X = N^{0.8} < 10007$ 仅有因子 $2 \le X$ 且 $\varphi^*(2) = 0$，或 $X = 1$）时明确陈述两侧界同时为零、商 $0/0$ 无定义（取 $0$ 仅为连续延拓）；Suite 2C 显式断言 $M_{2\cdot 10007}(N^{0.8}) = 0$（唯一因子 $2$ 具 $\varphi^*(2)=0$）与 $M_N(1) = 0$；Suite 2D 经 `B10-2` 移除阻断断言后，通过同一行变换与格式化路径对 `N = 214 = 2 * 107`（$X = N/4 = 53.5$，`n_vis = 0`）真实到达、断言并打印 `pwr=undef`，同时对 5 个具名非空行单独断言非空 |
| `B8-3` | MINOR | §2.3 定理 2.3(2) 证明、§2.4 Suite 4B、§3.1 `B5-1`、Suite 4B | 统一全篇随机见证记号至定理 2.3(2) 正文（原 R326）精确表述：**自 $\{1, 3\}^2$ 等概率独立抽取 $(X, Y)$ 并映射为三元组 $(X, Y, Y)$**（彻底移除误记 $(X, Y, Y) \in \{1, 3\}^2$）；更正测试归属：两项确定性等均值例（$K = 3.25$ 与 $q = 5, K = 0$）经守卫辅助函数 `check_equal_means` 核验，而随机 $(X, Y, Y)$ 见证由独立精确 `Fraction` 代码段验证（显式断言逐样本 $X + 2Y \ge 3$ 与 $\mathbb E[u] \neq 0$，因 $X \neq Y$ 时逐样本等均值前提不成立） |

### 3.1 Batch-5 Sign-Off 全部 4 条 MINOR 补丁封口清单（`B5-1` 至 `B5-4`——4/4 已由 Batch-8 复核 CLOSED，且无回退）

Batch-5 独立审查确认 `0 FATAL / 0 MAJOR / 4 MINOR`（`B5-1..B5-4`），全部 4 条已于 `v3` 关闭并由 Batch-8 复核确认 `CLOSED`（`B5-1` 记号与脚本归属微调见 §3.0 `B8-3`）：

| 编号 | 级别 | 定位 | 精确修复与脚本见证 |
|---|---|---|---|
| `B5-1` | MINOR | §2.3 命题 2.3A、定理 2.3(2) 及证明、§2.4 Suite 4B、§3.2/§3.3/§3.5、Suite 4B | **100% 补齐 `B3-3`**：定义归一化带号/无号和 $s, u$；对一切 $K \in \mathbb R$ 无条件陈述线性恒等式 $s = -K/(q-1)$ 与 $(q-2)s = -u$，仅在 **$K \neq 0$** 下断言商 $s/u = -1/(q-2)$（记录 $q=5, K=0$ 见证 `(0, 1, -1)` 处 $s = u = 0$ 使 $s/u = 0/0$ 无定义）；对随机统计量明确区分**期望之比** $\mathbb E[s]/\mathbb E[u] = -1/(q-2)$（$\mathbb E[u]\neq 0$）与**比值之期望** $\mathbb E[s/u]$（记录 $q=5$ 随机见证：自 $\{1, 3\}^2$ 等概率独立抽取 $(X, Y)$ 并映射为三元组 $(X, Y, Y)$ 赋给非主偶与两奇特征，精确得 $\mathbb E[s]/\mathbb E[u] = -1/3$ 而 $\mathbb E[s/u] = -31/105 \neq -1/3$）。脚本在精确 `Fraction` 下分别核验：两项确定性等均值例 `(i) K = 3.25 != 0` 与 `(ii) q = 5, K = 0` 经守卫辅助函数 `check_equal_means` 验证；随机见证 `(iii) (X, Y, Y)` 由独立精确 `Fraction` 代码段验证（显式检查 $X + 2Y \ge 3$ 与 $\mathbb E[u] \neq 0$，因 $X \neq Y$ 时逐样本等均值前提不成立；见 `B8-3`） |
| `B5-2` | MINOR | §2.3 命题 2.3A、定理 2.3(2) 反照例及证明、§2.4 Suite 4B、Suite 4B | 保留 Hadamard 公式所需的系数 `2`，将报告与脚本输出中的截断带号奇偶均值准确重标为 **$2\mathop{\mathrm{Re}}\nolimits(L'/L)$**（$q=101$ 处 `+0.12482` 即 `0.59b`），并显式核对未加倍 $\mathop{\mathrm{Re}}\nolimits(L'/L)$ 截断带号均值为 `+0.062407582`（`0.2959325b`）；在定理 2.3(2) 中对正主阶 $(\log 2)/\log q$ 显式使用绝对值 $\lvert s/u\rvert$（同时注明带号比值 $s/u$ 本身主阶为 $-(\log 2)/\log q$，脚本断言 `signed_ratio < 0`） |
| `B5-3` | MINOR | §1.1 一致筛水平间隙段、§1.4 Suite 2A、§3.2、Suite 2A | 将 $D = \lfloor N/\log^{12} N\rfloor$ 的水平指数由精确等式更正为大-$N$ 渐近式 $\theta = \frac{\log\lfloor N/\log^{12} N\rfloor}{\log N} = 1 - \frac{12\log\log N}{\log N} + O(\frac{\log^{11} N}{N})$，明示取整在有限 $N$ 处引入 $O(\log^{11} N/N)$ 偏移而不影响 $\theta \to 1$ 极限与 $D \le N/\log^{12} N$ 主项估计；Suite 2A 增补并验证 $N = 2^{68}$ 取整见证（$N/\log^{12} N = 2.4548627735$、$D = 2$、$\theta = 1/68 = 0.0147058824 \neq 0.0190535644$） |
| `B5-4` | MINOR | 三问 ② 第 3 条（原 R35）、§1.2 引理 1.3(3)、§1.4 Suite 1 | 在三问 ② 概要中于 $\le \sqrt{\ell} + O(1)$ 与 $= o(\sqrt{\ell})$ 左侧显式补回 **$\log\mathbb E_N[M^{t_N}]$**（与引理 1.3(3)、其证明及 Suite 1B 完全一致），并简要说明未取对数期望 $\mathbb E_N[M^{t_N}]$ 在素数阶乘上对 $\sqrt y < p \le y$ 因 $u_p = (p^{t_N}-1)/(p-1) \to 0$、$p^{t_N} \gg \ell^{1/4}$ 与 $\sum \frac{1}{p-1} \to \log 2$ 满足 $\log\mathbb E_N[M^{t_N}] \ge \sum \log(1+u_p) \gg \ell^{1/4}$，故其本身增速远超 $\sqrt{\ell}$ |

### 3.2 Batch-3 Sign-Off 增量补丁封口清单（`B3-1` 至 `B3-4`——`B3-1/B3-2/B3-4` 已由 Batch-5 复核 CLOSED，`B3-3` 经 `B5-1` 补齐后全量封口）

| 编号 | 级别 | 定位 | 精确修复与脚本见证 |
|---|---|---|---|
| `B3-1` | MAJOR | §1.3 注 1（1–4 项）、§1.4 Suite 2A、§3.5 | 将注 1 的提升构造（$N=2^k, A_0=2, D=N-1, z=\lfloor N/\log^2 N\rfloor$）及其 **$X = 1$ 主特征项障碍**（$U_{\mathrm{prin}} \gg N/\log N$，仅用 PNT 与初等算术）明确标为 **`[PROVED UNCONDITIONAL]`**；将排除非主壳抵消并延伸至定理 1(B) 三个增长截断的论证显式标为 **`[CONDITIONAL ON GL(1)-GRH]`**（因调用式 (1.1) 非主界及引理 1.2 的 GRH 零点位置），并明示直接双边 Parseval 仅得 $\sqrt{N \cdot G_0} \gg N/\sqrt{\log N}$ 无法无条件排除 $N/\log N$ 尺度相消；Suite 2A 明确标注仅验算无条件 $X=1$ 主项见证 |
| `B3-2` | MINOR | 三问 ②、§1.1、§1.3 定理 1(B) & 注 1、§3.3/§3.5 | 将全部对固定 $\eta > 0$ 的“必要/必须”措辞更正为精确的**“足以令式 (1.1) 通过固定 $\varepsilon$ 给出一致幂次节省（而仅凭逐点 $\theta_{\max}(N) < 1$ 不足以推出一致 $o(H_N)$）”**；在 §1.1 显式补充非必要性例：$N=2^k, D=\lfloor N/\log^{12} N\rfloor$（$\theta = 1 - \frac{12\log\log N}{\log N} + O(\frac{\log^{11} N}{N}) \to 1$，取整余项见 `B5-3`）在同样 RH 下 $\sum_{m\le x,\,2\nmid m}\lambda(m) = L(x)+L(x/2) \ll x^{3/4} \implies \lvert\widetilde f_{1,j}(\chi_0)\rvert \ll N/\log^3 N \implies$ 主项 $o(N/\log^2 N)$ |
| `B3-3` | MINOR | §2.3 命题 2.3A & 定理 2.3(1)/(2) 及证明、§2.4 Suite 4B、§3.1/§3.5 | 在定理 2.3(2) 就地拆出 **`[PROVED UNCONDITIONAL]`** 重排恒等式与等奇偶条件均值（$\mu_+ = \mu_- = K$）线性恒等式 $s = -K/(q-1),\; (q-2)s = -u$ 及 **$K \neq 0$ 商条件**与随机 $\mathbb E[s]/\mathbb E[u]$ vs $\mathbb E[s/u]$ 区分（`B5-1` 全量补齐），与 **`[CONDITIONAL ON GL(1)-GRH]`** 纵坐标核 $1/(\frac{1}{4}+\gamma^2)$ 反照例（与 §3.5 一致）；在证明中补齐 2 行无号均值推导（将 $\chi(-1)$ 换为 $+1$，$n=1$ 项因 $\Lambda(1)=0$ 消去，同余列贡献 $O(\log^2 q/q)$，精确得无号均值 $\log(q/\pi)+\frac{1}{2}(\psi(1/2)+\psi(1))+O(\log^2 q/q) = \log q + O(1)$，严证双侧 $\lvert s/u\rvert = \Theta(1/\log q)$ 比值，见 `B5-2`）；Suite 4B 同步校验 `K=0` / `K=3.25` / 随机 `(X,Y,Y)` 见证与精确无号渐近公式（$q=101,251,443$ 残差 `0.37b, 0.20b, 0.07b`） |
| `B3-4` | MINOR | 页眉声明、§1.4 Suite 1、Suite 1A/1B、§3.5 | 将全部 `25` 组已计算实例（`7` 小合数 + `14` 素数阶乘/平方 + `4` 个 2 的幂）全部并入 `max_E_sig`（`3.4171`）与 `max_sharp_logE`（`0.4584`）两项全局极值（脚本断言 `n_mom_instances == 25`）并在 §1.4 明示精确 25 组域；移除全部自授签收徽章（改写为 `Candidate package prepared for independent Codex sign-off`），并在文首显式界定继承自 `SV-91`/`IP-41` 的基线与本工作的增量贡献 |

### 3.3 Batch-1 Sign-Off 增量补丁封口清单（`M1` 至 `M6`——6/6 已由 Batch-5 复核 CLOSED，且无回退）

| 编号 | 级别 | 定位 | 精确修复与脚本见证 |
|---|---|---|---|
| `M1` | MAJOR | §1.1、§1.3 定理 1(A)/(B) & 注 1、§1.4 Suite 2A、§3.5 | 明确式 (1.1) 逐点成立；固定 $\eta > 0$ 使 $D_{1,j} \le N^{1-\eta}$ 一致成立足以令式 (1.1) 取固定 $\varepsilon < \eta/2$ 得一致幂次节省（连续 `SV-91` 曲线峰值：纯 Tier I $153/256$ 具 $\eta = 103/256$，条件 `SV-86` $\mathcal M_6$ $313/512$ 具 $\eta = 199/512$；README 较小采样帽 $477/800, 213/352$ 分别具 $\eta = 323/800, 139/352$，见 `B10-1`），而仅逐点 $\theta_{\max}(N)<1$ 不足（详见 `B3-1`/`B3-2`）；完整证明并数值验证 $N = 2^k, A_0=2, D=N-1, z=\lfloor N/\log^2 N\rfloor$ 反例主项见证（Suite 2A 在 $4096, 65536, 262144$ 精确复现 `lifts=15,1611,8428` 与攀升比值 `-0.1201 -> +0.2514 -> +0.4142`） |
| `M2` | MINOR | §2.3 命题 2.3A & 定理 2.3(2)、§2.4 Suite 4B | 明确两奇偶条件均值相等 $\mu_+=\mu_-=K \in \mathbb R$ 无条件推出线性恒等式 $s = -K/(q-1),\; (q-2)s = -u$，严格在 $K \neq 0$ 时成立商 $s/u = -1/(q-2)$（随机统计量对应期望之比 $\mathbb E[s]/\mathbb E[u]$ 而非 $\mathbb E[s/u]$，详见 `B5-1`），严禁推广到“同公式异谱求值”；显式在 GRH 下对照 $1/(\frac{1}{4}+\gamma^2)$ 的带号均值 $-\log 2 + O(\log^2 q/q)$ vs 精确无号均值 $\log(q/\pi)+\frac{1}{2}(\psi(1/2)+\psi(1))+O(\log^2 q/q)$（Suite 4B 在 $q=101,251,443$ 实测 $\lvert s/u\rvert = 0.2562, 0.2085, 0.1804 \gg 1/(q-2)$；详见 `B3-3`/`B5-2`） |
| `M3` | MINOR | §1.4 经验注记、Suite 2E | 撤回“$-U_0$ 质量位于 $q_\chi=1$”的有限计算误述；实测报告 5 个目标上实际合格素数集合的精确主/非主分裂（明确验证 $N=4096$：直接 $U_0=110$，主特征 `1364*227/2048 = 151.185546875`，非主总和 `-41.185546875`） |
| `M4` | MINOR | §1.2 引理 1.3(3)–(4) 及其证明、§1.4 Suite 1B/1C | 将 $\log\mathbb E_N[M^{t_N}]$ 割线第三项修正为上界 $\le \sqrt{\ell}+O(1)$ 并补 2 行 $\log p=(1-\delta)\ell$ 拆分证出 $o(\sqrt{\ell})$（概要显式冠以 $\log\mathbb E_N[M^{t_N}]$，见 `B5-4`）；补齐 3 行**初等对称和下界**（限定于非空 $S \neq \varnothing$：$\mathbb P(Z_S=k) \ge \mathbb P(Z_S=0)\frac{\mu_S^k}{k!}(1-\binom{k}{2}b_S/\mu_S)$；空集时 $\mathbb P(Z_\varnothing = k) = 0$，见 `B8-1`），同时严证顶二进区间的 $\frac{\log 2}{\ell}$ 系数与 $(y^{1-\delta},y]$ 上的精确开侧临界常数 $C_* = K$（Suite 1B/1C 数值核验） |
| `M5` | MINOR | §1.1、§1.2 引理 1.2、§1.3 注 2、§1.4 表格与 Suite 1F/2C/2D | 改为精确划分**合格素数** $\{p\in\mathbb P: N^{1/3}\le p < N^{1/2}\}$（证出偶数 $N\ge 16$ 时两端点均非素数，$(N^{1/3},N^{1/2}]\cap\mathbb P = [N^{1/3},N^{1/2})\cap\mathbb P$）；在非空壳前提 $M_N(X) > 0$ 下恢复稀疏 `8p` 完整比值中的 $N^\varepsilon/(\log N)^{11/2}$ 因子（按 README 采样基准 $\varepsilon=0$ 实测 `4.07e-07`；空壳 $M_N(X) = 0$ 时商无定义，见 `B8-2`/`B10-2`）；将 Suite 2D 第 8 列精确标注为按 `SV-91` README $u = 2/5$ 采样基准略去对数与 $\varepsilon$ 的纯幂指数比 $\sqrt{M/\varphi}\,N^{477/1600}$（空样本经 `B10-2` 真实可达并标 `undef`） |
| `M6` | MINOR | §1.4 样本极值、表格头与 Suite 1B/2D | 明确区分未平方素数阶乘极值 $\log(P_{500}\#)=3499.3$、平方极值 $\log((P_{500}\#)^2)=6998.7$ 及 $2^{10000}$ 极值 `6931.5`（现双矩极值覆盖全部 25 组实例，见 `B3-4`）；将 Suite 2D 变换最大误差升级为含全部三项的 `err3 = max(err_u1, err_u1wm, err_rlam)`；将表头中绝对值竖线改写为 `\lvert...\rvert` 消除 Markdown 表格歧义 |

### 3.4 原始 13 条审查捕获完整封口清单（`CATCH-W10-2-1` 至 `CATCH-W10-2-13`——13/13 已由 Batch-5 复核 CLOSED）

| 捕获编号 | 级别 | 关闭位置 | 精确修复内容 |
|---|---|---|---|
| `CATCH-W10-2-1` | FATAL | §2.3 命题 2.3A、定理 2.3(2)、Suite 4A/4B | **彻底撤回**普遍纵向谱禁令；证明并验证 Hadamard 奇偶恢复反例 $x[2H_\chi(x)-\log(q/\pi)-\psi(x/2)]\to\mathfrak a$；严格限定 $s=-K/(q-1),\,(q-2)s=-u$（$K\neq 0$ 时 $s/u=-1/(q-2)$；随机统计量取期望之比 $\mathbb E[s]/\mathbb E[u]$）为两奇偶条件均值相等并在 GRH 下对照 $1/(\frac{1}{4}+\gamma^2)$（`M2`/`B3-3`/`B5-1`/`B5-2`）；撤回平坦 GUE 相消声称并注明 $\log X_1/\log q < 1$ 及 arXiv:2108.10238 |
| `CATCH-W10-2-2` | MAJOR | §2.3 定理 2.3 及其证明 | 按零点出现（计重数，零单纯性假设）索引 $j_1 \neq j_2$；经 $Y=q^2$ 分部求和由 $\psi_\chi(t)\ll\sqrt t\log^2(qt)$ 得 $O(q^{-1}\log^2 q)$ 带号与无号均值误差；显式计入 $T=q$ 以上对角尾 $O(\log q)$、$J_0$ 交替配对积分与总体平方交叉误差 $O(q^{1/2}\log^4 q)$；明确 $2q$ 正渐近仍条件于 HL |
| `CATCH-W10-2-3` | MAJOR | §2.1–2.2、推论 2.2A、Suite 3A/3B | 严分无条件 ZFC 恒等式与条件于 RH（$O(\log^4 q)$）/ HL（$(1-C_2)q,\, 2(1-C_2)/\log q$）渐近；补全 $E_2$ 对完整 $q$ 投影的精确能量 $(S_0-E_0)^2/(q-1)$ vs 主项 $(S_0+E_0)^2/(q-1)$ 并在 $q=11$（$q-2=9$，$k=1$ 项 `1.523000`）验证；区分加权互素正性与素数对正性及双变量 $w_-$ |
| `CATCH-W10-2-4` | MAJOR | §1.3 推论 1B、Suite 1D | 修正素数阶乘预测亏空常数为精确 **$e^{\gamma_E} N/\log N$**（并在 $P_{50}\#, P_{200}\#, P_{500}\#$ 实测趋向 `1.0`）；明确 GRH 单独仅局部化实际主项偏差，等同于奇异级数亏空另需 $o(N/\log N)$ 误差的 HL 渐近 |
| `CATCH-W10-2-5` | MAJOR | §1.1、§1.4 | 删除 $s=1/2$ 极点双侧渐近、恒定符号与 $10^{10}$ 交叉猜测；保留完整 RH 上界（$\lambda=\mathbf 1_\square *\mu$、$\prod_{p\mid N}(1+p^{-s})$、$\tau(N)=N^{o(1)}$，并配充分固定 $\eta > 0$ 与 $\varepsilon < \eta/2$）；修正 `SV-86` $\mathcal M_6$ 上界 $213/352 > 3/5$ |
| `CATCH-W10-2-6` | MAJOR | §1.1、定理 1 | 显式定义条带冻结对象 $U_1^{\mathrm{strip}}(N)$（合格素数二进条带划分，`M5`）并注明连续 $\gamma$ 需额外分段冻结归约与条带数核对；保留非单位余项 $O_\varepsilon(N^{2/3+\varepsilon})$；将全部“100%”精确限定为“模 $o(H_N)$” |
| `CATCH-W10-2-7` | MINOR | §1.2 引理 1.2、Suite 1F | 改用精确半整数 $X_+=\lfloor N_+\rfloor+\frac{1}{2},\, X_-=\lceil N_-\rceil-\frac{1}{2}$（验证修复 `N=124, A0=2, b=119` 错纳）；选取 $U\in[N^2+\frac{1}{2}, N^2+1]$ 同时避开上下两高度非平凡零点及 $s=0$ 平凡零点 |
| `CATCH-W10-2-8` | MAJOR | §1.2 引理 1.3(3)–(4)、定理 1、Suite 1B/1C | 明确下界仅针对计数/Cauchy–Schwarz 界（带号相消仍开放）；完整证明 $t_N=\frac{\log\ell}{2\ell}$ 的对数矩 $o(\sqrt{\ell})$ 上界（`B5-4`）、$\mathop{\mathrm{Bin}}\nolimits(m,1/y)$ 比较与初等对称和开侧临界常数 $C_* = K$（`M4`），并保留简明 $O(1)$-矩界 $N\exp(-A\ell^2)$ |
| `CATCH-W10-2-9` | MINOR | §1.2 引理 1.3(2)、Suite 1A | 用绝对有限常数 $K_1<\infty$ 取代错误的 `< 3.5`（实测部分和 `3.7069`，全尾 `< 4.707`）；修正切换点为精确 $N\ge\exp(\exp 4)\approx 5.15\times 10^{23}$ |
| `CATCH-W10-2-10` | MINOR | §1.3 定理 1 注 2、Suite 2C | 明确交叉点取决于 $M_N(X)/\varphi(N)$ 且比值仅在非空壳 $M_N(X) > 0$ 时定义（空壳时两侧贡献同时为零、商无定义，见 `B8-2`），补充并实测 $N=8p$（$M_N(N^{0.8})=3 > 0$，含对数完整比 `4.07e-07`）与 $N=2p$（$M_N(N^{0.8})=0$，空壳无商）稀疏因子反例（`M5`） |
| `CATCH-W10-2-11` | MAJOR | §1.4、Suite 2B/2D | 将脚本 RI 奇数步修正为标准线性筛支撑 `d_prev * p^3 <= D`，在 Codex 证人 `N=75052, D=537, z=8, n=105` 实测标准 `1` vs 旧 `SV-91` `p^2` 的 `0` 并验证 $1\dots 1000$ 上界筛性质；将 Suite 2D 准确标注为单水平无 `R2` 有限变换校验 |
| `CATCH-W10-2-12` | MAJOR | §2.3–2.4、Suite 4C | 报告与脚本统一精确重排公式 $B-(V-A_0^2/(q-1))/(q-2)$，并列实际/模型双基线并在 $q=101$ 精准核对 `86.0912 / 98.6485` 与 `18.4373 / 30.9946`；明确余项为推断 1-点代理；删除未证 $O(\sqrt q)$ 涨落声称 |
| `CATCH-W10-2-13` | MINOR | §1.4、§2.4、Suites 1–3 | 精确区分未平方/平方/2次幂对数极值（`3499.3 / 6998.7 / 6931.5`）并将全部 25 组实例并入双矩极值（`B3-4`）；报告全部三项 Plancherel 最大残差 `max(err_u1, err_u1wm, err_rlam)` 并转义表头绝对值符号（`M6`）；精确报告样本计数、容差、实测对角残差与 `std / mean_gap`（`1.27` 至 `2.37–3.99`） |

### 3.5 成果总汇与诚实边界

| 本文条目 | 精确结论 | 证据分级 | 仍未解决的硬壁垒 |
|---|---|---|---|
| **定理 1** | 逐点建立两项界 (1.1)；在**充分的固定一致筛水平间隙 $D_{1,j}\le N^{1-\eta}$**（$\eta > 0$，足以令式 (1.1) 得一致幂次节省：连续 `SV-91` 曲线峰值 Tier I $153/256$ [$\eta=103/256$] 与条件 `SV-86` $\mathcal M_6$ $313/512$ [$\eta=199/512$]，及较小 README 采样帽 $477/800, 213/352$ 均满足，见 `B10-1`；仅逐点 $\theta_{\max}<1$ 不足，而对个别族如 $D=\lfloor N/\log^{12} N\rfloor$ 并非严格必要，见 `B5-3`）下，将 `SV-91` §3.3 条带冻结对象 $U_1^{\mathrm{strip}}(N)$ 的 $\mathrm{GL}(1)$-GRH 可见导子门槛推进至锐相变门槛 **$N\exp(-C(\log\log N)^2/\log\log\log N)$**（$C>30$，开侧优化 $C>15$）与简明门槛 **$N\exp(-A(\log\log N)^2)$**（$A>15$），有界 $\tau(N)\le(\log N)^C$ 达 **$N/(\log N)^B$**（$B>15+C$），并由初等对称和下界锁定精确临界常数 $C_* = K$ | `[CONDITIONAL ON GL(1)-GRH]`（引理 1.1、1.3 与注 1 构造及 $X=1$ 主项障碍 `[PROVED UNCONDITIONAL]`；注 1 向定理 1(B) 三个增长截断的延伸 `[CONDITIONAL ON GL(1)-GRH]`；主特征项 `[CONDITIONAL ON RH]`） | 超顶余导子壳仍含 $1 - o(1)$ 比例的特征；带号特征和相消未知；变 $\gamma$ 权重向冻结条带的归约须另证；$w_-$ 壁垒未破，固定偶数 `1+1` 未证 |
| **推论 1B** | 证出 $\mathfrak S(N)/(N/\varphi(N)) = \prod_{p>2,p\nmid N}(1-(p-1)^{-2})<1$ 及素数阶乘精确亏空量级 **$e^{\gamma_E} N/\log N$**；GRH 下实际主项偏差模 $o(N/\log N)$ 全集于超顶壳 | 比值与亏空常数 `[PROVED UNCONDITIONAL]`；偏差局部化 `[CONDITIONAL ON GL(1)-GRH]`；等同奇异级数亏空另需 HL | 超顶壳高导子相位和的带号相消完全未知 |
| **定理 2.1–2.2 & 推论 2.2A** | 建立 $(q, 2q)$ 全对角零化、$R_\Lambda^{\mathrm{cop}(2q)}(2q) = -4\mathop{\mathrm{Re}}\nolimits\langle S_\Lambda^{\mathrm{odd}}, D_\Lambda^{\mathrm{odd}}\rangle_{\mathrm{odd}}$、$\mathcal H_{\mathrm{odd}}$ 秩-1 $C_{\mathrm{odd}}$ 正交投影（含全 $q$ 的 $E_2$ 修正 $(S_0\mp E_0)^2/(q-1)$ 与 $q=11$ $k=1$ 项）及精确互素正性门槛 $\rho_\perp(q) < \Theta_{\mathrm{cop}}(q) \sim 2/\log q$ | 定理 2.1–2.2 `[PROVED UNCONDITIONAL]`；推论 2.2A 严分 `[CONDITIONAL ON RH]` 与 `[CONDITIONAL ON HARDY-LITTLEWOOD]` | 正交余项 $\langle S_\Lambda^{\perp}, D_\Lambda^{\perp}\rangle_{\mathrm{odd}}$ 仍受相位盲 Cauchy–Schwarz 亏损 $\frac{1}{2}\log q$ 封锁 |
| **命题 2.3A & 定理 2.3** | 证明 GRH 下完整纵坐标多重集通过 Hadamard 公式可恢复奇偶 $\mathfrak a$（撤回普遍纵向谱禁令）；无条件证明重排期望 $B - (V - A_0^2/(q-1))/(q-2)$ 及两奇偶条件均值相等 $\mu_+=\mu_-=K\in\mathbb R$ 推出线性恒等式 $s=-K/(q-1),\;(q-2)s=-u$，严格在 $K\neq 0$ 时成立商 $s/u=-1/(q-2)$（随机统计量对应期望之比 $\mathbb E[s]/\mathbb E[u]$ 而非 $\mathbb E[s/u]$）；在 GRH 下建立精确 1-点对角和 $-(\log 2)\alpha q + O(\log^2 q)$、精确无号均值 $\log(q/\pi)+\frac{1}{2}(\psi(1/2)+\psi(1))+O(\log^2 q/q)$（确立双侧 $\lvert s/u\rvert = \Theta(1/\log q)$ 比值，带号主阶 $-(\log 2)/\log q$）及总体误差 $O(q^{1/2}\log^4 q)$ | 重排期望与等奇偶条件均值 / 等标量恒等式 `[PROVED UNCONDITIONAL]`；命题 2.3A、1-点带号/无号均值、纵坐标核反照例及 $\mathcal O_{\mathrm{off}}(q)$ `[CONDITIONAL ON GL(1)-GRH]`；$\mathcal O_{\mathrm{off}}(2q)$ 正渐近另条件于 HL | 解析控制 $\chi(-1)$ 与非对角零点对差 $\gamma_{j_1}-\gamma_{j_2}$ 间的相位耦合仍完全开放 |

---

*原稿 `w10_2_v5_pr_ready` 以 `a1f9df0` 为对照基线。引用本稿时请注明条带冻结与筛水平间隙。*
