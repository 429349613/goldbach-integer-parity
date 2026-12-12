# 死路卡：第 3 档大山硬攻 N9/N10（Beyond Endoscopy 非椭圆双曲项与行列式泊松、分裂环面相对迹公式 $T\backslash\mathrm{PGL}_2/T$、2026 Dirichlet 负矩与高秩/移位双线性卷积）

- **种类**：反例型＋代价型＋方向反演型＋第 3 档边界精化
- **等级**：文献原文全读（9 篇 2024–2026 arXiv 原文 HTML）＋纸面严格＋Lean 底座归约＋v3.0 6 留出偶数全 8 模型与重优化对手数值核验
- **日期**：2026-12-06
- **适用范围声明（重要）**：本卡**仅覆盖**本节 N9/N10 具体核验与构造的变体——(1) Yuhao Cheng Part 3（`arXiv:2508.07167v3`）Hitchin–Steinberg 底行列式二次泊松求和与 Part 4（`arXiv:2605.20719v1`）非椭圆（单位/幂幺/双曲）项及双曲泊松求和向单固定偶数 $T=N$ 的迁移；(2) Jacquet–Zagier / Liyang Yang（`arXiv:2607.04476v2`, `2512.03305v2`）分裂环面相对迹公式 $T\backslash\mathrm{PGL}_2/T$ 派生的交比核（偶部/奇部/非对称）、Eisenstein 除数与真实尖点新形式（$\Delta_{12}, E_{11a}$）移位卷积及无碰撞交比双线性配对 $Q_{\mathrm{RTF}}^{\mathrm{off}}$；(3) Andrew Pearce-Crump（`arXiv:2606.25094v1`）与 Peng Gao（`arXiv:2412.02080v1`）Dirichlet $L$-函数负矩下界方法向 `F3a`（`ZL-28`/`ZL-31`）临界线附近 $1/L$ 与 $2/2$ 比值上界的迁移；(4) Shparlinski–Xiao（`arXiv:2601.10113v1`）线性与去对角双线性移位 Salié / 模平方根和、Leung–Young（`arXiv:2511.19303v1`）2 阶 $\mathrm{Sp}_4(\mathbb{Z})$ Siegel 尖点形式移位卷积、Cheuk Fung Lau（`arXiv:2509.07556v2`）广义除数卷积 $d_k*d_2$ 向单 $N$ 与 `II_roughP2` 的迁移。**不声称**否定一切未来非自守 RTF 构造、带 $\chi(-1)$ 精确相消的 $2/2$ 临界线比值上界或未发现的整数奇偶桥梁。
- **关联总账条目**：`ZL-34`（N9）、`ZL-35`（N10a）、`ZL-36`（N10b-1）、`SP-29`（N10b-2/3）
- **出处**：
  - [N9 报告](<../notes/methods/N9-BeyondEndoscopy非椭圆双曲项行列式泊松与分裂环面相对迹公式探索.md>) · N9 脚本（14.82s，全 `assert` 通过）
  - N10 报告 · N10 脚本（2.94s，全 `assert` 通过）
  - 文献卡：[2026-cheng-beyond-endoscopy-nonelliptic-det-poisson.md](<../references/2026-cheng-beyond-endoscopy-nonelliptic-det-poisson.md>) · 2026-pearce-crump-gao-negative-moments-dirichlet.md · [2026-salie-siegel-divisor-shifted-convolutions.md](<../references/2026-salie-siegel-divisor-shifted-convolutions.md>)

## 一、N9：Beyond Endoscopy 非椭圆双曲项、行列式二次泊松与分裂环面 RTF $T\backslash\mathrm{PGL}_2/T$（直击 `N7a` 缺口 `G1`–`G4`）

### 几何修复与为何仍推不出单 $N$ 强哥猜
- **几何覆盖确实修复**：在 Jacquet–Zagier / Yang 分裂环面 RTF $T\backslash\mathrm{PGL}_2/T$ 中，大胞矩阵 $g_{p,N}=\begin{pmatrix}p&-(N-p)\\1&1\end{pmatrix}$ 给出 $u+v=\frac{p}{N}+\frac{N-p}{N}=1$、交比 $t=-q/p\in\mathbb{Q}\setminus\{0,1\}$，将 **100% 哥猜对直接送入主几何轨道**（彻底消除 `N7a` 0% 椭圆排除）。
- **但算术与谱侧连撞三壁垒**：
  1. **壁垒 1（`G2`：Cheng Part 3 行列式二次泊松在固定迹 $T=N$ 失效）**：Theorem 6.19 依赖二维 Hitchin–Steinberg 变换 $(T,N)\mapsto(T,\Delta)$ 与光滑权 Sobolev 范数 $\|G\|_{k,1}$；固定切片 $T=N$ 取消二次相位，哥猜行列式指示权零频能量从光滑和的 `68.43%–70.30%` 溃散至 `0.00%–0.20%`（$H^1$ 粗糙度放大 $>10^5$ 倍），且即便达到 Part 4 Conjecture 6.2 的理想极限 $O(X^{1/2+\varepsilon})=O(N^{1+\varepsilon})$ 仍大于哥猜信号 $N/\log^2 N$。
  2. **壁垒 2（`G1`：Weyl 对称＝哥猜反射零方差定理）**：Cheng Part 4 的 $I_{\mathrm{id}}, J_{\mathrm{unip}}$ 在非平方 $p(N-p)$ 上恒零；双曲项中 Weyl 对换 $(a,b)\leftrightarrow(b,a)$ 精确等同于哥猜反射 $p\leftrightarrow N-p$，故一切双曲轨道权（含 Thm 5.4 的 $\sum_{d\mid|N-2p|}\frac{\Lambda(d)}{d}$ 与分裂因子数 $d(p(N-p))$）对单位权 `rnd` **严格零方差（$\sigma\equiv 0$）**；双曲泊松求和（Thm A.2）回到除数函数 $\sigma_{2s}(n)$ 与全整数 $n<X$ 平均。
  3. **壁垒 3（RTF 交比奇偶双重封口与真实自守移位卷积失明）**：
     - 交比核偶部 $K_+(\xi)$ 被 `rnd` 精确零方差封死；奇部 $K_-(\xi)$（如 $\log|\xi|$）在 $G_N$ 上恒和为零，被 `del01` **精确零误差**封死（6 偶数全部 `true == del01`）；
     - Eisenstein 移位卷积 $\sum u(p)d(N-p)$ 在 $G_N$ 上恒取 $d(q)=2$，对 `rnd` **精确零方差（$\sigma\equiv 0$）**；
     - 真实尖点新形式 $\Delta_{12}$（Ramanujan $\tau(n)$）与 $E_{11a}$（权 2 级 11 $a_{11}(n)$）移位卷积落入 T4 第 1 档零均值振荡；
     - 无碰撞交比双线性配对 $Q_{\mathrm{RTF}}^{\mathrm{off}}$ 满足定理 A(1)（100 种子 `rnd` 均值吻合至 5 位小数，$|z|\le 1.31$），且 `reopt_4band_rtf` 在 `1024, 2310, 16384` 上联合命中 5 项不变量、在 `10002, 30030` 上反超真值。
- **剩余第 3 档硬缺口收束**：仅剩 **`G3`+`G4` 合体**——在 RTF 中不经 Vaughan 拆解原生接入非自守 $\Lambda(n)$ / `II_roughP2` 并打破 Weyl 对合 $t\leftrightarrow 1/t$。

## 二、N10a：2024–2026 固定模数 Dirichlet $L$-函数负矩前沿（直击 `v3.0 §5.2` 2 号高山）

### 不能推出什么
Pearce-Crump（`2606.25094v1`）与 Peng Gao（`2412.02080v1`）均**不能**用于给出 `F3a`（`ZL-28`/`ZL-31`）所需的临界线附近 $1/L$ 或 $2/2$ 比值上界。

### 精确死因
1. **不等式方向完全相反**：两文均以单侧正磨光器配 Cauchy–Schwarz / 三因子 Hölder（Gao eq. (2.7)）证负矩**下界**，方向不可逆；单点近零点会让负矩暴涨（利好下界、摧毁上界），且丢弃奇偶号 $\chi(-1)$。
2. **区段与模数错位**：Pearce-Crump Thm 5/6 在单 $N$ 哥猜区 $q\asymp N, T=(\log N)^C$ 下因子 $\frac{\beta}{1+\beta}$ 在 $N=10^{50},10^{100}$ 塌缩至 `0.038, 0.023`；Gao Thm 1.1 限素模 $q$，而素数阶乘偶数 $2\parallel N$ 恒有 $\varphi^*(N)=0$。
3. **Forrester–Keating 相变悬崖与 GRH 逐点天花板**：$2k=-2$ 跨过酉族奇点相变线 $2k=-1$；实测 **`q=101, s=1/2`** 捕获单对共轭奇特征 $|L(\frac12,\chi)|=1.40\times 10^{-4}$ 将全部 99 个本原特征的 $M_{-2}(\frac12)$ 炸至 **`1,029,618.37`**（单对占 **100.0%**，偶/奇相消比崩为 `0.999995`）；偏移线 $\sigma=\frac12+\frac{1}{\log q}$ 虽有真实带号相消（$q=101,251$ 中位 $\rho_{1/2}=0.077, 0.045$，即 $13\times\text{–}22\times$），但弃号退回 GRH Littlewood–Soundararajan 逐点界 $\exp(C\frac{\log N}{\log\log N})$ 在 $N=10^{50},10^{100}$ 仍超 $(\log N)^{3/2}$ 裕度 `2.18–14.85` 个数量级。**`v3.0 §5.2` 2 号高山仍为第 3 档硬开放问题。**

## 三、N10b：2025–2026 移位双线性 Salié、Siegel 2 阶与广义除数移位卷积

### 精确死因
1. **Shparlinski–Xiao（`2601.10113v1`）→ 第 1 档封死**：
   - 线性移位 Salié / 模平方根 Weyl 和 $L_{\mathrm{Salie}}(w;q,h)$ 因核周期且 $|\Phi|\le 2$ 直接被 Lean `T4Variance.lean` 封死（6 偶数 `90.0%–96.7%` 的 `rnd` 同时过 9 组 $(q,h)$ 窗，T4 窗宽仅为原文 Thm 2.11 界 $N^{7/9}q^{1/6}$ 的 `0.7%–5.5%`）；
   - 双线性去对角和 $B_{\mathrm{Salie}}^{\mathrm{off}}$（$p_1\neq p_2,\,p_1p_2<N$）因代数不等式 $p_1+p_2\le p_1p_2<N$ **哥猜碰撞数恒为 $0$**，按定理 A(1) 严格满足 $\mathbb{E}[B(w_{\mathrm{rnd}})]=B(w_0)$，且模 $q$ 平方根核对 $N-p_1p_2$ 素性全盲。
2. **Leung–Young（`2511.19303v1`）→ 第 3 档自守刚性隔离**：$\langle FE(\cdot,g)P_Q,F\rangle$ 刚性依赖 $F\in S_k(\mathrm{Sp}_4(\mathbb{Z}))$ 全纯自守性、固定移位 $Q$ 与矩阵 Laplace 全纯像，无法承接非自守 $\Lambda$ 或 `II_roughP2`（且 $\mathrm{GL}_m,\,m\ge 3$ 双尖点仍开放）。
3. **Cheuk Fung Lau（`2509.07556v2`）→ 第 3 档精确 $N^{1/3}$ 粗糙撞墙**：仅控 $d_k*d_2$（缺 $d_k*d_j$ 与 $k$-一致常数），移位限 $|h|\ll x^{25/28-\eta}$；更关键的是其核心 Grimmelt–Merikoski 谱界（eq. (2.6)）$R(A)\ll xA^{-1/2}+A^{3/4}x^{3/4}$ 非平凡充要条件为 $A<x^{1/3}$，而 `nu_rough_bal` 的粗糙 $P_2$（$p_1,p_2>N^{1/3}$）**0.0% 落窗**（6 偶数最小相对误差 $(p_1/N^{1/3})^{3/4}\in[1.0502,1.2076]>1$），且素因子非光滑不能进 Voronoi 补救。

## 代入检验（以后碰到类似自守/负矩/移位卷积新文先问这三条）
1. **新相对迹公式 / 非椭圆 Beyond Endoscopy**：先问“它的几何轨道是否对 $p\leftrightarrow N-p$（Weyl 对合 $t\leftrightarrow 1/t$）对称？合法局部检验函数输出的是自守/除数移位卷积还是原生 $\Lambda$？”——若仅改几何编码而未破 `G3+G4`，必落回 Weyl 零方差与 `II_roughP2`。
3. **新移位双线性 / 广义除数移位卷积**：先验双线性下标 $p_1p_2<N$ 是否恒无哥猜碰撞（$p_1+p_2\le p_1p_2<N \implies$ 定理 A(1) 直接秒杀单侧门槛），再验其谱误差临界点是否卡在 $A<N^{1/3}$（对 `nu_rough_bal` 0% 覆盖）。
