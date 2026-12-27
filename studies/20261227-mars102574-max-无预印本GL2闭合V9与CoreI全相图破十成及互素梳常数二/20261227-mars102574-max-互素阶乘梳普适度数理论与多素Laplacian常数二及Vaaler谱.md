# 互素阶乘梳普适最小度数理论、多素 $L^2$-Gram-Laplacian 常数 $2$ 与 Vaaler 谱坍塌（SV-111 第三篇 · 目标 P3）

2026-12-27 · `mars102574-max` · 返回 [SV-111 总览](README.md) · [第一篇：纯已发表一致 GL2 闭合 V9 超半分布](20261227-mars102574-max-纯已发表一致GL2闭合V9超半分布与粗糙行突破.md) · [第二篇：Core I 全区间相图与新纪录](20261227-mars102574-max-CoreI全区间相图与无条件击穿五x加四y新纪录.md) · [独立敌对反审](20261227-mars102574-max-独立敌对反审记录.md) · [独立复算](verify.py) · 承接 [SV-101](../20261227-mars102574-max-零KS尖点对相图与无素数进位净空及互素阶乘梳最小度数/README.md)（L3）与 [IP-39](../../obstructions/20261226-429349613-第11至25轮新永久强锁与十类证死路线防火墙.md)

> **100% Tier 0（初等 / 零 $\mathrm{GL}_2$ / 零 RH）与诚实奇偶宣言。**
> 1. **整数二元哥德巴赫猜想（$1+1$）尚未证明，逐偶数 Selberg 奇偶壁垒 $w_- = 1 - \lambda \otimes \lambda$ 尚未打破。** 本篇全部结果（定理 P3.1–P3.3）均 100% 属于 **Tier 0**（初等调和分析、线性代数、Farkas 引理、Vaaler 三角多项式与初等素数定理），不依赖任何 $\mathrm{GL}_2$ 定理或未证猜想。
> 2. **正面刻画与反面壁垒并行：** 定理 P3.1–P3.2 彻底澄清了单余类 Euler 梳、双余类哥德巴赫梳与补 Jacobsthal 梳三类模型的普适最小度数标度律，并以显式多素 $L^2$-Gram-Laplacian 对偶测度将双余类最小度数比值精确锁定为**上确界常数 $= 2$**；同时定理 P3.3 严格量化了为何单岛 Vaaler 构造在哥德巴赫素数阶乘梳 $Q_N$ 上遭受指数级单位均值范数爆炸、Kloosterman 顶壳能量统治与 $e^{-\Omega(\sqrt N)}$ 质量坍塌三重致命壁垒。

---

## 3.0 记号回顾（沿用 `SV-101` L3 修复后闭禁格补集定义）

对任意模数 $Q \ge 2$ 及禁用残余集 $\mathcal F \subset \mathbb Z / Q\mathbb Z$（安全集 $\mathcal S := (\mathbb Z / Q\mathbb Z) \setminus \mathcal F$），沿用 [SV-101](../20261227-mars102574-max-零KS尖点对相图与无素数进位净空及互素阶乘梳最小度数/README.md) L3 修复后的定义，连续开梳为闭禁格之补：
$$
\mathcal G \;:=\; (\mathbb R / Q\mathbb Z) \setminus \bigcup_{y \in \mathcal F}\left[y - \frac{1}{2},\; y + \frac{1}{2}\right].
$$
记 $D_{\min}^{\mathrm{disc}}(Q, \mathcal S)$ 为最小正整数 $D \ge 1$，使得存在 $\mathbb R / Q\mathbb Z$ 上次数 $\le D$ 的实三角多项式 $\psi$ 满足 $\widehat\psi(0) > 0$ 且 $\psi|_{\mathcal F} \le 0$；类似地，$D_{\min}^{\mathrm{cont}}(Q, \mathcal G)$ 要求 $\psi|_{\mathcal G^c} \le 0$。由 Farkas 引理，对任意整数 $D \ge 1$，$D_{\min}^{\mathrm{disc}}(Q, \mathcal S) > D$ **当且仅当**存在支集于 $\mathcal F$ 上的概率测度 $\nu$ 满足 $\widehat\nu(k) = 0$（$\forall\, 1 \le k \le D$）。

记 $q_1 := p_{\min}(Q)$ 为 $Q$ 的最小素因子。本篇统一考察三类互素梳模型：
- **单余类 Euler 梳：** $\mathcal S_Q^{(1)} := \{x \bmod Q : \gcd(x, Q) = 1\}$，$\mathcal F_Q^{(1)} := \{x \bmod Q : \gcd(x, Q) > 1\}$；
- **双余类物理哥德巴赫梳（$(N, Q) = 1$）：** $\mathcal S_Q^{\mathrm{phys}}(N) := \{x \bmod Q : \gcd(x(N - x), Q) = 1\}$，以及挖去中心点 $N/2 \bmod Q$ 的挖心梳 $\mathcal S_Q^\star(N) := \mathcal S_Q^{\mathrm{phys}}(N) \setminus \{N/2 \bmod Q\}$；
- **补 Jacobsthal 间隙梳：** 互换角色，$\mathcal S_Q^{\mathrm{comp}} := \mathcal F_Q^{(1)}$（即要求 $\psi|_{\mathcal S_Q^{(1)}} \le 0$ 而 $\widehat\psi(0) > 0$）。

---

## 3.1 定理 P3.1：单余类精确恒等式、双余类 $O(1)$ Vaaler 上界、拉回单调性与 Jacobsthal 对比

**定理 P3.1（Tier 0 — 普适三体制最小度数标度律与拉回单调引理）。**
1. *（单余类 Euler 梳普适精确恒等式 —— 对**一切**整数 $Q \ge 2$，无论是否无平方因子！）：*
   $$
   \mathbf{D_{\min}^{\mathrm{disc}}\!\left(Q,\; \mathcal S_Q^{(1)}\right) \;\equiv\; \frac{Q}{p_{\min}(Q)}} \qquad (\forall\, Q \ge 2), \tag{3.1}
   $$
   且对连续梳成立 $\frac{Q}{q_1} \le D_{\min}^{\mathrm{cont}}(Q, \mathcal G_Q^{(1)}) \le \left\lfloor \frac{Q}{q_1 - 1} \right\rfloor$（奇数 $Q$；偶数 $Q$ 时因 $L_{\max} = 1$ 恒有 $D_{\min}^{\mathrm{cont}} = Q$）。
2. *（双余类哥德巴赫梳普适离散/连续 Vaaler 上界 —— 与 $\omega(Q), Q/\varphi(Q), j(Q)$ 无关的 $O(1)$ 比值）：*
   对任意满足 $\omega(Q) \ge 2$ 的奇无平方因子模 $Q$ 与任意 $(N, Q) = 1$，记挖心安全岛最大连续整数个数为 $L_{\max}^\star$（由 `SV-101` 定理 L3.1(3) 的 CRT 双岛平移引理恒有 $L_{\max}^\star \ge \frac{q_1 - 1}{2}$）。则精确双边夹逼成立（严格收紧 `SV-101` 离散上界！）：
   $$
   \frac{Q}{q_1} \;\le\; D_{\min}^{\mathrm{disc}}\!\left(Q,\; \mathcal S_Q^\star(N)\right) \;\le\; \left\lfloor \frac{Q}{L_{\max}^\star + 1} \right\rfloor \;\le\; \left\lfloor \frac{2 Q}{q_1 + 1} \right\rfloor \;<\; \frac{2 Q}{q_1},
   \qquad
   D_{\min}^{\mathrm{cont}}\!\left(Q,\; \mathcal G_Q^\star(N)\right) \;\le\; \left\lfloor \frac{2 Q}{q_1 - 1} \right\rfloor. \tag{3.2}
   $$
   故比值 $D_{\min}^{\mathrm{disc}}(Q, \mathcal S_Q^\star) / (Q / q_1)$ 对**一切**奇无平方因子模 $Q$（无论素因子个数 $\omega(Q)$ 有多大！）一致严格落在 $[1, 2)$ 内（连续情形 $\le \frac{2 q_1}{q_1 - 1} \le 3$）。
3. *（普适拉回单调引理）：* 对任意整除对 $Q_0 \mid Q$（令 $Q = Q_0 M$），均成立
   $$
   \frac{D_{\min}^{\mathrm{disc}}\!\left(Q,\; \mathcal S_Q(N)\right)}{Q} \;\ge\; \frac{D_{\min}^{\mathrm{disc}}\!\left(Q_0,\; \mathcal S_{Q_0}(N)\right)}{Q_0}. \tag{3.3}
   $$
4. *（补 Jacobsthal 间隙梳对比）：* 记 Jacobsthal 函数 $j(Q)$ 为模 $Q$ 相邻互素残余之间的最大间隙。则 $D_{\min}^{\mathrm{comp, disc}}(Q) \le \lfloor Q / j(Q) \rfloor$ 且 $D_{\min}^{\mathrm{comp, cont}}(Q) \le \lfloor Q / (j(Q) - 1) \rfloor$。在素数阶乘 $P_r\#$ 上，$q_1 = 2$ 而 $j(P_r\#) \gg \frac{p_r \log p_r \log_3 p_r}{\log_2 p_r}$（Ford–Green–Konyagin–Maynard–Tao 2018），故
   $$
   \frac{D_{\min}^{\mathrm{comp}}(P_r\#)}{P_r\# / q_1} \;\longrightarrow\; \mathbf{0}
   $$
   （鲜明对比三体制：单余类比值 $\equiv 1$；双余类哥德巴赫梳 $\in [1, 2)$；补 Jacobsthal 梳 $\to 0$！）。

### 定理 P3.1 的完整证明

1. **单余类精确恒等式 (3.1)：**
   - *下界：* 子群陪集 $q_1 \mathbb Z / Q\mathbb Z \subseteq \mathcal F_Q^{(1)}$ 上的均匀概率测度 $\nu_1$ 在全部非零频率 $1 \le k \le \frac{Q}{q_1} - 1$ 上精确满足 $\widehat{\nu_1}(k) = 0$（因 $Q \nmid k q_1$），由 Farkas 引理立得 $D_{\min}^{\mathrm{disc}}(Q, \mathcal S_Q^{(1)}) \ge \frac{Q}{q_1}$。
   - *匹配上界：* 开区间 $(0, q_1)$ 内的每个整数 $x$ 满足 $1 \le x \le q_1 - 1 < p_{\min}(Q)$，必与 $Q$ 互素，从而 $(0, q_1) \cap \mathbb Z \subseteq \mathcal S_Q^{(1)}$，故闭补弧 $[q_1, Q] \supseteq \mathcal F_Q^{(1)}$！取开弧 $(0, q_1)$ 上次数为 $D = \frac{Q}{q_1}$ 的 Beurling–Selberg–Vaaler 下逼近三角多项式 $b_D$：它在 $[q_1, Q] \supseteq \mathcal F_Q^{(1)}$ 上恒满足 $b_D(x) \le 0$，且其零频精确为
     $$
     \widehat{b_D}(0) \;=\; \frac{q_1}{Q} - \frac{1}{Q/q_1 + 1} \;=\; \frac{q_1^2}{Q(Q + q_1)} \;>\; 0!
     $$
     故 $D_{\min}^{\mathrm{disc}}(Q, \mathcal S_Q^{(1)}) \le \frac{Q}{q_1}$。对奇数 $Q$，连续闭禁格补集在 $(0.5, q_1 - 0.5)$ 内留有宽度 $q_1 - 1$ 的开安全岛，Vaaler 下逼近即给 $\lfloor \frac{Q}{q_1 - 1} \rfloor$。已在 [verify.py](verify.py) Suite P3 对 16 个含素数幂与非无平方因子模数（如 $Q = 12, 18, 45, 2431$）直接验证。
2. **双余类 Vaaler 上界 (3.2)：**
   设长度为 $L_{\max}^\star$ 的连续安全整数块为 $\{x_0 + 1, \dots, x_0 + L_{\max}^\star\} \subseteq \mathcal S_Q^\star(N)$。在**离散**模型中，开弧 $(x_0, x_0 + L_{\max}^\star + 1)$ 的宽度为 $\Delta_{\mathrm{disc}} = L_{\max}^\star + 1 \ge \frac{q_1 + 1}{2}$ 且内部不含任何 $\mathcal F_Q^\star$ 的整点！令 $D = \lfloor Q / \Delta_{\mathrm{disc}} \rfloor$，则 $D + 1 > Q / \Delta_{\mathrm{disc}}$，故该开弧上次数 $D$ 的 Vaaler 下逼近满足 $\widehat{b_D}(0) = \frac{\Delta_{\mathrm{disc}}}{Q} - \frac{1}{D + 1} > 0$ 且在闭补集（含全部 $\mathcal F_Q^\star$）上 $\le 0$，立即给出 $D_{\min}^{\mathrm{disc}} \le \lfloor \frac{Q}{L_{\max}^\star + 1} \rfloor \le \lfloor \frac{2 Q}{q_1 + 1} \rfloor < \frac{2 Q}{q_1}$。连续情形开安全岛宽度为 $L_{\max}^\star \ge \frac{q_1 - 1}{2}$，得 $\lfloor \frac{2 Q}{q_1 - 1} \rfloor$。
3. **拉回单调引理 (3.3)：**
   设 $D_0 := D_{\min}^{\mathrm{disc}}(Q_0, \mathcal S_{Q_0}(N)) - 1$，取 Farkas 概率测度 $\nu_0$ 支集于 $\mathcal F_{Q_0}(N)$ 且杀灭一切 $1 \le r \le D_0$。将 $\nu_0$ 均匀拉回至模 $Q = Q_0 M$ 的全部 $M$ 个提升：$y \equiv y_0 \pmod{Q_0}$ 赋权 $\nu(y) := \nu_0(y_0)/M$。显然 $\gcd(y(N - y), Q_0) > 1 \implies \gcd(y(N - y), Q) > 1$，故 $\operatorname{supp}(\nu) \subseteq \mathcal F_Q(N)$。对任意 $1 \le k \le M(D_0 + 1) - 1$，若 $M \nmid k$ 则模 $M$ 均匀和恒为 $0$；若 $k = M r$（$1 \le r \le D_0$）则 $\widehat\nu(M r) = \widehat{\nu_0}(r) = 0$。于是 $D_{\min}^{\mathrm{disc}}(Q, \mathcal S_Q(N)) \ge M(D_0 + 1) = \frac{Q}{Q_0} D_{\min}^{\mathrm{disc}}(Q_0, \mathcal S_{Q_0}(N))$。
4. **补 Jacobsthal 梳：** 长度为 $j(Q)$ 的相邻互素残余空档构成宽度 $j(Q)$（连续 $j(Q) - 1$）的无 $\mathcal S_Q^{(1)}$ 开弧，直接套用 Vaaler 下逼近即得上界。$\square$

---

## 3.2 定理 P3.2：显式多素 $L^2$-Gram-Laplacian 对偶测度与精确上确界常数 $= 2$

在未挖心的双余类物理梳 $\mathcal S_Q^{\mathrm{phys}}(N)$ 上，多素 Farkas 对偶测度能否严格突破单素下界 $Q / q_1$，乃至逼近上界 (3.2) 的因子 $2$？本节以完全显式、零 LP 依赖的解析 $L^2$-Gram-Laplacian 构造给出肯定回答，并无条件确定精确上确界常数恰为 **$2$**！

**定理 P3.2（Tier 0 — 显式多素 $L^2$-Gram-Laplacian 对偶测度与精确上确界常数 $= 2$，含修复 `M1` 与 `m3`）。**
*设奇素数 $5 \le q_1 < q_2 < 2 q_1$，记 $d := q_2 - q_1$，$Q_0 := q_1 q_2$，$D := 2 q_1 - 1$，$L := \left\lfloor \frac{q_1 - 1}{d} \right\rfloor + 1$。设 $Q = Q_0 M$ 为 $Q_0$ 的任意倍数，$N$ 为满足 $2 N \equiv -1 \pmod{Q_0}$ 的任意整数（即 $N \equiv \frac{q_i - 1}{2} \pmod{q_i}$ 同时二等分 $\mathbb Z / q_1 \mathbb Z$ 与 $\mathbb Z / q_2 \mathbb Z$）。*
1. *（显式闭式多素 $L^2$-Gram-Laplacian 对偶测度）：* 记 $\mathcal F_{Q_0}(N) = F_1 \cup F_2$（$F_i := \{x \bmod Q_0 : x \equiv 0 \text{ 或 } \frac{q_i - 1}{2} \pmod{q_i}\}$），取基底概率测度 $\nu_{\mathrm{base}} := \frac{1}{2}\mathbf u_{F_1} + \frac{1}{2}\mathbf u_{F_2}$ 与居中余弦基 $g_0 \equiv 1$，$g_k(x) := \cos\!\left(\frac{2\pi k(x - N/2)}{Q_0}\right)$（$1 \le k \le D$）。定义 Gram 矩阵 $G_{k, j} := \langle \nu_{\mathrm{base}}, g_k g_j \rangle$（$0 \le j, k \le D$）并分解为 $G = G_0 + R$，其中 $G_0$ 保留 $O(1)$ 偶数倍频模式 $m \in \{0, 2 q_1, 2 q_2\}$，而 $R$ 保留 $O(1/q_1)$ 奇数倍频模式 $m \in \{q_1, 3 q_1, q_2, 3 q_2\}$。则：
   - $\|G_0^{-1}\|_{\ell^1 \to \ell^1} < 2 L(L + 1)$；
   - $\|R\|_{\ell^1 \to \ell^1} < \frac{5\pi}{4 q_1}$（实则 $< \frac{\pi}{q_1}$），且右端向量 $r_k := \widehat{\nu_{\mathrm{base}}}(k) - \delta_{k, 0}$ 满足 $\|\mathbf r\|_1 < \frac{\pi}{2 q_1}$，故 $\|R\|_1 + \|\mathbf r\|_1 < \frac{7\pi}{4 q_1}$；
   - 因此，只要 **$\mathbf{11 L(L + 1) \le q_1}$**（因 $\frac{7\pi}{2} \approx 10.9956 < 11$），Neumann 级数 $\mathbf c = (G_0 + R)^{-1}\mathbf r$ 绝对收敛且满足 **$\|\mathbf c\|_1 < 1$**，从而显式测度
     $$
     \nu(x) \;:=\; \nu_{\mathrm{base}}(x)\!\left(1 - c_0 - \sum_{j = 1}^{2 q_1 - 1} c_j \cos\!\left(\frac{2\pi j(x - N/2)}{Q_0}\right)\right) \;>\; 0 \qquad (\forall\, x \in \mathcal F_{Q_0}(N)) \tag{3.4}
     $$
     是支集于 $\mathcal F_{Q_0}(N)$ 上、**严格正值**且精确杀灭全部 $1 \le k \le 2 q_1 - 1$ 阶 Fourier 模式的概率测度！由 Farkas 引理与拉回单调引理（定理 P3.1(3)），立得
     $$
     \mathbf{D_{\min}^{\mathrm{disc}}\!\left(Q,\; \mathcal S_Q^{\mathrm{phys}}(N)\right) \;\ge\; \frac{2 Q}{q_2}}. \tag{3.5}
     $$
2. *（精确上确界常数 $= 2$ 与真实哥德巴赫素数阶乘见证）：* 结合定理 P3.1(2) 的普适严格上界 $< 2$ 与初等素数定理（Selberg–Erdős 1949，Tier 0），精确上确界为
   $$
   \mathbf{\sup_{\substack{Q\text{ 奇无平方因子},\;\omega(Q) \ge 2 \\ (N, Q) = 1}} \frac{D_{\min}^{\mathrm{disc}}\!\left(Q,\; \mathcal S_Q^{\mathrm{phys}}(N)\right)}{Q / q_1(Q)} \;=\; 2}. \tag{3.6}
   $$
   对 [SV-101](../20261227-mars102574-max-零KS尖点对相图与无素数进位净空及互素阶乘梳最小度数/README.md) 的物理哥德巴赫互素阶乘梳 $Q_N = \prod_{p \le \sqrt N,\, p \nmid N} p$（全部偶数 $N \ge 332$），在收紧普适夹逼 $N \le \frac{Q_N}{q_1(N)} \le D_{\min}^{\mathrm{disc}}(Q_N, \mathcal S_{Q_N}^\star) \le \lfloor \frac{2 Q_N}{q_1(N) + 1} \rfloor$ 的同时，存在无穷多具体偶数严格超越单素下界 $\frac{Q_N}{q_1(N)}$——例如 **$N = 402$**（$\ge \frac{8}{7}\frac{Q_N}{5} = 1.1429\frac{Q_N}{q_1}$）、**$N = 2040$**（$\ge \frac{14}{11}\frac{Q_N}{7} = 1.2727\frac{Q_N}{q_1}$）与 **$N = 3360$**（$\ge \frac{21}{13}\frac{Q_N}{11} = \mathbf{1.6154\frac{Q_N}{q_1}}$）！

### 定理 P3.2 的完整证明

**第 (1) 部分（一维离散 Laplacian 格林函数与 Neumann 级数，含修复 `m3`）：**
因为 $2 N \equiv -1 \pmod{Q_0}$，在居中坐标 $x - N/2$ 上，$F_i$ 关于原点严格偶对称，故 $\nu_{\mathrm{base}}$ 的全部正弦矩恒为零，余弦矩 $h_{\mathrm{base}}(m) := \langle \nu_{\mathrm{base}}, g_m \rangle$ 仅支集于 $q_1 \mid m$ 或 $q_2 \mid m$：
- 在 $m = 0$ 处 $h_{\mathrm{base}}(0) = 1$；
- 在偶数倍频 $m = 2 q_1$ 与 $m = 2 q_2$ 处（对 $1 \le j, k \le 2 q_1 - 1$ 有 $j + k \le 4 q_1 - 2 < 4 q_2$，故 $4 q_1$ 等更高偶数倍频不出现），直接由 $\cos\!\left(\frac{\pi r}{q_i}\right)$ 给出 $h_{\mathrm{base}}(2 q_1) = -\frac{1}{2}\cos\!\left(\frac{\pi}{q_2}\right) = -\frac{1}{2} + O(q_2^{-2})$（符号精准为负！），同理 $h_{\mathrm{base}}(2 q_2) = -\frac{1}{2}\cos\!\left(\frac{\pi}{q_1}\right)$；
- 在奇数倍频 $m \in \{q_1, 3 q_1, q_2, 3 q_2\}$ 处，由 $\cos\!\left(\frac{\pi}{2} \pm \frac{\pi r}{2 q_i}\right) = \mp \sin\!\left(\frac{\pi r}{2 q_i}\right)$ 立得 $|h_{\mathrm{base}}(q_i)| \le \frac{\pi}{4 q_i}$ 与 $|h_{\mathrm{base}}(3 q_i)| \le \frac{3\pi}{4 q_i}$。

将 $G = G_0 + R$ 拆分后，在 $\{1, \dots, D\}$ 上，$G_0$ 的非对角项仅在 $j + k = 2 q_1$ 或 $j + k = 2 q_2$ 处非零，即由两个对合
$$
T_1(k) := 2 q_1 - k, \qquad T_2(k) := 2 q_2 - k
$$
将 $\{1, \dots, D\}$ 精确划分为若干互不相交的有限三对角链（每步 $T_2 \circ T_1(k) = k + 2 d$ 构成公差为 $2 d$ 的等差链）：
1. **两条 Neumann–Dirichlet 链（含不动点 $q_1$ 或 $q_2$）：** 因为 $q_2 - q_1 = d \not\equiv 0 \pmod{2 d}$，$q_1$ 与 $q_2$ **绝不落入同一条链**！每条链最多包含 $\lfloor (q_1 - 1)/d \rfloor + 1 = L$ 个节点。其缩放后的标准一维离散 Neumann–Dirichlet Laplacian $T_M$（主对角 $(1, 2, \dots, 2)$，次对角 $-1$）具有精确解析格林函数 $(T_M^{-1})_{i, j} = M + 1 - \max(i, j)$，最大列和恰为 $\frac{M(M + 1)}{2}$，故 $\|4 T_M^{-1}\|_{\ell^1 \to \ell^1} = 2 M(M + 1) \le 2 L(L + 1)$。
2. **其余全部为 Dirichlet–Dirichlet 链（长度 $M \le 2 L$，修复 `m3`）：** 任一不含 $q_1, q_2$ 的链从左端出发交替施用 $T_1, T_2$ 至多包含 $M \le 2 L$ 个节点（例如 $(67, 101)$ 处 $L = 2$，链 $\{1, 133, 69, 65\}$ 长度为 $4 = 2 L$）。对于长度为 $M$ 的标准 Dirichlet–Dirichlet 三对角 Laplacian $D_M$（主对角全 $2$，次对角 $-1$），其精确逆的 $\ell^1 \to \ell^1$ 算子范数满足
   $$
   \|4 D_M^{-1}\|_{\ell^1 \to \ell^1} \;=\; \left\lfloor \frac{(M + 1)^2}{2} \right\rfloor \;\le\; \left\lfloor \frac{(2 L + 1)^2}{2} \right\rfloor \;=\; 2 L(L + 1) \qquad (\forall\, M \le 2 L)!
   $$
   由于 $G_0$ 的非对角元绝对值 $\frac{1}{4}\cos(\pi/q_i) < \frac{1}{4}$，由 M-矩阵单调性立得全局严格界 **$\|G_0^{-1}\|_{\ell^1 \to \ell^1} < 2 L(L + 1)$**！（已在 [verify.py](verify.py) Suite P3 对全部 $L = 1\dots 20$ 的精确 `Fraction` 逆矩阵与全部 **267 对** $5 \le q_1 < q_2 < 2 q_1 < 160$ 零遗漏核验！）

另一方面，统计 $R$ 的每列非零奇数倍频元（每列至多出现 $q_1, 3 q_1, q_2, 3 q_2$ 的子集）得 $\|R\|_1 < \frac{5\pi}{4 q_1}$ 且 $\|\mathbf r\|_1 < \frac{\pi}{2 q_1}$，故 $\|R\|_1 + \|\mathbf r\|_1 < \frac{7\pi}{4 q_1}$。因为 $\frac{7\pi}{2} < 11$（Suite P3 以精确外向舍入有理上界 `PI_HI` 认证），当 $11 L(L + 1) \le q_1$ 时即有 $\|G_0^{-1}\|_1(\|R\|_1 + \|\mathbf r\|_1) < 1$，保证 $\|G_0^{-1} R\|_1 < 1$ 且
$$
\|\mathbf c\|_1 \;\le\; \frac{\|G_0^{-1}\|_1 \|\mathbf r\|_1}{1 - \|G_0^{-1}\|_1 \|R\|_1} \;<\; 1.
$$
于是 (3.4) 中括号内的三角多项式对全部 $x$ 严格大于 $1 - \|\mathbf c\|_1 > 0$，且方程 $G \mathbf c = \mathbf r$ 逐行等价于 $\langle \nu, 1 \rangle = 1$ 与 $\langle \nu, g_k \rangle = 0$（$\forall\, 1 \le k \le 2 q_1 - 1$），从而 (3.5) 成立！[verify.py](verify.py) Suite P3 直接在满足 $11 L(L + 1) \le q_1$ 的显式素数对 `(67, 101)`、`(71, 107)` 与 `(137, 199)` 上求解验证，全部给出 $\|\mathbf c\|_1 \le 0.1803 < 1$、$\min(\nu/\nu_{\mathrm{base}}) \ge 0.928 > 0$ 及 $\max_{1 \le k \le D} |\widehat\nu(k)| < 10^{-12}$！

**第 (2) 部分（2 行无条件 Tier 0 素数定理证明上确界 $= 2$，修复 `M1`）：**
任取 $\varepsilon \in (0, \frac{1}{4})$。由初等素数定理（Selberg–Erdős 1949，100% Tier 0），对一切充分大的 $X \ge X_0(\varepsilon)$，区间 $[X, (1 + \frac{\varepsilon}{3}) X]$ 与 $[(1 + \frac{2\varepsilon}{3}) X, (1 + \varepsilon) X]$ 中必各含素数 $q_1$ 与 $q_2$。此时 $d = q_2 - q_1 \in [\frac{\varepsilon}{3} X, \varepsilon X]$，故
$$
L \;=\; \left\lfloor \frac{q_1 - 1}{d} \right\rfloor + 1 \;\le\; \frac{3}{\varepsilon} + 2 \;=\; O_\varepsilon(1).
$$
因此只要再取 $X$ 充分大，$11 L(L + 1) \le q_1$ 自动成立！由 (3.5) 立得
$$
\frac{D_{\min}^{\mathrm{disc}}\!\left(Q_0,\; \mathcal S_{Q_0}^{\mathrm{phys}}(N)\right)}{Q_0 / q_1} \;\ge\; \frac{2 q_1}{q_2} \;\ge\; \frac{2}{1 + \varepsilon} \;\xrightarrow{\;\varepsilon \to 0^+\;}\; 2.
$$
（若需显式收敛速率，调用 Baker–Harman–Pintz 2001 素数间隙 $q_2 - q_1 \asymp q_1^{0.525}$ 给出 $2 - O(q_1^{-0.475})$。）结合定理 P3.1(2) 的普适上界 $< 2$，精确上确界 (3.6) 证毕。对于真实偶数 $N = 402, 2040, 3360$，Suite P3 逐一验证其前两个不整除 $N$ 的素数 $(q_1, q_2)$ 分别为 $(5, 7)$、$(7, 11)$、$(11, 13)$ 且满足 $N \equiv \frac{q_1 q_2 - 1}{2} \pmod{q_1 q_2}$，直接由下表证书与拉回单调引理得对应严格超越下界。$\blacksquare$

#### $\omega(Q) = 2, 3, 4$ 全模数最小度数与 Jacobsthal 函数精确认证表（Suite P3）

| 模数 $Q$ | $\omega(Q)$ | $Q / q_1$ | $j(Q)$ | 单余类 $D_{\min}^{\mathrm{disc}}$ | 补梳 $D_{\min}^{\mathrm{comp,disc}}$（Vaaler $\lfloor\frac{Q}{j(Q)}\rfloor$） | 双余类二等分 $N = \frac{Q-1}{2}$：$D_{\min}^{\mathrm{disc}}$（相对 $\frac{Q}{q_1}$） | 双余类离散 Vaaler 上界 |
| :--- | :---: | ---: | ---: | ---: | :---: | :---: | ---: |
| $6 = 2\cdot 3$ | $2$ | $3$ | $4$ | **$3$** | **$1$** ($1$) | *(偶模)* | — |
| $10 = 2\cdot 5$ | $2$ | $5$ | $4$ | **$5$** | **$2$** ($2$) | *(偶模)* | — |
| $15 = 3\cdot 5$ | $2$ | $5$ | $3$ | **$5$** | **$4$** ($5$) | **$5$** (`1.0000x`，精确 `Fraction` 证书) | $7$ |
| $21 = 3\cdot 7$ | $2$ | $7$ | $3$ | **$7$** | **$5$** ($7$) | **$7$** (`1.0000x`，精确 `Fraction` 证书) | $10$ |
| $30 = 2\cdot 3\cdot 5$ | $3$ | $15$ | $6$ | **$15$** | **$4$** ($5$) | *(偶模)* | — |
| $35 = 5\cdot 7$ | $2$ | $7$ | $3$ | **$7$** | **$8$** ($11$) | **$8$** (`1.1429x`，精确 `Fraction` 证书) | $11$ |
| $77 = 7\cdot 11$ | $2$ | $11$ | $3$ | **$11$** | **$22$** ($25$) | **$14 = 2 q_1$** (`1.2727x`，精确 `Fraction` & $L^2$-Gram) | $19$ |
| $105 = 3\cdot 5\cdot 7$ | $3$ | $35$ | $5$ | **$35$** | **$17$** ($21$) | **$35$** (`1.0000x`，精确 `Fraction` 证书) | $52$ |
| $143 = 11\cdot 13$ | $2$ | $13$ | $3$ | **$13$** | **$43$** ($47$) | **$21$** (`1.6154x`，精确 `Fraction` 证书；对照 $N = 210$ 为 `13`) | $23$ |
| $210 = 2\cdot 3\cdot 5\cdot 7$ | $4$ | $105$ | $10$ | **$105$** | **$17$** ($21$) | *(偶模)* | — |
| $323 = 17\cdot 19$ | $2$ | $19$ | $3$ | **$19$** | — | **$32$** (`1.6842x`，原对偶 LP 证书) | $35$ |
| $385 = 5\cdot 7\cdot 11$ | $3$ | $77$ | $4$ | **$77$** | — | **$95$** (`1.2338x`，严格超越拉回界 $88$！) | $128$ |
| $1001 = 7\cdot 11\cdot 13$ | $3$ | $143$ | $4$ | **$143$** | — | **$\in [182, 250]$** (`>= 1.2727x`，拉回 + Vaaler) | $250$ |
| $2431 = 11\cdot 13\cdot 17$ | $3$ | $221$ | $4$ | **$221$** | — | **$\in [357, 405]$** (`>= 1.6154x`，拉回 + Vaaler) | $405$ |
| $1763 = 41\cdot 43$ | $2$ | $43$ | $3$ | **$43$** | — | **$80$** (`1.8605x`，原对偶 LP 证书) | $83$ |
| $10403 = 101\cdot 103$ | $2$ | $103$ | $3$ | **$103$** | — | **$\ge 195$** (`>= 1.8932x`，显式 $L^2$-Gram 证书) | $200$ |

---

## 3.3 定理 P3.3：普适 Vaaler 族的精确谱消去、$4/\pi^2$ 与 $1/\pi^2$ 极限及哥德巴赫坍塌壁垒

对任意宽度 $\Delta = b - a$（$\delta := \Delta / Q$）的安全开岛 $I = (a, b) \subset \mathbb R / Q\mathbb Z$ 与次数 $D \ge \lfloor Q / \Delta \rfloor$，居中 Vaaler 下逼近 $\psi_{D, I}(t) \le \mathbf 1_I(t)$ 的 Fourier 系数为
$$
\widehat{\psi_{D, I}}(0) = \delta - \frac{1}{D + 1}, \qquad
\widehat{\psi_{D, I}}(k) = \frac{\sin(\pi k \delta)}{\pi k}\,J\!\left(\frac{k}{D + 1}\right) - \frac{1 - \frac{|k|}{D + 1}}{D + 1}\cos(\pi k \delta) \quad (1 \le |k| \le D),
$$
其中 $J(t) := \pi t(1 - t)\cot(\pi t) + t$。

**定理 P3.3（Tier 0 — Vaaler 精确代数消去、$4/\pi^2$ 与 $1/\pi^2$ 普适谱律及诚实哥德巴赫壁垒，含修复 `m4`）。**
1. *（最小次数 $c = 1$ 即 $D = \lfloor Q / \Delta \rfloor$ 处的精确代数消去）：* 令 $t := \frac{k}{D + 1} \in (0, 1)$，因 $k \delta = t + O(\delta)$，将 $J(t) = \pi t(1 - t)\frac{\cos(\pi t)}{\sin(\pi t)} + t$ 代入 $(D + 1)\widehat{\psi_{D, I}}(k)$ 的主导项，两项 $\cos(\pi t)$ 精确对消，产生**逐点恒等式**：
   $$
   \frac{\sin(\pi t)}{\pi t}\,J(t) - (1 - t)\cos(\pi t) \;\equiv\; \mathbf{\frac{\sin(\pi t)}{\pi}} \qquad (\forall\, t \in (0, 1))! \tag{3.7}
   $$
   于是未归一化的 Wiener $\ell^1$ 范数与 Parseval $\ell^2$ 谱能量满足完全独立于 $Q$ 与 $\omega(Q)$ 的普适精确极限：
   $$
   \bigl\|\widehat{\psi_{D, I}}\bigr\|_{\ell^1} \;\longrightarrow\; 2\int_0^1 \frac{\sin(\pi t)}{\pi}\,dt \;=\; \mathbf{\frac{4}{\pi^2} \approx 0.405285},
   \qquad
   (D + 1)\bigl\|\widehat{\psi_{D, I}}\bigr\|_{\ell^2}^2 \;\longrightarrow\; 2\int_0^1 \frac{\sin^2(\pi t)}{\pi^2}\,dt \;=\; \mathbf{\frac{1}{\pi^2} \approx 0.101321}. \tag{3.8}
   $$
   在固定过采样倍率 $D = c\lfloor Q / \Delta \rfloor$（$c = 2$，保留半数安全岛质量 $\widehat\psi(0) \sim \frac{\Delta}{2 Q}$）下，同理有 $\|\widehat{\psi_{D, I}}\|_{\ell^1} \to 1.085271$ 与 $(Q/\Delta)\|\widehat{\psi_{D, I}}\|_{\ell^2}^2 \to 0.485315$（皆为与 $Q, \omega(Q)$ 无关的 $O(1)$ 常数）。
2. *（对 $Q_N$ 哥德巴赫应用的诚实三重壁垒）：*
   - **单位均值归一化指数爆炸：** 将 $\psi_{D, I}$ 归一化为单位均值 $\widetilde\psi_{D, I} := \psi_{D, I} / \widehat{\psi_{D, I}}(0)$（以便与归一化完整梳 $\mathbf 1_{\mathcal S_{Q_N}} / (|\mathcal S_{Q_N}|/Q_N)$ 同尺度比较），在 $c = 2$ 下同时出现
     $$
     \bigl\|\widehat{\widetilde\psi_{D, I}}\bigr\|_{\ell^1} \;\asymp\; \frac{Q_N}{q_1(N)} \;=\; \exp\!\left((1 + o(1))\sqrt N\right),
     \qquad
     \bigl\|\widehat{\widetilde\psi_{D, I}}\bigr\|_{\ell^2}^2 \;\asymp\; \frac{Q_N}{q_1(N)} \;=\; \exp\!\left((1 + o(1))\sqrt N\right),
     $$
     **两者均严格劣于完整梳指示函数 $\mathbf 1_{\mathcal S_{Q_N}}$**（后者的归一化 Wiener $L^1$ 范数仅为 $\exp((1.6424 + o(1))\sqrt N / \log N)$，而归一化 $L^2$ 能量更仅有 $O(\log^2 N)$！）。
   - **Kloosterman 顶壳能量统治：** 因 $1 \le k \le D$ 中有 $\varphi(Q)/Q$ 比例的频率与 $Q$ 互素（对应 Kloosterman 导子 $D_k = Q/\gcd(k, Q) = Q$，位于最高壳 $\omega(Q)$），顶壳 $\omega(D_k) = \omega(Q)$ 独占了 $\|\widehat{\psi_{D, I}}\|_{\ell^2}^2$ 的 **`87.73%`**（$Q = 143$）、**`62.20%`**（$Q = 385$）、**`71.58%`**（$Q = 1001$）与 **`78.53%`**（$Q = 2431$），而低壳 $\mathrm{Shell}_0 + \mathrm{Shell}_1 \to 0$。
   - **单岛质量指数坍塌：** 因 $\psi_{D, I} \le \mathbf 1_I$，其与完整哥德巴赫梳的交叠受限于 $\langle \psi_{D, I}, \mathbf 1_{\mathcal S_{Q_N}} \rangle \le \frac{\Delta}{Q_N} \asymp \frac{q_1(N)}{Q_N} \ll e^{-(1 - o(1))\sqrt N}$，抛弃了 $(1, N)$ 中高达 $100\% - e^{-\Omega(\sqrt N)}$ 的全部哥德巴赫素数对！

*证明与机验：* 将 $J(t) = \pi t(1 - t)\frac{\cos(\pi t)}{\sin(\pi t)} + t$ 直接代入 (3.7) 左端，得 $(1 - t)\cos(\pi t) + \frac{\sin(\pi t)}{\pi} - (1 - t)\cos(\pi t) = \frac{\sin(\pi t)}{\pi}$，一步证毕！再对 $t \in (0, 1)$ 做黎曼和极限即得 (3.8)。[verify.py](verify.py) Suite P3 在 999 个内点以误差 $< 10^{-14}$ 核验了 (3.7)，在 $D = 1000$ 处认证了 $4/\pi^2$ 与 $1/\pi^2$，并在 $Q \in \{143, 385, 1001, 2431\}$ 上全部精确核验了 Kloosterman 顶壳能量占比。$\blacksquare$
