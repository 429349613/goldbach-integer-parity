# Sarnak 零熵子移位、Bonnet–Myers 曲率塌缩、素数 Hankel/Nehari 与高阶 Gowers $U^s$ 壁垒（IP-43）

2026-12-26 · 作者：`nap` · 关联总账：`IP-43` · 离线复算：[check_sarnak_ricci_hankel_us_barriers.py](../tools/spectral/check_sarnak_ricci_hankel_us_barriers.py)

**整数二元哥德巴赫猜想（$1+1$）尚未证明，逐偶数筛法奇偶壁垒（$w_- = 1 - \lambda\otimes\lambda$）尚未打破。** 本文在 2026 年已证经典 RH、$\mathrm{GL}(1)$ 狄利克雷 GRH（Alpöge 2026 年 11 月 Lean 形式化并经 Lean FRO 机械验真，期刊同行评审进行中）及固定移位任意阶普通平均 Chowla 定理（由此已推出定性一致 Sarnak 莫比乌斯不相关性）的学术基线上，系统封装四组经独立敌对复审确认的结构障碍：Sarnak 零熵子移位与定量 $o(1/\log N)$ 奇偶壁垒、哥德巴赫 Cayley 扩张图与 5 行 Bonnet–Myers 曲率塌缩、素数 Hankel（$\mu_4 = 2$）与对称 Toeplitz（$\mu_4 = 8/3$）矩分离及 Adamjan–Arov–Krein（AAK）Nehari $H^\infty$ 距离壁垒、以及高阶 Gowers $U^s$ / 幂零序列对角塌缩双侧夹逼与二维二次 Weyl 切片壁垒。全部有限证书、精确有理数恒等式与谱检验均由同仓纯标准库脚本离线复现。

---

## 一、Sarnak 零熵子移位与定量 $o(1/\log N)$ 奇偶壁垒

在全移位 $\Sigma = \{0,1\}^{\mathbb{Z}}$（左移 $(\sigma x)(n) = x(n+1)$）上，定义四类算术子移位：
- **容许子移位** $\mathcal{X}_{\mathrm{adm}} := \{x \in \{0,1\}^{\mathbb{Z}} : \text{任一有限块 } x_{[a,b]} \text{ 对所有素数 } p \ge 2 \text{ 至少漏掉模 } p \text{ 的一个剩余类}\}$；
- **渐近素数子移位** $\mathcal{X}_{\mathbb{P}}^{\infty} := \omega(\mathbf{1}_{\mathbb{P}}) \subset \mathcal{X}_{\mathrm{adm}}$（等号成立当且仅当 Dickson / Hardy–Littlewood 素数 $k$-元组猜想成立）与**全轨道闭包** $\mathcal{X}_{\mathbb{P}} := \overline{\{\sigma^n \mathbf{1}_{\mathbb{P}} : n \in \mathbb{Z}\}}$（至多比 $\mathcal{X}_{\mathrm{adm}}$ 多出 $2L$ 个小素数瞬态字）；
- **稀疏密度子移位** $\mathcal{X}_{\mathrm{sp}}(c) := \{x \in \{0,1\}^{\mathbb{Z}} : \forall \ell \ge 1,\ \forall a \in \mathbb{Z},\ \sum_{j=a}^{a+\ell-1} x(j) \le B_c(\ell)\}$，其中 $B_c(\ell) := \max(1, \lceil c\ell/\log(\ell+1)\rceil)$（$c > 0$）。

### 定理 1.1（唯一遍历性、零拓扑熵与精确亚指数词复杂度）

设 $\rho^*(L) := \max\{|A| : A \subset [1, L]\text{ 容许}\}$，$p_{\mathrm{adm}}(L)$ 与 $p_{\mathrm{sp},c}(L)$ 分别为 $\mathcal{X}_{\mathrm{adm}}$ 与 $\mathcal{X}_{\mathrm{sp}}(c)$ 的长度 $L$ 词数。则无条件成立：

1. **大筛上界、唯一遍历与零拓扑熵。** 对 $L \ge 16$，取 $Q = \lfloor\sqrt{L/\log L}\rfloor$，由 Selberg（1974）/ Montgomery–Vaughan（1973）大筛不等式 $|A| \le (L - 1 + Q^2)/L(Q)$ 及 $L(Q) = \sum_{q \le Q}\mu^2(q)/\varphi(q) \ge H_Q > \log(Q+1)$，得
   $$\rho^*(L) < \frac{2L}{\log L}\cdot\frac{1 + 1/\log L}{1 - (\log\log L)/\log L} = (2 + o(1))\frac{L}{\log L}.$$
   由此对所有 $\nu \in \mathcal{M}_\sigma(\mathcal{X}_{\mathrm{adm}})$ 有 $\nu([1]_0) \le \rho^*(L)/L \to 0$，故 $\mathcal{M}_\sigma(\mathcal{X}_{\mathrm{adm}}) = \mathcal{M}_\sigma(\mathcal{X}_{\mathbb{P}}^{\infty}) = \mathcal{M}_\sigma(\mathcal{X}_{\mathbb{P}}) = \mathcal{M}_\sigma(\mathcal{X}_{\mathrm{sp}}(c)) = \{\delta_{\mathbf{0}}\}$，且四者拓扑熵均为 $h_{\mathrm{top}} = 0$。进一步，在 $\ell = 16$ 处上述上界比值取峰 $4.3987 < 4.5$（而 $\ell \le 16$ 精确值 $\le 1.0234$），故对**所有** $\ell \ge 1$ 皆有 $\mathcal{X}_{\mathrm{adm}} \subset \mathcal{X}_{\mathrm{sp}}(4.5)$。
2. **$\mathcal{X}_{\mathrm{adm}}$ 精确词复杂度恒等式（消去朴素 $\log_2\log L$ 因子）。** 设 $z = \lfloor L/(\log L)^2\rfloor$。先按 $p \le z$ 预筛剩余类得 $p_{\mathrm{adm}}(L) \le (\prod_{p \le z} p)\cdot 2^{M^*(L; z)}$（由 Erdős 界 $\prod_{p \le z} p \le 4^z$，前缀对数代价仅 $O(L/(\log L)^2)$）；再对最大预筛集 $U^*$ 按 $z < p \le M^*(L; z)$ 逐素数抽屉原理删去最少剩余类，保留下的容许子集满足 $|A_{\mathrm{surv}}| \ge M^*(L; z)\prod_{z < p \le M^*}(1 - 1/p) = M^*(L; z)(1 - O(\frac{\log\log L}{\log L}))$。结合平移素数容许集 $P_{\mathrm{sh}}(L) = (\mathbb{P}\cap(L,2L]) - L$，得
   $$(1 - o(1))\frac{L}{\log L} \le \pi(2L) - \pi(L) \le \rho^*(L) \le \log_2 p_{\mathrm{adm}}(L) \le \rho^*(L)\left(1 + O\!\left(\frac{\log\log L}{\log L}\right)\right) \le (2 + o(1))\frac{L}{\log L}.$$
   其中 $[1, 2]$ 常数窗与 Hensley–Richards / Brun–Titchmarsh 筛法奇偶常数 $2$ 窗渐近等价。
3. **$\mathcal{X}_{\mathrm{sp}}(c)$ 精确分离。** 由二元熵上界与隔板法（Stars-and-Bars）下界，
   $$\lim_{L \to \infty} \frac{\log_2 p_{\mathrm{sp},c}(L)}{(L\log_2\log L)/\log L} = c,$$
   与 $\mathcal{X}_{\mathrm{adm}}$ 精确相差一个 $\log_2\log L$ 因子。脚本精确回溯验证 $L = 1\text{–}16$ 全部满足 $p_{\mathbb{P}}^{\mathrm{asym}}(L; 10^5) = p_{\mathrm{adm}}(L)$（$L = 16$ 时 $p_{\mathrm{adm}} = 211, \rho^* = 5$）。

### 定理 1.2（三道 Sarnak 奇偶壁垒与两类显式零熵反例）

1. **壁垒 1（定性 $o(1)$ 与定量 $o(1/\log N)$ 归一化陷阱）。** 由 2026 年已证全部固定移位普通平均 Chowla 定理及 Furstenberg 不相关性，对任意零熵系统 $(X, T)$ 均成立一致定性 Sarnak 不相关性 $\lim_{N\to\infty}\sup_{x \in X}|\frac{1}{N}\sum_{n=1}^N \lambda(n) f(T^n x)| = 0$。但在 $\mathcal{X}_{\mathrm{adm}}$ 上该界**空洞**：即便把 $\lambda$ 换作常值 $+1$，也有 $\sup_{x \in \mathcal{X}_{\mathrm{adm}}}\frac{1}{N}\sum_{n=1}^N x(n) = \rho^*(N)/N \le (2+o(1))/\log N \to 0$。而打破逐偶数 $w_- = (1+\lambda)\mathbf{1}_{R_z}$ 需要沿 $N$-依赖反射素数点 $x_N(n) = \mathbf{1}_{\mathbb{P}}(N-n)$ 达到定量 $o(1/\log N)$（在 $R_z$ 上为 $o(1/(\log N)^2)$），定性 Sarnak 至少落后一整阶 $\log N$。
2. **壁垒 2A（否证 $\mathcal{X}_{\mathrm{adm}}$ 上一致定量 $o(1/\log N)$ Sarnak）。** 对任意 $\alpha \in (0, 1/2)$，取粗糙无平方因子半素数池 $S_\alpha(N) := \{p_1 p_2 \le N : N^\alpha < p_1 < p_2\}$，按 $N^\alpha < p \le |S_\alpha(N)|$ 依次用抽屉原理删去最少剩余类，所得确定性集合 $A_N^*(\alpha) \subset [1, N]$（外部补零）满足：
   - **严格容许**：对所有素数 $p \ge 2$ 零违例，故 $\mathbf{1}_{A_N^*(\alpha)} \in \mathcal{X}_{\mathrm{adm}}$（$h_{\mathrm{top}} = 0$）；
   - **双向奇偶锁死**：每个 $n = p_1 p_2$ 皆无平方因子且 $\Omega(n) = 2$，故对**全部元素同时有** $\lambda(n) \equiv +1$ 与 $\mu(n) \equiv +1$；
   - **无条件素数阶下界**：精确有理抽屉下界 $|A_N^*(\alpha)| \ge |S_\alpha(N)|\prod_{N^\alpha < p \le |S_\alpha(N)|}(1 - 1/p)$ 结合素数定理与 Mertens 第三定理给出
     $$\liminf_{N\to\infty} \frac{\log N}{N}\sup_{x \in \mathcal{X}_{\mathrm{adm}}}\sum_{n=1}^N \lambda(n) x(n) \ge \max_{\alpha \in (0,1/2)}\alpha\ln\!\left(\frac{1-\alpha}{\alpha}\right) = \frac{1}{t^*} \approx 0.278465 > 0,$$
     最优处 $\alpha^* = (1+t^*)^{-1} \approx 0.217812$（其中 $\ln t^* = 1 + 1/t^*, t^* \approx 3.591121$；$\alpha = 1/3$ 处为 $\frac{\ln 2}{3} \approx 0.231049$）。离线脚本在 $N \in \{4096, 16384, 65536\}$ 实测 $|A_N^*(\alpha^*)| = 280, 941, 3280$，占 $\pi(N)$ 比例达 **$49.65\%, 49.53\%, 50.14\%$**，对 $\lambda$ 与 $\mu$ 归一化相关均为 $+1.000000$，全素数容许违例数为 $0$。另有无贪心闭式算术见证 $A_N^{\mathrm{smooth}} := \{n \in S_{1/3}(N) : P^+(n-1) \le N^{1/3}\} \in \mathcal{X}_{\mathrm{adm}}$（$N = 4096, 16384$ 时计 $38, 131$ 元，全素数容许且 $\lambda \equiv \mu \equiv +1$）。
3. **壁垒 2B（否证单点固定轨道的定量 $o(1/\log N)$ Sarnak）。** 对任意 $c > 0$，置 $C = 4/(c\ln 2)$。在每个倍区间 $[2^m, 2^{m+1})$（$m \ge 3$）留空缓冲 $[2^m, 2^m + G_m)$（$G_m = \max(2, \lceil C m \rceil)$），将余段按步长 $G_m$ 切分并在含 $\lambda(n) = +1$（或 $\mu(n) = +1$）的子段取最小元，择偶号或奇号子段中较密者构成**不依赖 $N$ 的单一固定无穷点** $x^* \in \mathcal{X}_{\mathrm{sp}}(c)$。**完整多块界证明**：设区间 $J$ 长 $\ell$、含 $k \ge 2$ 点，最右点落于 $[2^m, 2^{m+1})$。若 $\ell \le 2^{m-1}$，则 $J$ 至多跨 $m-1, m$ 两块，相邻间距皆 $\ge G_{m-1}+1$，故 $k \le 1 + (\ell-1)/(G_{m-1}+1) < 0.30\,B_c(\ell)$；若 $\ell > 2^{m-1}$，各有效块 $r \le m$ 贡献至多 $2^r/G_r$ 点，求和得 $k \le \frac{c\ln 2}{4}\sum_{r=3}^m \frac{2^r}{r} \le \frac{3(\ln 2)^2}{2}\frac{c\cdot 2^{m-1}}{\log(2^{m-1}+1)} \le 0.7207\,B_c(\ell) < B_c(\ell)$。同时由素数定理，$\liminf_{N\to\infty}\frac{\log N}{N}\sum_{n=1}^N \lambda(n) x^*(n) \ge \frac{c(\ln 2)^2}{32} > 0$。脚本在 $N = 65536$ 对 $c \in \{0.5, 1, 2, 5\}$（$\lambda=+1$）及 $c = 2$（$\mu=+1$）穷举全部子区间验证 $\max_k k/B_c(L_{\min}(k)) \le 1$（$c = 2$ 时 $K = 809$，占比 $12.37\%$，$\max k/B_2 = 0.3333$）。
4. **壁垒 3（Furstenberg 塌缩、Chowla 测度同构与 Thue–Morse 诊断）。** $\mathcal{X}_{\mathbb{P}}$ 与 $\mathcal{X}_{\mathrm{adm}}$ 在标准 Furstenberg 对应下塌缩为平凡单点系 $(\{\mathbf{0}\}, \delta_{\mathbf{0}}, \sigma)$，全部 Host–Kra 幂零因子 $Z_s$ 平凡；在重标度 $W$-粗糙权 $w_\pm^{(W)}(n) = (1 \mp \lambda(n))\mathbf{1}_{(n,W)=1}$ 下，2026 年已证带周期权全部阶普通 Chowla 推出 $w_-^{(W)}$ 与 $w_+^{(W)}$ 对任意 $k \ge 1$ 与任意移位元组具有**完全相同的 $k$-点自相关**，因而 Furstenberg 系统测度同构、Host–Kra 因子与谱测度完全一致（$\sigma_{w_-^{(W)}} \equiv \sigma_{w_+^{(W)}}$）。另注：$N = 4^k$ 上反射 Thue–Morse 偏差（$0.126$ 于 $65536$）系 Newman 精确恒等式 $\sum_{0 \le n < 4^k,\ 3 \mid n}(-1)^{s_2(n)} = 2\cdot 3^{k-1}$（脚本核至 $k = 1\text{–}8$）所致，真素数与全部 $30$-粗糙零哥德巴赫替身同享该偏差；评估 $f_{\mathrm{flip}}$ 块香农熵时须区分三元字母表 $\{0,1,2\}$（$H_1 = 0.4815$）与二元支撑 $\{0,1\}$（$H_1 = 0.4470$，低于真素数）。

---

## 二、哥德巴赫 Cayley 扩张图、$H(2)/H(3)$ 与 5 行 Bonnet–Myers 曲率塌缩

为区分和（$p+q = N$）与差、以及有向与无向 Ihara 公式，记：
- $\overrightarrow{G}_M(S)$ 为 $\mathbb{Z}/M\mathbb{Z}$ 上 $d$-正则有向（正规矩阵）Cayley 图，特征值 $\lambda_\xi = \widehat{\mathbf{1}_S}(\xi)$，$(A^2)_{0,N} = r_{S,S}^{\bmod M}(N)$；
- $G_M^{\mathrm{add}}(S_{\mathrm{odd}})$（$M$ 偶，$S_{\mathrm{odd}} \subset [3,M)$ 奇子集）为简单无向二部 $d$-正则**加法素数图**（$x \sim y \iff x+y \in S_{\mathrm{odd}} \bmod M$），精确谱为 $\{+d, -d\} \cup \{\pm |\widehat{\mathbf{1}_{S_{\mathrm{odd}}}}(\xi)|\}_{1 \le \xi < M/2}$；
- $\mathcal{B}_X$ 为左部 $L = \mathbb{P}_{\mathrm{odd}} \cap [3, X]$、右部 $R = 2\mathbb{Z} \cap [6, X]$ 的二部哥德巴赫图，右顶点度恒为 $\deg_{\mathcal{B}_X}(2m) \equiv r_2(2m)$。

### 定理 2.1（Alon–Boppana / Parseval 直径 $2$ 不可能性壁垒）

设 $G$ 为 $M$ 顶点的 $d$-正则图（$1 \le d \le M-1$），非平凡谱半径 $\lambda_* := \max_{j \ge 1}|\lambda_j|$。

1. **3 步游走（三元哥德巴赫）畅通**：只要 $\lambda_* < d^2/(M-d)$（已证 GRH 与 Ramanujan 图均以幂次余量通过），即得全体 $(A^3)_{0,N} > 0$。
2. **2 步游走——有向/仅模长谱壁垒**：由普遍 Parseval 迹下界 $\lambda_*^2 \ge \frac{d(M-d)}{M-1}$，因子 $(M-1)$ 精确对消：
   $$\lambda_*^2\left(1 - \frac{1}{M}\right) \ge \frac{d(M-d)}{M-1}\cdot\frac{M-1}{M} = d - \frac{d^2}{M} \ge \frac{d^2}{M} \iff \mathbf{d \le \frac{M}{2}}.$$
3. **2 步游走——无向正半定极化锐界**：对无向 $d$-正则图，$0 \preceq A^2|_{\mathbf{1}^\perp} \preceq \lambda_*^2 I$。对 $x = e_u^\perp, y = e_v^\perp$（$u \neq v, \|x-y\|^2 = 2$）用极化恒等式得 $(A^2)_{u,v} \ge \frac{d^2}{M} - \frac{\lambda_*^2}{2}$（较朴素柯西界收紧 2 倍），代入 Parseval 下界仍强制
   $$\frac{d^2}{M} > \frac{\lambda_*^2}{2} \ge \frac{d(M-d)}{2(M-1)} \iff \mathbf{d > \frac{M^2}{3M - 2} > \frac{M}{3}}.$$
   且对一切 $d \ge 2$，即使达到理想 Ramanujan 界 $\lambda_* = 2\sqrt{d-1}$，仍有 $\frac{d^2}{M} - 2(d-1) < 0$（脚本对全体 $4 \le M \le 120, 1 \le d < M$ 以精确有理数验证；注：$d=1$ 时 $2\sqrt{d-1}=0$ 退化例外）。素数密度 $d \sim M/\log M$ 落后上述常数密度鸽笼门一整阶 $\Theta(\log M)$。

### 定理 2.2（严格次 Ramanujan 直径 $3$ 显式反例族）

即使同时满足非二部、简单无向、严格 Ramanujan 与趋零密度，图仍可有大量零 2 步游走对（$(A^2)_{u,v} = 0$，精确直径 $3$）：

1. **分裂 Cayley 广义六边形 $H(q)$（$q \ge 2$ 素数幂）**：定义在二次超曲面 $Q(6,q)$ 上，$M = (q+1)(q^4+q^2+1)$，$d = q(q+1)$（密度 $d/M \sim q^{-3} \to 0$），每顶点精确距离分布 $\{0:1,\ 1:d,\ 2:q^3(q+1),\ 3:q^5\}$（直径恒为 $3$），精确极小多项式 $(A-d)(A-(2q-1))(A+1)(A+(q+1)) = 0$，故 $\lambda_* = 2q - 1 < 2\sqrt{q^2+q-1} = 2\sqrt{d-1}$。脚本在**全部顶点**独立构造并认证：
   - **$H(2)$**：$M = 63,\ d = 6$，含 $63$ 个三角形（非二部），$\lambda_* = 3 < 2\sqrt{5} \approx 4.4721$；
   - **$H(3)$**：$M = 364,\ d = 12$，含 $1456$ 个三角形（非二部），$\lambda_* = 5 < 2\sqrt{11} \approx 6.6332$。
2. **平移四次剩余循环 Cayley 图**：对素数 $p \equiv 5 \pmod 8$，四次剩余群 $H_4 = \{x^4 \bmod p\}$ 的阶 $d = (p-1)/4$ 为奇数，故 $-1 \notin H_4$ 且 $0 \notin H_4 + H_4$。平移 $S = H_4 + c$（$2c \equiv N \pmod p$；当且仅当 $-N/2 \notin H_4$ 时无自环，例如 $N \equiv -1 \pmod p$ 因 $2 \notin H_4$ 恒无自环，而 $N \equiv -2 \pmod p$ 含自环 $0 \in S$）给出 $(A^2)_{0,N} \equiv 0$、直径 $3$ 且由 Weil 高斯和界满足 $\lambda_* \le \frac{3\sqrt{p}+1}{4} < 2\sqrt{d}$（脚本认证 $p \in \{101, 509, 1013\}$）。

### 定理 2.3（加法素数图 Bass–Ihara 临界圆盲区与二部图 $\mathcal{B}_X$ 秩-1 交错壁垒）

1. **Bass–Ihara 临界圆不可区分性**：在 $G_M^{\mathrm{add}}(S_{\mathrm{odd}})$ 上，Bass 行列式给出 $\zeta_{G_M^{\mathrm{add}}}(u)^{-1} = (1-u^2)^{\frac{d-2}{2}M}\prod_{\mu \in \mathrm{Spec}(H_S)}(1 - \mu u + (d-1)u^2)$，互反 Hashimoto 极点落在图-RH 临界圆 $|\mu| = \sqrt{d-1}$ 上当且仅当 $|\widehat{\mathbf{1}_{S_{\mathrm{odd}}}}(\xi)| \le 2\sqrt{d-1}$。脚本在 $M = 30$ 核对字面非回溯矩阵迹 $\mathrm{tr}(B^k) = [0,0,0,9360,0]$（$k=1\text{–}5$）与 Bass 极点幂和一致至 $< 10^{-8}$；在 $M = 4096$，真素数（$r_2 = 106$）与零哥德巴赫替身 $S_{\mathrm{global}}^{(30)}$（$r_2 = 0$）落在临界圆 $|\mu| = \sqrt{d-1}$ 上的极点数**精确相等**：均为 **$8036/8192$（$98.10\%$）**，而 $A_{\mathrm{dark}}^{\mathrm{bal}}$（$r_2 = 0$）为 $8028/8192$（$98.00\%$）。
2. **二部哥德巴赫图 $\mathcal{B}_X$ 秩-1 交错与例外集门**：删去单个偶数 $N$ 全部 $r_2(N)$ 条边仅减去秩-1 矩阵 $E_N$，$\|E_N\|_{\mathrm{op}} = \sqrt{r_2(N)}$，满足严格单调交错 $\sigma_k(B) \ge \sigma_k(B') \ge \sigma_{k+1}(B)$（脚本于 $X = 256$ 对 $N = 256, 252$ 验证）。一阶 Rayleigh 扰动给出**相对**顶奇异值偏移 $\Delta\sigma_1 / \sigma_1 \asymp 1/X$（**绝对**偏移 $\Delta\sigma_1 \asymp (\log X)^{-3/2}$）。在模 $N$ 奇剩余类二部图上，二部扩张混合引理给出零度偶数集合 $Z$ 满足 $|Z| < \frac{\lambda_*^2 N(N-2d)}{4d^3}$：已证 GRH 仅给 $O(N^{1/2}(\log N)^5)$，理想 Ramanujan（$\lambda_* = 2\sqrt{d}$）仍停在 $O((\log N)^2)$，即便在普遍 Parseval 下界处强制 $|Z| < 1$ 仍等价于奇剩余类鸽笼门 **$d > N/4$**（脚本精确有理验证）。

### 定理 2.4（精确二部 Ollivier–Ricci 恒等式、5 行 Bonnet–Myers 塌缩与 LLY 锐分离）

设 $I(u,v) := |N(u) \cap N(v)| = (A^2)_{u,v}$，$\kappa_{\mathrm{OR}}(u,v) = 1 - W_1(\mu_u, \mu_v)/d_G(u,v)$ 为非懒惰 Ollivier–Ricci 曲率，$\kappa_{\mathrm{LLY}}(u,v) = \lim_{\alpha\to 1}\kappa_\alpha(u,v)/(1-\alpha)$ 为 Lin–Lu–Yau 曲率。

1. **精确二部 Cayley 曲率恒等式**：对任意偶子图直径为 $2$ 的二部 $d$-正则阿贝尔 Cayley 图，任意边恒有 $\kappa_{\mathrm{OR}}(u,v) \equiv 0$，任意同奇偶距离-$2$ 对恒有 $\kappa_{\mathrm{OR}}(u,v) \equiv I(u,v)/d = (A^2)_{u,v}/d$（脚本在 $M = 210$ 奇素数对称 Cayley 图以精确匈牙利匹配核对至 $< 10^{-14}$）。
2. **5 行 Bonnet–Myers 直径-$2$ 鸽笼塌缩定理（无任何 Cayley 或对称假定）**：设 $G$ 为任意 $M$ 顶点连通 $d$-正则简单图。若每条边满足 $\kappa_{\mathrm{OR}}(u,v) > \frac{2}{3}$（离散 Bonnet–Myers 界 $\mathrm{diam}(G) \le \lfloor 2/\kappa_0\rfloor \le 2$ 的精确门槛），则无条件有
   $$\mathbf{d > \frac{M + 2}{2} > \frac{M}{2}}.$$
   *证明（5 行）：* (1) 边上每个未匹配质量至少移动距离 $1$，故 $W_1(\mu_u,\mu_v) \ge 1 - I(u,v)/d$，从而 $\kappa_{\mathrm{OR}} > 2/3 \implies I(u,v) > \frac{2}{3}d$（特别地强制 $d \ge 4$）。(2) 由 Bonnet–Myers（或直接由 $N(w)$ 内抽屉原理），$\mathrm{diam}(G) \le 2$，对任取顶点 $u$ 有分解 $V = \{u\} \sqcup N(u) \sqcup V_2(u)$。(3) 对任一 $w \in V_2(u)$，取 $v \in N(u) \cap N(w)$；$N(u)\cap N(v)$ 与 $N(w)\cap N(v)$ 皆为 $N(v)$ 中大小 $> \frac{2}{3}d$ 的子集，故抽屉原理得 $I(u,w) \ge |N(u)\cap N(v)\cap N(w)| > \frac{1}{3}d$。(4) 双重计数 $N(u)$ 与 $V_2(u)$ 间边数得 $|V_2(u)|\cdot\frac{d}{3} \le \sum_{v\in N(u)}(d - 1 - I(u,v)) < d(\frac{d}{3} - 1)$（首处取 $\le$ 以包含 $V_2(u) = \emptyset$ 的完全图 $K_M$，次处因 $d \ge 4$ 严格成立），故 $|V_2(u)| < d - 3$。(5) 从而 $M = 1 + d + |V_2(u)| < 2d - 2$，即 $d > \frac{M+2}{2}$。$\blacksquare$
3. **穷举认证与 Lin–Lu–Yau 锐分离**：脚本穷举检验常见正则图族与全部 $5 \le M \le 16$ 连通无向循环图（共 $42$ 个满足 $\kappa_{\mathrm{OR}} > 2/3$），反例数为 **$0$**，最紧裕量 $2d - (M+2) = +1$ 于 $K_5$ 达到。与之形成锐对照，$3 \times 3$ 车图 $K_3 \square K_3$（$M = 9, d = 4 < M/2, \mathrm{diam} = 2$）精确满足 $\kappa_{\mathrm{LLY}} = 3/4 > 2/3$ 而 $\kappa_{\mathrm{OR}} = 1/4 < 2/3$（另 `Paley(13)` 有 $M=13, d=6 < 13/2, \kappa_{\mathrm{OR}}=1/3, \kappa_{\mathrm{LLY}}=2/3$），证实非懒惰 $\kappa_{\mathrm{OR}} > 2/3$ 零松弛，而 $\kappa_{\mathrm{LLY}} > 2/3$ 必然带有 $-O(1)$ 松弛。

---

## 三、素数 Hankel（$\mu_4 = 2$）与 Toeplitz（$\mu_4 = 8/3$）矩分离、AAK Nehari 与 Schatten / $\mathbb{F}_2$ BM 壁垒

### 定理 3.1（奇素数镜像对称与精确秩-$Q$ 主弧谱）

设素数 Hankel 矩阵 $H_M(a,b) = \mathbf{1}_{\mathbb{P}}(a+b)$（$0 \le a,b < M$），拆为 $H_M = H_M^{\mathrm{odd}} + E_2$（$E_2(a,b) = \mathbf{1}_{a+b=2}$）。

1. **精确镜像对称**：由 $D = \mathrm{diag}((-1)^a)$ 满足 $D H_M^{\mathrm{odd}} D = -H_M^{\mathrm{odd}}$，故 $\lambda_k(H_M^{\mathrm{odd}}) = -\lambda_{M+1-k}(H_M^{\mathrm{odd}})$；又 $\|E_2\|_{\mathrm{op}} = 1$，由 Weyl 不等式得 $|\lambda_k(H_M) + \lambda_{M+1-k}(H_M)| \le 2$（脚本于 $M = 64$ 认证至 $< 10^{-13}$）。
2. **精确秩-$Q$ Ramanujan 主弧谱与条件锐性**：对任意**偶数**无平方因子 $Q \mid M$，常密度主弧矩阵 $H_M^{\mathrm{maj},(Q)}(a,b) = \rho\frac{Q}{\phi(Q)}\mathbf{1}_{(a+b,Q)=1}$ 精确具有秩 $Q$，其非零谱恰为对每个奇数因子 $d \mid Q$ 取 $\pm\rho M/\phi(d)$（各重数 $\phi(d)$）。两项条件皆锐：脚本验证当 $Q$ 为奇数整除 $M$（$Q=15, M=30$）时镜像对称破坏；当偶 $Q \nmid M$（$Q=30, M=64$）时简并 $d=3$ 尖峰发生 $O(1)$ 劈裂。

### 定理 3.2（Bryc–Dembo–Jiang 随机 Hankel $\mu_4 = 2$ 与对称 Toeplitz $\mu_4 = 8/3$ 精确矩分离）

设 $\{X_n\}$ 为独立同分布实随机变量，$\mathbb{E}[X_n]=0, \mathbb{E}[X_n^2]=1, \kappa_4 = \mathbb{E}[X_n^4] < \infty$，分别构造随机 Hankel $H_M(a,b) = X_{a+b}$ 与随机对称 Toeplitz $T_M(a,b) = X_{|a-b|}$。由精确有理数 RREF 与 Kuhn 单纯形半空间裁剪（遍及全部配对划分与全部 $2^k$ 个 Toeplitz 符号分支，零硬编码认证）：

1. **精确极限偶阶矩**：
   $$(\mu_2^{\mathrm{Hank}},\, \mu_4^{\mathrm{Hank}},\, \mu_6^{\mathrm{Hank}},\, \mu_8^{\mathrm{Hank}}) = \left(1,\; \mathbf{2},\; \mathbf{\frac{11}{2}},\; \mathbf{\frac{281}{15}}\right), \qquad (\mu_2^{\mathrm{Toep}},\, \mu_4^{\mathrm{Toep}},\, \mu_6^{\mathrm{Toep}}) = \left(1,\; \mathbf{\frac{8}{3}},\; \mathbf{11}\right).$$
   在 $k=4$（Hankel）中 $24$ 个异奇偶配对分解为 $14$ 个体积 $1$、$8$ 个体积 $1/2$ 与 $2$ 个体积 $11/30$；在 $k=3$（Toeplitz）中按 `(体积, 交叉数)` 精确分解为 $5$ 个无交叉（体积 $1$）、$6$ 个单交叉（体积 $2/3$）、**$3$ 个双交叉（体积 $1/2$）与 $1$ 个三交叉（体积 $1/2$）**。
2. **精确有限-$M$ 恒等式与代数根源**：对**每个** $M \ge 1$ 严格成立无 $O(1/M^2)$ 余项的恒等式
   $$\frac{1}{M^3}\mathbb{E}\bigl[\mathrm{tr}(H_M^4)\bigr] = 2 + \frac{\kappa_4 - 2}{M}$$
   （脚本在 Rademacher $\kappa_4=1, M=1\text{–}4$ 与三值分布 $\kappa_4=3, M=1\text{–}3$ 全空间穷举精确认证）。根源在于 Hankel 闭游走恒等式 $(a+b)-(b+c)+(c+d)-(d+a)\equiv 0$ 使 $k=2$ 交叉配对的约束行列式 $\det\begin{pmatrix}1 & 1 \\ -1 & 1\end{pmatrix} = 2 \neq 0$，强制塌缩至余维 $2$（故 $\mu_4^{\mathrm{Hank}} = 2$，首次偏离半圆律推迟至 $\mu_6 = 11/2 > 5$）；而对称 Toeplitz 允许反号匹配 $d_1 + d_3 = 0$，产生体积 $\int_{[0,1]^3}\mathbf{1}_{0 \le x+y-z \le 1}\,dx\,dy\,dz = 2/3$，给出 $\mu_4^{\mathrm{Toep}} = 2 + 2/3 = 8/3$。
3. **BBP 涌现壁垒与模-$Q$ 剥离实测**：固定素数阶乘 $Q$ 剥离主弧后，最小未剥离素数 $p_{\min}(Q)$ 会在 $M_{\mathrm{emerg}}(Q) \asymp \phi(p_{\min}(Q))^2 \ln M$ 处穿出随机体边；在 $M = 256, Q = 210$ 实测位移四阶矩：素数 Hankel 为 $2.101$（紧贴 $\mu_4^{\mathrm{Hank}} = 2$），而素数 Toeplitz 为 $2.709$（紧贴 $\mu_4^{\mathrm{Toep}} = 8/3 \approx 2.667$）；全部零哥德巴赫替身在模-$210$ 素数 Hankel 经验谱分布上均落入 Cramér 抽样噪声带内。

### 定理 3.3（循环 Hankel 相位盲区与四项 AAK Nehari $H^\infty$ 距离壁垒）

1. **循环 Hankel 精确谱与相位盲区**：对实向量 $f : \mathbb{Z}/N\mathbb{Z} \to \mathbb{R}$，循环 Hankel 矩阵 $A_N(a,b) = f((a+b)\bmod N)$ 的精确谱为 $\{S_f(0), S_f(1/2)\} \cup \{\pm|S_f(\xi/N)| : 1 \le \xi < N/2\}$（奇 $N$ 去掉 $S_f(1/2)$；脚本认证 $N = 64, 45$ 至 $< 10^{-12}$），对一切 $p \in [1, \infty)$ 有 $\|A_N\|_{S_p}^p = \sum_{\xi=0}^{N-1}|S_f(\xi/N)|^p$，完全丢失傅里叶相位。只要 $N\|f\|_2^2 \ge 2(S_f(0)^2 + S_f(1/2)^2)$，纯相位旋转即可在不改变任一特征值的前提下将 $r_2^{\mathrm{cyc}}(N)$ 旋至 $0$（$N = 4096$ 认证残差 $< 10^{-10}$；需声明纯相位旋转会离开非负锥 $\min f_{\mathrm{rot}} < 0$，但非负零哥德巴赫替身 $S_{\mathrm{global}}^{(30)}$ 独立将 $S_1/S_4$ 匹配在 $1.20\% / 0.11\%$ 以内）。
2. **四项 Nehari $H^\infty$ 夹逼与显式 AAK 极值符号**：对截断实符号 $P_c(\alpha) = \sum_{n=0}^{2M-2} c_n e(n\alpha)$ 及补零无穷 Hankel 算子 $H_\infty(c)$，由 Nehari（1957）与 Adamjan–Arov–Krein（AAK）理论成立
   $$F_M(c) \le \|H_M(c)\|_{\mathrm{op}} \le \|H_\infty(c)\|_{\mathrm{op}} = \mathrm{dist}_{L^\infty(\mathbb{T})}\bigl(P_c,\, \overline{H_0^\infty(\mathbb{T})}\bigr) \le \sup_{\alpha \in \mathbb{T}}|P_c(\alpha)|,$$
   其中 $F_M(c)$ 为 Fejér 三角权下界。脚本于 $M = 24$（模-$30$ 剥离素数符号）认证四项夹逼 $1.0866 \le 2.6517 \le 2.6590 \le 3.2897$，并显式构造 AAK 幺模极值符号 $\varphi^*(z) = \lambda_{\mathrm{top}} U(z)/\overline{U(z)}$，验证恒等模长 $|\varphi^*(z)| \equiv \|H_\infty\|_{\mathrm{op}}$（误差 $8.9\times 10^{-16}$）、非负傅里叶模式与 $c_n$ 精确一致（$5.1\times 10^{-15}$）及补零尾段消失（$3.8\times 10^{-14}$）。

### 定理 3.4（$P J_N P$ Schatten-$S_p$ 循环壁垒与 $\mathbb{F}_2$ Berlekamp–Massey 复杂度壁垒）

1. **Schatten-$S_p$ 循环壁垒**：设 $P = \mathrm{diag}(\mathbf{1}_{\mathbb{P}})$，$J_N(a,b) = \mathbf{1}_{a+b=N}$。则 $P J_N P$ 的精确谱为 $\{+1^{\lceil r_2(N)/2\rceil}, -1^{\lfloor r_2(N)/2\rfloor}, 0^{N - r_2(N)}\}$，迹 $\mathrm{tr}(P J_N P) = \mathbf{1}_{N/2 \in \mathbb{P}}$ 仅探测中点，而对**一切** $p \in [1, \infty)$ 皆有 $\|P J_N P\|_{S_p}^p \equiv r_2(N)$（脚本于中点合数 $N = 60$ 与中点素数 $N = 62$ 精确认证），故任何 Schatten-$S_p$ 下界皆与 $r_2(N)$ 循环等价。
2. **$\mathbb{F}_2$ Berlekamp–Massey 线性复杂度壁垒**：对二进制序列 $s \in \mathbb{F}_2^N$，极小 LFSR 长度 $L_N(s)$ 满足 $\mathrm{rk}_{\mathbb{F}_2}(H_m(s)) \le L_{2m-1}(s) \le L_N(s)$。脚本于 $N = 512$ 独立验证真素数（$L_{512} = 255$）与零哥德巴赫替身 $A_{\mathrm{dark}}^{\mathrm{bal}}$、$S_{\mathrm{global}}^{(30)}$（$L_{512} = 256$）均紧贴 Rueppel–Niederreiter 极大伪随机线 $N/2 + O(1)$，无低秩或 LFSR 可压缩区分信号。

---

## 四、高阶 Gowers $U^s$ / 幂零序列夹逼（$O((s\log N)/2^s)$）、二维二次切片（$Q = N$ `81.7%` 测度底）与和积免疫

### 定理 4.1（经审校的 $U^s$ 定义域、幂零奇偶盲区与模 $3$ 环绕湮灭）

1. **线性相位不变性的精确定义域**：$\|f(n)e(\alpha n)\|_{U^s} \equiv \|f\|_{U^s}$（$s \ge 2$）对任意 $\alpha \in \mathbb{R}$ 仅在嵌入 $\mathbb{Z}/N'\mathbb{Z}$（$N' > (s+1)N$）的区间 $[N]$ 上成立；在循环群 $\mathbb{Z}/N\mathbb{Z}$ 上该恒等式成立**当且仅当** $\alpha \in \frac{1}{N}\mathbb{Z}$（故除数和三角不等式在 $\mathbb{Z}/N\mathbb{Z}$ 上须限定 $d \mid N$；脚本在 $N = 32$ 认证离格 $\alpha = 1/3$ 破坏循环不变性，而嵌入 $\mathbb{Z}/128\mathbb{Z}$ 后恢复零误差 $< 10^{-14}$）。二维张量分解 $\|f \otimes g\|_{U^s(G\times G)} \equiv \|f\|_{U^s(G)}\|g\|_{U^s(G)}$ 在任意有限阿贝尔群上无条件精确成立。
2. **$w_-^{(W)}$ 与 $W_-^{(W)}$ 的 $U^s$ / 幂零奇偶盲区（含 $s \ge 3$ 粗糙度上限修补）**：设 $w_-^{(W)}(n) = (1+\lambda(n))\Lambda_{\mathrm{rough},W}(n)$，$W_-^{(W)}(a,b) = (1-\lambda(a)\lambda(b))\Lambda_{\mathrm{rough},W}(a)\Lambda_{\mathrm{rough},W}(b)$。由 Green–Tao（2012），对任意固定幂零流形 $G/\Gamma$ 及多项式相位，当 $C_1(\mathbf{1}_{(n,W)=1}) = 2^{\pi(w)} \ll (\log N)^B$ 时均满足 $O_A((\log N)^{-A})$ 正交；$s = 1, 2$ 亦由 Davenport（1937）与 Parseval 得 $O_A((\log N)^{-A})$。对固定 $s \ge 3$，因定量 $U^s$ 逆定理现为拟多项式（Tao–Teräväinen 2025；Leng–Sah–Sawhney 2024），经三角不等式乘以 $C_1 = 2^{\pi(w)}$ 时须限制 $2^{\pi(w)} \ll (\log\log N)^{c_s/2}$（或直接以 $w \le c_s \log\log N$ 施用 $W$-trick），不可将 $w$ 推至 $(\log\log N)(\log\log\log N)$ 令 $C_1$ 淹没衰减；同时双变量张量差满足 $\|W_-^{(W)} - \Lambda_{\mathrm{rough},W}^{\otimes 2}\|_{U^s([N]^2)} = \|\lambda\cdot\Lambda_{\mathrm{rough},W}\|_{U^s([N])}^2 \to 0$。
3. **回文四元组掩埋与精确模 $3$ 环绕湮灭**：令 $G_N = \{p \in \mathbb{P}\cap[1,N) : N-p \in \mathbb{P}\}$（$g = |G_N|$），剔除端点得 $G_N^\circ := G_N \setminus \{2, 3, N-3\}$。回文超额 $\Delta E_2^{\mathrm{pal}}(G_N) = g^2 - 2g + \mathbf{1}_{N/2 \in \mathbb{P}}$ 被随机四元组主体掩埋一整阶 $N/(\log N)^4$；当 $3 \nmid N$ 时，$G_N^\circ$ 全体元素满足 $p \equiv -N \pmod 3$，从而 $p_1+p_2 \equiv N \not\equiv 2N \pmod 3$，**循环环绕能量精确为零** $E_2^{\mathbb{Z}/N\mathbb{Z}}(G_N^\circ) \equiv E_2^{\mathbb{Z}}(G_N^\circ)$（且延伸至精确 $U^3$ 立方计数相等；脚本于 $N \in \{100, 256, 4096\}$ 认证，并显式标明当 $N - 3 \in \mathbb{P}$ 时未剔除的原始 $G_N$ 仍含来自 $\{3, N-3\}$ 的非零环绕）。局部双漏余类 Euler 因子 $\frac{1+(6p-16)/(p-2)^4}{1+1/(p-1)^3}$ 已对全部奇素数 $3 \le p \le 97$ 暴力精确认证。

### 定理 4.2（无穷复杂度壁垒与修订后的双尺度 Gowers 对角塌缩夹逼）

1. **无穷 Cauchy–Schwarz 与真复杂度及无逃逸嵌入**：固定偶数哥德巴赫型 $\Psi_N(x) = (x, N-x)$ 及任意包含固定常数约束 $L_1(\mathbf{x}) + L_2(\mathbf{x}) \equiv N$ 的高维仿射线性系 $\widetilde{\Psi}$ 均满足 $\dot{L}_2 = -\dot{L}_1$，故 $\mathrm{complexity}_{\mathrm{CS}}(\widetilde{\Psi}) = \mathrm{true\_complexity}(\widetilde{\Psi}) = \infty$；显式反回文 $0/1$ 见证 $g_B(N-x) = 1 - g_B(x)$ 恒使 $\Lambda_{\widetilde{\Psi}}(g_B, g_B, 1,\dots,1) \equiv 0$（对标 $1/4$），同时 $\|g_B - \frac{1}{2}\|_{U^s} \ll_s N^{-1/2^s} \to 0$（脚本于 $N = 64$ 验证）。
2. **双尺度对角塌缩与修订后的 $O((s\log N)/2^s)$ 夹逼界**：由 $k$-步非负递推 $\|f\|_{U^s(\mathbb{Z}/N\mathbb{Z})}^{2^s} \ge \max_{0 \le k \le s-1} N^{-k}\||f|^{2^k}\|_{U^{s-k}}^{2^{s-k}}$ 与全零对角界 $\|f\|_{U^s}^{2^s} \ge N^{-(s+1)}\|f\|_{\ell^{2^s}}^{2^s}$，必须严格区分两道塌缩尺度：
   - **尺度一（$k = 1$ 超平面塌缩）**：单模奇偶函数 $\lambda \in \{\pm 1\}$ 满足 $\|\lambda\|_{U^s} \ge N^{-1/2^s}$，于 $s_{\mathrm{crit}}^{\mathrm{diag}}(N) = \log_2 \log N$ 处停止衰减；$A_{\mathrm{dark}}^{\mathrm{bal}}$ 的 $k=1$ 对角在 $s_{\mathrm{crit}}^{\mathrm{bal}}(N) = \log_2(\log N/\log\log N)$ 处追上主体（而因 $\|\mathbf{1}_{\mathbb{P}}\|_{U^s}$ 更早于 $\log_2(2\log N/\log\log N)$ 离开主体，在 $s = \log_2 \log N$ 处 $f_{\mathrm{flip}}$ 的 $k=1$ 下界比值仍为 $(\log N)^{-1/2} \to 0$）。
   - **尺度二（$k = s$ 全零对角向 $\|\cdot\|_\infty = 1$ 塌缩的精确修订界）**：对任意密度 $\alpha = |A|/N$ 的 $\{0,1\}$-指示函数，由 $\alpha^{2^{-s}} N^{-s/2^s} \le \|\mathbf{1}_A\|_{U^s} \le 1$ 展开 $1 - \exp(-\frac{s\log N + \log(1/\alpha)}{2^s})$，分子主导项是来自 $N^{-s/2^s}$ 的 **$s\log N$**，而非仅 $\log(1/\alpha)$。由此得到严格修订后的双侧夹逼界：
     $$\bigl|\|\mathbf{1}_{\mathbb{P}}\|_{U^s} - \|\mathbf{1}_{A_{\mathrm{dark}}^{\mathrm{bal}}}\|_{U^s}\bigr| \;=\; \mathbf{O\!\left(\frac{s\log N}{2^s}\right)} \;\longrightarrow\; 0,$$
     全量 $L^\infty$ 塌缩发生于 $2^s \gg s\log N$，即 $s \ge \log_2\log N + \log_2\log_2\log N + \omega(1)$。因此无论 $s$ 停在固定阶以下（受奇偶与无穷复杂度盲区封锁）还是升至 $s \ge \log_2\log N + \log_2\log_2\log N + \omega(1)$（所有非空 $\{0,1\}$ 指示函数共同塌缩至 $1$），Gowers $U^s$ 范数皆被双侧夹死。

### 定理 4.3（二维二次 Weyl 切片双锁、$Q = N$ `81.7%` 测度底与和积免疫）

令 $S_2(\alpha, \beta) = \sum_{n=0}^{N-1} f(n) e(\alpha n^2 + \beta n)$，固定偶数切片 $F_N(\alpha) = \int_0^1 S_2(\alpha,\beta)^2 e(-\beta N)\,d\beta = \sum_{a+b=N} f(a)f(b) e(\alpha(a^2+b^2))$。

1. **精确 $L^2$ 正性与对偶检验锁**：因 $m(a) = a^2 + (N-a)^2$ 在 $a < N/2$ 严格单调，Parseval 恒等式精确给出 $\int_0^1 |F_N(\alpha)|^2\,d\alpha = 2\sum_{a+b=N}|f(a)|^2|f(b)|^2 - \mathbf{1}_{2\mid N}|f(N/2)|^4$（真素数时恰为 $2 r_2(N) - \mathbf{1}_{N/2 \in \mathbb{P}}$）。但任何对偶柯西下界检验 $\langle F_N, \Psi\rangle = \sum_{a+b=N} f(a)f(b)\overline{\widehat{\Psi}(a^2+b^2)}$ 均锁回原问题：常值 $\Psi \equiv 1$ 恒给 $0$，主弧检验恢复不定号和 $r_2(N)$ 本身，有理弧检验退化为同余限制二元哥德巴赫。
2. **次弧能量主导域与 $Q = N$ 处 `81.7%` 测度底（审校修订）**：二次频率带宽为 $\Theta(N^2)$，单个 $a/q$ 主弧宽 $\delta_\alpha \asymp W/N^2$。当 $Q = o(N)$（如 $Q = \sqrt{N}$）时，相干主弧能量 $O(W Q/(N\log^2 N))$ 与非相干测度底 $\mathrm{meas}(\mathfrak{M}_\alpha(Q)) \asymp W Q^2/N^2$ 同步趋零，次弧几乎占据全部能量（脚本在真实 $\alpha$-空间 $N = 256, Q = 16, W = 2$ 精确认证次弧占比 **$98.96\%$**）。但当 $Q$ 推至不交上限 $Q = N$ 时，非相干测度底升至 $\Theta(1)$：在真实 $\alpha$-空间 $N = 256, Q = 256, W = 2$ 下，主弧测度达 **`81.70%`**、主弧捕获能量 **`82.12%`**（次弧仅余 **`17.88%`**），此时保持 $O((\log N)^{-2})$ 量级的仅是扣除测度底后的**相干超额** $E_{\mathfrak{M}_Q}/E_{\mathrm{tot}} - \mathrm{meas}(\mathfrak{M}_\alpha(Q)) = \mathbf{+0.42\%}$。
3. **全局加性组合与精确唯一分解和积免疫**：奇素数具无界对数加倍 $K_+^{\mathbb{Z}} \sim \log N$，精确 Ruzsa 反射距离 $d(A, N-A) \equiv \log K_+^{\mathbb{Z}}(A)$，单点剔除 Bohr 余维需 $\ge \Omega(\log N)$。在 $N = 2310$ 上，$A_{\mathrm{dark}}^{\mathrm{bal}}$ 与 $S_{\mathrm{global}}^{(30)}$ 仅在 $(A+A)\bmod N$ 的 $N/2 = 1155$ 个偶剩余类中遗漏字面 **`1`** 个元素（$0 \bmod N$）；更为决定性的是，因 $A_{\mathrm{dark}}^{\mathrm{bal}} \subset \mathbb{P}_{\mathrm{odd}}$ 自身完全由素数组成，唯一分解定理强制其**零非平凡乘法碰撞**：
   $$\bigl|A_{\mathrm{dark}}^{\mathrm{bal}} \cdot A_{\mathrm{dark}}^{\mathrm{bal}}\bigr| = \binom{|A_{\mathrm{dark}}^{\mathrm{bal}}| + 1}{2}, \qquad E_\times\!\bigl(A_{\mathrm{dark}}^{\mathrm{bal}}\bigr) = 2\bigl|A_{\mathrm{dark}}^{\mathrm{bal}}\bigr|^2 - \bigl|A_{\mathrm{dark}}^{\mathrm{bal}}\bigr|$$
   （同时达到绝对组合极大值；对照 $S_{\mathrm{global}}^{(30)}$ 因引入合数在 $N = 2310$ 产生 $7164$ 项乘法碰撞超额），彻底封死仅凭 PFR、BSG、Bohr 集或任意和积不等式强制 $N \in A + A$ 的路径。

---

## 五、四类障碍适用边界总览与离线复算

| 障碍模块 | 失效或受限的工具族 | 经审校的精确门槛 / 见证 | 不可外推边界 |
| :--- | :--- | :--- | :--- |
| **一、Sarnak 零熵子移位** | 定性/定量 $o(1/\log N)$ Sarnak、Furstenberg / Host–Kra、块熵/LZ | $\log_2 p_{\mathrm{adm}}(L) \sim \rho^*(L)$；$A_N^*(\alpha^*) \in \mathcal{X}_{\mathrm{adm}}$ 达 $\ge 1/t^* \approx 0.2785$（实测 $50.14\%$，$\lambda \equiv \mu \equiv +1$）；单点 $x^* \in \mathcal{X}_{\mathrm{sp}}(c)$；$\sigma_{w_-^{(W)}} \equiv \sigma_{w_+^{(W)}}$ | 不排除利用 $n \mapsto \mathbf{1}_{\mathbb{P}}(N-n)$ 特有刚性算术结构（强于零熵与容许性）的非遍历方法 |
| **二、Cayley 扩张图与 Ricci 曲率** | 谱隙、Alon–Boppana、Ihara 图-RH、二部扩张、Ollivier–Ricci / Bonnet–Myers | 2 步游走 $d > M/2$（有向）/ $d > \frac{M^2}{3M-2}$（无向 PSD）；$H(2), H(3)$ 严格 Ramanujan 直径 $3$；$M=4096$ Ihara 临界圆极点 `8036/8192` 全等；$\kappa_{\mathrm{OR}} > 2/3 \implies d > \frac{M+2}{2}$（零松弛） | 仅封死只读特征值模长、全球扩张、$L^2$ 奇异值或局部曲率界的方法；不封死点对点相位相干工具 |
| **三、素数 Hankel / Nehari / BM** | Hankel 谱密度、循环 Schatten-$S_p$、Nehari $H^\infty$ 范数、$P J_N P$、$\mathbb{F}_2$ LFSR | $\mu_{\mathrm{Hank}}=(1,2,11/2,281/15)$ vs $\mu_{\mathrm{Toep}}=(1,8/3,11)$；AAK 幺模极值 $\varphi^*$ 误差 $< 4\times 10^{-14}$；$\|P J_N P\|_{S_p}^p \equiv r_2(N)$；$L_N = N/2 + O(1)$ | 循环相位旋转会离开非负锥（须与非负替身对照联读）；不排除读取非负符号联合相位结构的新算子 |
| **四、高阶 $U^s$ 与二次 Weyl 切片** | 固定阶 $U^s$ / 幂零序列、高维固定-$N$ 嵌入、2D 二次切片对偶、PFR / BSG / 和积 | $\mathrm{true\_complexity} = \infty$；修订夹逼界 $O((s\log N)/2^s)$（$s \ge \log_2\log N + \log_2\log_2\log N + \omega(1)$）；$Q = \sqrt{N}$ 次弧 $98.96\%$ vs $Q = N$ 测度底 $81.70\%$（相干超额 $+0.42\%$）；$A_{\mathrm{dark}}^{\mathrm{bal}}$ 零乘法碰撞 | 二次切片在 $Q = N$ 处主弧测度底已达 $81.70\%$（次弧余 $17.88\%$），真正保持 $O((\log N)^{-2})$ 衰减的是相干超额，且任何对偶检验仍退回 $r_2(N)$ |

### 离线复算命令

在仓库 `tools/spectral/` 目录下执行（纯 Python 3.12+ 标准库、确定性、离线、运行耗时约 `10s`，零错误退出）：

```powershell
py -3 -E -S -B -X utf8 check_sarnak_ricci_hankel_us_barriers.py
```
