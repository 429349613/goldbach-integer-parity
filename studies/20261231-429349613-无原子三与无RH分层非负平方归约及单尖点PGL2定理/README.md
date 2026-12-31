# SV-124：无原子 III、无 RH/GRH 的整数分层非负平方归约、单尖点 PGL₂(7/64) 删除定理与代数天花板

- **编号与作者**：`SV-124` · `429349613` · 2026-12-31
- **复算脚本**：[verify.py](verify.py)（纯 Python 3.14 标准库，`py -3.14 -E -S -B -X utf8 verify.py`，零浮点 `Fraction` 证书与全部 5 套件约 `5.8s` 全绿）
- **先例署名**：直接承接并接线本仓无条件成果 [SP-33](../20261224-429349613-粗糙分母的整数逆元分数联合四次矩/README.md)、[SV-58](../20261224-429349613-固定偶数的整片双标记相消/README.md)、[SV-71](../20261225-nap-半程除数奇偶局域与SP33全穷尽/README.md)（$\Omega_{\mathrm{wing}}$）、[SV-80](../20261225-nap-SP33逆Kuznetsov与AFE突破3分之7及B22封堵/README.md)（Suite 3 的 Kim–Sarnak 多边形 `151/352` 与 `199/64`），以及合著全有限域预印本 `hexagon:2612.03481v2`（§2.4、§4、§6.1）。
- **诚实边界声明**：本专题给出**零 $\zeta$-RH、零 Dirichlet GRH、零原子 III** 的整数二元哥德巴赫**条件归约定理**（仅依赖 `[Atom I + Atom II]`）、无条件高高区单尖点 $\mathrm{PGL}_2(7/64)$ 删除定理、零浮点精确有理数证书与分层平方代数天花板。**本专题未无条件证明原子 I 或原子 II，未证明逐偶数 `1+1`。**

---

## 一、主定理与两档零浮点精确证书

固定充分大偶数 $N$，记 $L := \log N$，中央窗 $I_N := [N/3, 2N/3]$（长 $H = N/3$；宽窗 $[N/L, N - N/L]$ 同理），粗糙参数 $\kappa \in (0, 10^{-3})$，$y := N^\kappa$，奇异级数
$$\mathfrak S(N) := 2\mathbf 1_{2\mid N}\prod_{p>2}\!\left(1-\frac{1}{(p-1)^2}\right)\prod_{\substack{p\mid N\\p>2}}\frac{p-1}{p-2}, \qquad V_y(N) := \prod_{p\le y}\!\left(1-\frac{1+\mathbf 1_{p\nmid N}}{p}\right).$$
记 $\mathcal R(y) := \{n\ge 1 : P^-(n)>y\}$。在无平方因子互素粗糙对 $(X, Y)$（$X, Y\in I_N$，$X+Y=N$，$XY\in\mathcal R(y)$，$\mu^2(XY)=1$）上定义归一化**非负**经验测度 $M$（权 $B_N^{-1} = L^2/(\mathfrak S(N)H)$），并与连续 Poisson–Dirichlet / Buchstab–Dickman 比较测度 $\Lambda_\kappa\otimes\Lambda_\kappa$ 作差得 $D(f, g) := M(f, g) - (\Lambda_\kappa\otimes\Lambda_\kappa)(f, g)$。写 $o^*(1)$ 表示迭代极限 $\limsup_{\kappa\downarrow 0}\limsup_{N\to\infty,\,2\mid N}|\cdot| = 0$（先固定 $\kappa$ 与网格 $N_{\mathrm{grid}}$ 令 $N\to\infty$，再令 $\kappa\downarrow 0$）。

### 两条显式条件输入（均严格排除双空点 $(u, v) = (0, 0)$）

- **原子 I（$4v \le 1+u-\delta$，含单空边 $u=0, v\in(\kappa', 1/4-\delta)$，严格排除 $(0,0)$）**：在 $0\le u\le v\le 1/2$、$(u,v)\ne(0,0)$、$4v\le 1+u-\delta$、$v-u\ge\eta_N$ 上，对与 $E$ 无关的有界权 $b_1(A,J)$，单行平均 $\mathcal S(E, J) := \frac{EJ}{H}\sum_{EA+JC=N,\,EA\in I_N}\mathbf 1_{AC\in\mathcal R(y)} b_1(A, J)\mu(C)$ 满足 $\sum_{(E,J)\in\mathcal B}(EJ)^{-1}|\mathcal S(E,J)| = o_{N\to\infty;\,\kappa}(V_y(N)\sum_{(E,J)\in\mathcal B}(EJ)^{-1})$（或带 $\kappa^{L_0}$ 底板且 $L_0 > 4$）。
- **原子 II（$0 < v \le u < 1/2,\; v + 2u < 1-\delta$，严格排除 $(0,0)$）**：对 $Y$ 端带任意有界子集依赖权 $b(W)$ 的带号标记 $Z_{u,b}$ 与 $X$ 端支于 $\min X < \min(u, 1-2u-\delta)$ 的有界型函数 $f$，有 $D(f, Z_{u,b}) = o^*(1)$。

**注意**：原有限域论文中的 **原子 III（双空点 $u=v=0$，$D(\mu,\mu)=o^*(1)$）已彻底取消**，且全程不使用 $\zeta$-RH 或 Dirichlet GRH。

### 定理 124.1（Tier A 零 $\mathrm{GL}_2$ 与 Tier B 单尖点 $\mathrm{PGL}_2(7/64)$ 逐偶数 1+1 归约）

1. **Tier A（完全零 $\mathrm{GL}_2$，无条件使用 `SP-33` 策略 1 $\cup$ `SV-58` $\cup$ `SV-71`）**：仅假设原子 I 与原子 II，对每个充分大偶数 $N$ 成立
   $$|D(p_1, p_1)| \;\le\; E_{\mathrm{no\text{-}III}}^{(A)} + o^*(1), \qquad r_{\mathbb P}(N; I_N) \;\ge\; \bigl(1 - E_{\mathrm{no\text{-}III}}^{(A)} - o^*(1)\bigr)\frac{\mathfrak S(N)H}{L^2},$$
   其中在 $N_{\mathrm{grid}} = 1200$（$9{,}170$ 个剩余格，$c_1 = 94/100$）经**零浮点精确 `Fraction` 认证**：
   - 按**整格四角绝对值最大值**（不依赖次格细分，直接满足整格总变差上界）：$E_{\mathrm{no\text{-}III}}^{(A,\max)} \le 0.33843007 \implies r_{\mathbb P}(N; I_N) \ge \mathbf{(0.66156 - o^*(1))\mathfrak S(N)H/L^2}$；
   - 按**双仿射精确 $L^1$ 四角均值包络**（由逐点密度 $|\delta(u,v)|\le W_{\mathrm{env}}(u,v)$ 推出）：$E_{\mathrm{no\text{-}III}}^{(A,\mathrm{avg})} \le 0.32580094 \implies r_{\mathbb P}(N; I_N) \ge \mathbf{(0.67419 - o^*(1))\mathfrak S(N)H/L^2}$；
   - $N_{\mathrm{grid}} = 2400$ 浮点参考：$E_{\mathrm{no\text{-}III}}^{(A,\max)} \approx 0.323783$（$\ge 67.621\%$），$E_{\mathrm{no\text{-}III}}^{(A,\mathrm{avg})} \approx 0.317597$（$\ge 68.240\%$）。

2. **Tier B（加入无条件单尖点 $\mathrm{PGL}_2(\theta=7/64)$ 删除定理 124.2，正式升级 `SV-80` 多边形）**：仅假设原子 I 与原子 II，对每个充分大偶数 $N$ 成立
   $$|D(p_1, p_1)| \;\le\; E_{\mathrm{no\text{-}III}}^{(B)} + o^*(1), \qquad r_{\mathbb P}(N; I_N) \;\ge\; \bigl(1 - E_{\mathrm{no\text{-}III}}^{(B)} - o^*(1)\bigr)\frac{\mathfrak S(N)H}{L^2},$$
   其中在 $N_{\mathrm{grid}} = 1200$（$8{,}219$ 个剩余格，$c_1 = 1$）经**零浮点精确 `Fraction` 认证**（全部下界严格向下截断，绝不向上舍入）：
   - 按**整格四角绝对值最大值**：$E_{\mathrm{no\text{-}III}}^{(B,\max)} \le 0.23115816 \implies r_{\mathbb P}(N; I_N) \ge \mathbf{(0.76884 - o^*(1))\mathfrak S(N)H/L^2}$；
   - 按**双仿射精确 $L^1$ 四角均值包络**：$E_{\mathrm{no\text{-}III}}^{(B,\mathrm{avg})} \le 0.22160653 \implies r_{\mathbb P}(N; I_N) \ge \mathbf{(0.77839 - o^*(1))\mathfrak S(N)H/L^2}$；
   - $N_{\mathrm{grid}} = 2400$ 浮点参考：$E_{\mathrm{no\text{-}III}}^{(B,\max)} \approx 0.220224$（$\ge 77.977\%$），$E_{\mathrm{no\text{-}III}}^{(B,\mathrm{avg})} \approx 0.215535$（$\ge 78.446\%$；若同时加回原子 III 可达 $\ge 99.168\%$）。

---

## 二、原子 III 代数消元证明与五项连续定理核对（闭环剩余核自由度）

### 2.1 无条件整数基础设施与自归一化质量（Option B）

1. **双域 Bonferroni 块筛（`lem:block-sieve`(1)–(4)）**：分离 Block 0（$p\le w := L^{100}$，偶深度 $h_0 = 2\lceil(\log L)^2\rceil + 2$，总模数 $N^{o(1)}$，误差 $\ll_A L^{-A}$）与二进块 $y^{2^{-i-1}}<p\le y^{2^{-i}}$（总模数 $\le N^{O(\sqrt\kappa)}$，误差 $\ll_L \kappa^L$），对含素数阶乘 $P_r\#$ 在内的全体偶数一致成立。无号比较 `lem:block-sieve`(3) 在 $r=1$ 处用经典 BV，在 $r\ge 2$ 处拆分 $Y = AB$（$A,B\ge N^\kappa$）用无条件双线性卷积 BV（Iwaniec–Kowalski Thm. 17.4），零 RH/GRH。
2. **Option B 自归一化质量与边界渗漏**：定义 $\tilde\Sigma_X(d) := \log d / \log X$，使 $\sum_{p\mid X}\tilde\Sigma_X(p) = 1$ 逐点精确成立，故 $p_1(X) = \tilde Z_c(X) + \tilde U_c(X)$ 与 $p_1(X) = Q_0(X) + 2D_4(X)$（$\min \tilde x_p \ge 0.238$）零误差成立（`verify.py` Suite 1 在 3,645 个无平方因子整数上实测误差 $\le 8.88\times 10^{-16}$）。在分析原子接口把 Option B 切回固定归一化 Option A（$\Sigma_N(d)=\log d/\log N$）时，全部边界薄带总渗漏经二维 Selberg 上筛控制为 $O_\kappa(1/\log N)\to 0$（对 $[N/L, N-N/L]$ 为 $O_\kappa(\log\log N/\log N)\to 0$），非无平方因子及非互素粗糙对代价为 $O(\kappa^{-1}L^2 N^{-\kappa})\to 0$。

### 2.2 `cor:min-prime-del`(2) 的严格修复与 3×3 Vandermonde 消元

1. **修正 `cor:min-prime-del`(2)（不靠 $\varepsilon_0 = \kappa^{100}$ 捷径，零原子 III）**：在 $D(p_1, p_1) - D(Z_c, Z_c) = D(W^{(c)}, W^{(c)}) + 2D(W^{(c)}, Z_c)$ 中，高段 $W_{\mathrm{hi}}^{(c)}$ 经补集 $S\mapsto X\setminus S$ 变为 $Z_{c,[1/2,11/20)}$，其与自身及 $Z_{c,\mathrm{hi}}$ 由无条件 `SP-33` 策略 1 全部消去（全部 3 条裕度 $\ge 0.25$）。对 $W_{\mathrm{hi}}^{(c)}$ 与 $Z_{c,\le 9/20}$（含 $u=0$），沿用 `main.tex` 第 548 行的粗糙度下调 $\kappa' := \kappa^{2A+2}$（$A=8$，避开固定 $\kappa$ 下取 $\varepsilon_0=\kappa^{100}$ 导致筛参数 $s=\varepsilon_0/(2\kappa)\ll 1$ 的漏洞）：差集 $\mathbf 1_{X\in\mathcal R(N^{\kappa'})}-\mathbf 1_{X\in\mathcal R(N^\kappa)}$ 的每对均有严格正最小素因子 $v=\min X\in(\kappa',\kappa]$，对 $u=0$ 由**原子 I 单空边**、对 $u>0$ 由**原子 I/II** 消去（全程不触及 $u=v=0$）；随后在 $1/2-\kappa^A$ 切分，下段入无条件双线性 BV（筛参数 $s=\frac{1}{2}\kappa^{-A-2}\to\infty$），上段删去 $\min X<1/100$ 后经二维 Selberg Cauchy–Schwarz 误差 $O(\kappa)\to 0$。
2. **精确追踪 $T := D(\mu, \mu)$ 与三条联立恒等式**：令 $G := D(p_1, p_1)$，$A := D_M(uv)$，$B := D_M(u+v)$，$C := D_M(1)$（$M = [1/3, 19/40)$）。
   - 在低段 $L = [0, 6/25)$ 上，$Z_{c,L} = -c\mu + Z_{c,L_+}$，由原子 I 得 $D(Z_{c,L}, Z_{c,L}) = c^2 T + o^*(1)$；在 $D(p_1, Z_{c,L})$ 中，由 $p_1 = Q_0 + 2D_4$（$Q_0 = (2-\mu-N_1-N_2)/3$）与非负平方 $W(Y) = c A_g(Y)^2 + \sum_{x\le 0.024} x A_g(Y\setminus\{x\})^2 \ge 0$（仅依赖经验测度非负 $M\ge 0$ 与无号比较）得 $D(p_1, Z_{c,L}) = \frac{c}{3}T + o^*(1)$，其全部误差项与 $|T|$ 无关。
   - 半带 $H_0 = [19/40, 1/2]$ 与 $[6/25, 1/3)$ 不触及 $u=0$ 或 $v=0$，按原论文消去后，对每个固定 $c > 0$（使用**同一测度、同一截断与同一剩余区 $M^2$**）精确有：
     $$G \;=\; A \;-\; c\!\left(B - \frac{2}{3}T\right) \;+\; c^2(C - T) \;+\; \eta(c; N, \kappa), \qquad \eta(c; N, \kappa) = o^*(1). \tag{2.1}$$
   - 代入 $c \in \{1, 2, 3\}$ 解 $3\times 3$ Vandermonde 线性方程组（$\det = 2$；常数项 $3P(1)-3P(2)+P(3)$ 误差放大因子至多为 $7$，一次项为 $8$，二次项为 $2$，在 $o^*(1)$ 下一致趋零），强制得到三条同步恒等式：
     $$\boxed{G = A + o^*(1), \qquad B = \frac{2}{3}T + o^*(1), \qquad C = D_M(1) = T + o^*(1).} \tag{2.2}$$
   - 特别必须同时保留 $C = T + o^*(1)$（不可在优化中让 $T$ 与 $C$ 脱钩），从而 $D_M(u+v-2/3) = o^*(1)$ 且
     $$G \;=\; \frac{1}{9}T \;+\; D_M\!\left(\left(u-\tfrac{1}{3}\right)\!\left(v-\tfrac{1}{3}\right)\right) \;+\; o^*(1). \tag{2.3}$$
   - 再叠加 `lem:compress-one-third` 在 $[1/3, 3/8)$ 上的自由剖面 $g(u)$（仅用原子 II，不触及 $(0,0)$），得 $D_M(g(u)(v-1/3)) = D_M(g(v)(u-1/3)) = o^*(1)$，故对任意 $c_1\in\mathbb R$ 与有界分片常数 $g$ 有
     $$G \;=\; D_M(\mathcal F_{\mathrm{no\text{-}III}}) + o^*(1), \qquad \mathcal F_{\mathrm{no\text{-}III}}(u, v) := u v - c_1\!\left(u+v-\tfrac{2}{3}\right) - g(u)\!\left(v-\tfrac{1}{3}\right) - g(v)\!\left(u-\tfrac{1}{3}\right). \tag{2.4}$$

### 2.3 五项连续定理核对与原始–对偶单纯形闭环

对照独立反审清单逐项核实：
1. **整格总变差包络**：`prop:stratified-squares` 对每个矩形格 $R = [l,e)\times[a,b)$（满足 $6B > A,\, 2A < 3l,\, 4A < 3(1-b)$，其中 $A=1-2e, B=1-2b$）利用非负测度 $M\ge 0$ 与非负分层平方给出的是**绝对质量/总变差上界** $\mathrm{TV}_R(D) \le W_{\mathrm{env}}^{\max}(R)\cdot\mathrm{area}(R)$，不会被格内带号相消隐藏。
2. **四角最大值 vs 四角均值双认证**：因 $\mathcal F_{\mathrm{no\text{-}III}}$ 在每格上是双仿射函数，其格上最大值必取于四角 $\max_{4\text{ corners}}|\mathcal F|$（直接给不需次格细分的严格上界：`66.156%` Tier A / `76.884%` Tier B），而在逐点密度极限下其格上 $L^1$ 积分严格不超过四角均值 $\frac{1}{4}\sum_{4\text{ corners}}|\mathcal F|$（给出严格上界：`67.419%` Tier A / `77.839%` Tier B）。两套零浮点 `Fraction` 证书在 [verify.py](verify.py) Suite 3 中同时输出。
3. **双空排除与端点薄带**：原子 I/II 均严格排除 $(0,0)$；对角线 $u=v$ 在 Tier A 中全被 `SP-33` 与 `SV-58` 覆盖，在 Tier B 中 $|u-v|\le\delta_0$ 贡献 $O(\delta_0)\to 0$（保留全部对角格在 $N=600$ 仅增 `+0.00455`）。
4. **原始–对偶强对偶验证（Suite 2，$N=120$ 中点单纯形）**：在允许剩余核每格独立任取符号 $|\delta_m|\le W_m$（零跨格相干性假定）且仅加 $\sum(u_m+v_m-2/3)\delta_m = 0$ 与条带约束下，显式最坏原始对手 $\delta^*$ 与对偶上界的对偶间隙仅 `5.55e-17`（Tier A：$c_1^*=0.9577$，值 `0.305214`，自由 $D^*(\mu,\mu) = -2.9343$）和 `2.78e-16`（Tier B：$c_1^*=0.9851$，值 `0.221816`，自由 $D^*(\mu,\mu) = -2.0906$），证明除 $M\ge 0$ 外不存在任何隐含自由度约束。

---

## 三、定理 124.2：无条件单尖点 $(\infty,\infty)$ $\mathrm{PGL}_2(\theta=7/64)$ 删除定理（升级 `SV-80`）

**定理 124.2（无条件高高区删除，零 RH/GRH、零原子 I/II/III）**：在整数粗糙对模型 $M$ 的 $[1/3, 19/40]^2_{u<v}$ 上，除零 $\mathrm{GL}_2$ 区域
$$\Omega_{\mathrm{SP33}}^{(1)} = \{2v+3u>2,\; 9v+2u>5,\; 1-3v+2u>0\}, \qquad \Omega_{\mathrm{SV58}} = \{4u+5v>4,\; u+6v>3\}$$
外，结合 Kim–Sarnak（2003）$\theta = 7/64$，以下两条区域亦**无条件**满足 $D(Z_\Omega) = o^*(1)$（对含 $2q, 2^k, P_r\#$ 在内的全部偶数一致）：
$$\Omega_{\mathrm{rev}\text{-}K_4} = \left\{u<v<\tfrac{1}{2} :\; 2v+3u>2,\; 5v+2u > 3+\theta = \frac{199}{64}\right\},$$
$$\Omega_{\mathrm{fwd}\text{-}K_4} = \left\{u<v<\tfrac{1}{2} :\; u+6v>3,\; 14u+8v > 9+4\theta = \frac{151}{16}\right\}$$
（对角截点从 `SP-33` 的 $5/11$ 与 `SV-58` 的 $4/9$ 推至 $151/352 \approx 0.428977$）。

### 证明要点（逐项闭环 `SV-80` 双尖点、老形式、连续谱与小壳层问题）

1. **显式约去 $g_W = (W, N)$ 与严格无平方因子层 $Q_0$**：在粗糙对 $A E + D V = N$（$D = GP$）中用双域 Bonferroni 筛 $E, V\in\mathcal R(N^\kappa)$，将 $p\mid N, p\le N^\kappa$ 统一归入 $W\mid E$ 得 $(T_0, N) = 1$；令 $g_W := (W, N)$、$W = g_W W_1$、$N = g_W N_1$、$V = T_0 g_W V''$，约去 $g_W$ 后得 $A W_1 E' + G P T_0 V'' = N_1$。因 $T_0$ 为 $N^\kappa$-光滑而 $P, P'$ 为 $N^\kappa$-粗糙且 $(Y, N)=1$，必有 **$(T_0, P P') = 1$ 与 $(N_1, Q_0) = 1$** 对全部偶数 $2q, 2^k, P_r\#$ 恒成立，且 $Q_0 := T_0\,\mathrm{lcm}(P, P')$ **严格无平方因子**。
2. **Poisson #1 + `SV-58` Branch 1a/1b 切分**：先对 $E'\bmod GPT_0$ 做 Poisson #1（$\ell=0$ 在完整 $F(C)$ 上结算），再在 $\ell\ne 0$ 上对 $F(C)=\mu(C)-W_{t_0}(C)$ 实施 `SV-58` 有限傅里叶分离（$\ell^1$ 代价 $O(L^5)$）。因在 $\Omega_{\mathrm{rev}\text{-}K_4}$ 内点 $(0.355, 0.480)$ 处 $3u+4v=2.985<3\implies 4t_0>m$，将 Branch 1 显式分为 **Branch 1a**（$b\le a\implies P=b, G=a$）与 **Branch 1b**（$a<b\implies P=a, G=b$，由 $3t_0<m\iff 2u+3v>2$ 保证 $a>N^{t_0}$），确保 100% 满足 $P = \min(b, C/b)\in[N^{t_0}, \sqrt C]$（Suite 4D 实测 $C=17{,}357{,}977$ 见证及 242 个 Tier B 新增格的 4 条辅助裕度全部精确通过）。
3. **无约束整数 $G$ 上的 Poisson #2 $\implies$ 纯单尖点 $(\infty,\infty)$**：对 $(G, Z)$ 外置做 Cauchy–Schwarz 后将 **$Z := AW_1$ 与 $G$ 同时放松为全体正整数**（因 $|\sum_{P,\ell}\cdot|^2\ge 0$，即使 $(G, Q_0 N_1)>1$ 亦有 $\mathrm{rad}(G T_0 P P') = \mathrm{rad}(G Q_0)$）。从而 $Z\bmod c$（$c = G Q_0$）的 Poisson #2 精确生成**单尖点 $(\infty,\infty)$** Kloosterman 和 $S(N_1\Delta, n; G Q_0)$（$\Delta = \ell P_1' - \ell' P_1$，$g=(P,P')$，按 $(\mathrm{sgn}(\Delta), \mathrm{sgn}(n))\in\{\pm 1\}^2$ 分四象限并用 $S(-a,b;c)=S(a,-b;c)$），完全不经互反变换、无 $1/q_2'$ 尖点、无 Atkin–Lehner 相位（Suite 4A 6 组全族实测误差 $\le 2.24\times 10^{-13}$；$n=0$ 项相对指数 $\le d-2v-z < -v < 0$）。
4. **Hecke 反演、老形式与无平方因子 Eisenstein 连续谱**：
   - 采用 Kuznetsov 归一化系数 $\nu_j(n) = \sqrt n\,\rho_j(n)$。因 $(N_1, Q_0)=1$，Atkin–Lehner–Li 理论保证 $T_p$（$p\mid N_1$）在每个老类 $\mathcal V_f(Q_0)$ 上作标量 $\lambda_f(p)$，故任意 $L^2$-标准正交基均精确满足 $\nu_j(N_1\Delta) = \sum_{d\mid(N_1,\Delta)}\mu(d)\lambda_f(N_1/d)\nu_j(\Delta/d)$，无 $\sqrt{N_1}$ 损失、无 Petersson Gram 条件数损失，且 $|\lambda_f(N_1/d)|\le\tau(N_1)N_1^\theta$（Suite 4B 在 $V_\Delta(15)$ 上 1,005 组含素数幂测试误差 $\le 8.88\times 10^{-16}$）；各 $d$ 层向量按 $\sum_{d\mid N_1} 1 = \tau(N_1)\ll_\varepsilon N^\varepsilon$ 独立求和。
   - 因 $Q_0$ 严格无平方因子，每个尖点 $1/w$（$w\mid Q_0$）的 Eisenstein 级数 $E_{1/w}(z,\frac{1}{2}+it) = W_{Q_0/w} E_\infty(z,\frac{1}{2}+it)$ 天然是全部 $T_p$（$p\nmid Q_0$）的联合特征函数，特征值 $\tau_{it}(N_1/d)$（$\theta = 0$，无需换基；Suite 4C 576 组测试误差 $\le 4.49\times 10^{-15}$）。
5. **二维 Mellin 分离与 Deshouillers–Iwaniec (1982) 定理 5（小壳层闭合）**：经二维 Mellin 分离把 $\Phi_G(c/C_0)\widehat\Phi_Z(n Z_0/c)$ 化为紧支光滑核 $\phi_{\xi_1}(x)\in C_c^\infty((0,\infty))$，顶壳层 $X_{\mathrm{DI}}^{\max} = 4\pi$。对较小二进壳层 $M_0 = M_0^{\max} N^{-\alpha_1}, N_0 = N_0^{\max} N^{-\alpha_2}$，用 **DI (1982) 定理 5** 的 $Y^{2\theta_j}$ 加权例外谱大筛，取 $Y_1 = N^{\alpha_1}, Y_2 = N^{\alpha_2}$，使 $(Y_1 Y_2)^{\theta_j}$ 精确抵消 $X_{\mathrm{DI}}^{-2\theta_j}$，同时 $(M_0/d)Y_1/Q_0 \le N^{i_\gamma - r_\gamma} < 1$ 与 $N_0 Y_2/Q_0 \le N^{j_\gamma - r_\gamma} < 1$ 对全部 $\gamma\in[0, z]$ 恒成立。Step (ii) 与 Step (iii) 分别接 `SP-33`（放 $P$ 或 $C/P$）即得 $\Omega_{\mathrm{rev}\text{-}K_4}$ 与 $\Omega_{\mathrm{fwd}\text{-}K_4}$。

---

## 四、定理 124.3：分层非负平方放大器的精确代数天花板

在任意非负分层平方架构下，即使不断加密网格与优化剖面 $g$，仍有两道硬几何壁垒（Suite 5 核验）：
1. **原子 I 无法压至 $v < 1/5$（$\alpha = 5$）**：半带 $1/(1-2v)$ 非可积奇点强迫 $\alpha < 2 + 2\sqrt 2 \approx 4.8284$，改进 $W$-平方界进一步锁死 **$\alpha < 4 + \frac{3}{2\beta} = \frac{19}{4} = 4.75 < 5$**（$\beta = 2$；当前实测无原子 III 下可放宽至 $\alpha = 4.40$，即 $v < 0.2273$）。
2. **无法消去原子 II**：顶角 $\kappa^{-1}$ 发散锁死 **$\beta < 1 + \sqrt{6/5} \approx 2.095445$**（无条件；当前实测可放宽至 $\beta = 2.08$），即使假设完整 $\mathrm{GL}_2$ Ramanujan $\theta = 0$ 亦锁死于 **$\beta < 1 + 2/\sqrt 3 \approx 2.154701$**。

---

## 五、下一步最干净的首攻接口

本专题已把逐偶数 `1+1` 的前置要求压缩为零 RH/GRH、零原子 III 的 `[Atom I + Atom II]`。下一阶段建议先攻原子 I 单空边（$u=0, v=1/7 < 0.227$）的独立可证伪测试窗口（详见 [IP-55](../../obstructions/20261231-429349613-预平方四点行列式与五类高秩谱互反及带号行列式GRH紧致基准.md) 中的七次根窗口基准 $\mathcal P(N)\gg\mathfrak S(N)N/\log^3 N$ 与 $|\mathcal T_\kappa(N)|/\mathcal P(N) < 1/2$）。
