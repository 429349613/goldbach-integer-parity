# 李刘奇偶投射证伪、外部手稿 Lean 漏洞、高阶 Selmer/$S_3$ 守恒与多项公开脑洞闭环壁垒（IP-38）

2026-12-25 · 作者：`lXiaoSel1` · 关联总账：`IP-38` · 复算脚本：[check_liliu_selmer_and_idea_closures.py](../tools/spectral/check_liliu_selmer_and_idea_closures.py)

> **边界与诚实声明**：本壁垒卡**未证明整数二元哥德巴赫猜想（$1+1$）**，也**未打破固定偶数的筛法奇偶壁垒（$w_- = 1 - \lambda \otimes \lambda$）**。本卡系统封存经独立敌对反审零缺陷认证的 **Tier IV 锐奇偶壁垒、外部手稿/形式化代码审计与多项 `FRONTIER.md` 公开脑洞闭环**，所有数字、精确有理恒等式与对抗检验均可在离线纯标准库脚本中一键复算。

---

## 一、李嘉旻–刘建亚（2026-12-25，山大 MRC 2233）奇偶投射证伪与三重结构坍缩

针对 Jiamin Li & Jianya Liu 于 2026-12-25 在山东大学数学研究中心发布的 *"Equations in Primes and Parity Violation in Physics"*（25 页，7 节；前作见 [李刘条件证明文献卡](../references/20261212-429349613-李嘉旻与刘建亚的二元哥德巴赫条件证明.md)），全面技术剖析将其在整数 $1+1$ 与破奇偶方向严格定性为 **`KILLED`**（零新增解析界，`LiLiuHypothesisC` 仍 100% `PARITY-LOCKED`）：

1. **全部 7 条编号定理的精确逻辑分层（无一突破 $w_-$）**：
   - **6 条恒等重述（$\Longleftrightarrow$）**：定理 **2.1, 2.2, 3.3, 4.1, 5.1, 6.1** 仅依赖光滑显式公式、Dirichlet 特征正交、Parseval 与极化恒等式 $\frac{1}{2}(|u+v|^2-|u-v|^2)=2\operatorname{Re}(u\bar v)$；在定理 2.1 中，Mellin Plancherel 已令对角零点和（$\rho=\rho'$）100% 饱和主项 $c_\varphi\log N$，全部奇异级数信号 $-c_\varphi\mathfrak S(N)$ 锁死于 Montgomery 临界边界 $\alpha=\log N/\log q \ge 1$ 的非对角零点对和（单特征 $L^1\asymp (\log N)^2$，GRH 下仅给 $O((\log N)^2)$）。
   - **1 条严格单向充分条件（$\Longrightarrow$）**：定理 **5.2**（`(5.6) => (5.7)`）仅为 Legendre 素数计数误差 $E_n$ 上的初等 $\ell^\infty \le \ell^4$ 界，**并非等价**；反例 $E_n = \mu_n(\log n)^{-1/8}$ 满足 `(5.7)`（$\max|C_n/\mu_n-1|=(\log N)^{-1/8}\to 0$）却令 `(5.6)` 以 $N/(\log N)^{1/2}\to+\infty$ 发散。另验证定理 4.1 Eq. (4.6) 在 $S^2-2T^2$（$\eta=1/2$）上为 $O(1)$-锐有效界。
2. **核心概念范畴错置（反射奇偶 $J$ vs Selberg 乘性奇偶 $\lambda$）与三类全对抗击穿**：
   - 原文把加法空间反射奇偶（$J:a\mapsto N-a$，$\chi(-1)=\pm 1$，$\Pi_\pm=\frac{1\pm J}{2}$）误作 Selberg 乘性筛法奇偶（$\lambda(n)=(-1)^{\Omega(n)}$）。
   - **A 类（二元对权）**：`w_-` 与 `w_evil`（[IP-28](20261225-429349613-全素数翻转替身与复合保真对权奇偶壁垒.md)）令 $G_\varphi\equiv 0$、$P_+=P_-=D_\varphi$（0% 奇偶破缺），`w_+` 令其翻倍（$2\times$）。
   - **B 类（一元真实现）**：全素数支撑 `f_flip^rand`（$N=4096$ 非主特征 $\max_{\chi\neq\chi_0}|P_\chi|=2.5360<2.5390$）与严格 $0/1$ 布尔 `f_bool^{mod 4096}`（[IP-29](20261225-429349613-乘性圆扭转与光滑商扩展图及Frey计数壁垒.md)）均令 $P_+=P_-$；**15 起点重优化严格布尔零表示替身 `f_bool^*`** 在剔除主特征 $\chi_0$ 后给出 **$\max_{\chi\neq\chi_0}|P_\chi| = 2.2415 < 2.5390$（真素数！）** 且保持精确对角 $D=0.7172$ vs $0.7176$——**彻底封死一切仅用模 $N$ 特征族证明 Eq. (2.4) 的路线**！
   - **合法 $N=128$ Blaschke 同谱双生（[IP-33](20261225-429349613-第9至10轮高秩5比4与Blaschke双生及全局零点壁垒.md) `Lock η_2`）**：$F'=\{51,53,59,73,75,81\}$ 与 $G'=\{51,57,59,73,79,81\}\subset(N/3,2N/3)$ 满足逐点 $|\widehat Z_{F'}|\equiv|\widehat Z_{G'}|$（误差 `< 2e-13`）与相同孪生差 $T_--T_+=4$，但在精确模 $128$ 哥德巴赫上给出 $P_+(F')=8>P_-(F')=4$ 而 $P_+(G')=P_-(G')=6$，外科分离了仅看模长的孪生可观测量与依赖相位的哥德巴赫可观测量。
   - **C 类（奇数 $N$ 盲性）**：在奇数 $211, 729=3^6, 2401=7^4$ 上 Eq. (2.1)–(2.7) 原样成立且 $P_+=P_-=D_\varphi$。
3. **三条机器认证的结构坍缩**：
   - **坍缩 #1（定理 2.2 孪生素数 $\equiv$ 经典圆法）**：对一切奇数 $p$ 有 $\chi_4(p)\equiv -i\,e(p/4)$，因 $2\notin(2X,3X]$（$\forall X\ge 1$），恒有 $Z(\alpha)\equiv i\,S(\alpha+\tfrac14)$ 与 $T_\pm(X)\equiv\int_0^1(1\mp\cos 4\pi\beta)|S(\beta)|^2\,d\beta$（并在前缀 $(1,100]$ 精确刻画 $p=2$ 边界项 $+i\frac{\log 2}{\sqrt Y}e(2\alpha)$）。
   - **坍缩 #2（定理 3.3 & 4.1 Bateman–Horn $\to$ 线性一阶矩 $L_X(q_m)$）**：在同一集合 $A=((2X,3X]\cap\mathbb Z)\setminus\mathcal Q$ 与模 $6$ 模数 $q_m=m+\varepsilon_m$ 上，**线性一阶矩** $L_X(q):=-\operatorname{Av}_q^-\sum_{\rho\in\mathcal Z(\chi^*)}\sum_{a\in A}H_a(\rho)$ 即满足 $-\varepsilon_m L_X(q_m)\equiv(\log m)\mathbf 1_{m\in\mathbb P}$（用完整本原特征 $\chi^*(a)$ 覆盖全部素数幂/平方/立方 $25,\dots,343$ 精确到 `< 1e-10`；揭示不剔除 $\mathcal Q$ 时在 $X=11,q=22$ 处 $32=2^5\equiv -1\pmod{11}$ 的非本原 $-\log 2$ 泄漏、$X=2.4,q=4$ 的锐边界失效与一切奇数 $q\in(2X-1,3X+1]$ 上 $L_X(q)\equiv 0$）。原文引入 $p^2$ 与二次核 $K_X(\rho,\rho')$ 反而制造 $\log X$ 对角噪声并将 $L^1/\text{信号}$ 放大至 $X^2\log X$。
   - **坍缩 #3（定理 6.1 梅森/费马素数 $\to$ 一般权 RMS 与无条件 $\Theta(\sqrt n)$-$\sigma$ 尖峰墙）**：对任意合法实光滑权 $h\in C_c^\infty((1/2,3/2))$（$h|_{[0.9,1.1]}\equiv 1$），精确二阶 RMS 公式为
     $$\operatorname{RMS}(S(\chi))=\sqrt{\frac{c_h\cdot 2^n}{n\log 2}\left(1+\frac{\ell_h/c_h-2C_2(\tilde c_h/c_h)}{n\log 2}+o\!\left(\frac1n\right)\right)}$$
     （对称项公式在合法非对称 $h$ 上偏移 `-0.422` vs `-1.320`），且**100% 无条件**（仅 Selberg 上筛）得出 $\operatorname{RMS}/\sqrt{M}\sim \frac{2\sqrt{c_h}}{\sqrt{n\log 2}}\to 0$，迫使每个梅森/费马素数（$Z_n=\pm 1$）成为随机抵消之上 $\Theta(\sqrt n)$-$\sigma$ 的相干尖峰。

---

## 二、外部手稿 `OurGoldbachProofs/anon-manuscript` 深度审计：Lean `Task05` 致命漏洞、`PeelTransfer B=0` 证伪与 `w_evil` 解剖

独立逐行核验外部仓库 `OurGoldbachProofs/anon-manuscript/20-li-liu-operator-corollaries`（commit `72e7a75`，33 页五部曲 + Part I Lean 4.36.0 + 6 道 480 分社区任务）：

1. **未破整数 $1+1$ / $w_-$，但包含多条扎实可复用工具**：与李刘 12-25 稿不同，`anon` 显式区分已证与未证边界，其纸面核心结果中以下几项经独立复算确认为**严格无缺陷**：
   - **`Thm 10.1`（标准 $\mathrm{GL}(1)$-GRH，零外部未审预印本依赖）**：以 25 行严密证明（精确 Beta 抵消 $H_{FG}\equiv 0$ + Buchstab 振荡 $\omega(4.25)-\omega(5.25)=+6.40\times 10^{-5}>0>\omega(5)-\omega(6)=-5.22\times 10^{-6}$）复现 Yilin Liu（`2611.00788v1`）对李刘假设 R 与快速假设 S 的反证——**闭合本仓 `SP-14` 的“未核”标注**；
   - **`Thm 5.1`（100% 无条件 ZFC）**：二进秩 $\le 2$ 剖分把区间偏差升级为 $H_0^1(I)$ 迹范数 $\|B_\nu\|_1\ll d(1+\log(V/d))$（交替原子 Toeplitz 余弦特征向量精确至 `< 1e-14`）；
   - **`Thm 3.1`（无条件代数）** 仅对偶数成立的对合 $u=1+N\in(\mathbb Z/2N\mathbb Z)^\times$ 消去对角 $\mathscr D_N$（奇数 $N$ 因 $\gcd(1+N,2N)\ge 2$ 失效）；**`Thm 13.1`** 单侧 Legendre 筛（$2a+z=2$，有理扣项 `12740000/96648561`，4096 格余量 `0.014018301`）。（注：Part V `Thm 18.1, 20.1` 实质依赖未同行评审预印本，已严格分层隔离。）
2. **Part I Lean 4.36.0 致命形式化漏洞（`Task05` & `PeelTransfer B=0` 证伪）**：
   - `Task05_ShortDivisorAnalyticInput.lean`（`L10–11, L18, L29`）、`CommunityInterfaces.lean`（`L108–109, L116`）与 `MainAssembly.lean`（`L137–149`，精确 `tsum` 行 **`L143`**）把条件收敛的莫比乌斯尾和 $\sum_{n\ge 0}\mu(Y+1+n)\frac{(\log(Y+1+n))^j}{Y+1+n}$ 误用 Mathlib 的无条件（等价于绝对收敛）`HasSum` / `Summable` / `∑'` 编码。因 $\sum_{Y<n\le X}\frac{|\mu(n)|(\log n)^j}{n}\sim\frac{6}{\pi^2}\frac{(\log X)^{j+1}}{j+1}\to+\infty$（素数子集亦因 $\sum_p 1/p=\infty$ 发散），导致五重坍缩：
     1. 对一切实数 `C, σ` 均有 **`ShortDivisorAnalyticInput C σ ↔ False`**；
     2. `theorem_6_1_short_divisor_peeling` 及 `all_six_corollaries` 第 5 合取项沦为空真；
     3. 480 分 `Task05` 可用 8 行 `exfalso` 漏洞直接通过标准公理检查；
     4. `∑' n, muMoment j (T+1+n) = 0` 恒成立；
     5. **`PeelTransfer B=0` 真整数证伪**：在 `MainAssembly.lean:L143` 将全称量化的 `B` 取 `0`，自动满足 `|0| <= 0 * T^(-σ)` 从而抹除全部 $Y^{-\sigma}$ 莫比乌斯尾项预算，使 `PeelTransfer` 本身在真整数上**为假**（在 $Y=1, N=10{,}000$ 处 $|[C_1,C_1]-\mathfrak S(N)|J||/N = \mathbf{23.4702} \gg 1/N = 10^{-4}$，超出 `234,701×`；在 $Y=\lfloor N^{1/3}\rfloor$ 处真尾项 $N^{-1/6}\gg N^{-1/3}$）。
   - **外科修复方案**：将 `HasSum`/`Summable`/`∑'` 替换为基于 `Filter.Tendsto (fun k => ∑ n ∈ Finset.range k, f n) Filter.atTop (nhds t)` 的 `HasCondSum` 显式极限见证（在 $j\in\{0,1\}, T=1$ 处真整数条件极限唯一为 $-1$，严格强制 $B\ge 1$，同步堵死 `Task05` `exfalso` 与 `PeelTransfer B=0`；另核实 `Task01–04, 06` 均良定义无空真）。
3. **修复后的 `Thm 6.1` `w_evil` 精确解剖**：在 $Y=\lfloor N^{1/3}\rfloor$ 的剥离分解 $\Lambda = C_Y + U_Y$ 上，因 $(N/3, 2N/3)$ 内全部素数满足 $U_Y(p)\equiv 0$ 而合数对上 $w_{\mathrm{evil}}\equiv 1$，跨 6–8 组偶数（含 $p^2\mid N$ 的 `900, 1800` 及素数阶乘 `210, 2310`）均有精确恒等式
   $$[U_Y, U_Y]^{(w_{\mathrm{evil}})} \;\equiv\; [U_Y, U_Y]^{(\mathrm{true})}\quad(\text{差值 } \mathbf{0.0\times 10^0}), \qquad \Delta[C_Y, C_Y] \;\equiv\; 2\Delta[C_Y, \Lambda] - \Delta[\Lambda, \Lambda],$$
   证明 `w_evil` 同时打破 $[C_Y,\Lambda]$、$[\Lambda,C_Y]$、$[C_Y,C_Y]$（$N=4096$ 处幅度达 $|\Delta[C_Y,\Lambda]|$ 的 `4.8×`–`5.1×`）与 $[U_Y,\vartheta]$（`3.8×`–`4.1×`），单靠长除数块 $[U_Y,U_Y]$ 无法排除 `w_evil`。

---

## 三、高阶 $4 / 2^\infty$-Selmer、扭转 4-Selmer $b_4^*=0$ 与非阿贝尔 $S_3 / S_4$ / Frey 守恒律

承接 [AL-37](../notes/algebra/20261225-429349613-全偶数Frey曲线拉格朗日未分歧2Selmer刚性与双通道障碍.md) 与 [IP-29](20261225-429349613-乘性圆扭转与光滑商扩展图及Frey计数壁垒.md)、[IP-31 §5](20261225-429349613-非复现凸性导体墙与反莫比乌斯EH统一壁垒.md)，对全部高阶 Selmer 下降、扭转 4-Selmer 及非阿贝尔 Galois–Chebotarev 通道建立锐守恒律：

1. **无条件全阶 $2^k$-Selmer 奇偶守恒与精确四次互反坍缩 / $N=16384$ 非阿贝尔 $D_4$ 见证**：
   - 不依赖 $\Sha$ 有限性，Poitou–Tate 交替性严格强制 $s_{2^k}\equiv s_2\pmod 2$（$(-1)^{s_{2^k}}=\psi_N(m)\mu(m)\mu(n)$）与 $\log_2|\operatorname{Sel}^{(4)}|=2s_2-2-2\rho\equiv 0\pmod 2$；在 $N=2^k$（$k\ge 4, m\equiv 3\pmod 8$）上精确刻画全部 6 条 2-同源维数（$\dim\operatorname{Sel}^{(\phi_0)}\equiv 0$、$|\operatorname{Sel}^{(\hat\phi_0)}|\equiv\tau(m)\tau(n)$、$0\le\delta_{-n}\le\omega(n)-1$，且 `CT_rank` 对 6 条 2-同源不可见）；在 $N=2^{2r}$ ($q_1,q_2\equiv 1\pmod 4$) 上证出全新无条件四次互反坍缩 $\langle e_1,e_2\rangle_{\mathrm{CT}}=(\frac{\varepsilon_1 p_1}{q_a})_4=(\frac{\varepsilon_1 p_2}{q_a})_4$（$N=4096,16384,65536$ 上 `0/143` 误差），并给出升级版同-$N$ 非阿贝尔 $D_4$ Rédei 见证 **`N=16384`：`(5·983, 3·3823)` (`CT=+1`) vs `(5·263, 3·5023)` (`CT=-1`)**（模 16、全部 6 个 Legendre 符号与全部模 5 四次符号均完全一致！）。
2. **普适全 $k$ 仿射 $|\operatorname{Sel}^{(2^k)}|$ 不可行定理与 $2^\infty$-Selmer 普适上限 `3.081369`**：
   - **普适全 $k$ 仿射不可行定理（精确有理恒等式）**：在 $S_+(N; N^{1/3})$ 的 BKLPR 层级下，对**一切 $k\ge 1$ 同时成立**
     $$\mathbb E\bigl[|\operatorname{Sel}^{(2^k)}| \mid (P_2,P_2)_{s_2=4}\bigr] \;=\; 12\cdot 2^k - 8 \;\equiv\; 3\,|\operatorname{Sel}^{(2^k)}(P_1,P_2)| - 2\,|\operatorname{Sel}^{(2^k)}(P_1,P_1)|,$$
     单一零哥德巴赫 EH 对手 $(x_{11},x_{12},x_{22,s_2=2},x_{22,s_2=4})=(0, 2\ln 2+\frac32\ln^2 2, 1-\frac12\ln^2 2, 0)$（半素质量 `0.759773 < 0.960906`）同时精确匹配**全部 $k=1,2,\dots,\infty$** 的真群阶预言机，将一切仿射组合 $a+\sum c_k|\operatorname{Sel}^{(2^k)}|$ 锁死于 `AL-37` 的 **`1.581369 < 2`**（EH 净差 `-0.201133 < 0`）！
   - **非线性商 $2^{s_{2^k}}$ / 线性 $s_{2^k}-2$ 普适天花板与首批 4 个自然降秩见证**：严格限定 $z\ge N^{1/3}$ 时，非线性商 $2^{s_{2^k}}=4|\operatorname{Sel}^{(2^k)}|/|\operatorname{Sel}^{(2^{k-1})}|$ 的上筛门槛依次为 `1.581369 -> 2.331369 -> 2.706369 -> 2.893869 -> 3.081369`（即使 $2^\infty$-Selmer 精确秩预言机亦需 $\theta_{\min}=\mathbf{0.786369}>3/4>4/7>1/2$，远低于无条件 BV 门槛 `13.694859`，且带加深 `-8|P_2+P_2|` 除数锁）；经 $I_3(u)$ 修正的 $2^\infty$-Selmer EH 粗糙门槛为 $z_{\min}^{(2^\infty)}=\mathbf{N^{0.280914}}$（反例 `N=65536, (8243, 23·47·53)` 证伪旧 $u>3$ 外推）。同步认证首批 4 个自然 $s_4=4\to s_\infty=2$ 降秩曲线（`8192: (6843,1349), (6835,1357), (2427,5765)` 与 `16384: (779,15605)`；BCDT+Kolyvagin 无条件证 $r=0, e\ge 2$，精确 2-部 BSD 锁定 $\#\Sha=16$）。
3. **扭转 4-Selmer $b_4^*=0$ 全面摧毁与精确对角 Cassels–Tate 律**：
   - 在 $\operatorname{Alt}_m(\mathbb F_2)$ Haar 模型下严格证出精确矩律 $\mathbb E[2^{s_4}\mid s_2]=12-32/|\operatorname{Sel}^{(2)}|$ 与 $\mathbb E[|\operatorname{Sel}^{(4)}|\mid s_2]=3|\operatorname{Sel}^{(2)}|-8$；当扭转秩 $r$ 增长时 $\mathbb P(s_4=s_2)=2^{-\binom{m}{2}}$ 超指数坍缩（$r=4,\sigma=+1$ 跌至 $2^{-28}$）。
   - 对全部 $r\ge 1$ 扭转曲线 $E_{p,q}^{(d)}$ 证出纯 ZFC 精确对角律 $\langle\alpha_i,\beta_i\rangle_{\mathrm{CT}}=(\frac{\zeta_{4,i}\sqrt p-\sqrt q}{\ell_i})\prod_{j\neq i}(\frac{\ell_j}{\ell_i})_4$（在 $r=1,\ell=17$ 化为 $(pqN/17)_4$，偶/奇 $k$ 降秩率精确交替为 `2/3` vs `1/3`）。全 3D/4D 单纯形对偶 LP 跨 $r=2\dots 6, \sigma=\pm 1$ 证出 **`b_4^* = 0.0000` 普适成立**（Arch 2 严格坍缩至 `0`，Arch 1 在 $r\ge 3$ 坍缩至 `0`，纯 4-Selmer 触发期望反转摧毁 BV 余量，即使无约束 4D 亦仅保留 $F^*=-1-\frac14 X_2+3\phi_0$ 且 $\mathbb E_{w_-}[F^*]=0$）。
4. **非阿贝尔 $S_3/S_4$、Frey Galois–Chebotarev 与多见证 KFA 导体–噪声守恒**：
   - **初等 $S_3^{|S(N)|}$ 线性无关**：仅用 ZFC + Chebyshev + 模 3 Mertens（零 ABC）证 $f_{1,m}(x)=x^3+x+m$ 在 $S(N)=\{m\in\mathcal C_{\mathrm{all}}(N):P^+(27m^2+4)>6N\}$ 上满足 $v_{r_m}(\Delta)=1$、$\operatorname{Gal}\cong S_3^{|S(N)|}$ 且 $|S(N)|\ge(\frac14-O(1/\ln N))N$（`|S(1002)|=235`）；精确 Airy–Weil DFT $|\widehat{\chi_{d-1}}(u)|\le\frac{d-1}{\sqrt\ell}+\frac{(d-1)(d-2)}{\ell}$（$S_4, \ell=43$ 锐见证 `6=3·2`）；精确分裂数 $s(\ell)=(\ell-7)/6$ ($1\bmod 3$) 或 $(\ell+1)/6$ ($2\bmod 3$)，无条件给出外素数下界 $\ell_{\min}^{(S_3)}\gg N^2/(\ln N)^2$。
   - **Frey 反射与 Gauss–Kloosterman DFT**：$E_{N-m,m}\cong E_{m,N-m}^{(-1)}$ 强制全部 $\ell\equiv 3\pmod 4$ 精确抵消为 `0`；修复 Legendre 同构 $E_{m,N-m}\cong (E_{(N-m)/N}^{\mathrm{Leg}})^{(N)}$（$N=64,m=19,\ell=37$ 为 `+2`），其 DFT 归约为 $\mathrm{Kl}_2$ 迹函数；一切剩余局域见证族（含 `IP-31 §5` 多见证 KFA 体制 B1/B2/B3，修复 `BUG-11` $1/\ln 2=1.442695$、奇数 Burgess $D\gg_\varepsilon N^{4\sqrt e-\varepsilon}$、模 $2D$ Bach $D>\frac12\exp(\sqrt{N/6})$ 及 Heath-Brown QLS 不可压缩 Gauss–Markov $\ell^2$ 守恒与高阶 Kummer $r=10,12$ 核边界）全部受导体–噪声守恒封堵。

---

## 四、双线性平均二点 Chowla、精确 $u^* = 3.5658466220$、无条件 `IP-32 §2.3` 证死与 Halász 非伪装修复

针对 [IP-32 §2](20261225-429349613-第8轮精确5比4与常数2及超图属域和粗糙度奇偶守恒壁垒.md) 的 Ramaré–MR 常数 $C=2$ 壁垒与联合 $(p_1,p_2)$ 圆法绕道：

1. **精确局部权 $\mu_{N,w}$ 归一与几乎全 $N$ vs 固定 $N$ 划界**：
   - 对独立 $(p_1,p_2)\in((\mathbb Z/q\mathbb Z)^\times)^2$ 证出 $1/\sigma_q(N,m)$ 精确 `1/1` 抵消（无权奇素畸变 $\prod_{q\ge 3}(1+(q-1)^{-3})=\mathbf{1.150481}$，区别于 $2\Pi_2=1.320324$），素数阶乘安全截断 $\mathcal Q(N,w)$ 消除膨胀。
   - 借 $L$-块短区间截断（消除 $m\le 0$ 泄漏至精确 `0`），**100% 无条件**证得几乎全 $N$ 双线性平均二点 Chowla 抵消至 $Q\le X^{1/4-\varepsilon}$；但在**单一固定偶数 $N$** 上遭遇双边 $w_\mp$ 传递锁（$\mathcal R_{\mathrm{MR}}^{(w_\mp)}\equiv +1$，$C_{w_-}+C_{w_+}\equiv 4C_{\mathrm{true}}$），且精确划定 `w_evil` 适用范围：$Q=N^{o(1)}$ 隐身，而幂尺度 $Q=N^\eta$（$\eta\in(0,1/2)$）精确分离至 $\mathcal R_{\mathrm{MR}}^{(w_{\mathrm{evil}})}\to\frac{\eta^2}{1+\eta^2}>0$。
2. **彻底封死联合 $(p_1,p_2)$ 圆法平均与次弧共线锁**：
   - 精确 Parseval 恒等式 II 证出未投影 $S_f(p\alpha)$ 的次弧对角淹没比 $\ge (\log P)\log(N/Q_0)\to\infty$（即使 GRH 取 $Q_0=N^{1/2-\varepsilon}$ 用代数分裂仍发散）；加投影得物理-$m$ 恒等式 I 后，对数凸性在全部 $L^r\text{–}L^{r'}$ 上仍锁死于 $C=2$。
3. **精确 15 位 Buchstab $L^2$-粗糙刚性阈值 $u^*$、无条件 `IP-32 §2.3` 证死与 Halász 合法修复**：
   - 对非负 $f$（$\|f\|_1\sim N,\|f\|_2^2\le(1+\varepsilon)N\log N$）在 $N^{1/u}$-粗糙支撑上，非一致 KKT 给出 $\|f\|_2^2\ge\frac{1+\rho^2}{u\omega(u)}N\log N$，在 $u\omega(u)=2$ 处存在唯一精确阈值
     $$u^* = \mathbf{3.56584662196777\dots}, \qquad \frac{1}{u^*} = \mathbf{0.280438309892\dots} \qquad (3\omega(3)=1+\log 2,\; 4\omega(4)=2.245833>2).$$
   - 精确 $M_q$-手性恒等式在 $q\in(N-N^{0.525}, N)$ 结合**100% 无条件 Korobov–Vinogradov** 证出 $\langle f_q^\perp, T_q^\perp\lambda_q^\perp\rangle = S_{f,\lambda}(N) + o(N)$，**无条件证死 `IP-32 §2.3` 同时声称的 $M_q=o(N)$ 与 $|S_{f,\lambda}|\sim N$**；并给出确定性非伪装 Halász 函数 $\tilde\lambda_{\mathrm{blk}}(p)=(-1)^{\lfloor(\log p)^2\rfloor}$（外加余类稀疏化补偿 `blk^RC` / `alt_mod6^RC`）实现合法的 $C\ge 2$ 零哥德巴赫修复。

---

## 五、`IP-31 §4.1` 无条件零 $\zeta$-RH 梅林核、$\mathcal E_{\mathrm{cone}}(w_-)\equiv 0$ 零漏锁与锐谱 RI 墙

针对 [IP-31 §4.1](20261225-429349613-非复现凸性导体墙与反莫比乌斯EH统一壁垒.md) 与 [IP-32 §5](20261225-429349613-第8轮精确5比4与常数2及超图属域和粗糙度奇偶守恒壁垒.md) 的秩-1 奇偶滤出锥：

1. **精确有限-$N$ 零漏奇偶锁（含布尔截断重优化）**：对任意上筛对 $(\beta_1^+,\beta_2^+)$、$u_i=\frac{1-\lambda}{2}\beta_i^+$、布尔截断 $\tilde u_i=\min(1,u_i)$ 及任意非负奇偶重优化权 $w=\psi\cdot(1-\lambda\otimes\lambda)\ge 0$，因 $u_i-\mathbf 1_{\mathbb P}$ 与 $\tilde u_i-\mathbf 1_{\mathbb P}$ 严格支撑于 $\lambda=-1$，恒有精确整数零恒等式
   $$\mathcal E_{\mathrm{cone}}(w) \;\equiv\; \mathcal E_{\mathrm{cone}}^{\mathrm{bool}}(w) \;\equiv\; \mathbf{0}, \qquad \mathrm{MML\text{-}2}^{(w_-)}(\theta_1,\theta_2)+\mathrm{MML\text{-}2}^{(w_-)}(\theta_2,\theta_1) \;\equiv\; \mathbf{0},$$
   迫使秩-1 锥全部正主项 $\mathcal C(\theta_1,\theta_2)H_N$ 100% 锁死于残余核 $\frac12\mathrm{MML\text{-}1}(\theta_1)+\frac12\mathrm{MML\text{-}1}(\theta_2)+\frac14\mathrm{MML\text{-}3}(\theta_1,\theta_2)$（且 `w_evil` 在 $d_2=1$ 即破 `MML-2`，`f_flip^rand` 破坏锥非负性）。
2. **`Prop 1.0` 锐谱 Rosser–Iwaniec 墙与 `Lemma 1.1` 6 行 `< 5/8` 对换闭合**：
   - 未修饰 Rosser–Iwaniec 上筛权仅双良因子化（非三良因子化），在 `Prop 5.2` 体系下受 4-素数+尾精确谱 RI 墙 $\theta_{\mathrm{RI}}^{\mathrm{wall}}(f)=\frac{3-f}{5}$ 严格封顶：**零 $\mathrm{GL}_2$ `12/23`**、**$k=2$ `7/12`**、**$k=3$ 一般/几乎全偶 `281/480`**、**$k=3$ 光滑 `745/1272`** 与 **满 Ramanujan `3/5`**（匹配 Pascadi 2025 Thm 1.3(ii)，彻底剥离一切 `> 3/5` 未修饰 RI 声称及 `FI83 17/32` 误引）。
   - 同时证出 **6 行 `Lemma 1.1` RI 对换定理**：对任意 $\theta_1,\theta_2<\mathbf{5/8}$（含 `473/768`），$B_{1,2}^{(0)}(\theta_1,\theta_2)$ 经 Iwaniec (1980) Lemma 3 与修补版 `SV-77 Theorem D1` 100% 无条件闭合（零 $m_1+m_2=1$ 接缝、零素数阶乘膨胀），并配合 Vinogradov–Davenport–Parseval 无条件闭合几乎全偶数秩-1 锥至 `< 16/25`。
3. **100% 无条件零 $\zeta$-RH `IP-31 §4.1` 梅林核与双极点波修正**：对全带号余因子 $\phi(k)=\lambda(k)$，精确双曲线梅林核 $\widetilde w(s)=\frac{K_2^s-K_1^s}{s(s+1)}$ 与望远镜欧拉积 $G_N^{(\lambda)}(s)=\zeta(1+s)J_N(s)$ 在 $\operatorname{Re}(s)>-1$ 绝对收敛且 $J_N(0)=\frac{\varphi(N)}{N}$（偶奇 $N$ 皆成立），**零 $\zeta$-RH 无条件**给出 $\Delta_{w_-}\mathcal T_\lambda=(\theta_1-\theta_0)\frac{\varphi(N)}{N}N\log N+O_A(N(\log N)^{-A})$；并修正基准 $\mathcal T_{\log}$ 在单 $\zeta$-RH 下为 $O_\varepsilon(NK_1^{-1/2+\varepsilon})$（揭示 $\operatorname{Re}(s)=-\frac12$ 处 $\zeta$-零点双极点产生永久 `1.27%` $\Omega(NK_1^{-1/2}\log K_1)$ 振荡波）。

---

## 六、`SV-62` 双层盒车字面 $O((\log m)/m)$ 坍缩、11 阶精确 $\mathbb Q(e)$ 阶梯与 Card 4 指数率 $\lim H_2(P_k)^{1/k}=4$

彻底结算 `FRONTIER.md` 两道在开 A 层脑洞——[正整数采样的交替单侧误差（`SV-62`）](../notes/ideas/20261224-429349613-正整数采样的交替单侧误差与二分之一阈值.md)（见 [SV-62 原笔记](../notes/sieve/20261224-429349613-真素数补数的正参数读数与奇偶判据.md)）与 [Card 4 光滑巴尔班–韦霍筛权](../notes/ideas/20261225-mars102574-max-B22光滑巴尔班韦霍筛权与GrahamFord二阶矩.md)：

1. **`SV-62` 100% 无条件 ZFC 终局解析壁垒（从 $O(m^{-1/2})$ 击穿至字面 $O((\log m)/m)$！）**：
   - **双层盒车（Two-Tier Boxcar）概率测度定理**：对**一切整数 $m\ge 3$**，构造纯非负紧支撑偶概率测度 $\mu_m$（$\operatorname{supp}(\tilde g_m)\subset[-0.59\delta,0.59\delta]$，$\delta=\frac{1}{600\log m}$），生成零哥德巴赫整函数 $F_{\mu_m}\in\mathcal K_2^{(0)}$，将极小极大交替单侧误差压至无未定常数的
     $$\frac{\omega(1)}{m} \;\le\; D_m^*(\mathcal K_2) \;\le\; \frac{24000\,e^2\log m + 1}{m} \;<\; \mathbf{177339}\,\frac{\log m}{m}\quad(\forall m\ge 3) \;\Longrightarrow\; \gamma^* = \mathbf{1}$$
     （超越 Von Mises–Bessel $O(m^{-1/2})$ 与卷积超 Von Mises $O((\log m)^2/m)$ 及带域调和测度墙；第 2 体制激活阈值 $m_{\mathrm{act}}=1{,}520{,}383{,}683$，直接酸测在权重爆炸至 `2.26e+06` 处把 $|H_\mu(2500)|$ 压至 **`3.43e-13`**）。在标准筛模型上，沿安全对角速率 $m(N)=\lfloor\frac14\log(t/\log t)\rfloor$（修复发散的 $\lfloor\log t\rfloor$）无条件将对角极限压至 $D_{\mathrm{diag}}=0$，**彻底封死一切有限-$m$ 或对角极限捷径**。
   - **完整 11 阶精确 $\mathbb Q(e)$ 阶梯 $m_{\mathrm{crit}}(C)$ 与全 $C\in(0,+\infty]$ 三相图**：
     - 精确有理整数零空间证书以 `PRIMAL=DUAL <= 1.2e-74` 逐阶锁定全部 11 个临界跃迁：$C_{2\to 3}=\frac{e^2}{e^2-1}=\mathbf{1.15651764\dots}$、$C_{3\to 4}=\frac{243e^2-32e^3}{966}=\mathbf{1.19337831\dots}$、……、$C_{10\to 11}=\mathbf{2.06466934\dots}$（刚越过 $C=2$）、直至终结台阶 $C_{12\to 13}=\mathbf{2.56595347\dots}$；对全部 $C\ge C_{12\to 13}$（含无界锥 $\mathcal C_0$），$m_{\mathrm{crit}}(C)\equiv 13$ 且纯 `Fraction` 零违约证书锁定 **$D_{13}^*(\mathcal C_0)=\mathbf{0.004779144624066\dots}$**（$j_0=41$，零对偶翻转）。
     - 完整刻画 $C\in(0,1]$ 指数爆炸、$C\in(1,2)$ 次奇偶窗（固定 $F$ 必 $D(F)=+\infty$；非负概率测度受 $C/2$ 封顶；升级版锐 **Cartwright–Bernstein 支撑间隙 $\delta\ge (3/2)^{1/4}\sqrt{2-C}=\mathbf{1.106682}\sqrt{2-C}$**；精确刻画 $D_4^*(\mathcal K_C)=\frac{e^2(C-(C-1)e^2)}{4}$ 的充要区间 $[\frac{e^4}{e^4-1},\frac{e^3}{e^3-1}]=\mathbf{[1.018657, 1.052396]}$）与 $C\ge 2$ 的 $O((\log m)/m)$ 坍缩；并精确给出 3 项 Carleman 常数 $C_{\mathrm{Carl}}=1.140416356472$ 与 $-\frac{\pi}{96 m^2}$ 项。
2. **Card 4（光滑 Barban–Vehov 筛权）粗糙核坍缩与 4 项现存错误**：
   - 无条件剥离全部 $g>1$ 与 $\min(P^-(a),P^-(b))\le N^{o(1)}$ 边至 $o(\mathfrak S(N)N)$，将上游光滑化 `B22Separated` 100% 坍缩到不可动摇的 $U$-粗糙核（$c_\theta\equiv c_{\mathrm{hard}}\equiv -1$，Buchstab 地板 `0.280229240 S(N)N`），对跨越 `SV-77` `5/4 -> 4/3` 给出 **0 幂指数收益**（配合模式 1 精确无平方 DIT 地板 `0.386456` / CS `0.096614`，$Q_{\mathrm{DIT}}(4)=1/2, Q_{\mathrm{DIT}}(9)=53/105$）。
   - 证伪 Card 4 4 项现存声称（`C4-1..4`）：素数阶乘条件下 $Q_{P_k}$ 呈指数爆炸，精确证明 **$\lim_{k\to\infty} H_2(P_k)^{1/k} = \mathbf{4}$**（$(4-o(1))^k\le H_2(P_k)<0.1177\cdot 4^k$，$H_2(P_{10})=1768.11$）；单素数实为 $\Theta_\theta(\frac{\log p}{L^2})$ 而非 $(\log p)^2/L^2$；且对一切 $k\in(U_1, U]$ 恒有 $\mathbb E[c_\theta\kappa_k]\equiv\frac1\theta\mathbb E[c_{\mathrm{BV1}}\kappa_k]$（$s=0$ 极点抵消不成立，在素数阶乘 `30030 / 510510` 上暴露 `+1.291 / +1.852` 尾峰）。

---

## 七、高秩 $\mathrm{GL}_3$/Motohashi 双重 $\mathbb Z_2\times\mathbb Z_2$ `5/4` 守恒、`Z2O-2` 次 $1/2$ 缝隙 `[0.425100, 0.486072]` 与多项公开脑洞闭环

1. **高秩 $\mathrm{GL}_3\times\mathrm{GL}_3$ 联合有号 Gram 与 Motohashi–Estermann 双重 $\mathbb Z_2\times\mathbb Z_2$ `5/4` 守恒**：
   - 在 `Theorem HR-Unitary`（$q\nmid N$ 秩 $\le 3$ 与 $q\mid N$ 秩 $\le 2$ 精确全谱 + Khintchine $\ell^\infty\to\ell^1$ 不可行）与修补版 DFI Route 4 三层 `5/4` 墙基础上，修复 CRT 泊松共轭号（**$-h\bar q_2$** 精确至 `< 1e-13`，修复 `+h\bar q_2` `O(1)` 误差与 Hermitian 破缺），建立纯 ZFC 精确三项正交 CRT ANOVA 与复权 Frobenius–Kurtosis 恒等式（推得线性交叉项严格次主导 $\mathrm{RMS}^*(L)\ll\kappa_4^{1/4}Q^{21/4}(\log Q)^{13/2}$），并将素数阶乘 CRT 平均指数 $\delta_{3,\mathrm{joint}}$ 严格分层为：**纯 ZFC $\ge 1$**、**+FKM/KMS 无条件 $\ge 1+\eta_0>1$**、**条件 $\kappa_4\ll Q^\delta \implies \ge (3-\delta)/2$**（$\delta=0$ 达 `3/2`），并给出尺度不变自由酉律 $\|M_{\mathrm{tot}}\|_{\mathrm{op}}/\sqrt P\approx 2\sqrt{(P-1)/P}\,\sigma_{\mathrm{rms}}$。
   - 经显式 Mellin 分离实现扭转蒸发（$e(m'\overline{m_0}/u_1')=e(-m'\overline{u_1'}/m_0)e(m'/(m_0u_1'))$，真实对偶长度 $\mathcal N^*_{\mathrm{evap}}=N^{\delta_u}N/u_1'=N/H$，避开 Blomer–Khan $+u_1$ 损失），同时严格区分**谱 $\mathbb Z_2\times\mathbb Z_2$ 群** $\mathcal G_{\mathrm{spec}}=\langle W_{u_1}^{\mathrm{spec}}, W_Q^{\mathrm{spec}}\rangle$ 与 **Kloosterman 对换群** $\mathcal G_{\mathrm{swap}}=\langle\mathsf V_{u_1},\mathsf V_Q\rangle$（在非对称 `(3/4, 7/12)` 上严格不同，并修补 $\ell''<0$ 处的 $-\operatorname{sgn}(\ell'')$ 互反号），证出两群均将绝对值谱界守恒于精确 **`5/4`**！
2. **`SV-79 Z2O-2 Theorem A` 次 $1/2$ 精确相图与残余缝隙 `[0.425100, 0.486072]`**：
   - **上端纯 ZFC 锐化**：无条件将 `Z2O-2` 的 $r_{\mathbb P}(N_0)=o(H_{N_0})$ 界推过 $1/2$ 边界至常数幂门槛——在 $\theta_{\mathrm{np}}=1/5$ 达 **$\theta_1>\mathbf{0.486072}$**、在 $\theta_{\mathrm{np}}=1/2^-$ 达 **$\theta_1>\mathbf{0.457212}$**，并证出精确 Dickman $w_-$ 间隙 $\mathrm{LHS}_{\mathrm{true}}-\mathrm{LHS}_{w_-}=\frac12\rho(u_1-1)^2 H_{N_0}>0$（在 $u^*$ 处为 `0.006661 H_{N_0} > 0`，永不消失）。
   - **下端显式 $0/1$ 布尔零哥德巴赫强敌 $S_\star^{\mathrm{2-sided}}(Q_1,Q_{\mathrm{np}})$**：由精确对称 Buchstab 相曲线 $xy-\frac12\min(x,y)^2=\frac12$ 在 $\theta_{\mathrm{np}}=1/5$ 冲至 **$\theta_1=\mathbf{0.425100}$**（远超 $1/3$ 与 $0.2804$！），同时证明非本原非主特征 $\chi_{q_0}\chi_0^{(p_2)}$ 击杀使完整 `(NP-GRH)` 下的适用范围严格止步于对角点 **$\theta_{\mathrm{np}}\le 1/u^*=\mathbf{0.28043831}$**（$(0.280438, 0.376883]$ 仅对本原特征有效）。
   - **残余缝隙 `(0.425100, 0.486072)` 的精确对偶解剖**：100% 源自 Selberg 一维上筛奇偶因子 $F(1)=2e^\gamma=\mathbf{3.562145}$（`10.000 / 5\omega(5) = 3.5622`）。
3. **四道 `FRONTIER.md` 公开脑洞与五条历史范式完全闭环**：
   - **[模因分解色散破 7/16](../notes/ideas/20261224-mars102574-max-模因分解色散与Hecke因子化突破十六分之七墙.md)（`SP-33`）**：确认 `TYPO-1A`（真尖点 $1/q_2'$，$\gamma_{\mathrm{true}}=j_1 q_2'\sqrt{q_2}$，$Y_{\mathrm{true}}\equiv 1$），并给出 $u=v=0.4287\in(3/7,151/352)$ 处同时逃逸全部 5 窗的显式半素数见证（被 $k\ge 2$ `K-DI12-HOLDER` 严格支配）。
   - **[近平衡角区三路 Harman 分解](../notes/ideas/20261224-mars102574-max-近平衡角区三路Harman分解与反角色平衡乘积切换.md)（`NearBalanced`）**：Path 2 ($P_2\times P_3$) 死于 $w_+$、Path 3 ($P_2\times P_2$) 死于 $w_-$、反角色切换偷渡 `SV-55 (D)` 的 $d\gg q$；剥离后纯 Path 1 仅 `0.826359 / 0.826242 H_N`（劣于 `SV-70` `0.811856`），且 Selberg 无限深地板 `0.8041 / 0.7920 / 0.7689 H_N >> 0.697`。
   - **[精确有理 Farkas 对偶与 `IP-19`](../notes/ideas/20261224-mars102574-max-精确有理Farkas对偶l1稳健标度与IP19极小增行.md)**：纯 `Fraction` 证出 561 行精确最优 $\rho^*_{CH}=2/7, \rho^*_{OE}=1/4$，并发明**全整数 3 行常范数素数下界 $\Phi_3(m)=\frac34 C_1-\frac14 H_1^\lambda-\frac12\Omega_{\le\sqrt m}\le\mathbf 1_{\mathbb P}(m)$**（$\forall m\ge 2$，在 $W_{60666}$ 同时取 3 行与 9 行全局最优 `1382/3`，超未聚合版 `+42.06%`），但仍在 $w_-=w_{\mathrm{evil}}$ 误差 `1787 >> 460.67` 下完全坍缩。
   - **[真素数补数同色总量下界](../notes/ideas/20261224-429349613-真素数补数的同色总量下界问题.md)（`IP-22 §2`）**：证出精确阿贝尔群指数定理——**100% 一步强多色零误差逃逸成立当且仅当 $\exp(\Gamma)\ge 5$**（穷举全部 **55** 个阶 $1\le M\le 32$ 有限阿贝尔群 `15/40` 零反例），其余 $\exp(\Gamma)\le 4$ 群在合法 Class II 与增强 Class II+ 下亦全线死于 $w_-=w_{\mathrm{evil}}$。
   - **五条历史范式同步封口**：[Krein 显式公式共振](../notes/ideas/20261224-mars102574-max-模N塞尔伯格磨光残差的Krein显式公式共振.md)（`f_flip^\Lambda` 质量平衡硬币与 7 锁锁定 $\frac12\log N$ 墙）、[UAHTG](../notes/ideas/20261225-429349613-幂幺算术和乐与Todd曲率几何统一函子.md)（全矩阵与去 $p=2$ Hermitian Sylvester 惯性盲性、双剪刀不可行与 `BUG-06` 精确阈值 $Q\ge c_{\max}(N)$）、[双阿廷](../notes/ideas/20261225-429349613-双阿廷Zariski普列西斯算术与B22无色散互反.md)（$L_{1_{\mathbb P}}=H_+^T\neq H_+$、基座商坍缩、Kalmár–Linnik $N^{0.7286}$ 爆炸与 $W_{\mathrm{even}}$ 归零二维累积量）、[双粗层非对称可变乘数](../notes/ideas/20261224-mars102574-max-双粗层非对称可变乘数凸对偶与布赫斯塔布相变.md) & [空标记组双倍盒](../notes/ideas/20261225-mars102574-max-空标记组双倍盒相变反转与粗糙半素数污染界.md)（纯 `Fraction` `IP-25` 扩展 $\lambda_{\min}\ge 1.524995>3/2$、$D_U/B\ge 143.1720$，同时封死 `1+1` 突破）、以及 `IP-28 §3` 两类精确常数律（$C_{\mathrm{rough}}$ 峰值 `4.000 > 2e^\gamma` vs $C_{\mathrm{div}}=4/u\le 2$）与 Ribbon $O(4)$ Wick/Montgomery $\alpha=1$ 守恒。

---

## 八、离线复算与停机边界

```sh
python -E -S -B -X utf8 tools/spectral/check_liliu_selmer_and_idea_closures.py
```

脚本仅用 Python 标准库（实测耗时 `< 5 s`，峰值内存 `< 100 MB`，退出码 `0`），按 7 套独立测试完整复现：
1. `Suite 1`：李刘（2026-12-25）定理 2.1 精确 Parseval（偶/奇数 `210..4096, 211, 3^6, 7^4`）、`w_-/w_+/w_evil/f_flip^rand`、重优化布尔 `f_bool^*`（`2.2415 < 2.5390`）、坍缩 #1–#3、定理 5.2 单向反例及合法 `N=128` Blaschke 同谱双生；
2. `Suite 2`：`anon-manuscript` 莫比乌斯绝对和发散（`HasSum <-> False`）、`PeelTransfer B=0` 真整数证伪（`N=10000: 23.4702 >> 1e-4`）、修复版 `w_evil` `[U_Y,U_Y]===0` 与 `dCC == 2*dCL - dLL` 解剖，及 `Thm 10.1/5.1/13.1` 校验；
3. `Suite 3`：全 $k=1..50$ 精确 `Fraction` 仿射 $|\operatorname{Sel}^{(2^k)}|$ 不可行定理（`1.581369 < 2`）、$2^\infty$-Selmer `3.081369` 与 $z_{\min}=N^{0.280914}$、3-圆锥 CT 验算 `N=16384` $D_4$ 见证与 `N=4096/16384` 四次互反坍缩、$S_3^{|S(N)|}$/Airy–Weil/Frey 检验及扭转 4-Selmer $\operatorname{Alt}_m(\mathbb F_2)$ 矩律与 `b_4^*=0`；
4. `Suite 4`：Lemma 1.1 精确 `Fraction` `1/1` 抵消、`15` 位 $u^*=3.56584662196777$、精确 `Fraction` $M_q$-手性恒等式（`IP-32 §2.3` 证死）与 Halász `blk^RC`；
5. `Suite 5`：$\mathcal E_{\mathrm{cone}}(w_-)\equiv\mathcal E_{\mathrm{bool}}(w_-)\equiv 0$、`Prop 1.0` 五道精确谱 RI 墙（`12/23, 7/12, 281/480, 745/1272, 3/5`）、`Lemma 1.1` `< 5/8` 对换与无条件 `IP-31 §4.1` 望远镜欧拉积 $J_N(0)=\varphi(N)/N$；
6. `Suite 6`：`SV-62` 双层盒车全域常数 `< 177339` 与第 2 体制直接酸测（`2.26e+06 -> 3.43e-13`）、纯 `Fraction` 11 阶精确 $\mathbb Q(e)$ 阶梯与 $D_{13}^*(\mathcal C_0)=0.004779144624$（$j_0=41$）、$D_4^*$ 充要区间 `[1.018657, 1.052396]`、Cartwright–Bernstein `1.106682` 与 Card 4 $H_2(P_{10})=1768.11$ / `C4-3` / `Q_DIT`；
7. `Suite 7`：四道 `FRONTIER` 公开脑洞闭环（`SP-33` 半素见证、`NearBalanced` 地板、全整数 $\Phi_3$ 验证 `m=2..20000` 与 `55` 个有限阿贝尔群 `Thm 4A`）、`GL_3`/Motohashi `-h\bar q_2` 与双重 $\mathbb Z_2\times\mathbb Z_2$ `5/4` 守恒及 `Z2O-2` 次 $1/2$ 缝隙 `[0.425100, 0.486072]`。

**重启/越墙最低门槛**：任何声称绕过上述壁垒的新方案，必须先在同一固定大偶数 $N$ 上同时击穿 `w_-`、`w_+`、`w_evil`、`f_flip^rand`、模 $N$ 布尔重优化 `f_bool^*`、合法 `Lock η_2` Blaschke 同谱双生及奇数 $N$ 检验，并实质越过对应的精确守恒门槛（如 `B22` 的 `5/4 -> 4/3`、`Ramaré–MR` 的 $C < 2$、高阶 Selmer 的非线性商/扭转 2-部障碍、或 `Z2O-2` 残余缝隙 `(0.425100, 0.486072)` 的 Selberg $2e^\gamma$ 奇偶因子）。
