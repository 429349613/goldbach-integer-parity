# P1a：Beurling 假素数系统反例构造（方向 beurling，2026-12-09）

## 0. 问题与分层

对象：整数值 Beurling 素数集合 $P_S\subset\mathbb N_{\ge2}$（重数 0/1），$Z_S(s,\chi)=\prod_{n\in P_S}(1-\chi(n)n^{-s})^{-1}$，$r_S(N)=\#\{(n,n')\in P_S^2:n+n'=N\}$。记 $P$ 为普通素数，$G_N=\{p:p,N-p\in P\}$。交换型系统写作 $P_S=(P\setminus D)\cup A$，$D\subset P$，$A\cap P=\emptyset$。

| 层 | 公理 | 反例 | 依据 |
|---|---|---|---|
| L0 | $P_S\subset P$（Selberg 类 Euler 积轴）＋{0,1}＋$\pi_S(N)=\pi(N)+o(r(N))$ | **死**，塌缩 (d) | §2 定理 A，初等 |
| L1 | Beurling Euler 积（可含合数）＋每个固定 $\chi$：$Z_S(s,\chi)=L(s,\chi)e^{C_\chi(s)}$，$C_\chi$ 在 $\Re s>0$ 全纯＋$\pi_S=\pi+O(\log^3x)$＋CK | **成立** | §3 定理 B |
| L1′ | L1＋有限 $t$ 窗内近似 FE（相对误差 $\le\varepsilon$） | **成立** | §5 |
| L2 | L1＋BV（$q\le\sqrt x/L^B$ 一致） | 朴素交换**失败**；修复**开放** | §4 恒等式 C＋数值 |
| L3 | 真 FE：$Z_S\in S^\#$（任意度） | 保零点构造**死**；度 $<2$ **死**；度 $\ge2$ **开放** | §6 定理 D（KP 1999/2011） |
| 对照 | Selberg 类真元素 $\zeta_{\mathbb Q(\sqrt{-3})}$ | $r=0$ 对全部 $N\equiv0\ (3)$ | §6.3：局部障碍，非奇偶 |

- **想法总账**：grep \`Beurling\`、\`functional equation\`、\`Selberg class\`、\`Selberg 类\`、\`广义素数\`、\`假素数\`、\`multiplicity one\`、\`强重数一\`、\`S^#\` 全 0；\`函数方程\` 仅命中 SP-18（想法总账.md:239），判词"原函数方程及指定局部因子另含信息"——本节即补此缺口；\`Dedekind\` 命中 ED-03（Dedekind 和，无关）。
- **死路卡**：上述词全 0；\`函数方程\` 命中 DEAD-p1-swan、DEAD-f3a（用 $\chi$ 的 FE 消根数，无关）。
- **原题库快照** \`gaps-20261201.json\`：Beurling / functional equation / Selberg class / generalized prime / Kaczorowski / Dedekind 全 0。

## 2. 定理 A（L0 死）：子素数 {0,1} 系统的计数刚性　[纸面严格，初等]

若 $P_S\subset P$（这正是 Selberg 类 Euler 积轴对 {0,1} 系统的含义：$\log Z_S$ 只在素数幂上有系数），则 $r_S(N)=0$ 要求每个 $p\in G_N$ 的一端被删，故
$$\pi(N)-\pi_S(N)\ \ge\ \tfrac12 r(N),\qquad\text{即}\quad r_S(N)\ \ge\ r(N)-2\,(\pi(N)-\pi_S(N)).$$
若 $\pi_S(x)=\mathrm{Li}(x)+O(x^{1/2+\varepsilon})$，则 $\pi(N)-\pi_S(N)\le|\pi(N)-\mathrm{Li}N|+O(N^{1/2+\varepsilon})\ll N\exp(-c(\log N)^{3/5-\epsilon})$。于是在 L0 中 $r_S(N)=0$ **当且仅当**真素数本身 $r(N)\ll N e^{-c(\log N)^{0.6}}$（RH 下 $\ll N^{1/2+\varepsilon}$）。反例存在 ⇔ 定量 Goldbach 对真素数失败 ⇒ **塌缩 (d)**（数素数对本身）。不需要函数方程。补充：若再要求 $Z_S\in S$，Soundararajan 2004 给出删除集 $\ll x^{1/2-\delta}$ 时 $Z_S=\zeta$（文献，摘要），与定理 A 一致但更弱。

**推论**：要得到独立于真素数的反例，必须离开 L0：或用重数 2 补偿（SP-18，破 {0,1}），或补入合数（破 Selberg Euler 积轴，保 Beurling Euler 积）。本节走后者。

## 3. 定理 B（L1 成立）：删素数补近邻合数　[纸面严格；目标选取与 CRT 部分逐字沿用 SP-18]

沿用 [SP-18](<保留每个固定扭曲零点的真素数重数反射模型.md>) 第 1、2、4 节：阶段 $i$ 取 $Q_i=\mathrm{lcm}(1,\dots,i)$、$B_i>N_{i-1}^2$、富表示目标 $N_i$（$4\mid N_i$，CRT 使每个 $u\in P_S\cap[1,B_i]$ 有辅助素数 $\ell_u\mid N_i-u$，$N_i\ge\exp\exp i$），$G_{N_i}$ 的每个无序对在 $p\bmod Q_i$ 组内按序交替删一端，记删端 $d$。**新步**：对每个 $d$ 取
$$m=d+Q_it,\qquad 1\le|t|\le T_i:=\lceil\log^2N_i\rceil,$$
要求 (a) $m$ 合数且尚未在 $P_S$；(b) $N_i-m$ 合数、未被补入、不属于 $\{N_i-u:u\le B_i\}$；(c) $B_i<m<N_i-B_i$。存在性：由 Brun–Titchmarsh，窗口内 $d+Q_it$ 为素数的 $t$ 至多 $2T_i\frac{Q_i}{\varphi(Q_i)\log T_i}(1+o(1))$，$N_i-m\equiv$ 保留端 $\bmod Q_i$ 同理；已补元素占用至多同阶；$Q_i/\varphi(Q_i)\ll\log i=o(\log\log N_i)$，故坏 $t$ 少于 $T_i$。补入 $A_i=\{m\}$。

性质（每个固定模 $q$ 的特征 $\chi$；$i\ge q$ 时 $q\mid Q_i$，$\chi(m)=\chi(d)$）：
1. **{0,1}**：$P_S$ 是集合。**固定 $d$ 稀疏**：$m\equiv d\pmod{Q_i}$，$d>B_i\ge i$ 为素数 ⇒ $(m,Q_i)=1$，固定 $d$ 只整除有限多个补入元。
2. **部分和**：$\sum_{n\le x}(1_A-1_D)(n)\chi^k(n)$ 只剩"跨越 $x$"的对，个数 $\le\#\{d:|d-x|\le Q_iT_i\}\le 2Q_iT_i+1\ll\log^3x$；前 $q$ 个阶段吸收进 $C_q$。故 $\pi_S(x)-\pi(x)=O(\log^3x)$，每个固定余类同此。
3. **零点**：$F_{\chi}(s)=\sum(1_A-1_D)(n)\chi(n)n^{-s}$ 在 $\Re s>0$ 收敛；与 SP-18 第 6 节同法 $C_\chi(s)=\sum_kF_{\chi^k}(ks)/k$ 在 $\Re s>0$ 全纯，$Z_S(s,\chi)=L(s,\chi)\,e^{C_\chi(s)}$。开右半平面内 $Z_S(\cdot,\chi)$ 与 $L(\cdot,\chi)$ 零点（含重数）完全相同 ⇒ 若 Dirichlet GRH 定理则 $Z_S$ 全部固定扭曲满足 GRH。
4. **$r_S(N_i)=0$**：素–素对已断；含 $u\le B_i$ 或 $u\ge N_i-B_i$ 的对由 CRT（$N_i-u$ 合数）与 (b) 排除；含补入元 $m$ 的对由 (b) 排除；后续阶段只改 $>B_{i+1}>N_i$ 的数；早先目标不受影响。
5. **Corrádi–Kátai 型**：$\sum_{n\in P_S,n<N}\mu(N-n)$ 与真素数版之差 $\le|A\cap[1,N]|+|D\cap[1,N]|\ll N/\log^2N=o(\pi(N))$（$|D|$ 稀疏性同 SP-18 (*)），故逐 $N$ 相消对 $P_S$ 成立当且仅当对素数成立。整数侧 $\sum\lambda(n)\lambda(N-n)$ 不涉及 $P_S$，不变。
6. **整数计数**：$N_S(x)=E(1)x+O(\sqrt{x}\,\mathrm{polylog})$（$E=Z_S/\zeta$；由 $\{x/m\}-\{x/d\}$ 在 $d\gg\sqrt{xQT}$ 时 $\ll xQT/d^2$ 的梗概，[纸面梗概]），故为 Hilberdink 意义下 $[1/2,1/2]$ 系统，不违背其下界。

**结论**：GRH（所有固定扭曲）＋平方根 PNT＋CK＋{0,1}＋Beurling Euler 积 **不**推出 $r_S(N)>0$。可量化范围：扭曲模 $q\le c\log x$ 时也可（取 $Q_i=\mathrm{lcm}(1..c\log N_i)\approx N_i^c$，代价：零点保留区缩到 $\Re s>c$，仍含 $\Re s>1/2$）；Siegel–Walfisz 一致范围 $q\le(\log x)^A$ **未**达到（见 §4 的 $|A|/\ell$ 偏差）。

## 4. BV 层（L2）：恒等式 C 与朴素交换的失败

**恒等式 C**　[纸面严格，逐行可核]。对 $(q,N)=1$ 记 $\mathrm{dev}_X(q,a)=X(N;q,a)-X(N)/\varphi(q)$，$\tau^*_R(n)=\#\{2\le q\le R:q\mid n,(q,N)=1\}$。对 $P_S=(P\setminus D)\cup A$：
$$\sum_{\substack{2\le q\le R\\(q,N)=1}}\big[\mathrm{dev}_{S}(q,N)-\mathrm{dev}_P(q,N)\big]=\sum_{m\in A,\,m\le N}\tau_R^*(N-m)-\sum_{r\in D,\,r\le N}\tau^*_R(N-r)-(|A|-|D|)\!\!\sum_{\substack{2\le q\le R\\(q,N)=1}}\frac1{\varphi(q)}.$$
证明：$n\equiv N\pmod q\iff q\mid N-n$，逐项展开即得。对 $r\in G_N$，$N-r$ 为素数，$\tau^*_R(N-r)\le1_{N-r\le R}$。

**推论 C1**（最小删除 $D=D_G\subset G_N$）：若 $P_S$ 与 $P$ 在 $x=N$ 满足 BV（水平 $R=\sqrt N/L^B$，节省 $L^{-A}$）且 $|\pi_S(N)-\pi(N)|\ll N/L^{A+1}$，则 $\sum_{m\in A}\tau^*_R(N-m)\ll N/L^A+R$：几乎每个补入元的 $N-m$ 都没有 $\le R$ 的、与 $N$ 互素的因子，又 $N-m\notin P_S$ 且不能是保留素数，于是 $N-m$ 只能是（$N$ 的素因子部分）×（两素因子都在 $(\sqrt N/L^B,\sqrt NL^B)$ 的平衡半素数）。即 **BV 迫使补偿集合模仿 Goldbach 对的局部结构**。
**推论 C2**（允许额外删除非 Goldbach 素数 $D_x$）：只需 $\sum_A\tau^*\approx\sum_{D_x}\tau^*$（剖面平衡），但此后每个余类 $(q,a)$ 仍须逐类匹配 $A(q,a)\approx D(q,a)$，其中 $D_G(q,a)$ 的误差项就是"单个 $N$ 的 Goldbach 素数对在进程中的分布"——未知；能否用设计（差异论式选取 $A$）逐类追踪真实 $D_G$ 计数，开放。

**朴素交换（§3）的失败**：其 $N-m\equiv$ 保留端 $(\bmod Q_i)$，对 $q\nmid Q_i$ 无约束，$\sum_A\tau^*\approx|A|\sum_{q\le R,q\nmid Q_i}1/\varphi(q)\asymp|A|\log R\asymp N/\log N$，BV 只在节省 $\le\log x$ 时可能成立。[数值见 §7；渐近为梗概]
**对照**：SP-18 的 $\{0,2\}$ 重数补偿发生在 $G_N$ 内部，带号和恒为 0（数值 sgnN≈0），所以 SP-18 能过 BV（Hoeffding）而 {0,1} 不能免费过——这正是 {0,1} 公理的代价所在。

## 5. 近似 FE 层（L1′）　[纸面严格（紧窗）；一致于 $t$ 开放]

§3 构造中 $|m-d|\le Q_iT_i$，$|m^{-s}-d^{-s}|\le|s||m-d|d^{-\sigma-1}$，于是对 $\sigma\ge\delta>0$：$|C(s)|\le c|s|\sum_iQ_iT_i\,\#D_i\,B_i^{-\delta}$。$B_i$ 可任意大，故对任意 $\varepsilon,\delta,T_0$ 可使 $|C|\le\varepsilon$ 于 $\{\delta\le\sigma\le2,|t|\le T_0\}$，从而 $\Lambda_S(s)-\Lambda_S(1-s)=\Lambda_\zeta(s)(e^{C(s)}-e^{C(1-s)})$ 在 $\delta\le\sigma\le1-\delta,|t|\le T_0$ 内相对误差 $\le3\varepsilon$。代价：界随 $|t|$ 线性增长；$t\to\infty$ 一致的近似 FE 需要 $\sum_{\rm swap}d^{-1/2-it}$ 的平方根相消，未证。**有限窗口内任意精度的 FE 检验都看不出反例。**

## 6. 真 FE 层（L3）：定理 D 与边界

**定理 D**　[纸面严格，依赖两条文献结论（二手）]。设 $Z$ 是非负系数 Dirichlet 级数，$Z=\zeta\,e^{C}$，$C$ 在 $\Re s>0$ 全纯（§3 构造与 SP-18 模型都属此类）。若 $Z\in S^\#$（解析延拓、有限阶、Selberg 型 FE，任意 gamma 数据），则：
1. $Z$ 在 $0<\Re s<1$ 的零点与 $\zeta$ 相同；$\Re s=1$ 上 $Z=\zeta e^C\ne0$；由 FE，$\Re s=0$ 上只有 $O(1)$ 个 gamma 极点处零点。$S^\#$ 的 Riemann–von Mangoldt 公式 $N_F(T)=\frac{d_F}{\pi}T\log T+O(T)$ ⇒ $d_Z=1$。
2. KP 1999：$Z\in S^\#_1$ ⇒ $Z=\sum_{\chi\bmod q}P_\chi(s+i\theta)L(s+i\theta,\chi^*)$，系数 $a(n)n^{i\theta}$ 周期；$s=1$ 的极点与非负系数迫使 $\theta=0$，$a$ 以某 $M$ 为周期。
3. 对素数 $p$，$a(p)=1_{p\in P_S}$（SP-18 版为 $k_p$）。每个模 $M$ 既约类含保留素数 ⇒ 周期性使所有 $p\nmid M$ 的 $a(p)=1$ ⇒ $D\subset\{p\mid M\}$ 有限 ⇒ $r_S(N)\ge r(N)-O_M(1)$ ⇒ 反例 ⇔ Goldbach 本身失败：**塌缩 (d)**。

**度数一般情形**：KP 1999（$0<d<1$ 无）＋KP 2011 Annals（$1<d<2$ 无）＋$d=0$ 无极点 ⇒ 任何 $Z_S\in S^\#$ 若 $d<2$ 则 $d=1$ ⇒ 同上死。$d\ge2$：$S^\#_d$ 结构未知，§3 的 $E=Z_S/\zeta$ 只在 $\Re s>1/2$ 受控，$0<\Re s<1/2$ 可放额外零点，**刚性定理不覆盖**。若加 Selberg 正交猜想（SOC）且 $Z\in S$：$\sum_p|a(p)|^2/p=\log\log x+O(1)$（改动集 $\sum1/p<\infty$）⇒ 本原，$\langle Z,\zeta\rangle=1$ ⇒ $Z=\zeta$——但 $Z\in S$ 对 {0,1} 已被定理 A 更早杀死。

**6.3 对照：真 Selberg 类元素的局部障碍**　[纸面严格]。$K=\mathbb Q(\sqrt{-3})$，$\zeta_K=\zeta(s)L(s,\chi_{-3})\in S$（度 2，FE，Euler 积，Ramanujan；GRH 由 Dirichlet GRH 推出）。其 Beurling 素数（理想范数）为：$3$（一次）、$p\equiv1\ (3)$（两次）、$p^2$（$p\equiv2\ (3)$，一次）。模 3 余数分别为 0、1、1，故两范数之和 $\equiv0\pmod3$ 只有 $3+3=6$：**所有 $N\equiv0\pmod 3$、$N>6$ 有 $r_K(N)=0$**。它满足 GRH＋FE＋Euler 积，失败的是"扭曲分布同素数"：$Z_K(s,\chi_{-3})$ 在 $s=1$ 有极点（局部密度偏），奇异级数为 0。说明扭曲公理不可省，且缺它时的反例是局部障碍，不是奇偶障碍。

## 7. 数值（[swap_bv_probe.py](<../../tools/replacement/swap_bv_probe.py>)，输出 \`swap_bv_probe.out\`，两个 N 共约 1 分钟）

留出 $N=1000006,2000006$（先写死）。$Q=210$。BVd(R)$=\sum_{2\le q\le R}\max_a|\Delta(q,a)-\Delta_{\rm tot}/\varphi(q)|$（$\Delta=S-P$），sgnN(R) 为恒等式 C 左端（系统偏差），clsN$=\sum_A\tau^*$。

| N | 系统 | $r_S$ | $\|D\|$/$\|A\|$ | max$\|\pi_S-\pi\|$ | BVd(100/300/1000) | sgnN(100/1000) | clsN(100/1000) |
|---|---|---|---|---|---|---|---|
| 1000006 | P 本身 BV | 9742 | – | – | 3645/9742/26400 | – | – |
| | V0 SP-18 $\{0,2\}$ | 0 | 4871/0 | 17 | 3050/8457/21229 | 5/8 | – |
| | V1 朴素交换 | 0 | 4871/4871 | 12 | 17516/35632/61955 | 4875/8873 | 4875/8879 |
| | V2 $N-m$ 50-粗 | 0 | 4871/4871 | 33 | 5735/17381/40882 | 1651/6208 | 1651/6214 |
| | V2 $N-m$ 200-粗 | 0 | 4871/4871 | 520 | 3739/10645/32143 | 0/6652 | 0/6658 |
| | V2 $N-m$ 500-粗 | 0 | 4871/1605（3266 对找不到） | 3266 | 20025/29276/45721 | 7152/13474 | 0/2271 |
| 2000006 | P 本身 BV | 14671 | – | – | 4885/13126/35230 | – | – |
| | V1 朴素交换 | 0 | 7336/7336 | 6 | 25805/51954/89690 | 7046/12986 | 7046/12988 |
| | V2 200-粗 | 0 | 7336/7336 | 404 | 5075/13973/41044 | 0/8356 | 0/8358 |
| | V2 500-粗 | 0 | 7336/4818（2518 失败） | 2518 | 17727/27201/48562 | 6455/14779 | 0/4574 |

读法：(1) V1 的 sgnN 精确等于 clsN（$|A|=|D|$ 且 $D(q,N)=0$），与恒等式 C 一致；sgnN(1000)≈1.8$|A|$，即系统偏差 ≍ $|A|\log R$，BVd 是 P 自身 BV 和的 2.3–5 倍。(2) 把 $N-m$ 做成 $z$-粗糙恰好把系统偏差搬到 $q>z$（sgnN(100)=0 而 sgnN(1000) 仍 ≈1.1–1.4$|A|$），与推论 C1 一致。(3) $z\to\sqrt N$ 时找不到补入元（500-粗失败 34–67%），PNT 质量随之破裂：数值上看到推论 C1 的刚性。(4) SP-18 的 $\{0,2\}$ 版 sgnN≈0。注：V0 在 $N=2000006$ 时 $r_S=4$ 是 $N/2$ 为素数的边角（SP-18 要求 $4\mid N$），不影响结论。规模小，只作方向证据。

## 8. 判词

- **L0（{0,1}＋真素数子集，即 Selberg 类 Euler 积轴）：死。** 关键一步：§2 定理 A，一行计数 $r_S(N)\ge r(N)-2(\pi(N)-\pi_S(N))$；塌缩 (d)。
- **L1/L1′（Beurling 整数值 {0,1}＋全部固定扭曲零点＝Dirichlet 零点＋平方根 PNT＋CK＋紧窗近似 FE）：反例成立**，是 SP-18 的 {0,1} 升级（§3）。障碍定理（可入库）："GRH（所有固定扭曲）＋Euler 积（Beurling）＋CK＋任意有限窗 FE 检验 ⇏ 逐偶数 Goldbach"。
- **L2（BV）：部分。** 朴素交换被恒等式 C 判失败；任何 {0,1} 交换必须让补偿集合的 $N$-移位因子剖面与删除集合匹配（C1：最小删除时补入元的 $N-m$ 须是平衡半素数）。完整 BV 版可否实现＝开放，残余问题是单个 $N$ 的 Goldbach 对在进程中的分布（(d) 型），或一个组合匹配问题。
- **L3（真 FE）：** 保零点构造与一切 $d<2$ 情形**死**，原因是已知刚性定理（零点计数定度数＋KP 1999 度 1 结构定理＋KP 2011），最终塌缩 (d)；$d\ge2$ **开放**（$S^\#_d$ 无结构理论），不是可在本文集推进的方向。
- 对 SP-18 缺口的回答："真函数方程与指定局部因子"确实含信息，但它杀反例的方式是把系统钉回 $\zeta$（度 1 刚性），没有提供新的、能看见奇偶的统计量。

证据等级：定理 A、B、恒等式 C、定理 D 的第 1、3 步、§6.3 为纸面严格；定理 D 第 2 步与度数排除依赖 KP 1999/2011（文献，已刊，二手/摘要）及 $S^\#$ 的 Riemann–von Mangoldt（教科书级，未读原文行号）；§3 性质 6、§4 朴素交换的渐近为梗概；§7 为数值（N≈10⁶、2·10⁶）。
