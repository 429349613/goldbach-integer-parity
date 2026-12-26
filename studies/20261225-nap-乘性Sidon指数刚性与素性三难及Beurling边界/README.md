# 乘性 Sidon 上界、七类素性见证与 Beurling L2 的适用范围

2026-12-25 · 作者：`nap` · 独立验证脚本：[verify.py](verify.py)

**2026-12-26 复核。固定偶数 $1+1$ 仍为 OPEN。** 保留乘法图上界、注明假设的筛阈值和有限反测。原文固定 $C\log N$ 下的小量推论被同文 $A_{\rm ext}$ 反驳，删点对手存在模 3 偏置。原 Theorem M 降为七条路线的分类观察。以下解析输入只在相应公式注明的范围内使用，单独的 RH、Dirichlet GRH 或移位平均均不给本题逐偶数下界。记 $L=\log N$，$N$ 为偶数，$\mathbb P$ 在计数中限于 $[2,N-1]$，$r_A(k)$ 计有序和。

本文用 `[T]` 标示给出证明的结论，`[C]` 标示有限计算，`[X]` 标示反例或障碍。带条件的数值代入只核对所列公式。

---

## 一、乘性 Sidon 上界 W2.1 与第 7 类对手 $A_{\mathrm{del}}(N)$

### 1.1 W2.1 的无条件上界与固定对数截断反例

对任意布尔子集 $A \subseteq [2, N-1]$（指示函数 $\mathbf{1}_A \in \{0, 1\}$），定义纯组合、免因数分解的**非对角乘性能量**与**乘积三元组计数**：

$$
E_\times^{\mathrm{off}}(A) := \#\bigl\{(a,b,c,d)\in A^4 : ab = cd,\; \{a,b\}\neq\{c,d\}\bigr\} = E_\times(A) - \bigl(2|A|^2 - |A|\bigr),
$$

$$
T_\times(A) := \#\bigl\{(a,b,c)\in A^3 : a\le b,\; ab = c\bigr\}.
$$

由算术基本定理，真素数集精确满足 $E_\times^{\mathrm{off}}(\mathbb{P}) = 0$ 与 $T_\times(\mathbb{P}) = 0$。

**定理 W2.1（乘法图上界）**。设 $A\subseteq[2,N-1]$，$E_\times^{\rm off}(A)\le E$ 且所有 $a\in A$ 均有 $P^-(a)>y\ge2$。则

$$
|A \setminus \mathbb{P}| \;\ll\; \frac{N}{y \log N} + N^{3/4} + N^{1/2}(\log N)^{3/4} E^{1/4}.
$$

若 $y/L\to\infty$（例如 $y=L^2$）、$E=o(N^2/L^{11})$ 且 $|A|=\pi(N)+o(N/L^2)$，三项均为 $o(N/L^2)$，从而

$$
|A \triangle \mathbb{P}| = o\!\left(\frac{N}{(\log N)^2}\right) \;\Longrightarrow\; \bigl|r_A(N) - r_{\mathbb{P}}(N)\bigr| \le 2\,|A \triangle \mathbb{P}| = o\!\left(\frac{N}{(\log N)^2}\right).
$$

**证明。** 将 $C=A\setminus\mathbb P$ 依最大素因子是否大于 $\sqrt N$ 分为 $C_1,C_2$。先记二分图两侧点数为 $U,V$，边数为 $e$，矩形数为 $T$。令 $S$ 为左侧有序异点对的共邻数之和。右侧度数的平方和给 $e^2/V-e\le S$。共邻数 $h$ 满足 $\sum h(h-1)=4T$，故由 Cauchy 得 $S\ll U^2+U\sqrt T$，于是 $e\ll V+U\sqrt V+\sqrt{UV}T^{1/4}$。空图直接成立。

1. **大素因子合数 $C_1$**：每个 $c \in C_1$ 唯一分解为 $c = mp$，其中 $p = P^+(c) \in (\sqrt{N}, N]$ 为素数且 $y < m < \sqrt{N}$。构造二分图 $H$（左部 $U = (y, \sqrt{N})$，右部 $V = \mathbb{P} \cap (\sqrt{N}, N]$，边 $(m,p) \iff mp \in A$）。$H$ 中每个 $C_4$ 环 $(m_1, p_1, m_2, p_2)$ 给出 $E_\times^{\mathrm{off}}(A)$ 中 8 个互异有序四元组 $(m_1 p_1)(m_2 p_2) = (m_1 p_2)(m_2 p_1)$。将 $U$ 分为 $J = O(\log N)$ 个二进块 $U_M = [M, 2M)$（$y/2 < M \le \sqrt{N}$），其邻域落入 $V_M = \mathbb{P} \cap (\sqrt{N}, N/M]$，满足 $|V_M| \ll \frac{N}{M \log N}$。因每条边对应规范分解，不同二进块的 $C_4$ 四元组在 $E_\times^{\mathrm{off}}(A)$ 中两两不交，故 $\sum_M T_M \le E$。由带超饱和的 Kővári–Sós–Turán 引理，
   $$
   |E(U_M, V_M)| \ll |U_M|\sqrt{|V_M|} + |V_M| + |U_M|^{1/2}|V_M|^{1/2} T_M^{1/4} \ll \sqrt{\frac{MN}{\log N}} + \frac{N}{M\log N} + \frac{N^{1/2}}{(\log N)^{1/2}} T_M^{1/4}.
   $$
   对 $J = O(\log N)$ 个块应用 $(4/3, 4)$-Hölder 不等式得 $|C_1| \ll \frac{N}{y \log N} + \frac{N^{3/4}}{\sqrt{\log N}} + N^{1/2}(\log N)^{1/4} E^{1/4}$。
2. **光滑部分 $C_2$。** 若 $c\le N^{2/3}$，取 $(1,c)$。否则若存在 $N^{1/3}<p\le\sqrt N$ 的素因子，取其中最小者与 $c/p$。其余情形按素因子升序含重数首次累乘至 $\ge N^{1/3}$，所得积至多 $N^{2/3}$，余因子也至多 $N^{2/3}$。每次按大小排序，得到唯一指定的 $c=uv$，其中 $u\le\sqrt N$ 且 $u\le v\le\min(N/u,N^{2/3})$。按 $u\in[M,2M)$ 分块。四条边的积各有指定分解，故矩形可注入有序非平凡乘法碰撞，跨块不重复，$\sum_M T_M\le E$。$M\le N^{1/3}$ 时边数为 $O(MN^{1/3}+N^{2/3}+N^{1/2}T_M^{1/4})$，较大块为 $O(\sqrt{MN}+N/M+N^{1/2}T_M^{1/4})$。几何求和及 $N^{2/3}\log N\ll N^{3/4}$ 给出前两项的界。余项用
   $$
   \sum_{j=1}^J N^{1/2} T_j^{1/4} \le N^{1/2} J^{3/4} \left(\sum_{j=1}^J T_j\right)^{1/4} \ll N^{1/2}(\log N)^{3/4} E^{1/4},
   $$
   从而 $|C_2| \ll N^{3/4} + N^{1/2}(\log N)^{3/4} E^{1/4}$。
3. **固定 $C>0$ 时的反例。** 令 $y=C\log N$，取大于 $y$ 的最小素数 $q_0$。对充分大偶数 $N$ 定义
   $$
   A_{\rm ext}(y)=\bigl((\mathbb P\cap(y,N))\setminus(\sqrt N,N/q_0]\bigr)\cup\{q_0p:\ p\in\mathbb P,\ \sqrt N<p\le N/q_0\}.
   $$
   生成元中每个被替换素数 $p$ 只在 $q_0p$ 里出现一次。比较任意两乘积中的 $p$ 次数就恢复全部替换点的重数，余下素数重数由唯一分解恢复。因此 $E_\times^{\rm off}=T_\times=0$，$P^-(a)>y$，$|A_{\rm ext}|=\pi(N)-\pi(y)$。素数定理给 $q_0\sim y$，从而
   $$
   |A_{\rm ext}\triangle\mathbb P|
   =\pi(y)+2\bigl(\pi(N/q_0)-\pi(\sqrt N)\bigr)
   \sim \frac{2}{C}\frac{N}{L^2}.
   $$
   固定 $C$ 只得 $O(N/L^2)$。此例反驳小量对称差推论，单独的 $r_A(N)$ 误差还需另证。$N=40014$ 且 $y=7,19,50$ 时插入点为 $463,224,87$。$N=40014,60666,200004$ 且 $y=\lfloor L\rfloor$ 时对称差为 $930,1161,3429$。
4. **比较结论。** 在上述 $y/L\to\infty$ 等假设下，$|\mathbb P\setminus A|=|C|+o(N/L^2)$。改变一个点影响至多两个有序和，得所述不等式。$\blacksquare$

**与既有对手的比较。** W2.1 只涉及布尔集合。下列是与 [IP-28](../../obstructions/20261225-429349613-全素数翻转替身与复合保真对权奇偶壁垒.md)、[IP-30](../../obstructions/20261225-429349613-上半区间替换替身必然三角与正交残差壁垒.md) 有关的有限对照。
- $w_-,w_+,w_{\rm evil}$ 是对权，不能直接代作布尔集合。翻转权 $f_{\rm flip}$ 在非对角真对上取 $2,0$，故 $\sum(f^2-f)=r_{\mathbb P}(N)-\mathbf1_{\mathbb P}(N/2)$。
- $f_{\rm bool}^{\rm mod\,N}$ 与 $S_\alpha$ 在表中样本均有乘积三元组和非对角碰撞。
- 上半区替换若保留下半区的素数，每个插入的无平方因子 $c=pq$ 即给出 $pq=c$。$N=40014$ 可选 $687$ 个，故 $T_\times\ge687$。对 $N=40014,60666,200004$，程序的 $P_3$ 候选仅 $279/687,405/804,1836/2547$，不足以等量替换。四环和共享因子给的是所选子集的能量下界。

### 1.2 定理 W2.2（二次乘积交精确等价）与定理 W2.3（第 7 类对手 $A_{\mathrm{del}}(N)$）`[T]`/`[X]`

- **定理 W2.2（二次乘积交等价，`[T]`）**：记 $N = 2M$。由唯一分解，素数对 $a,b \in \mathbb{P}$ 满足 $ab = M^2 - t^2$（$0 \le t \le M-2$）当且仅当 $\{a,b\} = \{M-t, M+t\}$（即 $a+b=N$），故 $r_{\mathbb{P}}(N) = \#\{(a,b) \in \mathbb{P}^2 : ab \in \{M^2 - t^2\}\}$ 且严格 `0` 交叉分解（`cross = 0`）。相反，$S_\alpha$ 与 $f_{\mathrm{bool}}^{\mathrm{mod}\,N}$ 虽然 `diag = r(N) = 0`，却泄漏大量四因子交叉分解 $(q_1q_2)(q_3q_4) = (q_1q_3)(q_2q_4) = M^2-t^2$（`cross = 172, 278` 与 `68, 72`）。
- **W2.3 的删点反测。** 从每个无序素数对中删去一端，遇到素数中点必删。记无序对个数为 $K$。所得纯素数子集 $A_{\rm del}$ 满足 $r_A(N)=T_\times=E_\times^{\rm off}=0$，二次乘积交叉项为零。当 $3\nmid N$ 时，除可能含 $3$ 的一对外，每对两端均同余 $-N\bmod 3$。模 3 非主特征变化的绝对值至少 $K-2$，$65536,131072$ 两例对任意选向都恰为 $435,749$。取 $[X,2X]$ 内同余 $1\bmod3$ 的素数配对，由固定模素数定理与鸽巢，存在无穷多 $N\equiv2\bmod3$ 有 $K\gg N/L^2$。此偏差超过任何固定 $\sqrt N L^B$，Hoeffding 只控制随机变量偏离自身期望。撤回全模非主特征保证。表中三目标均为 3 的倍数，按固定随机种子重算所有 $q\le47$ 的非主特征，含非本原特征。若真源本无表示则 $K=0$，比较结论不能产生存在性。

| 目标 $N$ | 集合 $A$ | $\lvert A\rvert$ | $r_A(N)$ | $T_\times(A)$ | $E_\times^{\mathrm{off}}(\le 10^4)$ | `QuadProd` (`diag/cross`) | $\max_{q\le 47,\chi\neq\chi_0}\lvert\Delta\chi\rvert/\sqrt{N}$ |
| ---: | :--- | ---: | ---: | ---: | ---: | :---: | :---: |
| `40014` | $\mathbb{P}$ | `4,205` | `1,374` | `0` | `0` | `687 / 0` | `0.0000` |
| `40014` | $S_\alpha$ (`Q=7`) | `4,059` | `0` | `450` | `102,264` | `0 / 172` | — |
| `40014` | $f_{\mathrm{bool}}^{\mathrm{mod}\,N}$ | `4,201` | `0` | `388` | `30,352` | `0 / 68` | — |
| `40014` | **$A_{\mathrm{del}}(N)$（第 7 对手）** | `3,518` | **`0`** | **`0`** | **`0`** | **`0 / 0`** | **`1.1786`** |
| `60666` | $\mathbb{P}$ | `6,116` | `1,608` | `0` | `0` | `804 / 0` | `0.0000` |
| `60666` | $S_\alpha$ (`Q=7`) | `5,963` | `0` | `891` | `122,928` | `0 / 278` | — |
| `60666` | **$A_{\mathrm{del}}(N)$（第 7 对手）** | `5,312` | **`0`** | **`0`** | **`0`** | **`0 / 0`** | **`1.0973`** |
| `200004` | $\mathbb{P}$ / $S_\alpha$ / **$A_{\mathrm{del}}$** | `17985 / 17801 / 15438` | `5094 / 0 / 0` | `0 / 3340 / 0` | `0 / 112204 / 0` | — | `0 / — / 1.9054` |

---

## 二、统一 $(\theta, \alpha)$ 布尔–GRH 相变与 $1/\log N$ 次弧相干墙

以下把 $r_S(N)=0$、$f=\mathbf1_S$ 及 $q\le N^\eta$ 的全部 Dirichlet 特征和与真素数相差 $O(\sqrt N L^B)$ 当作待检条件。真素数的 GRH 估计不自动转移到删点集或配对集。

### 2.1 配对密度、Selberg 估计和条件阈值

1. **配对构造。** 取 $\mathcal R_z=\{2\le m\le N-2:P^-(m)>N^\eta,\ 2m\ne N\}$。Buchstab 密度给固定 $0<\eta<1/3$ 下 $\alpha=\pi(N)/|\mathcal R_z|\sim\eta/\omega(1/\eta)$。$u\omega(u)=2$ 的首根 $u_*=3.56584662\ldots$ 给 $\alpha_*=1/u_*=0.28043831\ldots$。在 $\eta<\alpha_*$、$\alpha<1/2$ 时，对双端可用的反射对按 $(\alpha,\alpha,1-2\alpha)$ 取 $(1,0),(0,1),(0,0)$，单端可用时以概率 $\alpha$ 取该端，各对独立。精确得到 $f^2=f$、$r_S(N)=0$ 和无 $\ell\le N^\eta$ 的素数倍数。归一化循环卷积满足 $\widehat f*\widehat f=\widehat f$。特征和仍需控制粗糙集期望。近邻、三素数、四次能量与 Titchmarsh 和仅作近似比较。$50004,z=11$ 时 $r(N+2)$ 真值和样本分别为 $790,796$。
2. **Selberg 条件估计。** 令 $f=\mathbf1_{\mathbb P}-a+b$。主特征约束先界定小素因子合数的总误差。在 $\eta\in(1/3,1/2)$，若水平 $D=N^\theta$ 的一维 Selberg 上筛对删点 $a(p)$ 的反射数 $N-p$ 给出以下损失且余项一致可和，则比较式为
   $$
   r_f(N) \;\ge\; r_{\mathbb{P}}(N) - \frac{4}{\theta}\log\!\left(\frac{1-\eta}{\eta}\right)\frac{\mathfrak{S}(N)N}{L^2} - o\!\left(\frac{\mathfrak{S}(N)N}{L^2}\right).
   $$
   另假设富偶数 $r_{\mathbb P}(N)\sim\mathfrak S(N)N/L^2$。$\theta=\eta$ 时解得临界值 $0.4706201\ldots$，$\theta=1/2$ 时临界值为 $(1+e^{1/8})^{-1}=0.4687906\ldots$。只有高于相应临界且满足上述输入时才排除零表示。
3. **富双粗糙集下的条件式。** 设 $R\sim r_{\mathbb P}(N)$，$|\mathcal D_z|\sim\alpha^{-2}R$，$0\le f\le M$ 支撑于 $\mathcal R_z$。取 $s=\theta/\eta$，$C_{\rm lin}(s)=e^{-\gamma}sF(s)$。若给出反射线性上筛 $U_{\rm lin}\sim C_{\rm lin}(s)R/(\theta\alpha)$ 及相应双粗糙比较输入，所检验的必要阈值是
   $$
   M \;\ge\; \frac{2 C_{\mathrm{lin}}(s)\,\alpha^2}{2 C_{\mathrm{lin}}(s)\,\alpha - \theta} \qquad \bigl(2 C_{\mathrm{lin}}(s)\,\alpha > \theta\bigr).
   $$
   - $s\le3$ 时 $C_{\rm lin}=2$，化为 $M\ge4\alpha^2/(4\alpha-\theta)$，须 $4\alpha>\theta$。$\alpha=1$ 和 $\theta=1/4,1/2,1$ 分别给 $16/15,8/7,4/3$。当 $M=1,\theta=1/2$ 时必须有 $4\alpha(1-\alpha)\ge1/2$。因此 $\alpha>(2+\sqrt2)/4$ 位于**排除**布尔替身的一侧。代入相应渐近密度，数值边界为 $\eta=0.4572117\ldots$。
   - **对 $\theta = 1$ 且 $s = \theta/\eta > 3$ 的线性筛修正注记**：在满 EH（$\theta = 1$）下进入 $\eta < 1/3$（$3<s=u\le5$）时，$C_{\mathrm{lin}}(u) = e^{-\gamma} u F(u) = 2 + 2\int_2^{u-1}\frac{\log(v-1)}{v}\,dv > 2$（在 $u_* = 3.56585$ 处达 `2.115423`），不再等于常数 `2`。由此该条件模型的排除式 $2\alpha(1-\alpha)\,e^{-\gamma} u F(u) < 1$ 的数值根约为 $u_{\mathrm{EH,lin}} = \mathbf{3.225327\dots}$、**$\eta_{\mathrm{EH,lin}} = \mathbf{0.310046\dots}$**，与构造下界 $\alpha_* = 0.280438$ 之间仍保留小幅线性筛间隙 $[0.280438, 0.310046]$。
4. **循环性检验。** 在 $1/2<\alpha<1$ 和 $0<\theta\le1$ 下，$4\alpha>2\ge\theta(1+\alpha)$。故取 $U=2R/(\theta\alpha)$ 时 $2(1-\alpha)U>(\alpha^{-2}-1)R$。在以上单独假设的密度模型里，所需输入已超过相应非真对质量。临界数本身不能作为存在性证明。

### 2.2 次弧 $1/\log N$ 相干墙与 $L^{2k}$ 偶矩松弛 `[T]`/`[X]`

令 $S(t)=\sum_n f(n)e(nt)$，$f^2=f$ 且总量 $\sim N/L$，则 Parseval 给总能量 $\sim N/L$。若另有主弧能量 $\sim\theta N/L$ 和主弧和 $\sim\mathfrak S(N)N/L^2$，对零表示样本，次弧相干度满足

$$
\rho_{\mathfrak{m}}(f, N) := \frac{\left|\int_{\mathfrak{m}} S(\alpha)^2 e(-N\alpha)\,d\alpha\right|}{\int_{\mathfrak{m}} |S(\alpha)|^2\,d\alpha} \sim \frac{\mathfrak{S}(N)}{(1-\theta)\log N} \;\longrightarrow\; 0.
$$

仅模长偶矩不记录相位。$N=1002,2004,4002$ 的浮点 DFT 检查了 $L^4,L^6$ 的 Hölder 松弛与选定频率上的卷积，Fejér 核 $H=4$ 给出 $43,59.5,108$，尽管 $r_F(N)=0$。$N=50004,z=11$ 时 $|\Delta\chi|/(\sqrt N L)$ 在素数模二次特征上最大约 $0.0409177033$，全部非主 $q\le100$ 最大约 $0.06983546858$（$q=89$，指数 $41$ 或共轭 $47$）。

---

## 三、公开研究台问题 `L-sieve-parity-u4-beurling-capacity-obstruction`（Beurling L2 相变边界）

承接 [研究台奇偶全检与双粗层剖解](../20261225-nap-研究台奇偶全检与双粗层剖解/README.md) 与 [U4BeurlingAndDeskObstructions.lean](../../lean/nap/NapIntegerParity/U4BeurlingAndDeskObstructions.lean)。以下区分计数恒等式、条件推论和有限构造。

- **1.1 观测恒等式与半素数阴影 $M_2$ 下界。** 对任意 $0/1$ 零哥猜替换集 $S = (\mathbb{P}\setminus D)\cup A \subset [2, N-1]$（$H = \lceil r_{\mathbb{P}}(N)/2 \rceil$，$Q = \lfloor\sqrt{N-1}\rfloor$）：
  1. 取 $W_Q(m)=\sum_{d\le Q,\ \mu^2(d)=1,\ (d,m)>1}1/\varphi(d)$。平衡带 $Q/L^B<p_1\le Q,\ p_1\le p_2,\ p_1p_2<N$ 内，$W_Q(p_1p_2)\ll(1+\log(Q/p_1))/p_1$，由 $\sum_{d\le x}1/\varphi(d)\ll1+\log x$ 得到。后式由 $d/\varphi(d)=\sum_{b\mid d}\mu^2(b)/\varphi(b)$ 展开，且 $\sum_b\mu^2(b)/(b\varphi(b))<\infty$。用 $\pi(N/p_1)\ll N/(p_1 L)$，再对 $p_1$ 二进分块，得到总权 $\ll_B\sqrt N L^{B-2}(1+\log L)$。未去掉末因子。脚本在 $N=100004$ 的两个模型算到净值 $-6.25256,-1.47994$。
  2. 令 $\Delta=\mathbf1_S-\mathbf1_{\mathbb P}$、$\Delta_0=\sum\Delta$。按素因子计，$\sum_{q\le Q,\ q\ {\rm prime}}(\Delta_0-\widehat\Delta(\chi_{0,q}))=\sum_{m\in A}\omega_{\le Q}(m)-|D\cap[1,Q]|$。逐行误差粗加的预算为 $\pi(Q)\sqrt N L^{C_0}$。
  3. **半素数阴影下界**：记 $A_{\mathrm{free}} = \{m\in A : \forall q\mid m,\, q\notin D\}$、$D_{\mathrm{cov}} = \{d\in D : \exists m\in A,\, d\mid m\}$。若 $P^-(A) > Z$，则每个 $(p, d)$（$p \in (\mathbb{P}\cap[2, Z])\setminus D,\, d \in D_{\mathrm{cov}}$）给出互异缺失半素数 $pd < N$（$a_S(pd)=0$），迫使
     $$
     M_2(S; N) := \sum_{n<N} (a_S(n)-1)^2 \;\ge\; |D| + |A_{\mathrm{free}}| + |D_{\mathrm{cov}}|\cdot\bigl(\pi(Z) - |D\cap[1, Z]|\bigr).
     $$
     因此对任意参考尺度 $U$，若 $M_2(S;N)=o(U)$，必有 $|D|=o(U)$。
- **1.2 有库存条件的 $S_{\rm UF}$。** 取 $N^{1/4}\le Z<Q$，删去 $\mathbb P\cap(Q,N/Z]$，删去所有剩余真对较大端和可能的素数中点。仅当 $Z<p_1\le Q<p_2\le N/Z$、$p_1p_2<N$ 的半素数库存足够，且能选出与保留集及彼此不反射、避开中点的等量点，才得 $r_S(N)=0$ 与 $\Delta_0=0$。加入点的 $p_2$ 已删，故满足线性割。小于 $N$ 的乘积至多含一个加入点。若两种表示用了不同加入点，唯一分解迫使大素因子相同，且 $p_1p_1'p_2>Z^2\sqrt N\ge N$（$p_2>Q$ 且 $N$ 为非平方时，仍有 $p_2>\sqrt N$；偶平方时 $\sqrt N$ 合数）。因此 $a_S(n)\le1$。小于等于 $Q$ 的前缀保持。

  $N=40014,Q=200,Z=199$ 时 $(Z,Q]$ 无素数，删带后仍有真对。$2018=2\cdot1009$ 说明仅删严格大于 $N/2$ 的端点会漏中点。表中五个可行 $Z$ 分别为 $23,29,29,41,53$。四环只给 $E_\times^{\rm off}$ 下界，未给所有 $Z$ 的库存结论。
- **1.3 带总量与粗糙条件的前缀界。** 设 $Z=N^\eta$，$1/3<\eta\le1/2$，加入集 $A$ 只含满足 $P^-(a)\ge Z$ 的合数，$a_S(n)\le1$，$|\#(S\cap[1,x])-\pi(x)|\le C_1x^\beta$ 对 $x\le N/Z$ 和 $x=N$ 均成立，$0<\beta<1$。因 $Z^3>N$，加入点皆为半素数且大于 $N/Z$。每点至少有一素因子 $d\in D$，否则产生两种分解。$Z\le x\le N/Z$ 上 $|D\cap[1,x]|\le C_1x^\beta$。对 $\sum_{d\in D,\ Z\le d<N/Z}\pi(N/d)$ 用 $\log(N/d)\ge\eta\log N$ 及分部求和，再用总量界，得
  $$
  |A| \;\ll\; \frac{C_1}{1-\beta}\,\frac{N^{1 - \eta(1-\beta)}}{\log N}, \qquad |D| \;\ll\; \frac{C_1}{1-\beta}\,\frac{N^{1 - \eta(1-\beta)}}{\log N} + C_1 N^\beta.
  $$
  取 $\beta=1/2+\varepsilon$、$Z=\sqrt N/L^B$，固定 $B\ge0$ 且 $0<\varepsilon<1/2$，得 $|A|,|D|\ll_{\varepsilon,B,C_1}N^{3/4+\varepsilon}$。仅保留前缀与唯一分解时，取 $S=\mathbb P\cap[2,\lfloor N/Z\rfloor]$ 即有零前缀误差和零表示，仍可删去 $\asymp N/L$ 个素数。$N=65536,Z=84$ 时删去 $6405$ 个。

| 目标 $N$ (`Q, H`) | 模型 | $r_S(N)$ | $\|D\|/\|A\|$ | $W_{Q,\mathrm{net}}$ | $\chi_0$-def | $M_2(S;N)$ | `< N` 碰撞 | `prefErr(Q)` | $E_\times^{\mathrm{off}}(<N^2)$ 下界 |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `40014` (`200, 687`) | `BAL_HI` / **`S_UF`** | `0 / 0` | `687/687` / `850/850` | `+5.42 / +23.52` | `+934 / +850` | `1,773 / 12,455` | `1,086 /` **`0`** | `0 /` **`0`** | `— / 269,152` |
| `50004` (`223, 693`) | `BAL_HI` / **`S_UF`** | `0 / 0` | `693/693` / `861/861` | `+2.00 / +12.90` | `+929 / +861` | `1,719 / 15,268` | `1,026 /` **`0`** | `0 /` **`0`** | `— / 361,368` |
| `60666` (`246, 804`) | `BAL_HI` / **`S_UF`** | `0 / 0` | `804/804` / `1002/1002` | `+1.88 / +14.22` | `+1098 / +1002` | `1,961 / 18,726` | `1,157 /` **`0`** | `0 /` **`0`** | `— / 492,624` |
| `100004` (`316, 627`) | `BAL_HI` / **`S_UF`** | `0 / 0` | `627/627` / `894/894` | **`-6.25 / -1.48`** | `+882 / +894` | `1,327 / 29,112` | `700 /` **`0`** | `0 /` **`0`** | `— / 638,128` |
| `200004` (`447, 2547`) | `BAL_HI` / **`S_UF`** | `0 / 0` | `2547/2547` / `2883/2883` | `+11.57 / +29.29` | `+3434 / +2883` | `6,458 / 57,471` | `3,911 /` **`0`** | `0 /` **`0`** | `— / 4,071,720` |
| `200004` (`447, 2547`) | **`A_del^hi`（第 7 对手）** | **`0`** | `2547 / 0` | `-16413.7279` (`W_Q=0`) | **`0`** | **`2,547 = H`** | **`0`** | **`0`** | **`0`** |

---

## 四、七条非分解素性见证的有限对照

保留原路线名称和历史判定。表内样本均按各自支撑计算。解析尺度、普遍分布和外部定理输入须另证，有限检查不覆盖这些推广。

| # | 路线与登记号 | 历史判定 | 保留范围 | 反例或限制 |
| :-: | :--- | :--- | :--- | :--- |
| **1** | **Kronecker–Hurwitz 类数与 Gauss 属论 2-进赋值** $D(t)=-4(M^2-t^2)$ | `KILLED_WITH_LESSON` | 类数闭式在 $M=1,\ldots,16$ 和五目标有理复算一致，Rédei 预测匹配 234 个无序素数对 | $N=400$ 检出 0/28 个有序对，$N=4002$ 有 170 个非互素或含平方因子的泄漏，对照 52 个真命中。另有 90 个 Hecke 测试。 |
| **2** | **权一 $S_3$ 水平 23 Artin 尖点形式** $f_{23}(z)=\eta(z)\eta(23z)$ (`g-s3-artin-value-filter`) | `KILLED_WITH_LESSON` | 双重核验至 $20004$。$23\mid N$ 时单位限制卷积由模 23 平方类相反而消失。$S_3$ 模型矩 $\mathbb E_j[F_{S_3}]=9-3^j$ 在 $1\le j\le4$ 复核。无平方因子且与 23 互素时模 3 指示式 $\mathbf1_{a\equiv2(3)}=J_{-23}(1-\mu)/2$ 核对 11657 项 | 完整平方系数在 $46,4002$ 为 $1,-3$。$H_{S_3}$ 在 $20004$ 的真源、$w_-$、翻转、布尔读数为 $97,0,99,50$。解析输入另见 [IP-27](../20261225-nap-B22分离短因子与广义奇偶障碍/README.md)。 |
| **3** | **反射底 Artin 乘法阶隙** $\rho_{-N}, \rho_{-N^2}$ (`g-reflection-artin-order-gap`) | `KILLED_WITH_LESSON` | 三目标的无平方因子 $1/2$ 与 $1/4$ 阶隙测试通过 | 素数幂处不能套用。$200004$ 双侧样本命中 $0/792$，所测 $\ell=2$ 截断放过半素数样本。 |
| **4** | **分裂/非分裂双环面 Fermat–Lucas** $W_{\mathrm{FL}}^{(N)}$ (`g-torus-orthogonal-fermat-lucas`) | `PROVED_TOOL`（定理 A/B）/ `KILLED`（`1+1`） | 三目标所测双环面条件无合数泄漏，另核 `SV-44` 的强 MR 例 | 素数对权可直接消掉信号。$N\equiv2,3\bmod5$ 时不可能两端都在 $\{2,3\}\bmod5$。半素数与粗糙合数的渐近上界需另证。 |
| **5** | **二元二次范数差** $\Phi_D = r_D - \frac{1}{4}r_D^2$ (`g-normform-quad-annihilator`) | `KILLED_WITH_LESSON` | 取 $D=-4$，无平方奇数 $m>1$ 有 $\Phi_D=\tfrac12r_D-\tfrac14\sum_{d_1d_2=m,\ d_1,d_2>1}r_D(d_1)r_D(d_2)$。程序复算 24585 项 | 含 $d_i=1$ 会多出两端。$w_-,w_{\rm evil}$ 在样本 $u=4$ 时为零，$u=5$ 时非正。 |
| **6** | **模 3 算术导数与三阶特征** $f_{1,2}^{(3)}$ (`g-arith-deriv-order3-prime-identity`) | `KILLED_WITH_LESSON` | $X_N^{(4)}$ 浮点恒等式误差小于 $10^{-13}$ | $N=40014$ 有 $\lvert S_T\rvert/M>1/2$，$w_-$ 对照为 1。保留有限反例，不据此推出 Halász 渐近余项。 |
| **7** | **联合乘积 Euler 与双环面见证** $W_{\mathrm{Euler}}^{(a)}(t), W_{\mathrm{JointFL}}(t)$ on $Q(t)=M^2-t^2$ | `KILLED_WITH_LESSON` | 在所测互素非对角对上核对联合 Korselt 条件 $L_c\mid(N-c-1)$。$200004$ 恰一端素数的基 2 命中共 254 个，全底为 132 个。按合数 $\Omega=2,3,4$ 分为 $70/136,52/104,10/14$ | 三目标所测联合双环面无 PS 或 SS 泄漏。对称锚定在非对角真对两端合计时保翻转值。零频小的数值没有给出全部频率上的质量分布。 |

### 原 Theorem M 的保留范围

七条路线中出现三种障碍。此分类没有穷尽一般非分解见证。

1. **单侧翻转。** 对称核在每个非对角素数对上合并两端，翻转前权重 $1+1$，翻转后 $2+0$，故该部分精确保持。任意单侧核可只选被删端的反射。$N=2018$ 取 $\Phi_N=\mathbf1_{\{1009\}}$，锚定真值为 $1$，翻转后为 $0$，仅支撑素数中点的对称核也如此。配对布尔集的生存率仅作样本读数。
2. **合数泄漏。** 设 $r=r_{\mathbb P}(N)>0$。若对权有界、在所有真对上消失，且合数项绝对总量为 $o(r)$，则加权后也是 $o(r)$。只有逐项为零等更强条件才给恒零，带号总和小也不足以控制重加权。指数模数傅里叶截断与固定导子粗糙截断需按具体见证分别估计。
3. **比较与存在性。** W2.1 在加强截断、总量和能量条件下给比较界。若真素数本无表示，纯删点操作可以不删任何点。粗糙条件另需去掉小素数，取 $y=L^2$ 的代价仍是 $o(N/L^2)$。比较式单独不排除这一情形。

---

## 五、离线复核与关联文档

本目录运行 `python -I -B -X utf8 verify.py` 可重算表中有限样本和阈值。60 秒预算按进程 CPU 时间计，另报墙钟耗时。另见[自足反测](../../certificates/finite/rigidity/README.md)。

- 配套 Lean 4.36.0 形式化（含 `U4BeurlingAndDeskObstructions.lean` 18 条定理及总计 117 条标准公理定理）：[lean/nap/README.md](../../lean/nap/README.md)
- 主攻线四与未认领 A 层奇偶壁垒总收束卡：[20261225-nap-主攻线四与未认领A层奇偶壁垒总收束.md](../../obstructions/20261225-nap-主攻线四与未认领A层奇偶壁垒总收束.md)
- 前序对抗壁垒参考：[IP-28](../../obstructions/20261225-429349613-全素数翻转替身与复合保真对权奇偶壁垒.md) · [IP-29](../../obstructions/20261225-429349613-乘性圆扭转与光滑商扩展图及Frey计数壁垒.md) · [IP-30](../../obstructions/20261225-429349613-上半区间替换替身必然三角与正交残差壁垒.md)

> 后续删点阈值见 `SV-85` 与 `IP-36`，需沿用各自的分布和观测假设。单独的零表示条件允许逐对删一端，不能推出固定正比例删点。
