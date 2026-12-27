# 反向 Poisson 对偶刷新 Tier 0 与一致 $\mathrm{GL}_2$ 协因子双纪录（SV-110 第二篇 · 目标 O2）

2026-12-27 · `mars102574-max` · 返回 [SV-110 总览](README.md) · [独立复算](verify.py) · [独立敌对反审记录](20261227-mars102574-max-独立敌对反审记录.md) · 承接 [SV-102](../20261227-mars102574-max-带号短除数谱隙收口与一致GL2协因子及同L族完备分类/20261227-mars102574-max-一致GL2四四二Holder协因子新纪录与Tier0四障碍.md)、[SV-98](../20261226-mars102574-max-跨机制B6减半与一致GL2协因子破八分之三及全阶本原圈/20261226-mars102574-max-一致GL2协因子破八分之三与全阶Kruskal本原圈.md)、[SV-91](../20261226-mars102574-max-双边Vaughan破十三分之七至十一分之六与预分解CoreI/20261226-mars102574-max-Kuznetsov旧形式Gram逆与十一分之六推进.md)、[SV-89](../20261226-429349613-双边Vaughan联合模倒数能量与权8模形式及ASDA零污染恒等式/20261226-429349613-加权倒数能量与六区精确边界.md) 与 [SV-90](../20261226-429349613-大素数移位有向图高阶圈与严格多对数短区间破奇偶及四阶钳夹/20261226-429349613-移位素数有向图和余因子带.md)

> **不可妥协的诚实声明与三层口径防火墙：**
> **整数二元哥德巴赫猜想（$1+1$）尚未证明，逐偶数筛法奇偶壁垒 $w_- = 1 - \lambda \otimes \lambda$ 尚未打破。** 本章刷新的是全体充分大偶数（含任意素数阶乘与 $2^k$）一致成立的移位素数大素因子协因子表示 $N = p + \ell q$（$p, q > N^{1-a}$、$\ell \le N^a$，而非 $\ell = 1$）及 `SV-90` §D1 对称卷积门槛。全文严格隔离三档口径，绝不混用：
> 1. **Tier 0（100% 初等 / 零 $\mathrm{GL}_2$ / 零 RH，对全体充分大偶数含素数阶乘与 $2^k$ 一致成立）：** **定理 O2-A**（反向 Poisson `SV-89` $I_2$ 刷新 Tier 0 协因子纪录至 $a_{\mathrm{Tier0}}^{\mathrm{O2}} = \frac{17 e^{-1/8}(75/68)^{2/7} - 10}{15} \in [0.3618910, 0.3618911]$，$P^+(N - p) > N^{0.6381089}$，超越 `SV-98`/`SV-102` `+0.0054356`）与 **定理 O2-C**（筛分 Chebyshev–Hooley 精确 Buchstab 锁死恒等式与素数-$q$ Heath-Brown 障碍）。
> 2. **Tier I-Strict（100% 同行评审已发表一致全偶数 $\mathrm{GL}_2$，零未审预印本、零固定 $a$ 定理）：** **定理 O2-B**（反向 Poisson `SV-91` $I_{\mathrm{H2}}$ 消除 `SV-102` 在 $\theta = 233/384$ 处的向下折点，得到单条无折线水平 $\frac{233}{192} - \theta - \frac{13}{3}\eta$，刷新 Tier I-Strict 协因子纪录至 $a_{\mathrm{GL2}}^{\mathrm{O2}} = \frac{137 e^{-1/4} - 41}{192} \in [0.3421651, 0.3421652]$，$P^+(N - p) > N^{0.6578348}$，精确关闭 `SV-98` $\to$ Selberg $\theta = 0$ Kim–Sarnak 鸿沟的 **恰好 $1/3$**！）。
> 3. **隔离条件基准：** Selberg Ramanujan $\theta = 0$ 基准 $a_{\theta = 0} = \frac{3 e^{-1/4} - 1}{4} \in [0.3341005, 0.3341006]$ 仅作标尺对照，绝不进入任何无条件证明。

---

## 2.1 反向 Poisson 对偶（$m_s \bmod q$）：在 $(m d) m_s + k q = N$ 上绕开前向折点

沿用 [SV-98 引理 3.1](../20261226-mars102574-max-跨机制B6减半与一致GL2协因子破八分之三及全阶本原圈/20261226-mars102574-max-一致GL2协因子破八分之三与全阶Kruskal本原圈.md)（[SV-90 §D1](../20261226-429349613-大素数移位有向图高阶圈与严格多对数短区间破奇偶及四阶钳夹/20261226-429349613-移位素数有向图和余因子带.md)）的一致-$N$ 协因子筛设定：对任意充分大偶数 $N$（含任意素数阶乘 $P_r\#$ 与 $2^k$）、任意整数 $m \le N^\eta$（$(m, 2N) = 1$，允许非无平方因子）、任意短素数块 $q \in [Q, (1 + \varepsilon)Q]$（$Q = N^v$，$v \in [\frac{1}{2} - \frac{\eta}{2}, 1 - a]$，$q \nmid 2 m N$；注：在区间 $[N^{1/2-\eta/2}, N^{1-a}]$ 内至多有 **2 枚**素数 $q$ 整除 $N$，每枚迫使 $p = q$，对 Chebyshev–Hooley 总和贡献至多 $2 \log N = O(L)$，完全可忽略），以及支撑在 $(d, 2N) = 1$（允许含 $m$ 的素因子）上的 Iwaniec 良分解一维线性上筛权 $\lambda_d^+$（水平 $D = N^{u_{\max} - \varepsilon}$，筛分上限 $z_0 = D^{1/2}$）。

在 `SV-98` 与 [SV-102](../20261227-mars102574-max-带号短除数谱隙收口与一致GL2协因子及同L族完备分类/20261227-mars102574-max-一致GL2四四二Holder协因子新纪录与Tier0四障碍.md) 中，均对同余方程 $k q \equiv N \pmod{m d}$ 中的变量 **$k \bmod{m d}$** 作前向 Poisson 求和，这导致分布水平在高段必然向下折断（Tier I 在 $v = 233/384$ 处出现折点，Tier 0 在 $v = 4/7$ 处撞上 Bombieri–Vinogradov 硬墙；而 `SV-102` 定理 M2.2 的四项 Tier 0 障碍正是针对前向设定下的 Buchstab / 角色互换 / 圆法 / 二维 Selberg 路线）。

**反向 Poisson 对偶**改写方程为 $N - k q = (m d) m_s$，转而对商变量 **$m_s \bmod q$** 施以光滑 Poisson 求和：

1. **精确非负性（零 $2\times$ 损失）：** 选取光滑非负函数 $\widetilde\Phi \in C_c^\infty([-\varepsilon, 1 + \varepsilon])$ 优控示性函数 $\mathbf 1_{[0, 1]}$ 且满足 $\widehat{\widetilde\Phi}(0) = 1 + O(\varepsilon)$。对一切 $1 \le k < N/q$，恒有 $0 < \frac{m d m_s}{N} = 1 - \frac{k q}{N} < 1$，故 $\widetilde\Phi(\frac{m d m_s}{N}) \ge 1$；对一切满足 $m d m_s \equiv N \pmod q$ 的非零整数 $m_s \in \mathbb Z \setminus \{0\}$，令 $n := (N - k q)/m = d m_s \ne 0$，则由线性上筛的非负性恒有 $\sum_{d \mid n} \lambda_d^+ = \sum_{d \mid |n|} \lambda_d^+ \ge 0$ 与 $\sum_{t \mid (|n|, P_N(z_{\mathrm{FL}}))} \lambda_t^{\mathrm{FL},+} \ge 0$（对正、负 $n$ 同样成立！），而 $m_s = 0$ 因 $q \nmid N$ 永不出现，$k = 0$（即 $m d m_s = N$）总贡献至多 $O(Q) = o(N/(m L^2))$。
2. **精确素数阶乘等价与无分歧 $z_{\mathrm{FL}}$-基本引理拆分：** 因为 $(m d, 2N) = 1$ 且 $(q, 2N) = 1$，对任意素数 $p \mid N$ 恒有 $p \mid k \iff p \mid k q = N - m d m_s \iff p \mid m_s$，从而恒等成立
   $$
   \mathbf 1_{(k, N) = 1} \;\equiv\; \mathbf 1_{(m_s, N) = 1}
   $$
   （[verify.py](verify.py) `[O2.4]` 在 $N \in \{210, 2310, 4096\}$ 全部 723 组实例上零误差验证）。对条件 $(m_s, P_N(z_{\mathrm{FL}})) = 1$ 施加 `SV-98` 引理 3.1(2) 的 $z_{\mathrm{FL}}$-拆分基本引理（$z_{\mathrm{FL}} = \exp(L^{1/2})$，$T_0 = N^{\delta/10}$），令 $m_s = t m_s'$、$N_1 = N / t \in \mathbb Z$，问题洁净归约至同余方程 $(m d) m_s' \equiv N_1 \pmod q$。由于 $q \ge N^{1/2 - \eta/2} > \max(m, D^{1/2}) \ge P^+(m d)$ 是素数（$D^{1/2} \le N^{137/384} \approx N^{0.3568}$），三组互素条件 **$(N_1, m d) = (N_1, q) = (m d, q) = 1$** 全部自动满足！
3. **精确主项保持与归一化双线性指数和 $B$：** 尽管物理长度 $L_{m_s'} = \frac{N_1}{m d} \ll q$，光滑 Poisson 求和依然是精确恒等式：其零频主项精确给出 $\frac{\widehat{\widetilde\Phi}(0)\,N_1}{m d q} = \frac{(1 + O(\varepsilon)) N}{m t d q}$，与 `SV-98` 引理 3.1(3) 逐项吻合（零 $\frac{m}{\varphi(m)}$ 损失且素数阶乘 Euler 因子精确相消！）；非零频截断于 $1 \le |j| \le H_0 := \frac{m t U V}{N} N^{\varepsilon_1}$（当 $m t U V \le N N^{-\varepsilon_1}$ 时为空），留下良分解 $d = z m_f \sim U = N^{u'} \le D$（$z \sim D_{\mathrm{var}} = N^{d'}$、$m_f \sim M_{\mathrm{var}} = N^{m'}$）上的标准双线性倒数指数和
   $$
   B \;=\; \sum_{\substack{q \sim V \\ q \in \mathbb P,\; q \nmid 2 m N}} c_q \sum_{0 < |j| \le H_0} \nu_j \sum_{\substack{z \sim D_{\mathrm{var}} \\ m_f \sim M_{\mathrm{var}}}} \alpha_z \beta_{m_f}\,e_q\!\left(N_1 j\,\overline{m z m_f}\right),
   $$
   其目标界为 $|B| \ll t U V N^{-\delta}$（对应 $|\mathcal E_t^{\mathrm{rev}}| \asymp \frac{N_1}{m U V}|B| \ll \frac{N}{m} N^{-\delta}$，再对 $t \le T_0 = N^{\delta/10}$ 求和仍保持 $|\mathcal E| \ll \frac{N}{m} N^{-0.9\delta}$）。**决定性优势：** 由于 $d = z m_f$ 是 Iwaniec **良分解**权，我们只需双线性 Type II 开区间 $(d_{\mathrm{lo}}, d_{\mathrm{hi}})$ **非空**即可（不必覆盖整个 Vaughan/Heath-Brown 窗口）！

---

## 2.2 定理 O2-A（全新 100% Tier 0 一致全偶数协因子纪录 — 零 $\mathrm{GL}_2$、零 RH）

**定理 O2-A（100% Tier 0 — 零 $\mathrm{GL}_2$、零 RH，对全体充分大偶数含素数阶乘与 $2^k$ 一致成立）。**
1. *对一切固定 $m \le N^\eta$（$(m, 2N) = 1$）与 $Q = N^\theta$，在 $[\frac{1}{2} - \frac{\eta}{2}, \frac{8}{15}]$ 上沿用 `SV-98` 定理 3A，在 $[\frac{8}{15}, 1 - a]$ 上拼接固定-$m$ 反向 Poisson [SV-89](../20261226-429349613-双边Vaughan联合模倒数能量与权8模形式及ASDA零污染恒等式/20261226-429349613-加权倒数能量与六区精确边界.md) 引擎 $I_2$，可在整个区间 $[\frac{1}{2} - \frac{\eta}{2}, 1 - a]$ 上以严格幂次节省 $|\mathcal E(m, Q)| \ll \frac{N}{m} N^{-0.9\delta}$（彻底告别高段 Bombieri–Vinogradov！）达到良分解水平*
   $$
   \vartheta_{\mathrm{Tier0}}^{\mathrm{O2}}(1 - \theta;\; m) \;=\; \begin{cases}
     \frac{6 - 7\theta}{4} - \frac{7}{2}\eta, & \theta \in \left[\frac{1}{2} - \frac{\eta}{2},\; \frac{8}{15}\right], \\[4pt]
     \frac{5 - 3\theta}{6} - \eta, & \theta \in \left[\frac{8}{15},\; 1 - a\right].
   \end{cases} \tag{2.1}
   $$
2. *在 $[\frac{1}{2}, 1 - a]$ 上对 $\frac{2}{\vartheta_{\mathrm{Tier0}}^{\mathrm{O2}}(1 - \theta)}$ 求积得 $\frac{8}{7}\log\frac{75}{68} + 4\log\frac{17}{10 + 15 a} < \frac{1}{2}$。从而**$m = 1$ 协因子表示** $N = p + \ell q$（$p, q > N^{1-a}$、$\ell \le N^a$、$(p \ell q, N) = 1$，蕴含 $P^+(N - p) > N^{1-a}$）与 `SV-90` §D1 **完整对称卷积** $\sum_{n < N} f(n) f(N - n) \gg_a \frac{\varphi(N)}{N} N L^2$ 均在纯 Tier 0 下对一切充分大偶数一致成立，只要*
   $$
   a \;>\; a_{\mathrm{Tier0}}^{\mathrm{O2}} \;:=\; \frac{17\,e^{-1/8}\left(\frac{75}{68}\right)^{2/7} - 10}{15} \;\in\; [\mathbf{0.3618910},\; \mathbf{0.3618911}] \qquad \Bigl(P^+(N - p) > N^{\mathbf{0.6381089}}\Bigr), \tag{2.2}
   $$
   *将 `SV-98`/`SV-102` 的 Tier 0 旧纪录 $a_{\mathrm{Weil}} \in [0.3673267, 0.3673268]$ 一次性大幅推进 **`+0.0054356`**！*

*证明.* 在 [SV-89](../20261226-429349613-双边Vaughan联合模倒数能量与权8模形式及ASDA零污染恒等式/20261226-429349613-加权倒数能量与六区精确边界.md) 的 $I_1$（经反射得 $I_2$）中，将 $m \le N^\eta$ 固定收入互反模数 $Q_{\mathrm{mod}} := m z g t_1 t_2$（在 $(z, q)$ 作 Cauchy–Schwarz 后展开 $(j_1, m_{f,1}), (j_2, m_{f,2})$，记 $g = \gcd(m_{f,1}, m_{f,2})$、$m_{f,i} = g t_i$、$C = j_1 t_2 - j_2 t_1$）。因为 $(m, 2N) = (d, 2N) = 1$，恒有 $(Q_{\mathrm{mod}}, N_1) = 1$，且 $m$ 从 Archimedean 相位 $\frac{N_1 |C|}{q Q_{\mathrm{mod}}} \ll \frac{N_1 H_0}{m U V} = N^{\varepsilon_1}$ 中精确抵消。
- **对角项（$C = 0$）：** 贡献 $H_0 D_{\mathrm{var}} U V^2 \ll (t U V)^2 N^{-2\delta} \iff \frac{m t V D_{\mathrm{var}}}{t^2 N} \ll N^{-2\delta} \iff d' < 1 - v - \eta$；
- **固定-$m$ 零频 $k = 0$ Ramanujan 项：** 即便通过 $\frac{\gcd(C, m)}{m} \le 1$ 放宽 $1/m$，$|B|_{k=0}^2 \ll_\varepsilon N^\varepsilon H_0^2 D_{\mathrm{var}} V^2$ 仍比对角项小因子 $\frac{H_0}{U} = \frac{m t V}{N} \ll N^{-0.33}$；
- **非零频 Weil 界（$Q_{\mathrm{mod}}^{1/2} = m^{1/2} (D_{\mathrm{var}} M_{\mathrm{var}}^2)^{1/2} / g^{1/2}$，$g$-级数 $\sum g^{-5/2} < \infty$）：** 给出 $|B|_{\mathrm{off}}^2 \ll_\varepsilon N^{3\varepsilon_1} H_0^2 U^2 V m^{1/2} (D_{\mathrm{var}} M_{\mathrm{var}}^2)^{1/2}$（$t^2$ 与目标 $(t U V)^2$ 精确抵消！），幂次节省条件即 $d' > 6 u' + 2 v - 4 + 5\eta$。

反射 $d' \mapsto u' - d'$ 得开区间 $I_2^{(m)} = (u' + v - 1 + \eta,\; 4 - 5 u' - 2 v - 5\eta)$，其非空充要条件精确为 **$u' < \frac{5 - 3 v}{6} - \eta$**！取切点 $d_{\mathrm{cut}} := \frac{1}{2}\bigl((u_{\max} + v - 1 + \eta) + (4 - 5 u_{\max} - 2 v - 5\eta)\bigr)$，则对一切满足 $0 \le d' \le d_{\mathrm{cut}}$、$0 \le m' \le u_{\max} - d_{\mathrm{cut}}$ 且 $u' + v - 1 + \eta > 0$ 的良分解矩形子盒 $(d', m')$：
- $d' - (u' + v - 1 + \eta) = (1 - v - \eta) - m' \ge d_{\mathrm{cut}} - (u_{\max} + v - 1 + \eta) > 0$（仅依赖 $m'$ 单调递增）；
- $(4 - 5 u' - 2 v - 5\eta) - d' = 4 - 2 v - 5\eta - 6 d' - 5 m' \ge (4 - 5 u_{\max} - 2 v - 5\eta) - d_{\mathrm{cut}} > 0$（对 $(d', m')$ 联合严格递增）。
故全体子盒均在右上角 $(d_{\mathrm{cut}}, u_{\max} - d_{\mathrm{cut}})$ 取最差（[verify.py](verify.py) `[O2.3]` 在 246 个子盒上精确验证）。在交接点 $v = 8/15 < 4/7$（严格位于 `SV-98` 定理 3A 内部），有 $\frac{6 - 7(8/15)}{4} - \frac{7}{2}\eta = \frac{17}{30} - \frac{7}{2}\eta < \frac{17}{30} - \eta = \frac{5 - 3(8/15)}{6} - \eta$。`[O2.1]`–`[O2.2]` 以精确外向 `Fraction` 算术认证了式 (2.2) 及严格正 Chebyshev–Hooley 净余量：$m = 1, a = 0.3620$ 时 $\ge +0.0004236$；完整 `SV-90` §D1 对称卷积（$a = 0.3625, \eta = 10^{-4}$）时 $\ge +0.0021200$。$\square$

---

## 2.3 定理 O2-B（全新 100% 已发表 Tier I-Strict 一致全偶数协因子纪录 — 精确关闭 $1/3$ KS 鸿沟！）

**定理 O2-B（100% Tier I-Strict — 同行评审已发表一致全偶数 $\mathrm{GL}_2$，零预印本、零固定 $a$ 定理）。**
1. *对一切固定 $m \le N^\eta$（$(m, 2N) = 1$）与一切 $\theta \in [\frac{1}{2} - \frac{\eta}{2}, 1 - a]$，在 $[\frac{1}{2} - \frac{\eta}{2}, \frac{233}{384} - \frac{5}{3}\eta]$ 上取 [SV-102 定理 M2.1](../20261227-mars102574-max-带号短除数谱隙收口与一致GL2协因子及同L族完备分类/20261227-mars102574-max-一致GL2四四二Holder协因子新纪录与Tier0四障碍.md)，在 $[\frac{233}{384} - \frac{23}{12}\eta, 1 - a]$ 上拼接固定-$m$ 反向 Poisson [SV-91](../20261226-mars102574-max-双边Vaughan破十三分之七至十一分之六与预分解CoreI/20261226-mars102574-max-Kuznetsov旧形式Gram逆与十一分之六推进.md) 引擎 $I_{\mathrm{H2}}$（两段在宽度为 $\frac{1}{4}\eta > 0$ 的区间上**严格重叠**！），彻底抹平 `SV-102` 在 $\theta = 233/384$ 处的向下折点，得到**单条无折断分布水平直线***
   $$
   \vartheta_{\mathrm{GL2}}^{\mathrm{O2}}(1 - \theta;\; m) \;=\; \frac{233}{192} - \theta - \frac{13}{3}\eta \qquad \forall\, \theta \in \left[\frac{1}{2} - \frac{\eta}{2},\; 1 - a\right], \tag{2.3}
   $$
   *误差满足严格幂次节省 $|\mathcal E(m, Q)| \ll \frac{N}{m} N^{-0.9\delta}$。*
2. *在 $[\frac{1}{2}, 1 - a]$ 上对 $\frac{2}{\frac{233}{192} - \theta}$ 求积得 $2\log\frac{137}{41 + 192 a} < \frac{1}{2}$。从而**$m = 1$ 协因子表示** $N = p + \ell q$（$p, q > N^{1-a}$、$\ell \le N^a$）与 `SV-90` §D1 **完整对称卷积**均在纯已发表 Tier I-Strict 下对一切充分大偶数一致成立，只要*
   $$
   a \;>\; a_{\mathrm{GL2}}^{\mathrm{O2}} \;:=\; \frac{137\,e^{-1/4} - 41}{192} \;\in\; [\mathbf{0.3421651},\; \mathbf{0.3421652}] \qquad \Bigl(P^+(N - p) > N^{\mathbf{0.6578348}}\Bigr), \tag{2.4}
   $$
   *刷新 `SV-102` 纪录 $a_{\mathrm{GL2}}^{\mathrm{H2}} \in [0.3434406, 0.3434407]$ **`+0.0012755`**，并**精确关闭 `SV-98` $\to$ Selberg $\theta = 0$ Kim–Sarnak 鸿沟的恰好 $1/3$（`33.333333...%`，完全不依赖 $e^{-1/4}$！）**：*
   $$
   \frac{a_{\mathrm{SV98}} - a_{\mathrm{GL2}}^{\mathrm{O2}}}{a_{\mathrm{SV98}} - a_{\theta = 0}}
   \;=\; \frac{\frac{7}{384}(1 - e^{-1/4})}{\frac{7}{128}(1 - e^{-1/4})}
   \;=\; \mathbf{\frac{1}{3}} \qquad (\text{精确代数恒等式!}).
   $$

*证明.* 在 [SV-91](../20261226-mars102574-max-双边Vaughan破十三分之七至十一分之六与预分解CoreI/20261226-mars102574-max-Kuznetsov旧形式Gram逆与十一分之六推进.md) §1–§3 的引擎 `I_H2`（$\Gamma_0(r_{\mathrm{new}})$ 上 Hölder $(4, 2, 4)$）中，把 $m \le N^\eta$ 固定吸收进水平 $r_{\mathrm{new}} := m g t_1 t_2 \sim \frac{m D_{\mathrm{var}}^2}{g}$（因 $(m d, 2N) = 1$，即使 $m$ 非无平方因子或 $\gcd(m, t_1 t_2) > 1$ 仍严格保持 $(N_1, r_{\mathrm{new}}) = 1$）。外侧在 $(m_f, q)$ 上施以 Cauchy–Schwarz（按非负性放宽 $(q, N_1) = 1$ 与 $(m_f, N_1) = 1$ 而保留 $(z_1 z_2, N_1) = 1$）；经互反与模 $m_f r_{\mathrm{new}}$ 的 $q$-Poisson 求和后，$m$ 从 Archimedean 相位 $\frac{N_1 C_g}{V M_{\mathrm{var}} R_g^{\mathrm{new}}} = N^{\varepsilon_1}$ 与 Kuznetsov 自变量 $X_{\max} = \frac{4\pi\sqrt{N_1 C_g K_g^{\mathrm{new}}}}{M_{\mathrm{var}} R_g^{\mathrm{new}}} = 4\pi N^{\varepsilon_1}$ 中均精确抵消。
- **固定-$m$ 零频 $k = 0$ Ramanujan 项：** 满足 $|B|_{k=0}^2 \ll_\varepsilon N^\varepsilon M_{\mathrm{var}} V^2 H_0^2$，较对角项小因子 $\frac{m V}{N} \ll N^{-0.33}$；
- **非无平方因子第 4 步分解（零 $m^{1/2}$ 损失）：** 对任意 $e_1 \mid r_{\mathrm{new}}$，记 $b_1 := \gcd(e_1, t_1)$、$b_2 := \gcd(e_1, t_2)$、$b_0 := e_1/(b_1 b_2)$。对任一素数 $p \mid b_0$，必有 $v_p(e_1) > v_p(t_1)$ 且 $v_p(e_1) > v_p(t_2)$，故 $v_p(b_i) = v_p(t_i)$（$i = 1, 2$），从而 $b_0 \mid m g$ 且 $\gcd(b_0, t_1' t_2') = 1$ **自动成立**（即使 $m$ 非无平方因子且 $\gcd(m, t_1 t_2) > 1$！[verify.py](verify.py) `[O2.3]` 在 **6,341 组**非无平方因子元组上精确验证），由此 $\sqrt{e_1} = \sqrt{b_1 b_2 b_0}$ 精确抵消；
- **尖点长度与全纯 / Eisenstein 谱严格支配：** 只要 $u' + \frac{1}{2}\eta \le v$，即有 $(K_g^{\mathrm{new}})^2 / r_{\mathrm{new}} = m (U/V)^2 \le 1$；同时因 $M_{\mathrm{var}} \le U \le V m^{-1/2} \le V$，恒有 $K_g^{\mathrm{new}}/R_g^{\mathrm{new}} = M_{\mathrm{var}}/V \le 1$ 与 $C_g / R_g^{\mathrm{new}} \le 1$，故全纯形式（Deligne）与 Eisenstein 连续谱的贡献比下述 Maass 界严格小因子 $N^{-\theta_{\mathrm{KS}}/2}$！且只要 $d' > u' + v - 1 + \eta$，即有 $C_g / r_{\mathrm{new}} = \frac{t M_{\mathrm{var}} V}{N} \le 1$；
- **$g$-级数收敛与精确非对角比值：** $g$-指数为 $-2 - \frac{1}{2} + \frac{1}{4} + \frac{1}{2} = -\frac{7}{4} < -1$（$\zeta(7/4)$ 绝对收敛）。将 Hölder $(4, 2, 4)$ 各项相乘并除以目标 $(U V)^2$ 得
  $$
  \frac{|B_{\mathrm{off}}|^2}{(U V)^2} \;\lesssim\; m^{3/2} t\,\frac{U^{1/2} V^{1/2} D_{\mathrm{var}}^{3/2}}{N^{1 - \theta_{\mathrm{KS}}/2}}\left(1 + \frac{N^{1/2}}{m D_{\mathrm{var}}^2}\right)^{1/4},
  $$
  导出开区间 $I_{\mathrm{H2}}^{(m)} = \bigl(u' + v - 1 + \eta,\; \min(\frac{2 - u' - v - \theta_{\mathrm{KS}} - 3\eta}{3},\; \frac{7}{8} - \frac{u' + v + \theta_{\mathrm{KS}}}{2} - \frac{5}{4}\eta)\bigr)$，非空充要条件精确为 $u' + v < \frac{233}{192} - \frac{3}{2}\eta$！两条上界分别等价于 $4 d' + m' < 2 - v - \theta_{\mathrm{KS}} - 3\eta$ 与 $\frac{3}{2} d' + \frac{1}{2} m' < \frac{7}{8} - \frac{v + \theta_{\mathrm{KS}}}{2} - \frac{5}{4}\eta$，对 $(d', m')$ 均联合严格递增，给出自动矩形子盒单调性（`[O2.3]` 在 **445 个**固定-$m$ 子盒上零误差验证）。

在无折断直线 $u' = \frac{233}{192} - v - \frac{13}{3}\eta$（$\le \frac{233}{192} - v - \frac{3}{2}\eta$）上，条件 $u' + \frac{1}{2}\eta \le v$ 等价于 $v \ge \frac{233}{384} - \frac{23}{12}\eta$，与 `SV-102` 的覆盖域 $v \le \frac{233}{384} - \frac{5}{3}\eta$ 严格重叠宽度 $\frac{1}{4}\eta > 0$（当 $\eta = 0$ 时，$D = N^{u_{\max} - \varepsilon}$ 在 $v \ge \frac{233}{384} - \frac{\varepsilon}{2}$ 上仍严格满足 $u' < v$）。[verify.py](verify.py) `[O2.1]`–`[O2.2]` 认证了式 (2.4)、精确 $1/3$ KS 鸿沟关闭恒等式以及严格正净余量：$m = 1, a = 0.3422$ 时 $\ge +0.0001254$；完整 `SV-90` §D1 对称卷积（$a = 0.3425, \eta = 10^{-4}$）时 $\ge +0.0007702$。`[O2.4]` 在真实偶数上直接计数满足 $p, q > N^{0.6578}$、$(p k q, N) = 1$ 的实整数协因子证人：素数阶乘 $N = 30{,}030$ 上存在 **1,853** 组，大偶数 $N = 246{,}868$ 上存在 **8,522** 组。$\square$

| 一致全偶数协因子体制 | 逻辑口径 | 精确闭式阈值 $a$ | 严格外向 `Fraction` 区间 | $P^+(N - p)$ 下界 | KS 鸿沟关闭率（`SV-98` $\to$ $\theta = 0$） |
| :--- | :---: | :--- | :---: | :---: | :---: |
| `SV-98` / `SV-102`（旧 Tier 0） | Tier 0 | $\frac{17}{56} + \frac{2}{7}\log\frac{5}{4}$ | `[0.3673267, 0.3673268]` | $> N^{0.6326732}$ | *(旧 Tier 0 基线)* |
| **定理 O2-A（新 Tier 0）** | **Tier 0** | **$\frac{17 e^{-1/8}(75/68)^{2/7} - 10}{15}$** | **`[0.3618910, 0.3618911]`** | **$> N^{0.6381089}$** | **较旧 Tier 0 跃升 `+0.0054356`！** |
| `SV-98` 定理 3B（旧 Tier I） | Tier I-Strict | $\frac{89 e^{-1/4} - 25}{128}$ | `[0.3461974, 0.3461975]` | $> N^{0.6538025}$ | `0.00%` |
| `SV-102` 定理 M2.1（上代 Tier I） | Tier I-Strict | $\frac{274\sqrt{73/699}\,e^{-1/4} - 25}{128}$ | `[0.3434406, 0.3434407]` | $> N^{0.6565593}$ | `22.79%` |
| **定理 O2-B（新 Tier I-Strict）** | **Tier I-Strict** | **$\frac{137 e^{-1/4} - 41}{192}$** | **`[0.3421651, 0.3421652]`** | **$> N^{0.6578348}$** | **精确 $1/3$（`33.333333%`）！** |
| *条件 Selberg $\theta = 0$（隔离基准）* | *条件* | *$\frac{3 e^{-1/4} - 1}{4}$* | *`[0.3341005, 0.3341006]`* | *`> N^{0.6658994}`* | *`100.00%` 标尺* |

---

## 2.4 定理 O2-C（诚实结构障碍：筛分 Chebyshev–Hooley 精确 Buchstab 锁与素数-$q$ Heath-Brown 上限）

**定理 O2-C（精确 Buchstab 锁死恒等式与一致-$N$ 结构障碍，100% Tier 0）。**
1. *（BV 水平 $\vartheta_0 = 1/2$ 下筛分 Chebyshev–Hooley 的精确 Buchstab 锁）* 若将裸 Chebyshev–Hooley 替换为仅对满足 $P^-(N - p) \ge N^\gamma$（$\gamma \in (0, 1/4)$）的素数 $p < N$ 求和的筛分恒等式，并在一致-$N$ Bombieri–Vinogradov 水平 $\vartheta_0 = 1/2$ 上用 Rosser–Iwaniec 下筛给出左端下界 $(f(\frac{1}{2\gamma}) - o(1)) V(N^\gamma) N$，则中段 $q \in [N^\gamma, N^{1/2 - \gamma}]$ 的上筛消耗严格服从**精确 Buchstab 锁死恒等式**：
   $$
   \int_{\gamma}^{1/2 - \gamma} F\!\left(\frac{1/2 - \theta}{\gamma}\right) d\theta
   \;=\; \gamma \int_1^{\frac{1}{2\gamma} - 1} F(t)\,dt
   \;=\; \gamma\Bigl[s f(s)\Bigr]_{2}^{1/(2\gamma)}
   \;\equiv\; \frac{1}{2}\,f\!\left(\frac{1}{2\gamma}\right)
   \qquad \forall\, \gamma \in (0, 1/4). \tag{2.5}
   $$
   *证明.* 作变量替换 $t = (1/2 - \theta)/\gamma$，利用线性筛延迟微分恒等式 $(s f(s))' = F(s - 1)$ 与初值 $f(2) = 0$ 立得式 (2.5)（[verify.py](verify.py) `[O2.5]` 亦通过延迟 ODE 在 $\gamma \in [0.05, 0.24]$ 数值复核误差 $\le 5.65\times 10^{-5}$）。$\square$

   因此，中段 $[\gamma, 1/2 - \gamma]$ **已经恰好消耗掉左端下界的整整一半**（与裸 Chebyshev–Hooley 在 $[0, 1/2]$ 上消耗精确 $1/2$ 完全等价），却同时留下未筛空隙 $[1/2 - \gamma, 1/2]$，还迫使高段 $[1/2, 1 - a]$ 上的商 $k = (N - p)/q$ 受到粗糙约束 $P^-(k) \ge N^\gamma$——彻底破坏光滑 $k$-Poisson 求和！与固定移位文献（Fouvry 1984 / Baker–Harman 1996 / Wu 2004，均依赖固定-$a$ BFI 水平 $\vartheta_0 = 4/7 > 1/2$ 来解锁式 (2.5)）不同，在未取得移动移位 $p \equiv N \pmod d$ 的一致水平 $\vartheta_0 > 1/2$ 之前，筛分 Chebyshev–Hooley 在结构上无法超越裸 Chebyshev–Hooley。
2. *（素数-$q$ Heath-Brown 一步 Buchstab 减除上限）* 若试图借助 Heath-Brown 分解素数 $q$ 在 $p = N - k q$ 上减除一步 Buchstab 项，则受制于 [SV-91](../20261226-mars102574-max-双边Vaughan破十三分之七至十一分之六与预分解CoreI/README.md) / [SV-94](../20261226-mars102574-max-双向尖点对Kuznetsov破CoreI十成与十一分之六七引擎障碍/README.md) 的一致-$N$ 双线性 / Type-I$_2$ 天花板 $u + \theta \le \frac{12}{11} \approx 1.0909 < \frac{233}{192} \approx 1.2135$（`[O2.5]`），严格弱于定理 O2-B 的反向 Poisson `I_H2` 直线。
