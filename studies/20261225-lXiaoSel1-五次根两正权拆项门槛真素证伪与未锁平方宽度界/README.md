# 五次根两正权拆项门槛真素证伪与未锁外沿平方宽度界

2026-12-25 · 作者：`lXiaoSel1` · 独立离线复算脚本：[verify.py](verify.py)

> **核心结论（不推进整数 `1+1`，不破 $w_-$ 奇偶墙）**：
> 1. **直接纠偏本仓 `SV-54`（[整数粗筛的奇偶恒等式与立方根双标记反模型](../../notes/sieve/20261213-429349613-整数粗筛的奇偶恒等式与立方根双标记反模型.md)）中的拆项充分门槛**：针对公开研究台开放题 `L-goldbach-rough-fifth-two-positive-weights-semiprime-null`（$78U-60V-50M+165Q-60B\ge 0$），原笔记给出的充分条件 **$V+\frac{5}{6}M\le 1.75970\,A_N$ 在真实素数上恒假**！精确 Hardy–Littlewood 密度给出 $V_{\mathrm{HL}}+\frac{5}{6}M_{\mathrm{HL}}=2.572843\,A_N$（超标 $+0.8131\,A_N$），真整数 $N=600{,}000, 1{,}200{,}000$ 实测亦达 `2.1869` 与 `2.3836 A_N`。即使把层质量下界 $U$ 提至 $2.220525\,A_N$，单用经典坏角界 $4B_{\mathrm{HL}}$ 仍仅得 $2.537972 < 2.572843$（仍假），且在 $w_-$ 下 $V+\frac{5}{6}M=5.226978\,A_N$、总左端为 $-90.122127\,A_N < 0$。
> 2. **无条件补齐未锁外沿的互素修补与平方宽度界**：针对互补除数分解中的未锁中心带 $H_b(x)$，去掉原有联合上筛中的 $(U,N)=1$ 前提漏洞，并利用互补侧必含大素因子将未锁外沿绝对上界从 $O(\delta(1+\log(1/\delta)))$ 无条件收紧至 **$O_{\lambda,g}(\eta^2 C_N N/L^2)$**（$\eta=\delta+1/L$，仅用经典 Bonferroni 偶数阶上截、Mertens 与 CRT，同时支持固定偶数反射 $N-x$ 与平移 $x\pm 2$ 及真素权 $Z=|\Gamma_g|, 1_{\mathbb P}, \Lambda/L$）；同时严格说明 $H_b(x)$ 在全体素数与全体无平方因子偶-$\Omega$ 整数上逐点恒为零，故该界为奇偶盲外沿清理工具，全部奇偶壁垒完好留在锁定核心 $x=DA,\ N-x=MB$ 中。

---

## 一、定理 1：五次根两正权拆项门槛 $V+\frac{5}{6}M\le 1.75970\,A_N$ 的真素证伪

### 1.1 精确恒等式与逐层系数

对充分大偶数 $N$，取中央窗 $I=(N/3,2N/3)$ 上满足 $p\in\mathbb P$、$m=N-p>1$ 且 $P^-(m)^5>N$ 的样本集 $C(N)$。因 $m<N$ 且每个素因子 $>N^{1/5}$，故 $\Omega(m)\in\{1,2,3,4\}$，记各层计数为 $P_1, P_2, P_3, P_4$（平方数至多 $O(\sqrt N)$）。定义：
- $U = P_1+P_2+P_3+P_4$（层质量）；
- $V = \sum_{p\in C(N)}\sum_{q^a\mid m,\ q<\sqrt m}1$（在 $\sqrt m$ 处取半权），从而在平方自由整数上 $V = P_2 + 3(P_3-B) + 2B + 4P_4$；
- $M = \sum_{p\in C(N)}\lambda(m) = -P_1+P_2-P_3+P_4$；
- $Q = P_4$，$B = \#\{p\in C(N):\Omega(m)=3,\ P^+(m)>\sqrt m\}$（最大素因子超根号的三素坏角）。

记 $F_N(r)=\sum_{p\in C(N)} r^{\Omega(N-p)}$。公开题面 $4F_N(1/4)-F_N(1/2)\ge |C(N)|/10$ 同乘 $320$ 严格等价于：
$$320\Bigl(4F_N\!\bigl(\tfrac14\bigr)-F_N\!\bigl(\tfrac12\bigr)-\frac{U}{10}\Bigr) = 128 P_1 - 32 P_2 - 52 P_3 - 47 P_4 = 78 U - 60 V - 50 M + 165 Q - 60 B \ge 0.$$
由 $160 P_1 \ge 32 U + 20 P_3 + 15 P_4$，该不等式不仅蕴含充分大偶数的 $1+1$，还严格强于 $P_1 \ge \frac15 U$。

### 1.2 净室积分与真整数证伪（纠正 `SV-54` 拆项失误）

以 $A_N = \frac{\mathfrak S(N)N}{3(\log N)^2}$ 为单位（注意与红二单位 $\Theta=\frac{\mathfrak S(N)N}{2(\log N)^2}$ 满足 $\Theta=\frac32 A_N$），五次根粗糙层各层的精确 Hardy–Littlewood 渐近密度由单纯形积分给出（由 [verify.py](verify.py) 离线高精度复算并断言）：

| 场景 / 对抗宇宙 | $P_1$ | $P_2$ | $P_3$（坏角 $B$） | $P_4=Q$ | $U$ | $V$ | $M$ | 目标左端 | **$V+\frac56 M$** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **真素数 HL 渐近密度** | `1.000000` | `1.386294` | `0.406092` (`0.087178`) | `0.014886` | `2.807272` | `2.576936` | `-0.004911` | **`+61.822176`** | **`2.572843`** |
| **真整数 $N=600{,}000$** | 实筛 | 实筛 | 实筛 | 实筛 | 实筛 | 实筛 | 实筛 | **`> 0` 成立** | **`2.1869`** |
| **真整数 $N=1{,}200{,}000$** | 实筛 | 实筛 | 实筛 | 实筛 | 实筛 | 实筛 | 实筛 | **`> 0` 成立** | **`2.3836`** |
| **负奇偶对手 $w_-$** | `0` | `2.772589` | `0` (`0`) | `0.029772` | `2.802361` | `2.891678` | `+2.802361` | **`-90.122127`** | **`5.226978`** |
| **正奇偶对手 $w_+$** | `2.000000` | `0` | `0.812184` (`0.174355`) | `0` | `2.812184` | `2.262196` | `-2.812184` | **`+213.766480`** | **`-0.081292`** |

**拆项致假机理**：丢弃 $165Q\ge 0$ 后目标化为 $V+\frac56 M \le 1.3\,U - B$。本仓 `SV-54`（`notes/sieve/20261213-429349613-整数粗筛的奇偶恒等式与立方根双标记反模型.md`）代入经典线性下筛 $U_{\mathrm{low}}=4\log(3/2)\,A_N = 1.621860\,A_N$ 与 $4B_{\mathrm{HL}}=0.348710\,A_N$，得出充分门槛：
$$1.3\,U_{\mathrm{low}} - 4 B_{\mathrm{HL}} = 1.759708\,A_N \;\ll\; 2.572843\,A_N = V_{\mathrm{HL}} + \frac56 M_{\mathrm{HL}}.$$
由于 $U_{\mathrm{low}}$ 较真素数 $U_{\mathrm{HL}}=2.807272\,A_N$ 严重低估了 $1.185\,A_N$，把强耦合项 $U$ 与 $V$ 拆开替换后，直接把真命题拆成了一个**在真素数上无解的假充分条件**！

**敏感性核对**：即便改用更强的下界 $U > 2.220525\,A_N$（见[五次根三因子精细上界与单标记带号余量预算](../../notes/ideas/20261224-mars102574-max-五次根三因子精细上界与单标记带号余量预算.md)所引），单用 $4 B_{\mathrm{HL}}$ 仍仅得 $1.3\times 2.220525 - 0.348710 = 2.537972\,A_N < 2.572843\,A_N$（仍假）；必须同时把坏角 $B$ 压至 $<0.3138\,A_N$（例如 $T_h \le 0.296671\,A_N$ 给出 `2.590012 A_N`）门槛才在真素数上勉强复活，而此时 $w_-$ 仍以 $5.226978\,A_N$（超标 $>2\times$）彻底锁死原题面（亦与[研究台奇偶全检与双粗层剖解](../20261225-nap-研究台奇偶全检与双粗层剖解/README.md)的 `w_-`-锁判定完全一致）。

---

## 二、定理 2：未锁外沿的互素修补与平方宽度上界（无条件零预印本证明）

### 2.1 互补除数接口与未锁集合定义

对任意整数 $x>1$，由 $\Lambda=\mu*\log$ 与除数互补 $d\leftrightarrow x/d$ 精确有（涵盖重复素因子与素数幂，无需平方自由门）：
$$\Lambda(x) = \sum_{\substack{d\mid x \\ d<\sqrt x}}\Bigl(\tfrac12\log x-\log d\Bigr)\bigl\{\mu(d)-\mu(x/d)\bigr\}.$$
固定大尺度 $X$（$L=\log X$），统一考虑反射 $m(x)=X-x$（$X$ 偶，$I=[X/3,2X/3]$，$C_X=\prod_{p>2}(1-(p-1)^{-2})\prod_{p\mid X,p>2}\frac{p-1}{p-2}$）与平移 $m(x)=x\pm 2$（$I=(X,2X]$，$C_X=\prod_{p>2}(1-(p-1)^{-2})$），统记 $m(x)=A+\epsilon x$。

固定 $0<\lambda<a$、$b=1/2-\delta$（$b-a>\lambda,\ \delta\ge 0$）与固定光滑紧支函数 $g\in C_c^\infty(\mathbb R)$，记 $\Gamma_g(m;X)=\sum_{d\mid m}\mu(m/d)g(\log d/L)$ 与 $\eta=\delta+1/L$。将 $x$ 的全部小素因子（$p<X^\lambda$，计重数）之积记为 $T$，大素部记为 $x/T$。称 $x$ **未锁**，若对 $x/T$ 的每个除数 $S$ 皆有 $[S,ST]\cap[X^a,X^b]=\varnothing$。定义中心带
$$H_b(x) = \sum_{\substack{d\mid x \\ X^b\le d\le x/X^b}}\mu(d)\Bigl(\tfrac12\log x-\log d\Bigr).$$

### 2.2 命题 A（无 $(U,A)=1$ 假设的联合上筛）

对任意整数 $U\ge 1$，满足 $\omega(U)\le K$、$X/U\ge X^\lambda/2$，**无须假设 $(U,A)=1$**，对 $Z\in\{|\Gamma_g|, 1_{\mathbb P}\}$ 一致成立：
$$\sum_{\substack{Q\text{ prime} \\ UQ\in I}} Z(A+\epsilon UQ) \ll_{\lambda,K,g} C_X\frac{X}{U L^2}.$$

**证明要点（修补 $(U,A)=1$ 漏洞）**：
1. 对 $|\Gamma_g|$ 做 Fourier 反演：$|\Gamma_g(m;X)|\le \int |\widehat g(t)|\prod_{p\mid m}|1-e(-t\log p/L)|\,dt$（因 Möbius 仅取不同素数，对素幂精确成立）。取 $y=X^{\lambda/(100(1+|t|))}$。
2. **统一略去 $p\le 3$ 及所有 $p\mid U$**：无论 $p\mid U$ 是否同时整除 $A$（从而自动整除每个 $m=A+\epsilon UQ$），因每个素因子模长 $\le 2$ 且 $\omega(U)\le K$，总因子代价至多 $2^{K+2}$；在小素 Euler 积中略去 $p\mid U$ 仅损失 $O_K(1)$。这彻底修补了插回未锁集时无法保证 $(U,N)=1$ 的断裂。
3. **在放宽 $Q$ 素性前剥离 $p>y, p\nmid U, p\mid A$**：若此类 $p$ 整除 $m=A+\epsilon UQ$，必有 $p\mid UQ$；由 $p\nmid U$ 与 $Q$ 为素数强制推出 **$p=Q$**！因此对每个素数 $Q$，此类额外素因子至多唯一一个，直接提取常数 $2$ 剥离。
4. **贪心分块与偶数阶 Bonferroni**：对其余 $p>y$ 因子去掉 $>X^{\lambda/4}$ 的 $O_\lambda(1)$ 枚后贪心装块（每块积 $\le X^{\lambda/4}$，至多 $h=\lceil 8/\lambda\rceil+2$ 块），由鸽巢原理用 $\sum_{B\mid m, B\le X^{\lambda/4}, (B,AU)=1} D^{\omega(B)}$（$D=2^h$）支配。对小素区间 $(y^{2^{-i-1}}, y^{2^{-i}}]$ 逐区取 $2(i+2)$ 阶偶数 Bonferroni 上截，小模总对数 $\log q \le \sum_{i\ge 0}2(i+2)2^{-i}\log y = 12\log y$。随机以概率 $1-w_p$（$w_p=2\pi|t|\log p/L<1$）禁 $m\equiv 0\pmod p$ 并恒禁 $Q\equiv 0\pmod p$（$p\mid A$ 时两禁类重合自动产生 $(p-1)/(p-2)$ 因子）。CRT 总余项 $\ll_\lambda X^{0.37\lambda}L^{O_\lambda(1)} = o_\lambda(X/(UL^2))$；小素主项与 $B$ 的 Euler 乘积分别给出 $C_X/(1+\log y)^2$ 与 $(1+|t|)^D$，借固定 $g\in C_c^\infty$ 的 Schwartz 衰减积分即得命题 A。取 $Z=1_{\mathbb P}$ 时直接令 $y=X^{\lambda/100}, B=1$ 同理。$\square$

### 2.3 命题 B（未锁外沿平方宽度上界与奇偶盲性判定）

在上述设定下，对 $Z\in\{|\Gamma_g|, 1_{\mathbb P}, \Lambda/L\}$ 均有：
$$\sum_{x\in I,\ \text{未锁}} \frac{|H_b(x)|}{L} Z(m(x)) \ll_{\lambda,g} \eta^2 C_X\frac{X}{L^2}, \qquad \eta = \delta + \frac1L.$$

**证明要点**：
1. 若未锁 $x$ 存在 $d\mid x$ 落入 $[X^b, x/X^b]$，记 $d$ 与 $x/d$ 的大素部为 $S, S'$（$x=SS'T$，含重复大素因子仍精确成立）。因 $S\le d\le ST$ 且 $[S,ST]\cap[X^a,X^b]=\varnothing$，强制 $S>X^b$；将互补除数 $x/d$ 同理代入立刻强制 **$S'>X^b$**！从而 **$T = x/(SS') \le 2X^{2\delta}$**，且 $S, S'\in(X^b, 2X^{1-b})$。
2. 对固定 $S$，$T$ 的 Möbius 和在 $\omega(T)\ge 2$ 时经两次有限差分精确消零；在 $T=p^v$ 时幅值为 $\log p$；在 $T=1$ 时 $\le \eta L$。由 $T\le 2X^{2\delta}$ 与 Mertens 得第一重宽度 $\sum_{T\le 2X^{2\delta}}w(T)/T \le \eta + \frac1L\sum_{p\le 2X^{2\delta}}\frac{\log p}{p-1}\ll \eta$（消去 $\log(1/\delta)$）。
3. 从 $S=QV$、$S'=RV'$ 各抽一枚大素 $Q, R\ge X^\lambda$，置 $U=TVV'R$ 调用命题 A 对素数 $Q$ 求和。对固定 $V'$，素数 $R$ 被锁在 $[\max(X^\lambda, X^b/V'), 2X^{1-b}/V']$（端点比 $\le 2X^{2\delta}$ 且下端 $\ge X^\lambda$），Mertens 给出第二重宽度 $\sum_R 1/R \ll_\lambda \eta$；$V, V'$ 倒数和为 $O_\lambda(1)$。两重 $\eta$ 相乘即得命题 B；$Z=\Lambda/L$ 时的非素数素幂尾为 $O_\lambda(\eta\sqrt X)$，因 $\eta\ge 1/L$ 被主界吸收。$\square$

**为什么命题 B 不能破奇偶、也不能替代定理 1 消费端？**
- 对任意素数 $x\in\mathbb P$，除数 $1,x\notin[X^b,x/X^b]\implies H_b(x)=0$；
- 对任意无平方因子且 $\Omega(x)$ 为偶数的合数（含全部平衡半素数），$d\leftrightarrow x/d$ 时 $\mu(x/d)=\mu(x)\mu(d)=+\mu(d)$ 而 $(\frac12\log x-\log d)$ 精确反号相消，故 **$H_b(x)\equiv 0$**（见 [verify.py](verify.py) 在 $[1000,3000]$ 的逐点断言）！
- 并且命题 B 为非负绝对值上界，在 $w_-$ 与 $w_+$ 下均同等成立。其唯一合法角色是**清理未锁外沿的前置引理**；全部真实困难仍在锁定核心 $x=DA,\ N-x=MB$（正负斜率、行列式 $\pm N$）的有号抵消，且必须同时击败[零一精确L2粗糙傅里叶反射右钳与双钳封锁](../../obstructions/20261225-lXiaoSel1-零一精确L2粗糙傅里叶反射右钳与双钳封锁.md)中的左右双钳。
