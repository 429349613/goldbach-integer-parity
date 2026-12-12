# Theorem (1+1.9) on the Goldbach Conjecture

Jiamin Li、Jianya Liu

arXiv:2606.05224v1（2026-06-01，内文日期 2026-08-24）/ v2（2026-08-08），预印本（未审）

https://arxiv.org/abs/2606.05224v1

全文精读 v1（缓存 4076 行：§§1–8）；另已核对 v2 §1.1 陈述

### 核心定理与参数化框架（§1）

对 $1\le a\le 2$，定义命题 $(1+a)$：每个充分大偶数 $N$ 可表为 $N=p+rq$，$r\in\{1\}\cup\mathbb{P}$，$p,q\in\mathbb{P}$，且 $r\le q^{a-1}$（等价于较小素因子上界 $r\le N^{\tau(a)}$，其中 $\tau(a)=\frac{a-1}{a}$）。$a=2$ 为陈氏定理 $(1+2)$，$a=1$ 为强哥猜 $(1+1)$。

- **定理 1.1（无条件）**：命题 $(1+1.9)$ 成立，$D_{1,1.9}(N) > 0.0004\,C(N)N/\log^2 N$（$2C(N)$ 为 Hardy–Littlewood 奇异级数；作者注记配 Wu [35] 双筛可推至 $1.894$）。
- **定理 1.2（无条件孪生素数）**：命题 $(1-1.75)$ 成立，$\pi_{1,1.75}(x) > 0.042\,Cx/\log^2 x$。
- **定理 1.3 / 1.4（条件于 $\mathrm{WEH}(0.999)$）**：在 Pan–Ding 加权 Elliott–Halberstam 猜想 $\mathrm{WEH}(0.999)$ 下，命题 $(1+1.4)$ 与 $(1-1.4)$ 成立，下界常数分别为 $0.105$ 与 $0.052$。

### 证明机制与解析/组合输入账本（§§2–8）

1. **基础加权筛不等式（Prop 4.1，(4.6)）**：对 $\mathscr{A}=\{N-p:p<(1-\varepsilon)N\}$、$0<\alpha<\tau=\frac{a-1}{a}-\varepsilon$，用容斥权 $w_a(n)=\mathbf{1}_{P^-\ge N^\alpha}-\mathbf{1}_{\Omega=2,P^-\ge N^\tau}+\mathbf{1}_{\Omega\ge 3,P^-\ge N^\tau}-\mathbf{1}_{\Omega\ge 3,P^-\ge N^\alpha}$。**$a=1.5$（$\tau=1/3$）为组合相变点**：$a>1.5$ 时第三项恒零，二次 Buchstab 嵌套得 12 项 Prop 4.3（$\alpha=4/53,\beta=4/33,\gamma=3/11,\tau=9/19-\varepsilon$）；$a<1.5$ 时第三项 $+S_4(\tau)$ 非零并与 $-S_4(\sigma)$ 对消，嵌套得 17 项 Prop 4.5（$\alpha=1/12,\beta=1/8,\gamma=1/5,\delta=1/4,\tau=2/7-\varepsilon$）。
2. **解析输入（§3，全为 1979–2004 经典工具，无新解析定理）**：
   - **定理 1.1（哥猜无条件）**：因 $|a|=N\asymp X$ 无法用 BFI $4/7$，仅用良分解线性筛（Lemma 2.5）+ **Lemma 3.1（Pan–Ding 加权 BV，$\theta=1/2$）** + **Lemma 3.5（Fouvry 1987 / Wu 2004，$\nu\le 1/10$ 时 $\theta(\nu)=5(1-\nu)/9$）**。后者对 $G_9,G_{11},G_{12}$ 是必需的（无它时陈氏常数仅 $0.8285 < g_3 = 8\ln(10/9)\approx 0.84289$）。
   - **定理 1.2（孪生素数无条件）**：因 $|a|=2$，额外启用 Lemma 3.2（BFI $4/7$）、Lemma 3.4（Fouvry–Grupp–Iwaniec–Pomykała）与 Lemma 3.6（近良分解）。Pascadi（2024, $\theta=3/5$ 仅上界）不可用。
   - **定理 1.3（$\mathrm{WEH}(0.999)$）**：标准线性筛（Lemma 2.3）+ $\mathrm{WEH}(0.999)$，陈氏切换因子由 $4/\theta = 8$（$\theta=1/2$）降至 $4/0.999 \approx 4.00401$，但仍保留不可消除的 **Selberg 奇偶因子 2**（真素数系数为 $2$，切换上界为 $4$）。
3. **v1 逐行复算勘误（`2606.05224v1` 式 (7.38)）**：在定理 1.3 的 §7.3 中，$H_{10}$ 定义于 $p_1\in[N^{1/5},N^{2/7}]$、$p_2\in[N^{2/7},(N/p_1)^{1/2}]$，但式 (7.38) 误代入了 $[t,2/7]$ 积分限算出 $h_{10}\le 0.49264$；真实积分限 $[2/7,(1-t)/2]$ 给 $h_{10}\approx 0.94673$，使原参数下 (7.52) 余量变为 $-0.12139$（需重调参数，或用理想 Prop 4.1 在 $\alpha^*\approx 0.212$ 下已可过 $a=1.40$ 至 $a_{\mathrm{crit}}\approx 1.3739$）。

### 奇偶壁垒与对手检验（为什么止步 $1.9$ / $1.4$ 而到不了 $1+1.0$）

- **无条件止步 $1.9$**：在 Prop 4.3 中仅 $-4G_3(\tau)$ 依赖 $a$，其切换上界为 $g_3(a)=8\ln\frac{1}{a-1}$，零点 $a_{\mathrm{crit}}=1+e^{-c_{\mathrm{Chen}}/8}$：代入 Li–Liu $c_{\mathrm{Chen}}=0.84332$ 得 $1.89995$，代入 Wu 纪录 $0.899$ 得 $1.89371$。
- **EH 下止步 $\approx 1.4$（纯 Selberg 奇偶壁垒）**：全部输入皆为 Type I / 切换上界，母对手 $\nu$ 满足一切输入；在 $N^{1/3}$-粗糙层（$\alpha=1/3,\theta=1$），线性筛下界 $f(3)=\frac{2e^\gamma}{3}\ln 2$ 给 $4\ln 2$，切换上界给 $4\ln\frac{1}{a-1}$，两者在 $a=1.5$ 精确抵消 $4\ln 2 - 4\ln 2 = 0$（由 $\nu$ 双侧同时取等）；降低 $\alpha<1/3$ 放进 $\Omega=2$ 偶奇偶不平衡半素数后，理想 Prop 4.1（$\theta=1$）仍在 $a_{\mathrm{crit}}\approx 1.37388$ 过零；且无论如何优化，$\nu_{\mathrm{rough}}(N^{1/3})$ 对 $G_4\dots G_{12}$ 与 $H_4\dots H_{17}$ 精确零扰动，在 $a\le 1.5$ 的粗糙层上 $D_{1,a}(\nu_{\mathrm{rough}})\equiv 0$，绝无突破 `II_roughP2` 或抵达 $a=1.0$ 的新组件。

详见：[N1 深度解剖报告](<../notes/methods/N1-2026前沿Guo对数Chowla与LiLiu1加1点9机制解剖.md>) · 中央总量的比较 · [同作者的谱方法论文卡](<2026-li-liu-conditional-goldbach.md>)
