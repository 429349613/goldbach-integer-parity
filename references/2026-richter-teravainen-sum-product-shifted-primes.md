# Sum-product patterns in the shifted primes

Florian K. Richter, Joni Teräväinen

arXiv:2610.03417v1 [math.NT], 2026-10-02（预印本，未审稿）

https://arxiv.org/abs/2610.03417

原文精读（§1–§5、§6 尾段、§7）

## 结论（原文精确核对）

- **Theorem 1.1**：移位素数集 $\mathbb{P}-1=\{p-1:p\in\mathbb{P}\}$ 包含无穷多组和积构型 $\{x,x+y,xy\}$（$x,y$ 任意大且相异）。
- **Proposition 1.2（作者自明奇偶墙）**：$\{x,y,x+y,xy\}$ 乃至 $\{x,y,xy\}\subset\mathbb{P}-1$ 在当前方法下**不可企及**，因 $\lambda(xy)=\lambda(x)\lambda(y)$ 会迫使无穷多素数满足 $\lambda(p-1)=+1$。本文恰因**不要求 $y\in\mathbb{P}-1$** 才彻底绕开奇偶障碍。
- **Theorem 1.3 & Corollary 1.4**：对任意 $k\ge 1$ 及两两不成比例的线性型 $L_j(x,y)=a_jx+b_jy$（$a_j,b_j\in\mathbb{N}$），$\mathbb{P}-1$ 含无穷多 $\{x,xy,L_1(x,y),\dots,L_k(x,y)\}$，特别地含 $\{x,x+y,\dots,x+ky,xy\}$（内含 Green–Tao 定理）。
- **Theorem 1.6（主渐近下界）**：取 $\Delta=B!$、$\mathcal{D}=p_1^D\cdots p_\ell^D$（$D=\lfloor(\log N)^\delta\rfloor$，$\ell=\lceil 30k/\delta\rceil$，$p_i\nmid Q$ 避开 Siegel 导子）、$M=\lfloor N^{3/4}\rfloor$、$w_1=\exp((\log N)^{1/4})$、$w_2=\exp(\frac12(\log N)^{1/10})$，令 $x=\Delta dm,\; y=\frac{\Delta\mathcal{D}}{d}n$，则
  $$\sum_{d\mid\mathcal{D}}\sum_{\substack{m\le M\\(m,W_1)=1}}\sum_{n\le N}\Lambda(\Delta dm+1)\Lambda(\Delta^2\mathcal{D}mn+1)\prod_{j=1}^k\Lambda\!\left(L_j\!\left(\Delta dm,\tfrac{\Delta\mathcal{D}}{d}n\right)+1\right)\gg\frac{\tau(\mathcal{D})\varphi(W_1)MN}{W_1}.$$

## 机制（四步拆解，零破奇偶组件）

1. **Step 1（§2.1, §4 — 短区间局域 Gowers 范数 $U^{2k+3}$）**：对 $(m,n)$ 做 **Cauchy–Schwarz** 直接剥离乘法项 $\Lambda(\psi_0(\mathcal{D}mn))$（仅付 $\log N$ 损失）；展开 $d_1,d_2\mid\mathcal{D}$ 后，由 $\tau(\mathcal{D})\ge(\log N)^{22k+4}$ 压掉比例对角，对非比例对 $(d_1,d_2)$ 用广义 von Neumann（Prop 4.1）归约到同伴论文 [8] 的短区间 Gowers 界 $\|\Lambda-\widetilde{\Lambda}_{W_2}\|_{U^{2k+3}(X,X+H]}\ll w_2^{-a_s}+\exp(-(\log X)^\gamma)$（Theorem 3.2，区间长 $H\asymp\mathcal{D}M\asymp N^{3/4+o(1)}\ge X^{5/8+\varepsilon}$），从而把 $k$ 个线性型换成 Siegel 模型 $\widetilde{\Lambda}_{W_2}$。
2. **Step 2（§2.2, §5 — 低水平 Bombieri–Vinogradov）**：用 Lemma 3.1 将 $\widetilde{\Lambda}_{W_2}$ 在 $L^1$ 中逼近为短 Type I 筛 $\widetilde{\Lambda}_{W_2}^{(I)}$（光滑模 $q\le w_2^{2sk}=N^{o(1)}$），展开进等差数列后用带 Siegel 修正的 BV（Lemma 3.3）把外层乘法项 $\Lambda(\Delta^2\mathcal{D}mn+1)$ 换成 $\frac{m}{\varphi(m)}\widetilde{\Lambda}_{W_1}$。所需分布水平仅为 $\frac{\log M}{\log(MN)}=\frac{3/4}{7/4}=\mathbf{3/7}<1/2$！
3. **Step 3（§2.3, §6 — 筛法基本引理 + Weil 特征和界）**：用 Weil 界（Prop 2.8）去掉 Siegel 特征修正，用筛法基本引理（Prop 2.7）将 $n$-和化为奇异级数 $\mathfrak{S}(m,d)$。
4. **Step 4（§2.4, §7 — Siegel–Walfisz / Landau–Page）**：对光滑模 $\Delta dr\le w_0=\exp((\log N)^{1/3})$ 的单线性型 $\Lambda(\Delta dm+1)$ 给出渐近主项。

## 对我们的意义

把该构型搬到固定偶数反射集 $A_N=\{N-p:p<N\}$ 时出现五重精确封死：
1. **模 2 局部死锁（纸面严格）**：对任意偶数 $N>8$，若 $p_1,p_2,p_3$ 皆奇素数，则 $x=N-p_1$ 奇、$x+y=N-p_2$ 奇 $\Rightarrow y$ 偶 $\Rightarrow xy$ 偶 $\Rightarrow p_3=N-xy$ 偶，矛盾！故字面构型 $\{x,x+y,xy\}\subset A_N$ 仅剩 $p_3=2,\; xy=N-2$ 的至多 $\tau(N-2)$ 个退化三元组（而 $\mathbb{P}-1$ 全在 $0\bmod 2$ 下封闭）。
2. **$\Delta$-伸缩构型逐位盲（纸面严格）**：即便改写为模 2 可容许构型 $\{x,x+2y,xy\}\subset A_N$（对应 Thm 1.3 的 $L_1=x+2y$），Thm 1.6 的构造强迫每个坐标皆被固定合数因子 $\Delta$ 整除，故无一坐标为素数或 $N^{1/3}$-粗糙数，$\nu_{\mathrm{rough}},\nu_{\mathrm{rough,bal}},\mathrm{del01},\mathrm{rnd}$ 与 `true` **逐项精确相等**。
3. **无 $\Delta$ 反射和积计数不依赖 $r(N)>0$**：$xy$ 恒为合数，$(x,x+2y)$ 以 $1-O(1/\log N)$ 概率同为合数，五个零素数对对手在无限定版与 $N^{1/5}$-粗糙版（$P^-(x),P^-(xy)>N^{1/5}$）上均全面饱和甚至反超；仅当强行收紧到 $P^-(x),P^-(xy)>N^{1/3}$ 时才被迫 $x\in\mathbb{P}$（直接内嵌 $r(N)$，落入 G6 完整证书 `(d)`）。
4. **Prop 1.2 反向落空**：即便考察奇偶敏感的 $\{x,y,xy\}\subset A_N$，哥猜母对手 $\nu(p)=1+\lambda(N-p)$ 支撑在 $\lambda=+1$（乘法封闭！），反而使计数暴涨至真值的 $\approx 2\times$ 而非归零。
5. **四步工具全部奇偶盲**：短区间 $U^s$ Gowers、水平 $3/7$ 的 BV、基本引理、Siegel–Walfisz 均被 $\nu,\nu_{\mathrm{rough}},\mathrm{del01},\mathrm{rnd}$ 无差别通过。

## 我们的评估与证据等级

文献（预印本，已精读原文核心章节）；反射移植与五重封死为纸面严格＋8 模型数值核验（`n3_pascadi_sumproduct_check.py`）。

## 被引用

- [N3 报告](<../notes/methods/N3-Pascadi非阿贝尔Kloosterman放大与移位素数和积构型探索.md>)

## 变更

- 2026-12-06 N3 方向建卡（精读原文）。
