# On the level of distribution of Goldbach primes and its applications

Mizuki Akeno（明野瑞希，University of Tsukuba / 筑波大学）

https://arxiv.org/abs/2606.29559

原文 HTML 全读（核对 Theorem 1.1–1.3、Theorem 2.1、Theorem 3.1、Lemma 3.12、§4 加权筛与 §5 附录阈值表）

## 结论（原文精确陈述）

1. **Theorem 1.1（几乎所有偶数上哥德巴赫素数的分布水平 $1/6$）**：任取 $\theta\in(0,1/6)$、$A>0$、$k\ge 0$ 及支于 $[\eta,1]$ 的光滑函数 $w_1,w_2$。对 $N\in(X/2,X]$ 中除至多 $O(X(\ln X)^{-A})$ 个例外整数外，均有
   $$\sum_{d\le X^\theta}\tau(d)^k \sup_{l:\,(d,l(N-l))=1} |R_{d,l}(N)| \ll \frac{X}{(\ln X)^A},$$
   其中
   $$R_{d,l}(N) = \sum_{\substack{m+n=N \\ m\equiv l\bmod d}}\Lambda(m)\Lambda(n)w_1(m/X)w_2(n/X) - \frac{\mathfrak{S}(N)}{\psi_N(d)}\sum_{m+n=N}w_1(m/X)w_2(n/X),$$
   $\psi_N(d)=d\prod_{p\mid d,\,p\mid N}(1-\frac1p)\prod_{p\mid d,\,p\nmid N}(1-\frac2p)$。关键突破在于**允许余类 $l$ 依赖 $N$**（突破 Maier–Pomerance [9] 的小常数 $c\approx 10/314\approx 0.0318$ 至 $1/6$；Tolev $D_1=X^{1/2},D_2=X^{1/3}$ 与 Matomäki $D_1=D_2=X^{1/2}$ 均要求 $l_i$ 独立于 $N$）。
2. **Theorem 3.1（广义乘积权与切换方程 $2m+n=N$）**：将第二个 $\Lambda(n)$ 替换为 $k$-重素数乘积 $\beta(n)=\sum_{n_1\cdots n_k=n,\,N_i<n_i\le N_i'}\Lambda(n_1)\cdots\Lambda(n_k)$，对 $m+n=N$ 与切换方程 $2m+n=N$（$2\nmid d$）同样给出分布水平 $\theta<1/6$（仅在除 $O(X(\ln X)^{-A})$ 个例外 $N$ 外成立）。
3. **Theorem 2.1（核心新指数和均方估计）**：对 $D\le X$ 与 $|\alpha-a/q|\le 1/q^2$，
   $$\sum_{d\sim D}\sum_{b\in\mathbb{Z}/d\mathbb{Z}}\left|\sum_n \Lambda(n)e((\alpha+b/d)n)w(n/X)\right|^2 \ll X^{2+\varepsilon}\left(\frac{D}{q}+\frac{qD}{X}+D^2 X^{-1/3}\right).$$
   在 $q\in[X^\varepsilon D, X^{1-\varepsilon}D^{-1}]$ 且 $D\le X^{1/6-\varepsilon}$ 时严格优于大筛法 $\ll X^2(\ln X)^2$；$D^2 X^{-1/3}$ 正是瓶颈 $\theta<1/6$ 的精确来源。
4. **Theorem 1.2 & Theorem 1.3（加权筛应用）**：
   - 将 Matomäki–Zúñiga-Alterman [12] 带切换的 Kuhn 加权筛从 $\mathbb{P}_3$（门槛 $0.267$）推广到 $\mathbb{P}_4$（门槛 $0.1635<1/6$，Appendix §5.2 用 FLINT/Arb 区间算术给出 $k=2,\dots,7$ 认证阈值表），证得除 $O(X(\ln X)^{-A})$ 个例外偶数外，$N=p_1+p_2$ 有解满足 $p_1-p_2+1\in\mathbb{P}_4$；
   - 配合 Richert 加权筛，证得除 $O(X(\ln X)^{-A})$ 个例外 $6\mid N$ 外，$N=p_1+p_2$ 有解满足 $2p_1p_2+1\in\mathbb{P}_{13}$。

## 机制（借了什么结构 / 关键证明瓶颈）

1. **次弧核心依赖对 $N\in(X/2,X]$ 的 Bessel 不等式平均（Lemma 3.12，式 (25)–(26)）**：先用正交性把 $\sup_l$ 化为 $\frac{1}{d}\sum_{b\bmod d}|\int_{\mathfrak{m}}S^{(1)}(\alpha+b/d)S^{(2)}(\alpha)e(-N\alpha)d\alpha|$，再用 Cauchy–Schwarz 与**对 $N$ 求和的 Bessel 不等式**消去相位 $e(-N\alpha)$：
   $$\sum_{X/2<N\le X} E_{\mathfrak{m}}(N)^2 \ll (\ln X)^3 \sum_{d\le D}\sum_{b\in(\mathbb{Z}/d\mathbb{Z})^\times}\int_{\mathfrak{m}}|S^{(1)}(\alpha+b/d)|^2|S^{(2)}(\alpha)|^2 d\alpha \ll X^{3-\varepsilon/2},$$
   随后套用 Theorem 2.1（由 Vaughan 恒等式 $U=V=X^{1/3}$＋泊松求和 Lemma 2.2＋有理逼近计数 Lemma 2.3–2.4 证得）与 Parseval $\int_{\mathbb{T}}|S^{(2)}|^2\ll X(\ln X)^{O(1)}$。
2. **主弧（Lemma 3.14–3.15）**：取主弧参数 $P=DX^\varepsilon$，利用 Choi–Kumchev [3] Dirichlet 多项式均值定理与 Maynard [14] 论证，在 $\theta\le 9/40-2\varepsilon$ 下控制主弧对 $N$ 的 $L^1$ 平均误差 $\sum_{X/2<N\le X}E_{\mathfrak{M}}(N)\ll X^2(\ln X)^{-2A}$。
3. **例外集剥离（§3.3 末）**：通过 Markov 不等式从 $\sum E_{\mathfrak{M}}$ 与 $\sum E_{\mathfrak{m}}^2$ 导出例外偶数个数 $\ll X(\ln X)^{-A}$。

## 对我们的意义（单固定偶数 $N$ 强哥猜破奇偶审视）

- **结论：对单固定偶数 $N$ 破奇偶无任何新组件**（详见 N7 报告）：
  1. **对 $N$ 的平均（Bessel 不等式）不可移除**：Theorem 1.1 的 $d=1$ 特例本身就是经典“几乎所有偶数成立的哥猜”，其例外集规模 $O(X(\ln X)^{-A})$ 远大于 $1$，对任一固定 $N$ 毫无断言能力。若试图固定单个 $N$，Lemma 3.12 的 Bessel 步立即失效，退化回二元圆法次弧墙 $\int_{\mathfrak{m}}|S^{(1)}||S^{(2)}|d\alpha \gg N\sqrt{\log N}$（已由 N6 / `DEAD-n5-n6` 封死）。
  2. **外层应用纯属筛法／陈氏几乎素数框架**：Theorem 1.2–1.3 是在几乎所有 $N$ 的哥猜集合 $\mathbb{P}\cap(N-\mathbb{P})$ 已非空的前提下，以其 $\theta<1/6$ 级 Type I 输入驱动 Kuhn/Richert 加权筛产出 $\mathbb{P}_4,\mathbb{P}_{13}$，本身完全遵守筛法奇偶律（不破奇偶）。
  3. **非循环 Type I 侧落入已有死路与第 1 档封死**：若只取单 $N$ 上不循环的 Type I 信息（素数集 $P_N$ 在 $d\le N^{1/6}$ 模余类中的分布），既完全属于线性统计量族（被 `T4Variance.lean` 的 `exists_good_orientation_log` 无条件判入 v3.0 第 1 档，并在 N7 留出集 6 个偶数含 `1024, 16384` 上被 `rnd`、`nu_rough_bal` 与 `Af/Ar` 对照组全数验证），也在 `DEAD-type1-level-up-to-eh.md` 覆盖范围内（哪怕白送到 $\theta=1/2$ 乃至 EH 亦不能破奇偶）。

## 我们的评估与证据等级

- **原文主定理、指数 $1/6$ 来源与平均型证明链**：文献（预印本未审，原文 HTML 全读核对）。
- **不可迁移至单 $N$ 破奇偶及 Type I 第 1 档归属**：纸面严格＋留出集 $N\in\{1002,1024,2310,10002,16384,30030\}$ 全对手与 T4 同步验证（`n7_beyond_endoscopy_check.py`）。

- N7-2026前沿BeyondEndoscopy固定迹轨道与哥猜分布水平探索-20261206.md

## 变更

- 2026-12-06：首次建卡（N7 方向拉取 `2606.29559v1` 原文 HTML 精读核实后撰写）。
