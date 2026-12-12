# Improved Bounds for 3-Progressions

Rushil Raghavan

arXiv:2603.27045v1 [math.NT]（2026-03-27，预印本，未审）

https://arxiv.org/abs/2603.27045

原文 HTML 全读（核对 Theorem 1.4–1.5、§2.2 证明框架、Proposition 4.2、Lemma 4.4–4.10 与 Theorem 4.9）

## 结论（原文精确陈述）

- **Theorem 1.4（整数 3-AP 密度新界）**：设 $N > 1$ 为奇数，$A \subseteq \mathbb{Z}/N\mathbb{Z}$ 不含非平凡三项等差数列 $\{a, a+d, a+2d\}$（$d \neq 0$），则存在绝对常数 $c > 0$ 使
  $$|A| \le \exp\!\left(-c\,\frac{(\log N)^{1/6}}{\log\log N}\right) N = \exp\!\left(-\log(N)^{1/6 - o(1)}\right) N.$$
  这将 Kelley–Meka（2023）的 $\exp(-\Omega((\log N)^{1/12}))N$ 与 Bloom–Sisask（2023）的 $\exp(-\Omega((\log N)^{1/9}))N$ 推进至指数 $1/6 - o(1)$（下界为 Behrend 构造 $\exp(-c(\log N)^{1/2})N$）。
- **Theorem 1.5（有限域模型）**：对素数 $q \ge 3$ 与 $N = q^n$，无非平凡 3-AP 的 $A \subseteq \mathbb{F}_q^n$ 满足 $|A| \le \exp(-\Omega((\log N)^{1/5}))N$。作者指出 $\mathbb{F}_q^n$ 与 $\mathbb{Z}/N\mathbb{Z}$ 之间指数倒数仅差 $1 + o(1)$ 而非通常的 $2$（即只损失一个对数因子），源于对 Bohr 集半径膨胀的精细控制。

## 机制（迭代 Kelley–Meka 筛分与 Bloom–Sisask 谱提升）

全文围绕 **Proposition 4.2（Bohr 集上的二选一：大量 3-AP 或密度增量）**，在规范化概率测度 $\mu_A = \frac{|G|}{|A|}\mathbf{1}_A$ 下分五步推进（§2.2, §4）：
1. **Hölder 提升与失衡（Lemma 4.4）**：在正则 Bohr 集 $B' \subseteq_{c/d} B$ 中，若 $A \subseteq B$（相对密度 $\alpha$）与 $C \subseteq B'$（相对密度 $\gamma$，对 3-AP 取 $C = 2\cdot((A+y)\cap B^2)$）既无大量 3-AP（$\langle \mu_A * \mu_A, \mu_C\rangle < \frac12 \mu(B)^{-1}$）又无直接密度增量，则必存在嵌套 Bohr 集 $B''' \subseteq_{c/d} B'' \subseteq_{c/d} B'$ 及 $p = O(\mathcal{L}(\gamma))$（其中 $\mathcal{L}(\gamma):=\log(2/\gamma)$）使
   $$\|\mu_A \circ \mu_A\|_{p(\nu)} \ge (1 + 2^{-5})\,\mu(B)^{-1}, \qquad \nu = \mu_{B''}\circ\mu_{B''} * \mu_{B'''}\circ\mu_{B'''}.$$
2. **迭代加权筛分（Lemma 4.5, 4.6, 4.8，本文核心创新）**：借 Bloom–Sisask 提示的加权筛分恒等式（Lemma 4.6）与概率型 Bohr 集分离（Lemma 4.8），将单次 sifting 迭代至多 $O(\mathcal{L}(\alpha))$ 轮（因 $\|\mu_A\circ\mu_A\|_\infty \le \alpha^{-1}$），输出嵌套 Bohr 集中的子集 $A_1 \subseteq B'$、$A_2 \subseteq B''+t$（相对密度仍保持 $\alpha^{p + O(\mathcal{L}(\alpha))}$），不仅使 $\mu_{A_1}\circ\mu_{A_2}$ 集中在水平集 $S=\{\mu_A\circ\mu_A \ge (1-2^{-10})\sigma\mu(B)^{-1}\}$ 上，还强迫**谱 Cauchy–Schwarz 平衡条件**（§2.2 式 (1)）：
   $$\langle \mu_A\circ\mu_A, \mu_{A_1}\circ\mu_{A_1}\rangle^{1/2}\langle \mu_A\circ\mu_A, \mu_{A_2}\circ\mu_{A_2}\rangle^{1/2} \le C\,\langle \mu_A\circ\mu_A, \mu_{A_1}\circ\mu_{A_2}\rangle.$$
3. **$L^\infty$ Croot–Sisask 几乎周期性（Theorem 4.9）**：构造相对稠密平移集 $X \subseteq B^7$（$|X| \ge \exp(-O(k^2\varepsilon^{-2}\mathcal{L}(\eta)\log(2K)))|B^7|$）使 $\|\mu_X^{(k)} * \mu_{-A_2} * \mu_{A_1} * \mathbf{1}_{-S} - \mu_{-A_2} * \mu_{A_1} * \mathbf{1}_{-S}\|_\infty \le \varepsilon$。
4. **Chang 引理 / Bohr 集谱提升（Lemma 4.10）**：由大谱集 $\Delta_{1/2}(X) := \{\gamma\in\widehat{G} : |\widehat{\mu_X}(\gamma)|\ge 1/2\}$ 提取新正则 Bohr 集 $B'$（秩至多 $d + O(\mathcal{L}(\alpha)^4)$，半径 $\Omega((c/2d\mathcal{L}(\alpha))^{O(\log\sigma)}\rho)$），将几乎周期平移转化为 Bohr 集卷积。
5. **密度增量迭代**：推出存在平移 $x$ 使 $|(A+x)\cap B'|/|B'| \ge \sigma\alpha$（$\sigma \in [1+2^{-12}, \alpha^{-1}]$），不断迭代至密度超 $1$ 导出矛盾。

## 对我们的意义（在二元强哥猜 $p+q=N$ 上的三重精确断裂）

- **结论：无法迁移至单固定偶数 $N$ 强哥德巴赫猜想破奇偶**（详见 N8 报告 §4）：
  1. **缺第三自由变量（Lemma 4.4 单点塌缩）**：3-AP 依赖三元内积 $\langle \mu_A * \mu_A, \mu_{2\cdot A}\rangle$，其中目标集 $C = 2\cdot A$ 具正密度 $\gamma = \alpha$；单偶数强哥猜仅为卷积 $(w*w)(N)=0$ 在**单点 $C=\{N\}$** 上的求值（$\gamma = 1/N$）。代入 Lemma 4.4 得 $\mathcal{L}(\gamma) = \log(2N)$、$p = O(\log N)$，第一步筛分密度 $\alpha^{2p} \ll (\log N)^{-O(\log N)} \ll N^{-1}$ 立即空集，且 Bohr 集秩 $O(\mathcal{L}(\gamma)^4) = O((\log N)^4)$ 瞬间塌缩为 $\{0\}$。Fourier 侧等价于二元次弧无第三因子可提 $L^\infty$ 或吸收谱能量。
  2. **Alsetri–Shao（2025）与 `del01` 密度反例封死一切密度增量框架**：[2025-alsetri-shao-density-goldbach.md](<2025-alsetri-shao-density-goldbach.md>) Theorem 1.1 构造了相对素数密度 $> 1-\varepsilon$ 但 $A+A$ 漏正比例偶数的素数子集；对单固定偶数 $N$，`del01` 仅删去相对密度 $O(1/\log N)$ 的 $G_N$ 即令 $r(N)=0$。故任何容忍 $o(1/\log N)$ 密度损失的密度增量定理原则上不可能证出单偶数强哥猜。
  3. **大谱集 $\mathrm{Spec}_\eta(w)$ 与 Bohr 集限制对奇偶全盲**：由 Lean `T4Variance.lean` 线性族同时集中与 Type I 等分布，大 Fourier 谱集 $\mathrm{Spec}_\eta(w)$、$L^p$ 差卷积范数 $\|\mu_w\circ\mu_w\|_p$ 及 Bohr 集最大密度增量在 `true` 与全部零对对手（`nu`、`nu_rough`、`nu_rough_bal`、`del01`、`rnd`）上均无奇偶区分力，Bohr 集限制不能消除 $P_2^{\mathrm{r}}$ 粗糙半素数替身。

## 我们的评估与证据等级

- **原文定理与证明步骤**：文献（预印本未审，原文 HTML 全读逐项核对）。
- **二元强哥猜三重断裂**：纸面严格＋引用已发表文献（Alsetri–Shao 2025）＋留出集 6 偶数全 8 模型数值验证（`n8_tier2_heavycoin_km_check.py`）。

- [N8-v3第2档未封区重硬币随机归一完整余类与KelleyMeka探索-20261206.md](<../notes/methods/N8-v3第2档未封区重硬币随机归一完整余类与KelleyMeka探索.md>)

## 变更

- 2026-12-06：首次建卡（N8 方向拉取 `arXiv:2603.27045v1` 原文 HTML 精读后撰写）。
