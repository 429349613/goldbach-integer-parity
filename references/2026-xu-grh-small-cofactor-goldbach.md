# Richard Xu（Zenodo:25208409）：Dirichlet GRH 下渐近小余因子 $N=p+aq$ 渐近公式与 Lean 4 形式化

2026-12-15。核读 Richard Xu，[Zenodo:25208409](https://zenodo.org/records/25208409)（2026-12-14，74 页 PDF），*Goldbach with an Asymptotically Small Cofactor under the Generalised Riemann Hypothesis*。核读了第 1–6 页（引言、Theorem 2.1–2.3、Remark 2.4–2.5、证明架构）与第 69–71 页（Section 14 形式化声明与公理检查）。按用户要求未复现其 Lean 仓库。

## 1. 主定理与假设

固定大整数 $K\ge K_0$ 与指数 $1/10 < a_1 < \dots < a_K < 1/5$，取标记素数段
\[
 \mathcal{P}_i = \big\{p\text{ 素} : \exp((\log N)^{a_i}) < p \le \exp(2(\log N)^{a_i}),\ p\nmid N\big\},\qquad
 \mathcal{A} = \{p_1\cdots p_K : p_i\in\mathcal{P}_i\}.
\]
则每个 $a\in\mathcal{A}$ 满足 $a\le\exp(2K(\log N)^{1/5})=N^{o(1)}$。记 $r(N)=\#\{(p,a,q):p,q\text{ 素},\,a\in\mathcal{A},\,p+aq=N\}$。

- **Theorem 2.1 与 Corollary 2.2（p. 5）**：在 **Dirichlet GRH** 下，存在绝对常数 $K_0$，使得对所有 $K\ge K_0$ 及任意上述 $a_i$，沿偶数 $N\to\infty$，
  \[
   r(N) = \big(\mathfrak S(N)(\log 2)^K + o(1)\big)\frac{N}{(\log N)^2}.
  \]
  推论：每个充分大偶数 $N$ 均可表为 $N=p+aq$，其中 $p,q$ 为素数，$a$ 是恰 $K$ 个素数之积且 $a\le\exp(2K(\log N)^{1/5})=N^{o(1)}$。
- **Theorem 2.3（p. 6）**：加权形式（将 $p$ 换为 $\Lambda(n)$），给出任意对数幂误差 $O(NL^{-A})$（阈值 $K_0(A)$ 依赖 $A$）。
- **核心方法**：把 Lü–Wang–Wu 处理 $\sum_{p\le x}\mu(p+2)$ 的标记素数 + 粗糙扭转 Vaughan 恒等式 + Type II 双线性算子范数方法从固定移位 $+2$ 推广到**随目标变化的移位 $N$**，并把原本的 $\mu$ 系数替换为**素数余因子 $q$**（利用 Cauchy–Schwarz 消去 $q$ 处系数、主弧处仅依赖 Dirichlet GRH 对模 $kN$ 特征和与粗糙 Möbius 扭和的估计、劣弧处用 Kloosterman 和证明格点参数 $c/u$ 均匀分布并复用算子迹界）。

## 2. Lean 4 形式化与本地 GRH 接口对照

- **作者声称的形式化范围（Section 14，pp. 69–71）**：全文（含主项、Type I/II、GRH 主弧推论、Kloosterman 计数引理、算子范数估计与最终渐近式）已在 Lean 4.36.0 + Mathlib 中形式化（仓库 `sx349/goldbach-small-cofactor-asymptotic-lean`，约 7 万行新代码 + 4.9 万行复用的 Bombieri–Vinogradov / PNT+ / Weil Kloosterman 公开代码；标注由 Claude Fable 5.2 / Claude Opus 5.5 在人工指导下生成）。
- **公理与假设匹配**：作者报告 `#print axioms Target2.theoremD` 仅含 `{propext, Classical.choice, Quot.sound}`，唯一显式前提为
  ```lean
  def GRH : Prop :=
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      χ.LFunction s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2
  ```
  **该签名与本库 [Dirichlet GRH 五条定理](2026-dirichlet-grh.md) 中的 `LFunction_eq_zero_re` 完全一致**。作者在 §14.3 坦承主声明本身尚未经过独立人工逐项核对语义对应，且本库未本地编译复现。

## 3. 与本地二元哥德巴赫的对比及硬边界

- **突破与价值**：在本地已可用的 Dirichlet GRH 条件下，首次对**每个充分大偶数 $N$** 给出 $N=p+m$ 且 $m$ 具有**精确指定素因子个数**（$\Omega(m)=K+1$）且除一个大素数 $q$ 外其余因子乘积 $a=N^{o(1)}$ 的**精确渐近公式**（不再受陈氏 $1+2$ 只能给下界、不能分离 $1$ 与 $2$ 的限制）。
- **无法直达 $1+1$ 的硬边界（Remark 2.5，p. 6）**：$K_0$ 是数千量级的固定大整数，方法**根本不允许 $K=0$**——标记素数乘积 $a\in\mathcal{A}$ 正是 Type II 双线性估计与 Cauchy–Schwarz 产生非平凡双线性结构的引擎，令 $a=1$ 时整个机制立即失效。此外，它对 $N-p=aq$ 的主素因子 $q$ 仅在主项/Type I 中保留，在 Type II 经 Cauchy–Schwarz 后把 $q$ 的算术结构完全擦除，这解释了为何对大 $K$ 能破奇偶而对 $K=0$（或 $K=1$ 的单半素数）仍无能为力。
