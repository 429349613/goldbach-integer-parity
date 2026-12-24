# Kerr等与Banks等论Kloosterman双线性型与短和

原题　Bounds on Bilinear Forms with Kloosterman Sums (Kerr–Shparlinski–Wu–Xi 2023) & Short Kloosterman Sums for Polynomials over Finite Fields (Banks–Harcharras–Shparlinski 2003)

Bryce Kerr, Igor E. Shparlinski, Xiaosheng Wu, Ping Xi; William D. Banks, Asma Harcharras

已审稿，J. London Math. Soc. 108 (2023), 578–621（arXiv:2204.05038）；Canad. J. Math. 55 (2003), 225–246

https://arxiv.org/abs/2204.05038

原文精读（2204.05038 LaTeX §1–§2 核对；Banks–Harcharras–Shparlinski 2003 摘要核对）

## 结论（原文精确陈述）

1. **Kerr–Shparlinski–Wu–Xi (2023, `2204.05038`, 任意合数模 $q$)**：
   - **Type II 不完备 Kloosterman 双线性型（Theorem 2.2, `thm:TypeII-incomplete-q`）**：对**任意合数模 $q$**（含无平方因子模）与 $r \mid q$，定义
     $$W_{q,a}(\boldsymbol{\alpha}, \boldsymbol{\gamma}; r, c) = \sum_{m \in \mathcal{I}} \sum_{\substack{k \in \mathbb{Z}_q^* \\ \langle ck \rangle_r \le K}} \alpha_m \gamma_k e_q(a m k^{-1}),$$
     当 $(r,c)=(q,1)$ 时，式 `(eq:Delta21)` 给出
     $$W_{q,a}(\boldsymbol{\alpha}, \boldsymbol{\gamma}) \ll \|\boldsymbol{\alpha}\|_2 \|\boldsymbol{\gamma}\|_\infty M^{1/2} K q^{o(1)} \left(M^{-1/4} + M^{-1/2} + K^{-1/2}\right),$$
     对几乎全部区间 $M, K \ge q^\varepsilon$ 非平凡（在 $M, K \ll q^{1/2}$ 以下仍有双线性节省！），且全初等计数，适用于任意合数模 $q$。
   - **重要界定（单变量 $M=1$ 退化）**：当 $M = 1$（即固定分子 $a m = B_r$、只对单个变量 $k$ 求短和）时，节省因子 $M^{-1/4} = 1$，界退化为平凡界。
   - **任意集合支撑（Theorems 2.3–2.6）**：当一个变量取任意集合 $\mathcal{M} \subset \mathbb{F}_p$ 时，借助 Rudnev–Shkredov–Stevens 加性组合与 $ab$-移位技巧越过 Pólya–Vinogradov 范围（$M > p^\varepsilon, N > p^{1/2-\delta}$），但**严格限定素模 $p$**（原文 §2.4 明确说明加性组合无法迁至合数模）。
2. **Banks–Harcharras–Shparlinski (2003, *Canad. J. Math.* 55, 225–246)**：将 Karatsuba 的短 Kloosterman 和方法推广到有限域多项式环 $\mathbb{F}_q[T]$ 上的**特殊乘积/薄集结构**（如小次不可约多项式乘积构成的双线性/多线性子集，类似无平移乘法结构），给出幂次节省界。

## $q = 2$ 函数域具体情形是否有人做过？

- **单变量任意平移 $\eta \le 1/2$ 未解决；但双线性平均有明确结构启示**：
  1. Banks–Harcharras–Shparlinski (2003) 依赖变量集合的乘法分解结构（与 Karatsuba / Bourgain–Garaev $M=0$ 相同），不适用于一般平移的短区间 $\{f_r + s : \deg s < t\}$（$f_r \neq 0$）；
  2. Kerr–Shparlinski–Wu–Xi (`2204.05038`, Theorem 2.2) **虽然不给单变量 $M=1$ 的界，但它对任意合数模 $q$ 的双线性不完备 Kloosterman 和 $\sum_{m \sim M}\sum_{k \sim K} \alpha_m \gamma_k e_q(a m k^{-1})$ 在 $M, K \ll q^{1/2}$ 以下给出了全初等非平凡界**——这对 R1 中外层 $2 \bmod 4$ 系数变化诱导 $B_r$ 变化的双线性平均提供了关键对照：单纤维固定 $B_r$ 撞墙，而外层平均若能解耦 $(B_r, f_r)$ 才可能进入双线性通道。

## 证据等级

文献（已审稿，JLMS 2023 原文 LaTeX §1–§2 核对；Canad. J. Math. 2003 摘要核对）。
