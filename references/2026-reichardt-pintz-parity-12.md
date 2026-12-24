# Jasper Reichardt（Hexagon:2612.01708v1）：Maynard 筛改进 Pintz 奇偶定理至 $0<|d|\le 12$

2026-12-15。核读 Jasper Reichardt，[Hexagon:2612.01708v1](https://hexagonmath.org/2612.01708)（2026-12-11 成稿、12-13 上线，7 页 [PDF](https://hexagonmath.org/pdf/2612.01708v1)），*Pintz's parity theorem via Maynard's sieve: $\lambda(p+d)=-1$ for some even $0<|d|\le 12$*。核读了第 1–2 页（引言、Theorem A、Theorem B 与背景对照）。作者声称其中的组合推演已在 Lean 中形式化，并给出了有理认证的 Maynard 下界 $M_5>2$；未做本地复现。

## 1. 主定理（无条件）

记 $\lambda(n)=(-1)^{\Omega(n)}$。Pintz 曾以 GPY 一维权（6 元可容许组）证明存在偶整数 $0<|d|\le 16$ 使 $\lambda(p+d)=-1$ 对无穷多素数 $p$ 成立。作者将 Maynard 多维筛权代入 Pintz 判据，把可容许组维数从 6 降到 5（仅需 $M_5>2$），无条件证明：

- **Theorem A（p. 1）**：存在偶数 $0<|d|\le 12$，使 $\lambda(p+d)=-1$ 对无穷多素数 $p$ 成立。更精确地：
  - **(A′)** 要么存在 $d\in\{2,4,-2,-4,-8\}$ 使 $\lambda(p+d)=-1$ 对无穷多素数 $p$ 成立，要么 $\liminf_n(p_{n+1}-p_n)\le 12$；
  - **(A″)** 存在正偶数 $0<d\le 14$（以及正整数 $0<d\le 13$）使 $\lambda(p+d)=-1$ 对无穷多素数 $p$ 成立（改进 Pintz 的 18）。
- **Theorem B（粗糙几乎素数奇数因子版，p. 1）**：存在常数 $C,c>0$、奇数 $b\le C$ 与偶数 $0<|d|\le 16$（改进 Pintz 的 30），使 $P^-(p+d)>p^c$ 且 $\Omega(p+d)=b$ 对无穷多素数 $p$ 成立；且二分加强为“要么 $|d|\le 10$ 成立，要么 $\liminf_n(p_{n+1}-p_n)\le 16$”。

这相当于将 Pintz 原本依赖 $\vartheta>0.515$ / $\vartheta>0.584$ 的条件定理无条件化。

## 2. 对本地研究的边界

- 结论是在**有限可容许移位集合中至少存在一个 $d$** 出现奇数个素因子（且对无穷多 $p$），并非针对**单个预先指定的移位 $d=2$**，更不是针对**固定偶数 $N$ 的反射补数 $N-p$**。
- 与同作者的 [Hexagon:2612.01296v1](2026-12-12-reichardt-review.md) 一样，清晰界定了当前无条件多维筛法在破奇偶问题上“只能靠元组鸽巢做存在性择一，无法锁定单一移位或单一偶数”的准确位置。
