# The polynomial X²+Y⁴ captures its primes

John Friedlander, Henryk Iwaniec

Ann. of Math. 148 (1998), 945–1040（已审）；arXiv:math/9811185。配套 Asymptotic sieve for primes, Ann. of Math. 148 (1998), 1041–1065

https://arxiv.org/abs/math/9811185

摘要（主定理逐字）；机制据 Tao 2007 博客与本文集 G 路线破局案例学（二手）

## 结论（原文精确陈述，摘要）
Σ_{a²+b⁴≤x} Λ(a²+b⁴) = 4π⁻¹ κ x^{3/4} (1 + O(log log x / log x))，a,b 过正整数，κ = ∫₀¹(1−t⁴)^{1/2} dt = Γ(1/4)²/(6√(2π))。故有无穷多素数形如 a²+b⁴。

## 机制（二手）
- Vaughan 恒等式 → 双线性（Type II）误差项，后者捕获与 λ 的相关（Tao 2007）。
- n = a²+b⁴ = |w|²，w = a+ib² ∈ ℤ[i]：序列是 ℤ[i] 中"虚部为平方"这一**非旋转不变**薄集的范数像；Gauss 整数乘法 w=uv 搬动该条件，产生一般系数 Type II，最终化为 Möbius 与 Jacobi 符号的相关（"自旋"）加大筛。
- 配套渐近筛论文给出公理化：Type I 水平 + 一般系数 Type II ⇒ 素数渐近。

## 对我们的意义
- 已知破奇偶的两大范例之一；I 路线"同时抬升/借结构"以它为模板。
- [DEAD-simultaneous-lift](<../obstructions/simultaneous-lift.md>)：对 A_N={N−p} 的抬升只用到范数（旋转不变）条件，推前退回秩 1 → 塌缩到 ΣαβΛ(N−ab)（清单 a）或 G5。FI 的关键在**元素**上的非范数条件，A_N 没有。

## 我们的评估与证据等级
文献（Annals，已审）；读到摘要，机制二手。

## 被引用
- borrow-struct-20261202.md
- rough-mech-20261202.md
- 反向绝对性-随机定向对手-20261201.md
- 有结构的二元变体-20261201.md
- 破局案例学-20261201.md

## 变更
- 2026-12-02 lit-kb3 建卡。
