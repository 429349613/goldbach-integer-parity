# Open question: The parity problem in sieve theory

Terence Tao

博客 What's new，2007-06-05（非审稿）

https://terrytao.wordpress.com/2007/06/05/open-question-the-parity-problem-in-sieve-theory/

## 结论（原文精确陈述）
- "Parity problem. If A is a set whose elements are all products of an odd number of primes (or are all products of an even number of primes), then (without injecting additional ingredients), sieve theory is unable to provide non-trivial lower bounds on the size of A. Also, any upper bounds must be off from the truth by a factor of 2 or more."（归于 Selberg 首先阐明）
- 论证：下界 1_A(n) ≥ Σ_d c_d 1_{d|n}（d≤R）两边乘非负权 1+λ(n)、对 n 求和；λ 与因子和近似正交 ⇒ 0 ≥ Σ c_d N/d + …，即无法优于平凡下界；用 1−λ 得上界至少 2|A|。
- 已破案例：PNT 初等证明（素数在殆素数中的乘法结构）；Friedlander–Iwaniec a²+b⁴（Vaughan 恒等式→双线性误差项，经 Gaussian 整数分解化为 Möbius 与 Jacobi 符号的相关）；Heath-Brown a³+2b³；Heath-Brown–Moroz、Helfgott 的三次型。

## 机制
"Liouville 函数与一切光滑集合/函数近似正交，而筛法只用光滑集合估计一切"→ 无法消除 λ 带来的二义性。破奇偶必须注入双线性（Type II）信息，且已知例子都借了代数结构（二元形式的因子分解）。

## 对我们的意义
- 我们 ν 对手的标准出处；"借结构"方向（I 路线 borrow-struct、DEAD-simultaneous-lift）的先例清单来自此文所列 FI/HB 例。
- 原文强调"product of twin primes is not a twin almost prime"——乘法结构不随加法移位保持，对 N−p 同样成立。

## 我们的评估与证据等级
文献（博客，非审稿，内容为领域共识）；原文读到。

## 被引用
- 高阶与非多项式泛函-R1R2-20261130.md

## 变更
- 2026-12-02 lit-kb3 建卡。
