# Primes with restricted digits

James Maynard

arXiv:1604.01041（v1 2016-04-04，v2 2019-10-28）；Invent. Math.（2019，卷页 217:127–218 据仓库记忆，未核）

https://arxiv.org/abs/1604.01041

摘要（另有仓库破局案例学二手）

## 结论（摘要原文）
对任意 a₀∈{0,…,9}，有无穷多素数的十进制展开不含数字 a₀。

## 机制（摘要原文）
"an application of the Hardy–Littlewood circle method to a binary problem, and rests on obtaining suitable Type I and Type II arithmetic information for use in Harman's sieve to control the minor arcs"；把"素数 Fourier 变换大"的 Diophantine 条件与"数字受限集 Fourier 变换大"的数字条件去相关；工具：数的几何、大筛、与 Markov 过程比较得到的矩估计。
仓库二手补充：Â 是乘积 ∏_i(Σ_{d≠a₀} e(d10^iθ))，L¹ 范数异常小。

## 对我们的意义
- 注意：本例绕过的是**稀疏障碍**，素数一侧仍是 Vaughan + Type I/II；不是"无 Type II 破奇偶"。
- 破局案例学 C6（数值，e6_circle.py，N=2²⁰）：z-粗糙数是 CRT 坐标下的缺数字集，满周期时 Fourier L¹ 指数 0.29≈数字集 0.31，但截断到 [1,N] 后升到 0.43≈随机 0.49；二元圆法 L¹ 界比目标大 19.9 倍。Maynard 式动作对 Σλ(N−p)（粗糙 N−p）失效。

## 我们的评估与证据等级
文献（Invent. Math.，已审）；读到摘要。

## 被引用
- borrow-struct-20261202.md
- rough-mech-20261202.md
- 破局案例学-20261201.md
- 非范数条件变体-20261201.md
- 维度提升-20261130.md

## 变更
- 2026-12-02 lit-kb3 建卡。
