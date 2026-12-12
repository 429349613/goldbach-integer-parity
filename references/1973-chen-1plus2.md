# On the representation of a larger even integer as the sum of a prime and the product of at most two primes

陈景润 (Jingrun Chen)

Sci. Sinica 16 (1973), 157–176（已审；书目经 MTMT、OEIS 引用核实）。改进版常数见 Wu, Acta Arith. 114 (2004) 215–273（atlas 已核书目）

https://doi.org/10.1142/9789814542487_0019（重印本 DOI，据 OEIS A109611）

二手（未读原文；内容为教科书共识 + atlas v0.3 O14）

## 结论（二手，标准陈述）
每个充分大偶数 N 可写成 p + P₂（P₂ 为素数或两素数之积），且表示数 ≫ 𝔖(N)N/(log N)²。原文常数未核，不引用。

## 机制（二手）
下界线性筛（Jurkat–Richert）数 N−p 无小素因子，再减去 N−p=p₁p₂p₃ 型的贡献；后者用 Chen 切换原理转化为对另一序列的上界筛。关键是对 P₃ 部分的**上界**足够好，下界才保持为正——本质上避开了"只数素数"，所以不违反奇偶。

## 对我们的意义
- atlas O14"κ₂ 的刀刃"：单 N 上陈氏型计数 #{N=q+p₁p₂: p_i>N^{1/4}} 的上界常数 κ₂；ν 恰给 κ₂=2；已证方法给 ≈3.4（**出处未核**，Lean proven_bound_insufficient 只把 3.4 当硬编码常数）；门槛 κ₂* 在 10⁶–10⁷ 为 2.02–2.16，渐近密度启发 1+1/log 3≈1.910。即 κ₂<2 本身是奇偶障碍内的问题。

- k33-check：BT 平均常数 >2，给不出 κ₂<2（见 Baker–Harman 卡）。

## 我们的评估与证据等级
文献（经典，已审）；本卡二手。"3.4"未核，不得作为文献常数引用。

## 被引用
- README.md
- 三因子全域阶段界.md

## 变更
- 2026-12-02 lit-kb3 建卡（二手）。
