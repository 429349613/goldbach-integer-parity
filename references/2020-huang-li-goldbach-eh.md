# On the connection between the Goldbach conjecture and the Elliott–Halberstam conjecture

Jing-Jing Huang, Huixi Li

https://arxiv.org/abs/2005.03811

## 结论（原文精确陈述，摘自 huang-li-wf2 §1）
- 摘要：若 EH 与"Möbius 扭的 EH 变体"同时成立且两水平之和超过 1，则充分大偶数满足二元哥猜；延续潘承洞 1982；孪生素数类比为 Ram Murty–Vatwani 2017。
- Thm 1.1：给定 A>0，若 EH(N^θ(log N)^{2A+8}) 与 EH_μ(N^{1−θ})（0<θ<1），则对所有正偶数 N：r̃(N) ≥ 𝔖(N)(1−𝒜(N))N + O(N/(log N)^A)；且 r̃(N)∼𝔖(N)N ⇔ T(N)=Σ_{n<N}Λ(n)μ(N−n)=o(N)。
- Cor 1：特别地 BV + EH_μ(N^{θ′})（θ′>1/2）⇒ 大偶数哥猜。EH_μ 是**相对**均匀分布（减自身均值），不要求 T 小。

## 机制
潘承洞式分解 Λ=μ*log 按除数大小拆两段：普通部分用 EH，扭部分对偶后用 EH_μ；两处都取绝对值。

## 对我们的意义
- 已判死：DEAD-huang-li-twist-below-half——两水平之和 ≥1 严格（除数覆盖 D₁D₂≥N）；普通部分必须是 GY 型 Möbius 系数，Lichtman 153/256（良分解权）用不上；Λ(n)μ(N−n) 在任何水平都无 BV 型定理，ν 在单模 k=3 上即违反。
- 最省链（仓库纸面梗概）：Dirichlet GRH 定理∧ 单个带号数 Y⁻ ⇒ 大偶数哥猜；奇偶全在 Y。

## 我们的评估与证据等级
文献（正式发表，arXiv 版已读主干）；仓库推导为纸面严格/梗概（见报告）。

## 被引用
- huang-li-wf-20261202.md
- README.md
- B类分布水平-20261201.md

## 变更
- 2026-12-02 lit-kb3 建卡（摘取自 huang-li-wf-20261202.md）。
