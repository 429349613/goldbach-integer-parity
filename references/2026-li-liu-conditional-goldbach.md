# A conditional proof of the Goldbach conjecture

李嘉旻 (Jiamin Li), 刘建亚 (Jianya Liu)

预印本（山东大学数学中心页面 2026-11-13，据 atlas v0.2）；arXiv 编号未见；未审

原文（ clean.txt；本卡核对了摘要与 Thm 1.1/1.2；全文由 A 路线读过）

## 结论（原文精确陈述）
- 摘要：在 Dirichlet L 函数 GRH 加两个谱假设之一下，首次给出对所有充分大偶数的二元 Goldbach 条件证明；方法不同于经典筛法与圆法。模 N 的奇特征给出光滑 Goldbach 相关的精确投影；减去精确对角与 Euler beta 模型后得算术残差，GRH 下定义 Hardy 空间上紧自伴 Hilbert–Schmidt 算子 T_N；精确恒等式 c_φ𝔖(N) − G(N) = ⟨T_N v_N, v_N⟩。
- Hypothesis S：谱函数 X_N 在 Re q > 1−η_N 无零点（η_N 由 h(N)、(log N)³、N𝔖(N) 规定；原文注明 GRH 已给同形零点区域但宽度不够）。Theorem 1.1：GRH + S ⇒ G(N) = c_φ𝔖(N) + O_φ(𝔖(N)/h(N))。
- Hypothesis R：X_N 零点全在 Re q = 1/2。Theorem 1.2：GRH + R ⇒ 误差 O_φ(√(𝔖(N)/N)·(log N)^{3/2})（按 clean.txt 排版读出）。
- 推论：≫_φ 𝔖(N)N/(log N)² 个有序表示，两素数在 [N/3, 2N/3]。

## 机制
二次型恒等式 + Cauchy–Schwarz：|⟨T_N v,v⟩| ≤ ‖T_N‖‖v‖²；谱假设即 ‖T_N‖ 足够小。

## 对我们的意义（A 路线结论）
- 谱假设是算子范数上界的改写，二次型就是加权 Goldbach 误差本身 → 奇偶内容全在 S/R 里；"删除+补偿"模型 A 满足其定理 6.2 全部输入（‖T^A‖_HS ≪ (log N)²）却 r_A ≈ c𝔖，且违反 S 与 R；显式化需 ‖T_N‖ ≲ 0.074（N ≥ 4·10¹⁸），GRH 只给 (log N)²（路线状态 A 行、atlas O18）。
- 二手警示：hexagonmath 2611.00788 声称 GRH 下 R 不成立（AI 生成，未核）。

## 我们的评估与证据等级
文献（预印本未审）。原文定理为条件结果，与我们"GRH 不破奇偶"不冲突。

## 被引用
- 筛选与实攻.md
- README.md
- GRH推论收割-20261130.md
- N本身算术-R4-20261130.md

## 变更
- 2026-12-02 lit-kb3 建卡。
