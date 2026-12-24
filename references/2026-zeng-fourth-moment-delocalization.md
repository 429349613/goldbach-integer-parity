# Zeng Chunping（Hexagon:2612.02034v1）：Li–Liu 谱框架的四阶特征矩、逆参与率与对角代数消去

2026-12-15。核读 Chunping Zeng，[Hexagon:2612.02034v1](https://hexagonmath.org/2612.02034)（2026-12-13 上传、12-14 公开，100 页 [PDF](https://hexagonmath.org/pdf/2612.02034v1)），*Fourth Character Moments and Spectral Delocalization in a Conditional Framework for the Binary Goldbach Problem*。接续本库 [2026-li-liu-conditional-goldbach.md](2026-li-liu-conditional-goldbach.md) 与 [2026-meng-li-liu-kernel-certificates.md](2026-meng-li-liu-kernel-certificates.md)。核读了第 1–5 页（摘要、目录与引言六层主结果）。无形式化声明。

## 1. 核心结果与诚实边界

作者在 Li–Liu 条件二元哥德巴赫的 Hilbert–Schmidt 残差算子及其 Gram 接口下，严格分清了“**仅由 GRH 能推出的部分**”与“**GRH 之外仍缺的实质算术输入**”（p. 4 明确声明：*The paper therefore provides a conditional reduction and rigorously proved components, not a proof of the binary Goldbach conjecture from GRH alone*）：

1. **奇特征投影二阶矩与 GRH 下四阶矩界（§§2–3）**：
   - 无条件证明固定光滑权下 $P(N)=c_\varphi\log N+O_\varphi(\log\log N)$；
   - 仅用 $\mathrm{GRH}(N)$（不需零点间距、四阶零点相关或 Hardy–Littlewood 素数对渐近），通过光滑显式公式证明 $\max_{\chi\in\mathcal X_N^-}|P_\chi|\ll_\varphi\log N$ 与 $C_H^{(I)}(N)\ll_\varphi\log N$。
   - 在短支撑 $X=N^\alpha$（$\alpha<1/2$）上无条件证明归一化四阶矩为 $2+o(1)$（§4）。
2. **相干阈值的三因子精确分解（§5，Theorem 5.1）**：
   \[
    M_N \rho_N^{(2)} = A_N\, C_H^{(I)}(N)\, \kappa_\lambda(N),
   \]
   将问题严格拆为 GRH 已控的 $C_H^{(I)}(N)$ 与 GRH **无法控制**的两个结构因子（基旋转/逆参与率因子与逆谱矩因子）。
3. **对角能量的纯代数消去（§6，Theorem 6.11）**：
   - 仅靠奇特征正交性（**无需任何零点估计**）给出精确向量恒等式
     \[
      J_{PP} + J_{DD} - 2\Re J_{PD} = \|O_N(s)/(1+s)\|_{H_N}^2,
     \]
     其中 $O_N$ 只含非对角素数对；因此二阶算术矩 $m_{N,2}$ 精确等于真实素数对偏差行减去 Beta 模型行的 Hardy 范数平方。
   - 借助相邻块互补重排（Theorem 6.12），把非对角行进一步写成 Goldbach Dirichlet 多项式减去一个与 Riesz 向量正交的反对称长变量行。
4. **明确证明的障碍与反例（§§6.10–6.11，pp. 3–4）**：
   - 给出**交替符号正 Gram 饱和反例**与**秩一 Riesz 测试反例**：仅靠坐标四阶相干性、平坦投影、一般窗估计或自然 Hilbert–Schmidt 尺度下的极限定律（其缩放二阶矩为 $O_\varphi((\log N)^{-1})$，弱极限必退化为 $\delta_0$），**均无法推出特征向量离域或压低 $L^3$ 包络**。
   - 证明偶特征 Plancherel 恒等式：若非主偶特征总均方具平方根抵消，则可推出 $m_{N,2}=O_\varphi(L^{5/2}(\log\log N)^{1/2})$，但**该偶特征联合均方输入尚未证明**。

## 2. 对本地研究的参考价值

- 非常清晰地封堵了“试图只靠 Dirichlet GRH + 通用泛函/随机矩阵/四阶特征矩估计来打通 Li–Liu 谱假设”的死胡同，与本库对 [谱假设 C](desk.md) 的既有判断完全一致。
- Theorem 6.11 的奇特征对角代数消去与偶特征 Plancherel 判据，为评估 Li–Liu 路线剩余算术缺口提供了精确的等价目标，但不提供该缺口的无条件或 GRH 解法。
