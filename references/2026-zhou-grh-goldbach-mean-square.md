# Tianbao Zhou 等（Hexagon:2612.01454v1）：Dirichlet GRH 下二元哥德巴赫均方与 $X^{3/8+\varepsilon}$ 例外集

2026-12-15。核读 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao, Tong Yang（PKU / Harvard / DataCanvas），[Hexagon:2612.01454v1](https://hexagonmath.org/2612.01454)（2026-12-13，31 页 [PDF](https://hexagonmath.org/pdf/2612.01454v1)），*A mean-square estimate for the binary Goldbach problem under Dirichlet GRH*。核读了第 1–3 页（引言、Theorem 1.1、Corollary 1.2、1.1–1.3 节结构与前人对照）。作者声称在 Lean 4 中形式化了两条条件界，按要求未做本地复现。

## 1. 主定理与假设

令 $R(n)=\sum_{j+k=n}\Lambda(j)\Lambda(k)$，$\mathfrak S(n)$ 为 Goldbach 奇异级数。唯一假设为 **Dirichlet GRH**（本原 Dirichlet $L$-函数含 $\zeta(s)$ 的所有非平凡零点满足 $\Re s=1/2$），落在本库 [Dirichlet GRH 五条定理](2026-dirichlet-grh.md) 的范围内。

- **Theorem 1.1（均方误差，p. 1）**：在 Dirichlet GRH 下，对任意 $\varepsilon>0$ 与 $X_0\ge 2$，
  \[
   \sum_{X_0 < n \le 2X_0} \big|R(n)-n\mathfrak S(n)\big|^2 \ll_\varepsilon X_0^{19/8+\varepsilon}.
  \]
- **Corollary 1.2（例外集，p. 1）**：在 Dirichlet GRH 下，$[4,X]$ 中不能表为两素数之和的偶数个数为 $O_\varepsilon(X^{3/8+\varepsilon})$；更一般地，对任意 $H>0$，偏差超过 $H$ 的点数为 $O_\varepsilon(X^{19/8+\varepsilon}H^{-2})$。

## 2. 证明机制与与其他 GRH 例外集结果的差异

- **核心估计（§1.3，p. 3）**：在尺度 $Y=4X_0$、阶 $Q=\lfloor\sqrt{Y}\rfloor$ 的 Farey 弧上从光滑素数指数和中减去局部 Ramanujan 逼近得到偏差 $D(\theta)$，主任务为四阶矩
  \[
   \int_{\mathbb T}|D(\theta)|^4\,d\theta \ll_\varepsilon Q^{19/4+\varepsilon}.
  \]
  相比平凡乘积界 $\sup|D|^2\lesssim Q^3$ 与 $\int|D|^2\lesssim Q^2$ 所得的 $Q^5$（对应均方 $X^{5/2}$），节省了 $Q^{1/4}$（对应均方节省 $1/8$）。方法：用 Heath-Brown 恒等式结合双线性界将超额压到五因子乘积，提取素数变量在扩张大值点上构造二分图，借两对素数标签交换、中国剩余定理提升与三维格点平面路径双计数得到阈值精确锁在 $19/4$ 的四阶矩界（§1.1 明确说明边界不等式本身卡死在 $19/4$，该方法不能直接给更大固定省幂）。
- **与 [Droll（29/225 ≈ 0.129）](2026-droll-marked-rough-weights.md) 及 Alpha Squared Labs（69/200）的区别（§1.2，p. 3）**：Droll 与 Alpha Squared Labs 通过比较权给出的是**单侧下界型例外集**（例如低于主项常数倍的偶数），其均方对象是删减或加权组合 $F^2-(T^2+2U)-M$；而本文 Theorem 1.1 给出的是**原始无修饰 von Mangoldt 卷积 $R(n)-n\mathfrak S(n)$ 的双侧精确 $L^2$ 均方误差**，不仅排除了零表示，还同时控制了双向大偏差。

## 3. 对本地研究的边界

- 属**平均 $n\in(X_0,2X_0]$ 上的 $L^2$ 均方控制**，对**单个固定偶数 $N$** 仍无法排除其落入 $O_\varepsilon(X^{3/8+\varepsilon})$ 例外集。
- 其 Farey 弧偏差四阶矩路径计数框架可作为理解 GRH 下圆法劣弧高阶矩上限的基准，但不能替代逐偶数奇偶突破。
