# li-liu-spectral-hypotheses-lean · PrimeResidual

Leiming Fu

部分（PrimeResidual、PerronHardy、PerronDiagonal、PerronOperators 中的定义与误差声明）

对合格偶数及原稿局部 GRH 输入，residual_error 给出一个存在常数 \(C>0\)，令真实 Hardy 算子和 primeResidual 的算子范数之差不超过 \(C/(\log N)^{16}\)。替换算子的两项是截断的素数幂 Gram 算子和对角算子，第三项仍是完整的连续模型。代码选择 \(m=\max(1,\lceil100\log\log N\rceil)\)，算术截断上限 \(X=N^{2m}\)。在 \(N=30030\) 时，\(m=234\)，\(X\) 有 2096 位十进制数字。定义及误差定理 · 截断尺度 · 截断对角和

这个误差可用于渐近充分条件。对指定 \(N\) 的实际区间数值仍需可计算的常数，有限投影还要另付连续模型及空间余项。证据为公开 Lean 源码及上游核验记录，本次没有重新编译联合工程。核验记录
