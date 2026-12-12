# Goldbach’s conjecture holds for all but O(X^0.129) even numbers up to X

Andrew D. Droll

Hexagon 2611.01394v1，2026-12-01，未审预印本

https://hexagonmath.org/2611.01394v1

部分（§6.1 定义 6.1、引理 6.2，§§7.3–7.4 引理 7.4、命题 7.5–7.6、定理 7.7）

定义 6.1 在固定比例区间上给 \(X^t\)-粗糙整数赋权 \(\sum_{d\mid n}c(d,n)\)，允许有界重数的粗糙除数标记，\(0<t\le1/3\)。提取标记后对余因子的粗糙截断作 Buchstab 展开。定理 7.7 的三素数除数权以控制哥猜例外集为输出。这为“粗糙支撑上按除数标记、再算余因子”的做法提供了公开先例。[原稿 §6.1](<https://hexagonmath.org/pdf/2611.01394v1#page=21>) · [原稿 §7](<https://hexagonmath.org/pdf/2611.01394v1#page=30>)

§7.4 与 Calzado 偏差有更直接的重叠。在整数窗 \((X/4,X/2]\) 上取 \(W_B(n)=\log X\,\Phi_Z(n)(1-\sum_{Z\le p\le\sqrt{X/2},\,p\mid n}1)\)，\(Z=\lceil X^t\rceil\)。命题 7.6 给出的均值满足
\[
 t C_B(t)=\omega(1/t)-\int_t^{1/2}\omega((1-u)/t)\,\frac{du}{u}.
\]
原文以该函数的正性界定可用的 \(t\)，并报告在 \([0.1841084030870174,1/3]\) 上的正性证书。取 \(t=1/5\) 后，直接得到项目全带常数的表达式 \(1-\log(5/2)-C_B(1/5)/(5\omega(5))\)。引理 7.4 给普通整数粗糙数的缩放区间均值，命题 7.5 给确定的带标记权在至 \(X^{1/30}\) 互素类中的子区间估计。另要求真实反射素数和共同例外集上的全部移动窗。[原稿 §7.3–7.4](<https://hexagonmath.org/pdf/2611.01394v1#page=29>)

证据限于以上定义与陈述。作者在展示页说明使用 Dirichlet GRH 并自报 Lean 形式化，本次未独立重建。此处未采用其例外指数作算术输入。[作者说明](<https://hexagonmath.org/2611.01394v1>)
