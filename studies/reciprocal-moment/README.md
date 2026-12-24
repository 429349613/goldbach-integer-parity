# 粗糙分母的整数逆元分数联合四次矩

2026-12-24 · [函数域来源与相邻工作](../../references/2026-12-24-integer-moment.md) · [固定偶数的分项](component.md) · [整片标记的结算](../double-mark/README.md) · [全局检验](../whole-window/README.md)

本节给出整数估计的书面证明与有限复算。它允许分母上的任意有界复权和分子的同一子区间。对固定偶数的若干带号分项有严格节省，不能推出整个双标记余项的下界。

## 定理

记 \(e(z)=e^{2\pi iz}\)，\(e_q(z)=e(z/q)\)。固定 \(\kappa,\varepsilon>0\)。令 \(1\le H\le A\le X,\ 1\le Q,J\le X^{10}\)，\(Y=AJ/H\)，
\[
 \Phi_Y(\theta)=\frac{2Y}{Y^2+4\pi^2\theta^2},\qquad
 Z(q,w,\theta)=\frac1{AH}\sum_{\substack{A\le a<2A\\(a,q)=1}}\alpha_a
   \sum_{t\in\mathcal T\cap\mathbb Z} e_q(wt\bar a)e(\theta t/a).
\]
\(|\alpha_a|\le1\) 仅支撑在平方自由且 \(P^-(a)>X^\kappa\) 的分母上，\(P^-(1)=\infty\)。\(\mathcal T\subseteq [1,H]\) 是一个共同区间。\(\bar a\) 是模 \(q\) 的逆元，模 1 的有限相位为 1。则
\[
 \boxed{
 \sum_{Q\le q<2Q}\frac1q\sum_{w\bmod q}^{*}
       \int_{\mathbb R}|Z(q,w,\theta)|^4\Phi_Y(\theta)\,d\theta
 \ll_{\kappa,\varepsilon}X^\varepsilon
 \left(H^{-4}+\frac{Q}{(AH)^2}+\min\left(1,\frac{A}{QHJ}\right)\right).
 \ }
\]
星号对单位求和，模 1 有一类。亦可加 \((t,a)=1\)。允许共同权 \(\beta_t\) 在整数轴上零延拓后总变差有界。不能只控制内部变差，任意大的常数权就是反例。按前缀指示分解后用四次范数三角不等式即可。没有赋予 \(\alpha_a\) 依赖 \(q,w,\theta,t\) 的自由。

## 证明路径

1. [弱界与共享素因子](shared.md)先处理既约分数。弱界按有理和为零与否分开，非零部分直接估计只得 \(1/J\)。对重复出现的素数，先纠正重数，再把各行分离。只在多项式长的实频窗内用点态界，窗外另付概率尾部。
2. [连续正核与吸收](continuous.md)用凸函数的三角混合代替函数域中固定次数的互补。较小模数保留正核，较大模数保留正的原矩。分母乘积的变化由窄盒内解析展开处理。
3. [互素组的补偿](local.md)用除数互补、Ramanujan 和及 Mellin 移线求出限模引起的修正项。乘子在零点消掉极点。四行先分离再估计，给出能在上确界中吸收的增益。
4. 回到[连续核证明的第 3、4 节](continuous.md)。先解上确界不等式，再恢复宽盒和非既约分数。若 \(\kappa\ge1\)，可以下调到 \(1/2\)。缓降 \(\kappa\) 时不能直接把随参数的隐常数当定值，见[一致性核算](../double-mark/frequencies.md)。

两份证明的概率密度相差固定尺度。比较绝对上界时可互换，核的精确变换一律采用上式。

## 实频零点

\(J=1\) 时有不损失幂次的点值版。令 \(b=2/Y,\ d\sigma=(\delta_0+\delta_b+Y\mathbf1_{[0,b]}(u)du)/2\)。对 \(0\le\xi\le b\)，直接积分得 \(\int e^{-Y|\xi-u|}d\sigma(u)=1\)。写 \(g(\theta)=\int e(\theta u)d\sigma(u)\)。因 \(Z^2\) 的频带在 \([0,b]\)，
\[
 Z(0)^2=\int Z(\theta)^2\overline{g(\theta)}\Phi_Y(\theta)d\theta,\qquad
 \int|g|^2\Phi_Y=2 .
\]
所以 \(|Z(0)|^4\le 2\int|Z|^4\Phi_Y\)。这给出[单个标记类型](component.md)式 (4) 的输入。

## 检查

从仓根运行 `py -3.14 -I -B studies/reciprocal-moment/verify.py`。[标准库脚本](verify.py) · [输出](replay.txt)。45 组宽盒、28,812 组混合四元组、1,796 组 Poisson 等式和 26 个故障实例。方向相反的相位、丢失共同因子、错误零模、未按共享重数归一均有反测。复参数数值积分仅为浮点诊断。两个实际窄盒在 \(X=90\,000\,000\) 下共 118 条路径，逐项与原定义对照。有限检验不能给出一致渐近常数。独立数学复核、核与应用的分项复核均已在本地执行，未作 Lean 形式化。
