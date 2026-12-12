# 中央首个源空窗的两点真谱与 Schur 返回

**纸面推导，含 \(N=26482\) 的 Arb 区间复算。** 冻结中央列在 \((5/8,11/8)\) 内没有新源。截取其左半中的一个物理区间 \(I=(c,d)\subset(5/8,1)\)，令 \(Q=1_I,\ P=1-Q\)。真实算子在 \(Q\) 上的压缩恰有一个正、一个负的非零本征值，两者可由 \(n<N\) 的有限素数幂和给出。在同一模数 26482 上，选两个不同的 \(I\)，冻结平面上的 Schur 返回实部在所有预解高度分别非正、非负，第一枚冻结方向的两种符号都严格。全空间采用原题的局部 Dirichlet GRH；首格算术计算本身无条件。这里的符号是预解式内部的自能符号，完整正部还取决于余下空间。

## 首格全核与空窗的两个本征值

使用原物理内积 \(w(Y)dY/Y\)，其中 \(w(Y)=(NY)^{-2/\log N}+(NY)^{-1/4}\)。记 \(\sigma=\mathfrak S(N)\)，并令
\[
 d\nu(u)=\sigma\,du
 -\frac1N\sum_{\substack{1\le r<N\\(r,N)=1}}
        \Lambda(r)\Lambda(N-r)\delta_{r/N}(du),\qquad 0<u<1.
\]
它在 \(u\mapsto1-u\) 下对称，且中点没有约化余类原子。定义
\[
 F(Y)=\int_{1/2}^{Y}\sqrt{u(1-u)}\,d\nu(u),\qquad Y\in I.
\]
由于 \(Y,Z<1\)，两坐标的正整数差不可能出现。同点离散对角在 \(T=G-D-M\) 中已扣净。唯一可见的镜像关系为 \(u+v=1,\ 1-Z\le u\le Y\)。在首格中这条线的真素数幂项为负，连续模型为正。物理点评价核给出
\[
 (QTQ)(Y,Z)=\frac{2\pi}{YZ}\int_{1-Z}^{Y}\sqrt{u(1-u)}\,d\nu(u)
            =\frac{2\pi}{YZ}\,[F(Y)+F(Z)] .                          \tag{1}
\]
原连续模型的积分沿整条线；\(c>5/8\) 是为了使测试 \(J\) 落在 \(P\) 内并使 \(QTJ\) 下文只读首格常数。端点原子不影响作为积分算子的等式。[原两变量核和真实物理测度](<双侧带号前缀在整块物理核的平方和.md>) · [首格及相间物理格](<首次四阶返回只经相间物理格的平均值.md>)

写 \(\omega=\int_I w(Y)dY/Y^3\)，\(\mathbb E_I\) 对概率测度 \(w(Y)dY/(\omega Y^3)\) 取均值。设 \(e=1_I/(Y\sqrt\omega)\) 及 \(h=e(F-\mathbb E_I F)/\sqrt{\operatorname{Var}_I F}\)。函数 \(F\) 在原子之间的导数为 \(\sigma\sqrt{Y(1-Y)}>0\)，任意正长度的 \(I\) 上其方差都严格为正。于是 \(e,h\) 正交归一。在这两个向量张成的空间上 \(C=QTQ\) 的矩阵为
\[
 \begin{pmatrix}\alpha&\beta\\ \beta&0\end{pmatrix},\qquad
 \alpha=4\pi\omega\,\mathbb E_I F,\qquad
 \beta=2\pi\omega\sqrt{\operatorname{Var}_I F}.
\]
在 \(Q\mathcal H\) 的其余方向 \(C\) 精确为零。两枚非零本征值为
\[
 \lambda_\pm=2\pi\omega\left(\mathbb E_I F\pm\sqrt{\mathbb E_I F^2}\right),
 \qquad \lambda_-<0<\lambda_+.                                       \tag{2}
\]
\(\sup_I |F|\ll\sigma\) 对充分大偶数一致。确实，全首格真素数对用二元上筛并乘回两份对数为 \(O(N\sigma)\)，至少一端为高次素数幂的总代价 \(O(N^{1/2}\log^{O(1)}N)\)；连续部分也为 \(O(\sigma)\)。因此 \(\lambda_+\ll\sigma |I|\)，可选足够短的固定 \(I\) 使 \(\lambda_+<t=\sigma/(4U)\)，其中 \(U\) 是冻结的统一上界。对某个具体模数可直接使用 (2)，避开上筛隐常数。

## 在整个互补空间与冻结平面上的两种公式

令 \(A=PTP,\ B=QTP\)，分别作用在 \(P\mathcal H\) 或从 \(P\mathcal H\) 到 \(Q\mathcal H\)。对非实 \(z\) 有精确的 Schur 方程
\[
 P(z-T)^{-1}P=(z-A-\Sigma(z))^{-1},\qquad \Sigma(z)=B^*(z-C)^{-1}B .
\]
若 \(u_\pm\) 为 (2) 的实单位本征向量，谱分解直接给出整个 \(P\mathcal H\) 上的公式
\[
 \Sigma(z)=\frac{B^*B}{z}
  +\sum_{\pm}\frac{\lambda_\pm}{z(z-\lambda_\pm)}
      (B^*u_\pm)\otimes(B^*u_\pm).                                    \tag{3}
\]
这包括 \(Q\) 中无穷多个零本征方向的一般返回。式 (2) 有限可算；式 (3) 的 \(B^*B\) 与两个向量 \(B^*u_\pm\) 仍取完整的真实跨窗耦合。

对实的冻结权 \(f\)，实际首格前缀为
\[
 E_f^0=\int_{3/8}^{5/8}\sqrt u\, f(u)\,d\nu(u).
\]
完整列在 \(I\) 上恰为 \(\sqrt{2\pi}\,E_f^0/Y\)。令 \(v\in\mathbb R^2\) 的第 \(j\) 坐标为 \(\sqrt{2\pi\omega}\,E_{f_j}^0\)。于是 \(BJ=e\,v^\mathsf T\)。不必知道 \(B\) 在其它输入上的值，便可算出
\[
 J^*\Sigma(z) J
     = \frac{z}{z^2-\alpha z-\beta^2}\,vv^\mathsf T .                 \tag{4}
\]
取 \(z=t+is,\ s>0\)，标量实部的符号为
\[
             \operatorname{sgn}\big((t-\alpha)(t^2+s^2)-t\beta^2\big).
                                                                         \tag{5}
\]
若 \(t>\lambda_+\)，则 \(\operatorname{Re}(z-C)^{-1}\) 在整个 \(Q\) 上正定，故整个 \(P\) 上 \(\operatorname{Re}\Sigma(z)\succeq0\)。若 \(t\le\alpha\)，则 (4) 的非零方向上实部严格为负。若 \(\alpha<t<\lambda_+\)，(5) 随 \(s\) 只从负向正越零一次，转折点满足 \(s^2=t\beta^2/(t-\alpha)-t^2\)。各等号端点直接由 (5) 验证。

若 \(v^\mathsf T b=0\)，则 \(BJb=0\)，整份 \(\Sigma(z)Jb\) 精确为零。在取完整预解式时，\((z-A)^{-1}Jb\) 一般不再落在 \(B\) 的核中，故不能在投影后的预解式两侧都用首个 \(BJb=0\)。例如二阶返回可出现 \(BAJb\)。式 (4) 与真实正部的关系仍需通过式 (3) 的完整逆算子。[一般双块返回与正部公式](<低频双块与带外返回的真实正谱压缩.md>)

## 同一实际模数的两种严格取向

采用 \(N=26482\)，只重用既有模数、冻结归一和实际素数幂。以下区间均向外放宽。区间算术给 \(0.000549<t<0.000551\)，且第一冻结权 \(F_0\) 的首格 \(0.088<E_{F_0}^0<0.090\)，因此 (4) 在这枚方向上严格非零。

| 物理区间 \(I\) | \(\alpha\) | \(\lambda_+\) | 逐 \(s>0\) 的结论 |
|---|---:|---:|---|
| \((13/20,9/10)\) | \((0.0288,0.0290)\) | \((0.0290,0.0292)\) | 在 \(F_0\) 上冻结自能实部严格为负 |
| \((3/4,7501/10000)\) | \((0.00001439,0.00001441)\) | \((0.00001439,0.00001441)\) | 整个 \(P\) 上半正定，在 \(F_0\) 上严格为正 |

**复算做法。** 用 Arb 112 位球数。沿用已有脚本的 \(\texttt{primes_through(100000)}\)、\(\texttt{singular_interval}\)、\(\texttt{normalize(40000)}\) 与 \(\texttt{dyadic_moments}\) 给 \(\sigma,F_0,U\)。枚举 \(r<N\) 的全部素数幂，含 \((r,N)=1\) 的两端才进入原子表。将 \(I\) 两端、其中每个 \(r/N\) 以及 \(1024\) 个等宽分格的端点合并排序，两行分别得到 \(7645,1028\) 个节点。写
\[
 H(y)=\tfrac18\big[\arcsin(2y-1)+(2y-1)\sqrt{1-(2y-1)^2}\big],
 \qquad F(y)=\sigma H(y)-A_y ,
\]
其中 \(A_y\) 累加 \(N/2<r\le Ny\) 的 \(\sqrt{(r/N)(1-r/N)}\Lambda(r)\Lambda(N-r)/N\)。在相邻节点 \((l,r)\) 内，\(A_y=A_l\)；用 \(\sigma H(l)-A_l\) 与 \(\sigma H(r)-A_l\) 的区间包络给 \(F\) 及其平方。每小格的精确正权重为
\[
 \sum_{\gamma\in\{2/\log N,\,1/4\}}
    \frac{N^{-\gamma}}{2+\gamma}
    (l^{-2-\gamma}-r^{-2-\gamma}).
\]

以上计算只判明同一偶数中切去两个不同物理窗时的真实返回。在 (3) 左右继续作用互补空间的预解向量后，符号不由 (5) 单独决定。冻结谱 C 在该模数的判定仍待完成。
