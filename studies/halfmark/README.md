# 整数半程除数权的单侧 Möbius 相消与双合数恢复

2026-12-24 · 书面推导，待外部复核。采用经典无条件输入，未使用 RH、Dirichlet GRH 或 Goldbach 下界。仅处理指定权。本笔记没有证明每个充分大偶数都有素数表示。

[先例与迁移依据](../../references/2026-12-24-halfmark-transfer.md) · [光滑块频率界](frequency.md) · [四变量上筛](boxes.md) · [全层尾部和截点差](tails.md) · [复算与审查](audit.md)

**结论。** 对每个充分大偶数 \(N\) 及中央开窗 \(I=(N/3,2N/3)\) 的任意子区间 \(J\)，用下节的精确权，令 \(L=\log N\)，\(B_I=\mathfrak S(N)N/(3L^2)\)。任取固定 \(0<\eta<\rho=3/2-\sqrt2\)，有
\[
 \left|\sum_{m\in J}\mu(m)U(m)U(N-m)\right|
 \ll_\eta B_I L^{-\eta},
 \qquad
 \#\{p\in J:p,N-p\ {\rm prime}\}
 =\sum_{m\in J} C(m)C(N-m)+O_\eta(B_I L^{-\eta}).
\]
可以取 \(\eta=1/12\)，因为 \((17/12)^2>2\)。允许 \(J\) 随 \(N\) 变化，误差始终按全窗尺度计。因子层数无限制。对任意 \(0<z<1/20000\) 还有
\[
 \frac1{B_I}\sum_{\substack{m\in I\\P^-(m(N-m))\le N^z}}
      |C(m)C(N-m)|\ll_\eta z^\rho+L^{-\eta}.
\]
合数权及全窗恢复式由 [Jackn0 的 #12979 第二部分](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/12979) 提出。这里针对该帖请求复核的绝对尾界给出推导，并给出一个带误差率的恢复论证。论证先用互补除数把单侧问题分成短截点的两份主项，再在两端同时接近平方根的区域使用完整逆元和。与函数域中对行集合、外权和最大频率的估计相比，本结果只适用于指定权合并后的总和。

后续对真实边际的校正和双侧剩余矩阵见[中心化负差](../centered-loss/README.md)。原始单侧估计的量词不变。

后续参见[双侧标记的局部相消](../double-mark/README.md)和[全窗检验](../whole-window/README.md)。

## 1. 原窗和权

令 \(N\) 沿全部正偶数趋于无穷，\(L=\log N,\ I=(N/3,2N/3)\)，
\[
 \nu(p)=1+{\bf1}_{p\nmid N},\quad
 S=\prod_p\frac{1-\nu(p)/p}{(1-1/p)^2}
 =2\prod_{p>2}(1-(p-1)^{-2})
       \prod_{p>2,\ p\mid N}\frac{p-1}{p-2}\gg1,\qquad
 B_I=SN/(3L^2).
\]
乘积只取素数。写 \(n=N-m,\ [F,G]_J=\sum_{m\in J\cap\mathbb Z} F(m)G(n)\)，任何子区间 \(J\subseteq I\) 都允许随 \(N\) 移动。省略下标指整个 \(I\)。计有序对，保留公共因子、中点和全部重复素因子，除非权本身为零。不预选成功素对。

取固定 \(B=10,\ R=\sqrt N/L^B\)，记
\[
 U_Y(x)=\frac1L\sum_{d\mid x}\mu(d)(\log(Y/d))_+,\qquad
 V(x)=U_R(x),\quad U(x)=\mu^2(x)U_{\sqrt x}(x),\quad
 P(x)={\bf1}_{x\ {\rm prime}}\log x/L .
\]
截点相等时该除数权为零。对 \(x\in I\) 平方自由者，令 \(t_d=\log(\sqrt x/d)\)。换元 \(d\mapsto x/d\) 使 \(t_d\) 变号、系数乘 \(\mu(x)\)，故
\[
 (1-\mu(x))LU(x)=\sum_{d\mid x}\mu(d)t_d=\Lambda(x),\qquad
 (1+\mu(x))LU(x)=\sum_{d\mid x}\mu(d)|t_d|.
\]
第一式用 \(x>1\) 和 Möbius 反演。第二式在奇数个素因子时为零。原帖合数权在平方自由且 \(\omega(x)\) 为正偶数时定义为
\[
 C(x)=\frac1{2L}\sum_{d\mid x}\mu(d)\left|\log(x/d^2)\right|;
\]
其余位置为零。对非平方自由者 \(U=P=C=0\)。故全域精确有
\[
 P=(1-\mu)U,\qquad C=(1+\mu)U=2U-P,\qquad \mu U=U-P. \tag{1}
\]
“正偶数个”只规定因子数，\(C\) 可为负。

## 2. 统一短截点的两个主项

对每个上述 \(J\) 一致成立
\[
 [V,V]_J=\frac{|J|}{L^2}S+O(B_I(1+\log L)/L),\qquad
 [P,V]_J=[V,P]_{N-J}=\frac{|J|}{L^2}S+O(B_I(1+\log L)/L). \tag{2}
\]
\(|J|\) 是实长度。小窗仅声称总体尺度的加性误差。沿用 [Goldston–Yıldırım 的截断除数和](https://arxiv.org/abs/math/0209102)，下面直接核对反射与 \(N\) 的一致性，不用小位移限制。

设 \(w_d=(\log(R/d))_+\)。双端同余 \(m\equiv0\bmod d,\ m\equiv N\bmod e\) 恰在 \((d,e)\mid N\) 相容，故
\[
 L^2[V,V]_J=|J|D_2+O((\textstyle\sum_d w_d)^2),\qquad
 D_2=\sum_{d,e}\frac{\mu(d)\mu(e){\bf1}_{(d,e)\mid N}}{[d,e]}\,w_dw_e .
\]
每组相容同余的误差 \(O(1)\)，\(\sum_d w_d\le R\) 由积分得，故总误差 \(O(R^2)\ll N/L^{20}\)。这里 \([d,e]\) 表最小公倍数。未加单位指示，不会产生 \(2^{\omega(N)}\) 个额外进展。

混合项中，若 \((d,N)>1\)，进展 \(m=N\bmod d\) 中的素数只能整除 \(d\)，而 \(m>N/3>R\)，故没有贡献。其余模 \(d\) 取既约类 \(N\bmod d\)。按 [Vaughan 讲义第 3 页](https://personal.science.psu.edu/rcv4/Bombieri.pdf) 的 Bombieri–Vinogradov 定理，以 \(x=N,Q=R,A=4\) 控制 \(\psi\) 的最大前缀和最大既约类。单模删去所有高次素数幂粗计 \(O(\sqrt N L^2)\)，开闭端点由前缀及左极限处理。故
\[
 L^2[P,V]_J=|J|D_1+
 O\!\left(L(NL^{-4}+\sqrt N R L^6+R\sqrt N L^2)\right),\qquad
 D_1=\sum_{(d,N)=1}\frac{\mu(d)}{\varphi(d)}w_d .
\]
误差 \(O(N/L^3)\)，只对辅助模求和。

**同一奇异级数。** 令 \(W(y)=\sum_{r\le y}\mu(r)\log(y/r)/r\)，\(y<1\) 取零。经典零点自由区的 Möbius 和界 \(M(y)\ll y\exp(-c\sqrt{\log y})\) 经分部求和给 \(W(y)=O(1)\) 且 \(W(y)\to1\)。具体地，\(\sum\mu(r)/r=0,\ \sum\mu(r)\log r/r=-1\) 来自 \(1/\zeta\) 在 1 的值和导数，上述余项容许取极限及给第一和的尾再乘 \(\log y\)。

在 \(D_1,D_2\) 的系数生成式里逐变量除去对应的 \(\mu(r)/r\) 因子。记 \(X=p^{-1-s},Y=p^{-1-t}\)，余下两个局部因子是
\[
 \frac{1-p{\bf1}_{p\nmid N}X/(p-1)}{1-X}
 =1+\big(1-p{\bf1}_{p\nmid N}/(p-1)\big)\sum_{a\ge1}X^a ,
\]
\[
 \frac{1-X-Y+p{\bf1}_{p\mid N}XY}{(1-X)(1-Y)}
 =1+(p{\bf1}_{p\mid N}-1)\sum_{a,b\ge1}X^aY^b .
\]
令 \(h_i\) 为余下 Euler 积对 \(r^{-s}\) 或 \(r^{-s}u^{-t}\) 的系数，已包含 \(p^{-a}\) 或 \(p^{-a-b}\)。系数卷积给出精确的
\[
 D_1=\sum_r h_1(r)W(R/r),\qquad
 D_2=\sum_{r,u} h_2(r,u) W(R/r)W(R/u).
\]
两积的局部带号和皆为 \(p/(p-1)\) 当 \(p\mid N\)，否则为 \(1-1/(p-1)^2\)，故 \(\sum h_i=S\)。绝对和仅把后一种的减号改为加号，\(2\mid N\) 保证 \(\sum|h_i|\ll S\)。记 \(D=r\) 或 \(ru\)。几何级数的一阶矩给
\[
 \sum|h_i|\log D\ll S\left(\sum_{p\nmid N}\frac{\log p}{p^2}
 +\sum_{p\mid N}\frac{\log p}{p}\right)\ll S(1+\log L).
\]
末和对 \(p\le L\) 用 Mertens，余部用 \(\sum_{p\mid N}\log p\le L\)。因此 \(D>\sqrt R\) 的绝对质量为 \(O(S(1+\log L)/L)\)。另一部分每个 \(W\) 的自变量至少为 \(\sqrt R\)，由上面的零点自由区界有 \(W=1+O(1/L)\)。故 \(D_i=S+O(S(1+\log L)/L)\)，这就证明了 (2)。

## 3. 从短截点到半程权

(2) 单独不能用到 \(R(m)=\sqrt m\)。在该截点逐个同余类付一次取整误差，总费用可能与 \(N\) 同阶。以下是处理这一部分的论证顺序。

1. 在每一端先取小素因子组成的光滑部分 \(a\)。其内所有 Möbius 项在取绝对值前合并成折线 \(G_a\)。[频率引理](frequency.md) 中两个乘积的共同指数是 \(\sqrt2\)，折线二阶导数带来 \(3/2\)，相差 \(\rho\)。
2. 两端均有中心除数时留下 \(auv+bwx=N\)。[四变量计数](boxes.md) 约去 \((a,b)\)，固定 \(w\)，将 \(uv\) 的同余写成完整逆元图；对三个禁因子联合上筛后再筛 \(w\)。只估计非负计数，既不用绝对值控制原始带号卷积，也不把两端独立相乘。
3. [双端尾部证明](tails.md) 的 (A) 与 (6) 对所有因子层成立。共同因子要在两份频率界上同时登记。截点变化先在同一个光滑块内取差，平方自由指标的损失另算。具体得到
\[
 \sum_{m\in I}|U(m)-V(m)|\,|W(N-m)|
 \ll B_I L^{-\rho}(\log L)^{O(1)}
 \quad(W=U,V,P).
\]
以上三步分别在所链各节完整证明。两端取 \(\sqrt m,\sqrt{N-m}\)，由 \(|C|\le2|U|\) 及 (A) 的两个方向即得结论中的绝对尾。第 3 步应用于任意子窗 \(J\) 以及 \(N-J\)，由 (2) 得
\[
 [U,U]_J=\frac{S|J|}{L^2}+O_\eta(B_I L^{-\eta}),\qquad
 [P,U]_J=\frac{S|J|}{L^2}+O_\eta(B_I L^{-\eta}).
\]
两式相减并用 (1) 得单侧相消。**没有对 \(N\) 平均**，但也没有给任意行系数的消去。

## 4. 去权、恢复与仍缺的下界

由 (1) 对每个 \(J\) 有
\[
 [C,C]_J-[P,P]_J=2[\mu U,U]_J+2[\mu U,U]_{N-J}.
\]
反射不变的全窗才能直接将右端写成四倍。上式给出加权恢复式。由 \(|P|\le 2|U|\)，只需 \(\sum_I |U(m)U(N-m)|\ll B_I\) 来去权。固定 \(0<z<1/20000\)，尾部用 (A)，其余点每端至多 \(1/z\) 个素因子，权 \(O_z(1)\)，而这样的粗糙对数目由[两类上筛](boxes.md)式 (2) 直接筛 \(m(N-m)\) 得 \(\ll_z SN/L^2\)：每素数禁 \(\nu(p)\) 个类，平方展开余项 \(\ll N^{.004}L^2\)。因此真素数对数目为 \(O(B_I)\)，每对的对数权乘积为 \(1+O(1/L)\)。这就证明了开头的计数式。

**局限。** 令 \(T_z=[C{\bf1}_{P^->N^z},C{\bf1}_{P^->N^z}]_I\)，令 \(P_I\) 为中央有序素对数。现有
\[
 \limsup_{N\to\infty,\ 2\mid N} |P_I-T_z|/B_I\ll z^\rho .
\]
这把任意预定的加性精度化到固定的有限个偶数因子层。隐含常数没有数值化，不给指定 \(z\) 的显式门槛。在平方自由半素数上 \(C(pq)=2\log_N p\)（\(p<q\)）。四个素因子均接近 \(N^{1/4}\) 时，空集和单标记在 \(U\) 中共给 \(1/2-4/4+o(1)\)，双标记至多给 \(o(1)\)，故 \(C=-1+o(1)\)。混合配对可以为负。

等价地
\[
 P_I=B_I+[\mu U,\mu U]_I+O_\eta(B_I L^{-\eta}).
\]
若目标是正比例下界，还需独立保证双标记项不接近 \(-B_I\)，或直接证明 \(\liminf_{z\downarrow0}\liminf_{N\to\infty,\ 2\mid N} T_z/B_I>0\)。后者比只求存在性更强。把同一未知量换名或只估其中的正项不能给出该结论。
