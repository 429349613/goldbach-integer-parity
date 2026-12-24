# 用连续正核封闭整数反射差

取 \(e(t)=e^{2\pi i t},\ \Phi_Y(t)=2Y/(Y^2+4\pi^2t^2)\)，故 \(\widehat\Phi_Y(\xi)=e^{-Y|\xi|}\)。记
\[
 U=(AH)^2,\ F=A/H,\ T=UF=A^3H,\quad
 E(R,j)=\max(H^{-4}, R/U,\min(1,F/(Rj))).
\]
模数 \(q\ge1\)，按 \(q^{-1}\sum_{w\bmod q}^*\) 计，尺度 \(Y=FJ\)，\(1\le H\le A\le X,\ 1\le J,Q\le X^{10}\)。取 \(t\) 为 \([1,H]\) 的同一子区间内正整数，先限 \((t,a)=1\)，分母为 \(X^\kappa\)-粗平方自由数。行系数 \(\alpha_a\) 任意复数 \(|\alpha_a|\le1\)，与 \(q,w,\theta,t\) 无关。记[总论](README.md)中的矩为 \(K(A,H;Q,J)\)，\(q=1\) 只有一项。

固定 \(0<\kappa<1,\ 0<\eta<1/10,\ 0<\nu<\kappa\eta/100\)，\(\delta=X^{-3\nu}\)。先限 \(A\le a\le A(1+\delta)\)。令 \(\mathcal M\ge1\) 为 1 与所有上述参数、区间、权及 \(E\le1\) 下 \(K/E^{1-\eta}\) 的上确界。当 \(E>1\) 或 \(j>X^{10}\) 时用弱界 \(K\ll X^{o(1)}E\)，后一情形只需 \(j^{-1}\le H^{-4}\)，亦可直接用非零有理数最小绝对值及 Fourier 衰减。若 \(a=1\) 在支撑内则 \(A=H=1\)，用弱界。下设分母全大于 1。

[弱界和共享项](shared.md)中使用的另一密度为 \(Y/(\pi(Y^2+t^2))\)，与本页密度的比在 \([1/(2\pi),2\pi]\) 内。可直接按本页的密度重复弱界与共享估计，只把核的 Fourier 指数 \(2\pi\) 换成 1。精确核恒等式在本页统一采用本页归一化。

## 1. 连续差核

记 \(G(v)=1-\coth(\pi v)+1/(\pi v)\)，\(G(0)=1\)，\(W(y)=1-G(1/y)\)，\(W(\infty)=0\)。则 \(G\) 在正轴严格递减且凸，趋于零，\(G(v)\ll\min(1,1/v)\)，\(W(y)\ll\min(1,1/y)\)。凸性等价于 \(\sinh^3 x\ge x^3\cosh x\) 对 \(x>0\)，后者对数差的导数符号为 \(x(3+2\sinh^2x)-3\sinh x\cosh x\)，此函数从零起且导数 \(4\sinh x(x\cosh x-\sinh x)>0\)。

对 \(G_z(v)=G(e^zv)\)，\(|z|\le1/8\)（复圆盘），从原点幂级数与右半平面的指数衰减得
\[
 |uG_z''(u)|\ll\min(u^2,u^{-2}),\qquad
 G_z(v)=\int_0^\infty uG_z''(u)(1-v/u)_+\,du .
\]
三角函数 \((1-|\xi|/u)_+\) 的逆变换是非负的 \(u\,\mathrm{sinc}^2(\pi u t)\)（\(\mathrm{sinc}(x)=\sin x/x\)），质量 1，逐点被 \(C\Phi_{1/u}\) 控制。记 \(\mathcal L_z\) 为 \(e^{-Y|\xi|}G_z(\lambda|\xi|)\) 的逆变换。由 Cauchy 密度的卷积律，
\[
 |\mathcal L_z(t)|\ll\int_0^\infty \min(u^2,u^{-2})\Phi_{Y+\lambda/u}(t)\,du.                 \tag{1}
\]
\(\mathcal L_0\ge0\)，若 \(\lambda\le C Y\) 则 \(\mathcal L_0\gg_C\Phi_Y\)。只取 \(1\le u\le2\) 对应的正质量，在 \(|t'|\le c\lambda\) 上 sinc² 密度质量有绝对正下界，此区间平移后的 \(\Phi_Y(t-t')\gg_C\Phi_Y(t)\)。

若 \(r=\lambda/Y\le1\)，另一种表示更好：
\[
 \left|\mathcal F^{-1}\{ e^{-Y|\xi|}(1-G_z(\lambda|\xi|))\}(t)\right|
 \ll r\Phi_Y(t).                                                 \tag{2}
\]
缩放 \(Y\xi\mapsto v\)，因 \(1-G_z\) 原点为零，函数的一范和二阶分布导数的总变差均为 \(O(r)\)（在 0 的一阶导数跳变也为 \(O(r)\)），故反演和两次分部即得。

## 2. 固定一次 B 的反射差

令 \(\tau=E(Q,J)\le1\)，\(B_0=U\tau,\ B=X^\nu B_0\)，所以 \(B_0\ge Q,\ B_0\le U\)。若 \(\tau=1\) 或 \(Q=1\)，用弱界。否则
\(Q B_0\ge T/J\)。
四次展开时取 \(D=\prod a_i,\ \xi=\sum_{i=1}^4\epsilon_i t_i/a_i,\ x=D\xi\)，两正两负。每一组上用
\[
 e^{-Y|\xi|}\!\!\sum_{\substack{q\le X^{30}\\(q,D)=1}}\!\!
 \frac{c_q(x)}q\{W(q/B)-W(qB/|x|)\}.                            \tag{3}
\]
\(x=0\) 的第二项规定为零。按展开系数及 \((AH)^{-4}\) 求和记为 \(\mathcal D\)。不能在所有行上直接去模数上限，因 \(x=0\) 时对角会有对数发散。逐模展开可随时将 \(c_q(x)\) 换成 \(c_q(x\bar D)\)，后者恢复四行的单位相位。下面用二进尺度 \(R\) 分块。不完整块对正估计可放宽。

先给 \(\mathcal D\) 下界。令 \(\lambda_q=A^4/(qB)\)，\(z=\log(D/A^4)\in[0,4\delta]\)。
- 在 \(q\le B_0\)，大括号为 \(G_z(\lambda_q|\xi|)-G(B/q)\)。第一项暂取 \(z=0\)，得到非负积分。对 \(Q\le q<2Q\)，\(\lambda_q/Y=T/(qBJ)\le X^{-\nu}\)，故至少为原积分的固定正比例。第二项至多 \(O(R/B)\)，乘 \(K(R,J)\) 后，因 \(E(R,J)\le \tau B_0/R\)，全体损失
\[
 \ll X^{o(1)-\nu}\mathcal M\tau^{1-\eta}.
\]
- 在 \(q>B_0\)，保留 \(W(q/B)\) 乘原矩。它非负，在目标区间也有固定下界。第二项按 (2) 估，其代价为 \(O(X^{-\nu} B_0/R)\) 乘原尺度矩。取从 \(B_0\) 开始的倍长块，\(E(R,J)=R/U\)（\(R\ge B_0\)），直到 \(U\) 如前吸收。\(R>U\) 用弱界给 \(O(X^{o(1)-\nu}\tau)\)。弱界对多项式长模数同样成立。

处理随 \(D\) 的变化时，须在分离四行后才用绝对值。对 (1)、(2) 中的复参 \(z\) 在 0 作 Taylor，\(k\) 项的逆变换分别被右端乘 \(8^k\) 控制。将 \((\sum_i\log(a_i/A))^k\) 多项展开后吸收到四行独立归一化权，总费用不超过 \((32\delta)^k\)。允许的权对每行可不同，乘积积分用 Hölder 化到四份矩。故上述 \(q>B_0\) 的 (2) 估计求和无额外损失。在 \(q\le B_0\)，(1) 中 \(Y+\lambda_q/u\) 与 \(F j_u\) 相差至多二倍，\(j_u=J+T/(RBu)\)。由于
\[
 E(R,j_u)\le X^\nu\tau(1+u),
\]
Taylor 的 \(k\ge1\) 部分总计
\[
 \ll_\eta X^{o(1)}\delta\mathcal M (X^\nu\tau)^{1-\eta}
       \int_0^\infty \min(u^2,u^{-2})(1+u)^{1-\eta}\,du .
\]
此处 \(R\le B_0\le U\)，所以 \(E(R,j_u)\le1\)。若 \(j_u>X^{10}\)，仍由弱界或 Fourier 衰减。得到
\[
 \mathcal D\ge cK(Q,J)-O(X^{-\nu+o(1)}\mathcal M\tau^{1-\eta}).     \tag{4}
\]

## 3. 拆分共享素数与互素组

对共享素数组，在 \(q\ge2\) 使用共享素数引理。该引理在 \(E(R,j)\le1\) 给每份分离后的带限制混合矩绝对值上界
\[
 X^{o(1)}(\mathcal M^{1/2}+X^{-\kappa\eta}\mathcal M) E(R,j)^{1-\eta}.  \tag{5}
\]
具体取绝对值在标记一对和一个素数并独立化各行以后，用 Cauchy 和 Hölder。故任意依赖 \(q,\theta\) 且被对应 \(\Phi\) 控制的权也可以使用 (5)。对极大 \(j\) 及 \(R>U\) 只需用共享选择器 \(1-{\bf1}_{pc}\) 与独立矩筛、弱界。若 \(q=1\) 在 (1) 中，亦用此法，因 \(j^{-1}\le E(1,j)\)。

对 (3) 按第二节的两段再分解。\(q\le B_0\) 的 (1) 包括 Taylor 常数项，费用由 (5) 及 \(E(R,j_u)\le X^\nu\tau(1+u)\) 控制。减去的 \(G(B/q)\) 项直接按第二节处理（用选择器）。\(q>B_0\) 的第二项也按第二节处理。保留的 \(W(q/B)\) 项用
\[
 W(q/B)\ll\min(1,B/R),\quad E(R,J)=R/U.
\]
若 \(R>U\)，用弱界支付 \(O(X^{\nu+o(1)}\tau)\)。否则 \(\min(1,B/R)(R/U)^{1-\eta}\le (B/U)^{1-\eta}\)。综上
\[
 |\mathcal D_{\rm sh}|\ll X^{\nu+o(1)}\tau^{1-\eta}
  (\mathcal M^{1/2}+X^{-\kappa\eta}\mathcal M)
  +X^{-\nu+o(1)}\tau^{1-\eta}\mathcal M.                         \tag{6}
\]

若四个分母两两互素，因 \((a_i,t_i)=1\) 且 \(a_i>1\)，有 \((x,D)=1,\ x\ne0\)。此时可将 q 延长到无穷，误差按 \(|x|\ll X^4,\ |c_q(x)|\le |x|,\ W(v)\ll v^{-1}\) 计为 \(O(X^{-18})\)。用[局部补偿引理](local.md)处理两两互素部分。它给
\[
 |\mathcal D_{\rm pc}|\ll X^{\nu+o(1)}\tau^{1-\eta}
                  (1+X^{-\kappa\eta/2}\mathcal M).
\]
注意用 \(q=1\) 弱界时只须 \(\mathcal M\ge1\)。比较 (4) 与 (6)，对所有参数取上确界，得
\[
 \mathcal M\ll X^{\nu+o(1)}\mathcal M^{1/2}+o(\mathcal M),
 \qquad\mathcal M\ll X^{2\nu+o(1)}.
\]
恢复一般 \([A,2A)\) 只需 \(O(X^{3\nu})\) 个窄区间。最右端左端点可能至 \(2X\)，可取总参数 \(2X,\ \kappa/2\)。尺度 \(Y=AJ/H\) 变化至多二倍，Cauchy 密度可直接比较，归一化与 E 也只差常数。用四次范数三角不等式后至多损失 \(X^{12\nu}\)。因 \(\tau\ge H^{-4}\ge X^{-4}\)，任意小 \(\eta\)，再取更小 \(\nu\)，即得 \(K\ll_{\kappa,\varepsilon} X^\varepsilon E(Q,J)\)。

## 4. 去掉分子互素条件

按 \(v=(a,t)\) 分组。每个 \(v\le H\) 的归一化行是 \(v^{-2}\) 乘参数 \(A/v,H/v\) 的既约行，去掉 \(q\) 与 \(v\) 不互素的项可在取四次范数后放宽。此时 \(Y\) 保持不变，\(E'\le v^4 E\)。故各组四次范数至多为 \(X^{o(1)}v^{-1}E^{1/4}\)，调和求和即可。允许共同子区间和在整数轴上零延拓后有界总变差的共同 \(t\) 权，不能据此换成任意外系数或令 \(\alpha\) 依赖于模数。
