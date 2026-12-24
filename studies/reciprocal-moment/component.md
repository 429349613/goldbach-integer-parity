# 对固定偶数的一个双侧带号除数分项

本稿只在整数上使用 Poisson 求和、CRT、初等除数界、经典素数定理及文中指明的四次矩输入。联合稿第 2、6 节供选择变量与比较指数。这里不借用函数域估计，亦不引入 RH 或 Dirichlet GRH。下述传递的矩输入见[连续核证明](continuous.md)，结论只涉及一个可在原展开中无重数分出的分项。

## 1. 从有序对到一个原始分项

固定充分大偶数 \(X=N\)，令 \(L=\log X,\ I=(X/3,2X/3)\)，\(I'\subset I\) 为任意子区间，\(n=X-m\)。用 [SV-57 的定义](../halfmark/README.md)，
\[
 U(x)=\frac{\mu^2(x)}L\sum_{e\mid x}\mu(e)\log^+(\sqrt{x}/e),
 \qquad P(x)=\mathbf1_{\mathbb P}(x)\log_X x=(1-\mu(x))U(x).
\]
等式对平方自由 \(x>1\) 用互补除数及 \(\mu*\log=\Lambda\) 得出，其余点两边为零。于是
\[
 Z(x):=\mu(x)U(x)=\mu^2(x)\sum_{\substack{q\mid x\\q>\sqrt x}}
             \mu(q)\log_X(q/\sqrt x).
 \tag{1}
\]
计有序对，不筛掉公共因子、中点或偶数。原目标为单位权真素对计数。按 SV-57 的单侧结算（此处不另作独立审查），全窗计数为
\[
 B_I+[Z,Z]_I+O_\eta(B_I L^{-\eta}),\qquad
 B_I=\mathfrak S(X)X/(3L^2),\qquad 0<\eta<3/2-\sqrt2 .
\]
本稿对 \([Z,Z]_{I'}\) 的分项估计本身不依赖这条结算。两端 \(m,n\) 均没有预选真素数源。

取三个固定指数区间的直积 \(\mathcal R\)，令 \((\rho,\xi,\zeta)\in\mathcal R\)，\(t=\rho+\xi+\zeta-1\)。以下条件在闭包上一致成立，\(\Delta>0\) 固定，
\[
 \min\big\{\rho-\tfrac12,\ \xi+\zeta-\tfrac12,\ \xi-\zeta,\
 \rho-\zeta,\ t,\ \xi-t,\ \zeta,\
 2-3\rho-\zeta,\ 3-2\rho-4\xi-2\zeta\big\}\ge\Delta ,
 \qquad 0<\rho,\xi,\zeta<1 .
 \tag{2}
\]
特别地，最后一项与 \(\rho>1/2\) 给 \(\xi<1/2\)，又 \(\zeta<\xi\)，故 \(\xi+\zeta<1\)。令 \(q,b\) 为平方自由数，\(a\) 为素数，\((\log_X q,\log_X a,\log_X b)\in\mathcal R\)。在 \(q\mid m,\ ab\mid n\) 时写 \(m=qe,\ n=abj\)。两标记分别为 \(e,j\)，其质量 \(v=\log_X e,\ u=\log_X j\) 与 \(1-\log_Xq,\ 1-\log_X(ab)\) 仅差 \(O(1/L)\)。两余因子自动超过各自平方根。因为 \(a>b\)，\(a\) 是 \(ab\) 唯一超过 \(\sqrt{ab}\) 的素因子。因而选此构型不在原来的 \(q,ab\) 标记上添加重数。

允许再给两个任意正数区间 \(\mathcal E,\mathcal J\)，可随 \(X\) 移动，限制 \(e\in\mathcal E,\ j\in\mathcal J\)。不写限制时均取 \((0,\infty)\)。设
\[
 F_{q,ab}(y)=
 \left(\log_X q-\tfrac12-\tfrac12\log_X(1-y)\right)
 \left(\log_X(ab)-\tfrac12-\tfrac12\log_X y\right),
 \quad Y'=1-I'/X,
\]
\[
 \begin{aligned}
 \mathcal Y(q,ab)&=\{y\in Y':X(1-y)/q\in\mathcal E,\ Xy/(ab)\in\mathcal J\},\\
 I_{q,ab}&=\int_{\mathcal Y(q,ab)}F_{q,ab}(y)\,dy .
 \end{aligned}
\]
取任意 \(|\lambda_{q,b}|,|\alpha_a|\le1\)，允许依赖 \(X\)。定义
\[
 T(\lambda,\alpha)=
 \sum_{q,b,a}\lambda_{q,b}\alpha_a
 \sum_{\substack{m\in I'\cap\mathbb Z\\ q\mid m,\ ab\mid X-m\\
 m/q\in\mathcal E,\ (X-m)/(ab)\in\mathcal J}}
 \mu^2(m)\mu^2(X-m)F_{q,ab}((X-m)/X).
 \tag{3}
\]
式 (1) 的原分项恰取 \(\lambda_{q,b}=\mu(q)\mu(b),\ \alpha_a=-1\)。这时两端都带 Möbius 符号，且 \(T(1,1)\) 是先对每条标记路径取绝对值再求和的质量。

## 2. 输入与传递命题

记 \(e_M(x)=\exp(2\pi i x/M)\)，\(e(x)=e_1(x)\)。把三段分成 \(q\sim Q,\ a\sim A,\ b\sim B\) 的二进盒，\(r\sim R\) 表示 \(R\le r<2R\)，每盒起点 \(Q,A,B\) 分别落在原区间，端盒可截短。以下 \((\rho,\xi,\zeta)=\log_X(Q,A,B)\)，\(H_0=QAB/X=X^t\)。定 \(D=X^{\Delta/80}\)。只需下述**素数矩输入**。对 \(Q/D\le R_0\le QD^2\)，\(H_0/D\le H\le 2D^6 H_0\)，\(H\) 取整数，任意 \(|\gamma_a|\le1\) 支持在 \([A,2A)\) 的素数上，\(0\le h_0\le H\)，要求
\[
 \begin{split}
 Z_{M,w}(\theta)&=(AH)^{-1}
 \sum_{\substack{a\sim A\\ (a,M)=1}}\gamma_a
 \sum_{1\le l\le h_0} e_M(wl\bar a)e(\theta l/a),\\
 \mathcal K_0&=\sum_{R_0\le M<2R_0}\frac1M\sum_{w\bmod M}^{*}|Z_{M,w}(0)|^4\\
 &\ll_\epsilon X^\epsilon \mathcal F(A,H,R_0),\qquad
 \mathcal F(A,H,R_0)=H^{-4}+\frac{R_0}{(AH)^2}+\frac A{R_0H}.
 \end{split}
 \tag{4}
\]
\(H<A\) 由 (2) 保证，所以 \((l,a)=1\) 恒成立。可取本节中的 \(\kappa\) 小于 \(\inf_{\mathcal R}\xi\)。本节中的 \(J=1\) 四次矩推出 (4)。取 Schwartz 函数 \(K\) 使 \(\widehat K\) 在 \([-1,1]\) 恒为 1，\(Y=A/H\)。频率 \(l/a\in[0,1/Y]\) 给 \(Z(0)=\int Z(\theta)Y^{-1}K(\theta/Y)\,d\theta\)。核的绝对值受常数倍尺度 \(Y\) 的 Cauchy 概率密度控制，Hölder 即可。此处只需前缀指示，不要求任意 \(l\) 权。

**传递命题。** 若 (4) 成立，则有
\[
 T(\lambda,\alpha)
 =X\sum_{\substack{q,b,a\\ (a,Xq)=1}}
       \frac{\lambda_{q,b}\alpha_a}{a}\,\mathcal D_X(q,b)\,I_{q,ab}
     +O_{\mathcal R,\Delta}(X^{1-\Delta/800}),
 \tag{5}
\]
其中
\[
 \begin{split}
 D_*&=\prod_p\left(1-\frac{2-\mathbf1_{p^2\mid X}}{p^2}\right),\\
 \delta_p&=\frac{p-1-\mathbf1_{p\parallel X}}{p^2-2+\mathbf1_{p^2\mid X}},
 \qquad
 \mathcal D_X(q,b)=D_*\,\mathbf1_{(q,b)\mid X}
                             \prod_{p\mid qb}\delta_p .
 \end{split}
 \tag{6}
\]
特别地，对任意 \(C>0\)，
\[
 \sup_{I'\subset I,\ \mathcal E,\mathcal J}
 \left|T\big((\mu(q)\mu(b))_{q,b},-1\big)\right|
       \ll_{\mathcal R,\Delta,C} XL^{-C},\qquad
 T(1,1)\gg_{\mathcal R} XL^2\quad
 (I'=I,\ \mathcal E=\mathcal J=(0,\infty)).
 \tag{7}
\]
下界要求三个指数区间均有正长度。式 (5) 为幂节省的渐近展开。式 (7) 的带号结算用经典零点自由区，宣称任意对数节省。不能把 (6) 在每个 \(a,q,b\) 上直接解释为有限计数的精确密度，素因子 \(a\) 在大平方尾中的精确修正已吸收在总误差内。

## 3. 原窗、平方尾和单位余类

以下任意小的 \(X^\epsilon\) 吸收常数次除数函数及对数。每个 \(m\) 的路径数至多 \(\tau(m)\tau(n)^2\)。先删 \(a\mid X\) 的项，因 \(a\mid n\) 且 \(a\ge X^\Delta\)，损失 \(\ll X^{1-\Delta+\epsilon}\)。再删 \((q,X)>D\)，此时 \(m\) 含某个 \(d\mid X,\ d>D\)，损失 \(\ll X^{1+\epsilon}/D\)。在余下项上 \((a,q)=1\) 自动成立。中点若存在且进入删项也已计费。

在 \(Y'\) 上用通常实变量，在 \(\mathcal E,\mathcal J\) 上用自然对数变量。将三个区间的示性函数分别与固定光滑非负、积分为 1、支撑在 \([-1/D,1/D]\) 的缩放核卷积，得 \(\chi,\chi_E,\chi_J\)。第一类端点至多影响 \(O(X/D+1)\) 个整数。对标记端点 \(U_0\)，只需付 \(|\log(e/U_0)|\le 1/D\) 或 \(|\log(j/U_0)|\le 1/D\) 的路径。若有贡献，由
\(1-\rho>\Delta,\ 1-\xi-\zeta>\Delta\) 得 \(U_0\gg X^\Delta\)，其中后一式由 (2) 的最后一项推出。以 \(e\) 为例，先数 \(m\) 得
\[
 \sum_{|\log(e/U_0)|\le1/D}\lfloor X/e\rfloor
      \ll X/D+X/U_0.
\]
\(j\) 同理，再付 \(X^\epsilon\) 路径重数。总窗误差 \(\ll X^{1+\epsilon}/D\)，包括极短区间与任意开闭端点。

令 \(z=a/A\)，在 \([1,2]\) 上连续延伸
\[
 f_z(y)=\chi(y)\chi_E(\log(X(1-y)/q))\,
              \chi_J(\log(Xy/(Azb)))\,F_{q,Azb}(y).
\]
下文固定 \(a\) 时省略下标。现有支撑在 \(y\in[1/4,3/4]\)，链式法则给
\(\|\partial_y^i\partial_z^j f_z\|_\infty\ll_{i,j}D^{i+j}\)。对每个 \(q,a,b\)，三组边界在 \(y\) 上的过渡区总长 \(O(1/D)\)，故 \(\widehat f_z(0)=I_{q,ab}+O(1/D)\)。

将 \(\mu^2(m),\mu^2(n)\) 分别展开成 \(\sum_{s^2\mid m}\mu(s),\ \sum_{r^2\mid n}\mu(r)\)，各取 \(s,r\le D\)。丢失的项须有一端被某个 \(d^2,\ d>D\) 整除。连同两端全部路径及平方除数重数，损失
\[
 \ll X^\epsilon\sum_{D<d\le\sqrt X} X/d^2\ll X^{1+\epsilon}/D.
\]
写 \([x,y]\) 为最小公倍数。因为 \(a>D,\ a>b\)，
\[
 R=[q,s^2]=qW,\quad C=[b,r^2]=bV,\qquad
 W=\frac{s^2}{(s^2,q)},\quad V=\frac{r^2}{(r^2,b)},\quad
 [ab,r^2]=aC.
\]
于是 \(m=RE,\ n=aCJ\)。设 \(h=(R,C),\ d=(R,X)\)，若 \(h\nmid X\) 则和为空。否则 \(h\mid d\)，定义
\[
 k=d/h,\qquad M=R/d,\qquad c=C/h,\qquad X'=X/d.
\]
由 \((R/h,C/h)=1\) 得 \((kM,c)=1\)，同时 \((X',M)=1\)。因 \(k\mid X/h,\ k\mid R/h\) 且 \((a,k)=1\)，有 \(k\mid J\)。置 \(J=kj\)，原条件等价于
\[
 M E+acj=X',\qquad j\equiv w\bar a\bmod M,\qquad w=X'\bar c\bmod M\in(\mathbb Z/M)^\times.
 \tag{8}
\]
反向代回即得所有解，\(f\) 的支撑保证 \(m,n>0\)。式 (8) 中局部变量 \(E,j\) 对应原两个标记 \(WE,Vkj\)，窗口始终通过 \(f(n/X)\) 施于原标记。删去 \(a\mid X\) 后 \((a,R)=1\) 与 \((a,M)=1\) 等价，故依赖 \(a\) 的外部算术限制已全部进入矩的合法权或模互素条件。原非单位 \(X\) 并未当作可逆元使用。

按 \(\widehat f(\theta)=\int f(y)e(-y\theta)\,dy\)，对 (8) 求和得
\[
 \sum_{j\equiv w\bar a\bmod M} f(aCkj/X)
   =\frac{Xh}{aRC}\sum_{l\in\mathbb Z}
       \widehat f\left(\frac{lXh}{aRC}\right)e_M(lw\bar a).
 \tag{9}
\]
此处 \(Mk=R/h\)，这解释了主项与有效频长中 \(h\) 的相反位置。

## 4. 非零频率的第四次矩结算

逐二进盒，固定 \(s,r,W,V,h,d\)。每对 \(s,r\) 的后四个变量只有 \(X^\epsilon\) 种，因为 \(W\mid s^2,\ V\mid r^2,\ h,d\mid X\)。\(q,b\) 的其余条件可全放入外系数 \(\lambda_{q,b}\)。有
\[
 W,V\le D^2,\quad d\le W(q,X)\le WD,\quad
 R_0=QW/d\in[Q/D,QD^2],\qquad M\sim R_0 .
\]
固定 \(W,d\)，\(q\mapsto M\) 单射。固定 \(q\)，\(b\mapsto c=bV/h\) 单射，而且 \(c<2BD^2<Q/D\le M\)，由 (2) 的 \(\rho-\zeta\ge\Delta\) 保证。故 \(b\mapsto w\) 单射。这里的单射只在已固定的组内使用。尤其没有把 \(\lambda_{q,b}\) 拆成两个单变量。

取
\[
 H_*=\frac{QABWV}{hX}=H_0\frac{WV}h,\qquad H=\lceil D^2 H_*\rceil.
\]
由 \(h\le d\le WD\) 得 \(H_*\ge H_0/D\)，也有 \(H_*\le H_0D^4\)，故属于 (4) 的范围。对 \(|l|>H\) 用 \(\widehat f(\theta)\ll_j (D/|\theta|)^j\)，尾和 \(\ll_j H_*D^{2-j}\)。在 (9) 中乘前因子后为 \(O_j(D^{2-j})\)，选 \(j\) 依赖 \(\Delta\) 足够大可支付所有多项式个数的指标。

为核对频率权，吸收 \(A/a,\ Q/q,\ B/b\) 到相应系数。对 \(\sigma=\pm1\)，令
\[
 z=a/A,\quad y=|l|/H,\quad s_0=(q/Q)(b/B),\qquad
 K_{q,b}(z,y)=\widehat f_z\left(\frac{\sigma(H/H_*)y}{z s_0}\right).
\]
在 \([1,2]\times[0,1]\) 上 \(K_{q,b},\partial_z K_{q,b},\partial_y K_{q,b},\partial_{zy}K_{q,b}\) 均为 \(O(D^4)\)。确实，\(H/H_*\ll D^2\)，且 \(\partial_z^j\partial_\theta^i\widehat f_z(\theta)\ll D^j\) 对 \(j=0,1,\ i\le2\) 成立，故混合导至多付 \(O(D^3+D^4+D^2)\)。从右端点积分，写成常数、单前缀、双前缀的积分，例如混合项为
\[
 \int_1^2\!\int_0^1
   \mathbf1_{z\le u}\mathbf1_{y\le v}\,\partial_{uv}K_{q,b}(u,v)\,dv\,du .
\]
先固定 \(u,v\)，再对 \(q,b\) 用 Hölder。这样导数留在外系数，\(a\) 权和 \(l\) 前缀都与 \(M,w\) 无关。负频率只需置 \(w\mapsto-w\)。不能先对每个 \(q,b\) 各自取前缀最大值后套 (4)。

在上述固定组中，所需的矩行满足
\[
 \sum_{q,b\ {\rm 可用}} |Z_{M,\sigma w}(0)|^4\le 2R_0\mathcal K_0 .
\]
由 (9)、两变量积分和 Hölder，该组非零频率和除以 \(X\) 至多
\[
 \begin{aligned}
 &\ll X^\epsilon D^4\frac{h}{A Q B W V}
     AH (QB)^{3/4}
     \bigl(R_0\mathcal F(A,H,R_0)\bigr)^{1/4}\\
 &\ll X^\epsilon D^4\,\frac{hH}{WV}
     \left(\frac{W}{dB}\mathcal F(A,H,R_0)\right)^{1/4}.
 \end{aligned}
 \tag{10}
\]
有 \(hH/(WV)\le2D^2H_0,\ W/d\le D^2\)，且 \(\mathcal F(A,H,R_0)\le D^4\mathcal F(A,H_0,Q)\)，后者逐项用 \(H\ge H_0/D,\ R_0/Q\in[D^{-1},D^2]\)。再付 \(s,r\le D\) 的 \(D^2\) 种选择，(10) 的总和至多
\[
 \ll X^\epsilon D^{10}
   \left(\frac{H_0^4}B\,\mathcal F(A,H_0,Q)\right)^{1/4}
 =X^\epsilon D^{10}
   \left(X^{-\zeta}+X^{-(2-3\rho-\zeta)}
                         +X^{-(3-2\rho-4\xi-2\zeta)}\right)^{1/4}.
 \tag{11}
\]
故相对 \(X\) 的成本为 \(O_\epsilon(X^{-\Delta/8+\epsilon})\)。这一步不需要对 \(X\) 平均。若只用本节中的前界 \(1/J\) 且 \(J=1\)，(11) 内多 \(X^{4t-\zeta}\) 一项，在下文两例上都是正指数。

## 5. 零频率、完整局部因子与 Möbius 相消

零频 (9) 除以 \(X\) 后单项为
\[
 \frac{\widehat f(0)}a\,
 \frac{\mathbf1_{([q,s^2],[b,r^2])\mid X}}{[q,b,s^2,r^2]} .
 \tag{12}
\]
保留 \((a,Xq)=1\)。先在 (12) 的代数表达式内把 \(s,r\) 放回全部正整数，乘原系数 \(\mu(s)\mu(r)\)。对 \(s>D\) 或 \(r>D\) 绝对求和，用
\[
 \sum_{\substack{q,b,s,r\ge1\\\text{各自平方自由}}}
 \frac{(qb)^{-\epsilon}(sr)^{1/4}}{[q,b,s^2,r^2]}<\infty .
 \tag{13}
\]
这是因为每素数的非常数项总和至多 \(3p^{-1-\epsilon}+12p^{-3/2}\)。于是长尾 \(\ll_\epsilon X^{2\epsilon}D^{-1/4}\sum_{a\le X}1/a\)。这一步延长的是简化后的零频系数，不对 \(s,r>D\) 再断言 \([ab,r^2]=a[b,r^2]\)。

恢复 \((q,X)>D\) 的项，按某个 \(z\mid X,\ z>D,\ z\mid q\) 作上界。强制 \(z\mid q\) 后，(13) 中每个 \(p\mid z\) 的局部和至多 \(15/p\)，故恢复量 \(\ll_\epsilon X^{O(\epsilon)}/D\)，用 \(15^{\omega(z)}\tau(X)\ll_\epsilon X^{O(\epsilon)}\)。同理把 \(\widehat f(0)\) 换回 \(I_{q,ab}\) 的代价 \(\ll_\epsilon X^{O(\epsilon)}/D\)，因两积分只差 \(O(1/D)\)。全段误差均相对 \(X\) 计。

延长后的 \(s,r\) 和按 CRT 恰为 \(q\mid m,\ b\mid X-m\) 且两端平方自由的局部密度乘积。逐素数模 \(p^2\) 计数如下。

* \(p\nmid qb\) 时排除 \(m=0,X\bmod p^2\)，余 \(p^2-2+\mathbf1_{p^2\mid X}\) 类。
* \(p\) 恰除一端的标号 \(q\) 或 \(b\) 时，该端须为模 \(p^2\) 的非零 \(p\) 倍数，若 \(p\parallel X\) 还要删另一端为零的一个类。余 \(p-1-\mathbf1_{p\parallel X}\) 类。
* \(p\mid(q,b)\) 时必须 \(p\mid X\)，满足后同上一条。共同素数只计一次。特别地 \(2\parallel X\) 时偶数 \(q\) 或 \(b\) 贡献为零。

这给出 (6)。合并 (11) 与各尾项，最大相对成本 \(\ll_\epsilon X^{O(\epsilon)}D^{-1/4}\)，取 \(\epsilon\) 充分小即得 (5)。

现在把 (5) 中的 \(\lambda_{q,b}\) 换成 \(\mu(q)\beta_b\)，\(|\beta_b|\le1\)，保留任意 \(\alpha_a\)。在平方自由数上记 \(\delta(z)=\prod_{p\mid z}\delta_p\)。固定 \(b,a\)，写 \(q=gr\)，\(g=(q,b)\mid(b,X)\)。因 \(a>b,\ (a,X)=1\)，其余要求化为 \((r,ab)=1\)。于是
\[
 \mu(q)\mathcal D_X(q,b)=D_*\,\delta(b)\mu(g)\mu(r)\delta(r)
\]
对合法平方自由 \(r\) 成立。且 \(r\ge Q/b\gg X^\Delta\) 在各个盒上成立。需用的均匀估计为
\[
 \sum_{\substack{x\le r\le x'\\ (r,F)=1}}\mu(r)\delta(r)\ll_{C,\Delta}L^{-C},
 \qquad X^{\Delta/2}\le x\le x'\le X,\quad F=ab\le X .
 \tag{14}
\]
约定非平方自由 \(r\) 的被加数为零。为证明 (14)，将左端系数写成 \((\mu(n)/n)*h_F\)，其中 \(h_F\) 乘性且
\[
 h_F(p^j)=\big(p^{-1}-\mathbf1_{p\nmid F}\delta_p\big)p^{1-j}\quad(j\ge1).
\]
由 \(\delta_p=p^{-1}+O(p^{-2})\) 一致成立，
\[
 \sum |h_F(k)|\ll\prod_{p\mid F}(1-1/p)^{-1}\ll L^{O(1)},\qquad
 \sum |h_F(k)|k^{1/4}\ll_\epsilon X^\epsilon .
\]
第二积在 \(p\mid F\) 的因子为 \(1+O(p^{-3/4})\)，用除数界即够。卷积中 \(k>\sqrt x\) 的部分以 \(Lx^{-1/8}X^\epsilon\) 控制。其余项的 \(\mu(n)/n\) 和下限至少 \(\sqrt x\)，按 SV-57 第 2 节使用的经典 \(M(y)\ll y\exp(-c\sqrt{\log y})\) 作分部求和，得 (14)。这个证明不需要 Dirichlet 特征族的零点估计。

固定 \(y,a,b\) 后，\(F_{q,ab}(y)\) 关于 \(\log_X q\) 为有界仿射函数，\(X(1-y)/q\in\mathcal E\) 只再截一个区间，故乘积总变差有界。对 \(y\) 积分得 \(I_{q,ab}\) 关于 \(q\) 总变差一致有界，(14) 可再经分部求和带上该因子。用 \(0\le\delta_p\le1/p\) 和
\[
 \sum_{b\le X}\delta(b)\sum_{g\mid(b,X)}1\le \sum_{b\le X}\tau(b)/b\ll L^2,
 \qquad \sum_{a\le X}1/a\ll L
\]
（左端的 \(b\) 限平方自由），任意增大 (14) 中 \(C\) 即得 (7) 第一式。对一般 \(\lambda_{q,b}\)，只能保留 (5) 的主项。

## 6. 正权对照、两个参数盒与未付项

为验证 (7) 的相消有实质内容，取全窗和正权。由 (2)，\(I_{q,ab}\gg_\Delta1\)。固定大常数 \(y_0\)，在完整二进盒 \(Q\times B\) 中先令 \(q,b\) 均无 \(p\le y_0\) 的素因子。由固定模数的 CRT，其比例趋于 \(\prod_{p\le y_0}(1-1/p)^2\gg(\log y_0)^{-2}\)。再删去含某个 \(p^2,\ p>y_0\) 的 \(q\) 或 \(b\)、有公共素因子的对、以及 \(\sum_{p\mid qb}p^{-1}>1\) 的对，总比例 \(O(\sum_{p>y_0}p^{-2})=O(1/y_0)\)。最后一类只需估计该非负和的均值。给定 \(a\)，再删 \(a\mid q\) 的 \(O(1/a)\) 比例，仍有 \(\gg QB\) 对。这些对满足
\[
 \mathcal D_X(q,b)\ge \frac{D_*}{qb}\prod_{p\mid qb}(1-2/p)\gg\frac1{qb},
\]
用 \(D_*\ge\prod_p(1-2/p^2)>0\)。三个指数区间长度均固定为正时，有 \(\gg_{\mathcal R} L^2\) 个完整 \(Q\times B\) 盒，且素数定理给出 \(\sum_a 1/a\gg_{\mathcal R}1\)，删去 \(a\mid X\) 损失 \(o(1)\)。故 (5) 确实给 \(T(1,1)\gg XL^2\)。此下界针对带标记路径的总质量，不是互异素对数。

以下端点均以千分之一为单位，区间左闭右开。表中余量为 (11) 括号中三项的节省指数下确界，比较量 \(u_0=1-\xi-\zeta,\ v_0=1-\rho\) 使用最大值。

| \(\rho\) | \(\xi\) | \(\zeta\) | 三余量 | \(5v_0+2u_0\) | \(u_0+6v_0\) |
|---|---|---|---|---|---|
| [565,567) | [313,315) | [285,287) | .285, .012, .032 | 2.979 | 3.012 |
| [568,570) | [319,321) | [279,281) | .279, .009, .014 | 2.964 | 2.994 |

两例均可取 \(\Delta=.009\)，故 (5) 可取误差 \(O(X^{1-10^{-5}})\)。第二例在 \(u_0+6v_0<3\) 一侧仍可单独处理，原因是只挑出了特定尺寸的唯一大素因子。没有推出整个 \((u,v)\) 区域上的消去。对 \(5v+2u=3\) 等直线的比较仅用于核算参数，不把函数域界当作整数前界。

还可将分项按 \(m\leftrightarrow n\) 反射。在上述两盒中，\(q\) 与 \(ab\) 的指数区间互不相交，所以两个方向在有序的除数标记上也不重叠。任意有限个满足 (2) 且同方向互不重叠的矩形可以相加。加入反射项须另行证明不交，或对交集扣重。

**参数投影。** 固定 \(0<u_0,v_0<1/2\)，置 \(\rho=1-v_0,\ \xi+\zeta=1-u_0\)。存在正余量的 (2) 当且仅当下区间非空，
\[
 \max\{(1-u_0)/2,\ 2-u_0-3v_0\}<\xi<u_0+v_0-\tfrac12 .
 \tag{15}
\]
确实，左端第一项给 \(a>b\) 与 \(\zeta<1/2<\rho\)，第二项比 \(t=1-u_0-v_0\) 多 \(1-2v_0>0\)，右端小于 \(1/2<1-u_0\)。剩余两项正是 (11) 的第二、第三个严格余量。等价地 \(3u_0+2v_0>2,\ 4u_0+8v_0>5\)。在这些点上只能取 (15) 内的因子分项。靠边若余量趋于零则不能援引固定 \(\Delta\) 的结论。

**可选的多素因子版本。** 用[总论](README.md)中任意粗糙平方自由分母的矩，可把单素数 \(a\) 换成下述可唯一恢复的积，并从 (2) 删去 \(\xi-\zeta\) 项。预先给定素数集合 \(\mathcal P\subset(X^\kappa,\infty)\)，可随 \(X\) 变动。对平方自由的余因子 \(C_0\mid n\) 取 \(a=\prod_{p\mid C_0,\ p\in\mathcal P}p,\ b=C_0/a\)。在系数中令 \(a\) 的素因子全属 \(\mathcal P\)，\(b\) 无此类素因子，故 \((a,b)=1\)，也没有分解重数。取 \(\alpha_a=\mu(a),\ \lambda_{q,b}=\mu(q)\mu(b)\) 并附上这些限制。比如可在第二盒选 \(X^{.15}<p<X^{.17}\) 作 \(\mathcal P\)，使 \(a\) 必为两素数积。

置 \(D=X^\lambda,\ \lambda=\min(\kappa/2,\Delta/80)\)。现在 \(1-\xi-\zeta>\Delta\) 仍由 \(2\xi+\zeta\le 1-3\Delta/2\) 得出。删掉 \((a,X)>1\) 的项至多 \(\ll X^{1-\kappa+\epsilon}\)，因为有 \(p\mid X,\ p>X^\kappa,\ p\mid n\)。小平方与 \(a\) 互素，零频部分只需 \((a,b)=1\)，故 (12) 至 (14) 仍适用。对 (4) 的完整 \(l\) 行按 \(g=(a,l)\) 分组。固定 \(g\le H\) 后置 \(a=ga',\,l=gl'\)，在 \((g,M)=1\) 上相位精确约去 \(g\)，并有 \((a',l')=1\)。矩行的新参数为 \(A'=A/g,\ H'=\lfloor H/g\rfloor\)，系数为 \(\gamma_{ga'}\)，前缀为 \(\lfloor h_0/g\rfloor\)。归一化系数 \(A'H'/(AH)\le g^{-2}\)。取四次绝对幂后可放宽 \((g,M)=1\)。由
\[
 \mathcal F(A',H',R_0)\ll g^4\mathcal F(A,H,R_0)
\]
及第 2 节的卷积取点，\(L^4\) 三角不等式的总损失至多 \(O(\sum_{g\le H}1/g)\)，可用 \(X^\epsilon\) 吸收。因此 (5) 的误差可改为 \(O(X^{1-\lambda/10})\)，(7) 的带号上界仍成立。任意集合 \(\mathcal P\) 可能为空，此处不推广正权下界。

**边界。** 本页的 (4) 由[总论](README.md)及取点引理给出。去掉上述带号分项后，其余原标记仍缺乏 \(>-B_I\) 的带严格余量下界。例如 \(ab\) 所占的余因子本身为素数、没有本尺寸的大素因子、或 \(q\) 不在给定窗时均未由这一步处理。SV-57 的单侧结算专用于其完整权，不能将其再逐分项扣除。本稿没有给出 1+1 的正性或任一真素源上的均匀分布。
