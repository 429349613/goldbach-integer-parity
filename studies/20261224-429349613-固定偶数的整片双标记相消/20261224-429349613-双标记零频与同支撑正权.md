# 整片双标记的零频结算与同支撑正权

本稿固定一个充分大的偶整数 \(X\)，所有估计逐 \(X\) 成立。证明从原标记到保留非零频的近似式、其中零频的均匀消去及原标记正权的双边同阶。这里没有真素数源假设，不用 RH、Dirichlet GRH 或关于素对的分布输入。尚需估计的非零频列在 (6)。

## 1. 对象与结论

令 \(L=\log X,\ l=\log L,\ \kappa=\sqrt{\log l}/l,\ D=X^{\kappa/100}\)，记 \(\log_X^+ t=\max(0,\log t/L)\)。对整数 \(x>1\) 写
\[
 U(x)=\mu^2(x)\sum_{e\mid x}\mu(e)\log_X^+(\sqrt x/e),
 \qquad Z(x)=\mu(x)U(x)
 =\mu^2(x)\sum_{q\mid x}\mu(q)\log_X^+(q/\sqrt x).
\]
最后一式对平方自由 \(x\) 换 \(q=x/e\)，其余点两边皆零。互补后
\(U-Z=\mu^2(x)\sum_{e\mid x}\mu(e)\log_X(\sqrt x/e)
=\mu^2(x)\Lambda(x)/L=\mathbf1_{\mathbb P}(x)\log_X x\)。
故有序真素对的加权展开包含 \([Z,Z]\)。以下仅处理其中一块，不预删偶数、公共因子或中点。

固定一个紧长方形 \(\mathcal R\subset(1/2,1)^2\)，由[总论](README.md)指定适用的更小范围。取 \(\eta>0\) 使其坐标都在 \([1/2+\eta,1-\eta]\)。写
\[
 (\rho,c)=(\log_X q,\log_X C)\in\mathcal R,\quad
 v=1-\rho,\quad u=1-c,\quad m=qe,\quad n=Cj=X-m .
\]
实际标记指数为 \(\log_X e=v+O(1/L),\ \log_X j=u+O(1/L)\)。中央窗 \(I=(X/3,2X/3)\)，任取 \(I'\subset I\) 子区间，正数区间 \(\mathcal E,\mathcal J\) 可移动、可无界或退化，端点任意开闭。设 \(Y'=1-I'/X\)，
\[
 F_{q,C}(y)=\big(\rho-\tfrac12-\tfrac12\log_X(1-y)\big)
             \big(c-\tfrac12-\tfrac12\log_X y\big),\quad
 I_{q,C}=\int_{Y'}\mathbf1_{\mathcal E}(X(1-y)/q)
          \mathbf1_{\mathcal J}(Xy/C)F_{q,C}(y)\,dy .
\]
两对数在原窗均已为正。允许系数 \(|a(q,C)|\le \tau(q)^K\tau(C)^K\)，其中 \(K\ge0\) 固定，定义
\[
 \mathcal T(a)=
 \sum_{q,C}a(q,C)\!\!\sum_{\substack{m\in I'\cap\mathbb Z,\ n=X-m\\
 q\mid m,\ C\mid n,\ m/q\in\mathcal E,\ n/C\in\mathcal J}}
 \mu^2(m)\mu^2(n)F_{q,C}(n/X).                                      \tag{1}
\]
全文 \(q,C\) 按上述矩形求和。原权 \(a(q,C)=\mu(q)\mu(C)\) 对每对标记恰计一次。一般的 \(a(q,C)=\mu(q)\gamma(C)\) 允许 \(\gamma\) 随 \(X\) 变化，且可在非平方自由 \(C\) 上非零。原和由 \(\mu^2(n)\) 自动排除此类项，平方截断后须保留原先选定的系数。

记
\[
 B_X=\prod_p\Big(1-\frac{2-\mathbf1_{p^2\mid X}}{p^2}\Big),\qquad
 g(p)=\frac{p-1-\mathbf1_{p\parallel X}}{p^2-2+\mathbf1_{p^2\mid X}},
 \qquad g(z)=\prod_{p\mid z} g(p),
\]
\[
 \delta_X(q,C)=\mu^2(q)\mu^2(C)\mathbf1_{(q,C)\mid X}\,
                  B_X g(qC).
\]
共同素数仅计一次。以下写 \(O_A\) 时可依赖 \(\mathcal R,K\)。本稿证明对每个固定 \(A>0\)，一致地有
\[
 \begin{aligned}
 \mathcal T(a)&=X\sum_{q,C}a(q,C)\delta_X(q,C) I_{q,C}
                  +\mathcal N_D(a)+O_A(XL^{-A}),\\
 \mathcal T(\mu(q)\gamma(C))&=\mathcal N_D(\mu(q)\gamma(C))+O_A(XL^{-A})
                   \qquad (|\gamma(C)|\le\tau(C)^K).
 \end{aligned}                                                       \tag{2}
\]
第二行只在整条 \(q\) 权仍为 \(\mu(q)\) 乘区间限制时使用。第一行适用于联合系数，不假定联合主项有相消。另有不依赖 \(\mathcal N_D\) 的正权结论，对两边均有固定正长度的矩形、\(I'=I,\ \mathcal E=\mathcal J=(0,\infty)\)，
\[
 \mathcal T(1)=\mathcal T(|\mu(q)\mu(C)|)
       \asymp_{\mathcal R} XL^2\prod_{p\mid X}(1+1/p)
       \asymp_{\mathcal R} XL^2 X/\varphi(X).                           \tag{3}
\]
这是原标记逐路径取绝对值的总量，不能解释为互异素对数。

## 2. 在原整数上删尾和光滑化

对 \(z\le X^{O(1)}\) 用标准除数界 \(\tau(z)^{O_K(1)}\le X^{O_K(1/l)}=D^{o(1)}\)，下文的 \(D^{o(1)}\) 也吸收任意固定次对数。每个 \(m,n\) 上的全部路径、系数绝对值及平方展开重数至多此量。

先删 \((q,X)>D\)。必有 \(z\mid X,\ z>D,\ z\mid m\)，损失
\(\ll D^{o(1)}\sum_{z\mid X,z>D} X/z\ll XD^{-1+o(1)}\)。
固定非负、积分为 1、支撑于 \([-1,1]\) 的光滑核，以尺度 \(1/D\) 分别卷积
\(\mathbf1_{Y'},\mathbf1_{\log\mathcal E},\mathbf1_{\log\mathcal J}\)，得 \(\chi,\chi_E,\chi_J\)。令
\[
 f_{q,C}(y)=\chi(y)\chi_E\big(\log (X(1-y)/q)\big)
              \chi_J\big(\log(Xy/C)\big)F_{q,C}(y),                     \tag{4}
\]
在 \([1/4,3/4]\) 外取零。中央窗端点只影响 \(O(X/D+1)\) 个整数。标记端点 \(U\) 只有在 \(U\gg X^\eta\) 时可能有贡献，此时
\[
 \sum_{|\log(e/U)|\le1/D}\lfloor X/e\rfloor\ll X/D+X/U,
\]
而 \(j\) 同理。补上其余路径重数得总误差 \(O(XD^{-1+o(1)})\)，极短窗和端点碰整数也在内。每对 \(q,C\) 的边界过渡区在 \(y\) 轴总长 \(O(1/D)\)，故 \(\widehat f_{q,C}(0)=I_{q,C}+O(1/D)\)。对连续尺度 \(z\in[1,2]\) 置 \(C=C_0z\)，有 \(\|\partial_y^i\partial_z^j f_{q,C_0 z}\|_\infty\ll_{i,j}D^{i+j}\)。若 \(C=ab\) 并固定 \(b\)，同样适用于 \(z=a/A_0\)。

展开 \(\mu^2(m)=\sum_{s^2\mid m}\mu(s)\)、\(\mu^2(n)=\sum_{r^2\mid n}\mu(r)\)，截取 \(s,r\le D\)。截断差要求至少一端被某个 \(t^2,\ t>D\) 整除，连同全部重数至多
\[
 D^{o(1)}\sum_{D<t\le\sqrt X} 2X/t^2\ll XD^{-1+o(1)} .
\]
上述任意一项均为 \(O_A(XL^{-A})\)。

## 3. 非单位目标的精确同余与 Poisson 公式

对每个保留的 \(q,C,s,r\) 写
\[
 R=[q,s^2]=qW,\quad W=s^2/(s^2,q),\qquad
 T=[C,r^2]=CV,\quad V=r^2/(r^2,C),\qquad h=(R,T),\quad d=(R,X).
\]
若 \(h\nmid X\) 则无解。否则 \(h\mid d\)，置
\[
 k=d/h,\quad M=R/d,\quad t=T/h,\quad X'=X/d,\qquad
 w=X'\overline{t}\pmod M.
\]
有 \((t,kM)=(X',M)=1\)。写 \(m=RE,\ n=TJ_0\)，从
\((R/h)E+tJ_0=X/h\) 得 \(k\mid J_0\)，故 \(J_0=kJ\)。等价条件为
\[
 ME+tJ=X',\qquad J\equiv w\bmod M.
\]
反向按 \(J\) 唯一恢复 \(E\)，原始标记为 \(e=WE,\ j=VkJ\)，正性由支撑保证。尤其 \(w\) 是单位，无须假设 \(X\) 是单位。按
\(\widehat f(\theta)=\int f(y)\exp(-2\pi i y\theta)\,dy,\quad
\mathrm e_M(z)=\exp(2\pi i z/M)\)，有
\[
 \sum_{J\equiv w\bmod M} f_{q,C}(TkJ/X)
 =\frac{Xh}{RT}\sum_{\nu\in\mathbb Z}
       \widehat f_{q,C}\!\left(\frac{\nu Xh}{RT}\right)
       \mathrm e_M(\nu w),                                            \tag{5}
\]
因为 \(TkM=RT/h=[R,T]\)。因而 (2) 中保留的项精确为
\[
 \boxed{\displaystyle
 \mathcal N_D(a)=
 \sum_{\substack{q,C\\ (q,X)\le D}}a(q,C)
 \sum_{\substack{s,r\le D\\h\mid X}}\mu(s)\mu(r)
 \frac{Xh}{RT}\sum_{\nu\ne0}
       \widehat f_{q,C}\!\left(\frac{\nu Xh}{RT}\right)
       \mathrm e_M\!\left(\nu (X/d)\overline{T/h}\right).}              \tag{6}
\]
这里 \(W,V\le D^2,\ h\le d\le W(q,X)\le WD\)。若先分 \(q\sim Q,\ C\sim B\) 并固定 \(W,V,h,d\)，则
\[
 H_*=\frac{QBWV}{hX},\qquad QB/(DX)\le H_*\le D^4 QB/X,\quad
 M\sim QW/d,\quad Q/D\le QW/d\le QD^2.
\]
在 (6) 可对任何固定 \(\varepsilon_0>0\) 截至
\(H=\lceil X^{\varepsilon_0} H_*\rceil\)。对每条路径，乘 (5) 的前因子后，频尾由 \(i\) 次分部积分至多
\(O_i(D^i X^{-(i-1)\varepsilon_0})\)。取 \(i>2+10/\varepsilon_0\) 固定，总尾为 \(O(X^{-2})\)。若 \(C\) 为几个二进变量的积，\(B\) 取其下端点之积，只变绝对常数。这里没有用随 \(X\) 变化的分部次数，亦不把 \(D^{-i}\) 对固定 \(i\) 当成固定幂节省。

## 4. 恢复零频的完整平方筛

零频除去 \(X a(q,C)\widehat f_{q,C}(0)\) 后恰为
\[
 \sum_{s,r\le D}\frac{\mu(s)\mu(r)\mathbf1_{([q,s^2],[C,r^2])\mid X}}
                         {[q,C,s^2,r^2]}.
\]
先在此代数式中延长 \(s,r\)。取 \(\sigma=1/L\)，有
\[
 \sum_{\substack{q,C\ge1\\s,r\ {\rm squarefree}}}
 \frac{\tau(q)^K\tau(C)^K(qC)^{-\sigma}(sr)^{1/4}}
      {[q,C,s^2,r^2]}
 \ll_K (1+L)^{O_K(1)} .                                               \tag{7}
\]
确实，记 \(i,j\) 为 \(p\) 在 \(q,C\) 中的指数。在 \(p\nmid sr\) 时，\(\max(i,j)=1\) 贡献 \(O_K(p^{-1-\sigma})\)，大于 1 贡献 \(O_K(p^{-2})\)。在 \(p\mid sr\) 时总贡献至多
\[
 3p^{1/2}\sum_{a\ge0}(a+1)^{2K+2}p^{-\max(a,2)}\ll_K p^{-3/2}.
\]
欧拉积由常数乘 \(\zeta(1+\sigma)^{O_K(1)}\) 控制。原 \(q,C\le X\) 故 \((qC)^\sigma\le e^2\)。平方尾和替换 \(\widehat f(0)\) 为 \(I_{q,C}\) 的总成本为 \(O_K(X D^{-1/4}(1+L)^{O_K(1)})\)。固定的正 \(\sigma\) 会带来 \(X^{2\sigma}\) 损失，此处必须避免。

延长后的绝对收敛和按 CRT 等于 \(\delta_X(q,C)\)。若 \(q\) 或 \(C\) 含平方，对应素数处系数为零。其余情形模 \(p^2\) 逐类计数如下。

* \(p\nmid qC\) 时去掉 \(m\equiv0,X\bmod p^2\)，余 \(p^2-2+\mathbf1_{p^2\mid X}\) 类。
* \(p\) 只除一个标号时，指定端取非零的 \(p\) 倍数，若 \(p\parallel X\) 再去掉令另一端为零的一类，余 \(p-1-\mathbf1_{p\parallel X}\) 类。
* \(p\mid(q,C)\) 还须 \(p\mid X\)，相容时同上一条。若 \(2\parallel X\)，偶数标号的局部密度为零。

特别地，\(0\le g(p)\le 1/p,\ g(p)=1/p+O(p^{-2})\) 一致成立，且 \(\delta_X(q,C)\le1/[q,C]\)。最后恢复 \((q,X)>D\)。由
\[
 \sum_{C\le X}\frac1{[q,C]}=\frac1q\sum_{b\mid q}\varphi(b)
           \sum_{\substack{C\le X\\b\mid C}}\frac1C
 \le \frac{\tau(q)(1+L)}q
\]
得成本至多
\[
 XD^{o(1)}\sum_{\substack{z\mid X\\z>D}}\sum_{\substack{q\le X\\z\mid q}}\frac1q
 \ll X D^{-1+o(1)} .
\]
这就证明 (2) 第一行。此步骤不需把 \(C\) 分成因子，也没有要求 \(C\) 与 \(r\) 互素。

## 5. 一条 Möbius 权足以消去零频

现在 \(a(q,C)=\mu(q)\gamma(C)\)，只在完整零频内限 \(C\) 平方自由。写 \(b=(q,C)\mid(C,X),\ q=bz,\ (z,C)=1\)。于是
\[
 \mu(q)\delta_X(q,C)= B_X g(C)\mu(b)\mu(z)g(z).
\]
不能假设 \(C<q\)，也不能由 \(q\) 大直接推断 \(z\) 大。先单列 \(b>X^{1/4}\)。利用 \(b\mid X,\ b\mid C,\ g(C)\le1/C\) 得这部分除以 \(X\) 后的总量至多
\[
 \ll D^{o(1)}\sum_{\substack{b\mid X\\ b>X^{1/4}}}
         \sum_{\substack{C\le X\\ b\mid C}}\frac1C\sum_{z\le X}\frac1z
 \ll X^{-1/4+o(1)} .
\]
其余 \(b\) 给 \(z\ge X^{1/4}\)。对任意 \(C\le X\) 及任意区间 \(J\subset[X^{1/4},X]\)，有
\[
 \sum_{\substack{z\in J\\ (z,C)=1}}\mu(z)g(z)\ll_A L^{-A}.              \tag{8}
\]
证明时将系数写作 \((\mu(n)/n)*H_C\)，其中 \(H_C\) 乘性，
\[
 H_C(p^j)=p^{-j}\big(1-\mathbf1_{p\nmid C}p g(p)\big)\quad (j\ge1).
\]
比较各素数幂即得此恒等式。由 \(g(p)\) 的一致界，
\[
 \sum_k |H_C(k)|\ll\prod_{p\mid C}(1-p^{-1})^{-1}
      \le\zeta(2)\sum_{d\mid C}1/d\ll 1+L,\quad
 \sum_k |H_C(k)| k^{1/4}\ll\prod_{p\mid C}(1-p^{-3/4})^{-1}
      \le 3^{\omega(C)}=X^{o(1)} .
\]
卷积中 \(k>X^{1/8}\) 部分至多 \(O((1+L)X^{-1/32+o(1)})\)。其余 \(k\) 的内和下限不小于 \(X^{1/8}\)，用经典素数定理的 Möbius 余项
\(\sum_{n\le y}\mu(n)\ll y\exp(-c_0\sqrt{\log y})\) 分部求和，即得 (8)。此处只用普通 Möbius 前缀和。

固定 \(y,C,b\)，原矩形的 \(q\) 轴和 \(X(1-y)/(bz)\in\mathcal E\) 只截一个区间，\(F_{bz,C}(y)\) 关于 \(\log_X z\) 为有界仿射函数。故 (8) 经分部求和后可带上此权，再对 \(y\) 积分，一致覆盖 \(I',\mathcal E,\mathcal J\)。外部总成本为
\[
 \sum_{C\le X}\frac{\tau(C)^K}{C}\sum_{b\mid(C,X)}1
 \le \sum_{C\le X}\frac{\tau(C)^{K+1}}C\ll_K (1+L)^{O_K(1)},
\]
末式与 (7) 同样在指数 \(1+1/L\) 取欧拉积。增大 (8) 的对数节省即得 (2) 第二行。这里保留 \(\gamma(C)\) 的整条原系数，未按 \(C\) 的不同因子分解重复计费。

## 6. 原标记正权的独立核算

先作上界。原标记对应 \(e,j\le X^{1/2-\eta}\)，两对数有界。对每对 \(e,j\)，有解须 \((e,j)\mid X\)，解数至多 \(X/[e,j]+1\)。写 \(b=(e,j)\)，去掉余因子的互素限制后得
\[
 \mathcal T(1)\ll XL^2\sum_{b\mid X}1/b+X^{1-2\eta}
 \ll XL^2\prod_{p\mid X}(1+1/p).
\]
最后用 \(\prod_p(1-p^{-2})^{-1}=\zeta(2)\)。对下界，取互补指数 \(1-\rho,1-c\) 各自范围的固定正长度内区间 \(V_0,U_0\)。限 \((\log_X e,\log_X j)\in V_0\times U_0\) 时，对全中央窗和充分大 \(X\)，两原标号自动在矩形内，且 \(F_{q,C}\gg_{\mathcal R}1\)。记此时去掉对数权的平方自由标记数为 \(P\)。直接按短标记 \(e,j\) 计数，得
\[
 P=\frac X3\sum_{e,j}\delta_X(e,j)+O_A(XL^{-A}).
\]
确实，仍按第 2 节截平方尾，对固定 \(e,j,s,r\) 数 CRT 等差列产生 \(O(1)\) 的取整误差，总计
\(O(X^{1-2\eta}D^2)\)。主系数按 (7) 恢复全平方筛即可。此处未删 \((e,X)>D\)，也不需要估计 (6)。

以下证明 \(\sum_{e,j}\delta_X(e,j)\gg_{\mathcal R} L^2\prod_{p\mid X}(1+1/p)\)，保留随 \(X\) 变化的共同因子。固定足够大常数 \(Y\) 及 \(\epsilon=Y^{-1/2}\)。取
\[
 b\mid\operatorname{rad}X,\quad p\mid b\Rightarrow p>Y,\quad
 b\le X^{\eta/2},\quad \sum_{p\mid b}1/p\le\epsilon .
\]
这些 \(b\) 的 \(1/b\) 权总和 \(\gg_Y \prod_{p\mid X}(1+1/p)\)。去掉小素数因子只损固定比例。在其余除数上按 \(1/b\) 归一化，\(\sum_{p\mid b}1/p\) 的均值至多 \(\sum_{p>Y}1/(p(p+1))\ll Y^{-1}\)，由 Markov 剔除超过 \(\epsilon\) 的少量。过大 \(b\) 的总权至多 \(X^{-\eta/2}\tau(X)=o(1)\)。

固定上述 \(b\)，取 \(e=be',\ j=bj'\)。\(e',j'\) 在各自允许范围中均有 \(\gg_{\mathcal R}L\) 个完整二进区间，起点 \(\gg X^{\eta/2}\)。任取一对这样的区间，先限 \(e',j'\) 无 \(p\le Y\) 的素因子。由固定模数计数与 Mertens 乘积估计，比例
\(\prod_{p\le Y}(1-1/p)^2+o(1)\gg(\log Y)^{-2}\)。再删下列情形。

* \(e'j'\) 含某个 \(p^2,\ p>Y\)，包括 \(e',j'\) 有公共素因子。
* \((e'j',b)>1\) 或 \(\sum_{p\mid e'j'}1/p>1\)。

在完整二进区间中含 \(d\) 倍数的比例至多 \(O(1/d)\)，故第一类比例 \(O(\sum_{p>Y} p^{-2})\)。第二类由并集及非负均值估计，比例 \(O(\epsilon+\sum_{p>Y}p^{-2})\)，其中均值只取 \(p>Y\)。合计 \(O(Y^{-1/2})\)，取 \(Y\) 充分大后每盒仍保留正比例。对这些互素平方自由余因子，有 \((e,j)=b\)，因而不同 \(b\) 不重计。又 \(B_X\gg1,\ p g(p)\ge1-2/p\)，故
\[
 \delta_X(e,j)=B_X g(be'j')\gg 1/(be'j').
\]
每盒至少贡献常数乘 \(1/b\)，先累加二进盒再累加 \(b\) 即证 (3)。窗口可任意移动时只保留上界，空窗当然不具备同阶下界。
