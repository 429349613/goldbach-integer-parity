# 固定目标的非零频估计与坏整数

## 从整除条件独立得到的第一步

记 \(L=\log X,\ \ell=\log L,\ \kappa=\sqrt{\log\ell}/\ell,\ Y=X^\kappa,\ D=Y^{1/100}\)。
先限 \((q,X)\le D, r,s\le D\)，置 \(R=[q,s^2],\ d=(R,X),\ M=R/d\)。
对于 \(C=ab\) 和 \(P^-(a)>Y\)，有 \(T=[C,r^2]=aT_0,\ T_0=[b,r^2]\)，即使 \((a,b)>1\) 仍成立。
若 \(h=(R,T)\mid X\)，则 \(h\mid d\le D^3<Y\)，因而 \((a,R)=1,\ h=(R,T_0)\)。
反之，后两条件连同 \((R,T_0)\mid X\) 足够。
令 \(n=Tz\)，则 \(z\equiv (X/h)\overline{(T/h)}\pmod{R/h}\)。
故相位恰为 \(e_M(k(X/d)\overline{T_0/h}\,\bar a)\)，前因子为 \(Xh/(RT)\)。
这把所有非平凡的 \(a\) 与模数相互作用收在 \((a,M)=1\) 同 \((a,R)=1\) 的等价限制里，因为 \(d<Y\)。

后文的 \(\log\) 均为自然对数。这里估计的是整数标记的光滑截断和的非零频，以及坏整数的绝对质量。联合零频的主项相消、分解覆盖所有 \(C\) 的恒等式另计。本节不调用 RH、GRH、真素对输入或对 \(X\) 的平均。

## 1. 窄盒递推在变粗糙度下的一致性

以下重新核对相同参数下的 [连续差核](../reciprocal-moment/continuous.md)、[共享素因子](../reciprocal-moment/shared.md)、[局部补偿](../reciprocal-moment/local.md) 中用到的尺度与常数。取
\[
 0<\eta<1/10\ \text{固定},\qquad
 \nu=\kappa\eta/200,\quad \delta_0=X^{-3\nu}.
\]
本节 \(\preceq\) 允许乘
\[
 \mathfrak l_X=\exp\{O_\eta(L/\ell+\kappa^{-1}+\ell)\}=X^{o_\eta(\kappa)}
             =X^{o(\nu)} .
\]
各处常数可以不同。其固定次幂仍在此类，不能在 \(1/\kappa\) 层递推中逐层累乘。对 \(1\le n\le X^{O(1)}\)，
\(\tau(n)\le\exp(O(L/\ell))\)。按 \(p\le\sqrt L\) 和 \(p>\sqrt L\) 分，小素数对 \(\log\tau(n)\) 至多贡献 \(O(\sqrt L\,\ell)\)，大素数的指数和为 \(O(L/\ell)\)。另一方面，粗数 \(a\le4X\) 有 \(\omega(a)\le 2/\kappa\)。因 \(\kappa\ell=\sqrt{\log\ell}\to\infty\)，所有固定次除数损失、固定底的 \(O(1/\kappa)\) 次幂、固定次对数及倍增块之和均可按 \(\preceq\) 计。下面用一个共同上确界吸收递推，保证这些损失只出现固定次。

### 1.1 矩、弱界与共享部分

本节用 \(m_0\) 表示矩的模数，用 \(P\) 表示模数尺度，\(Y_0=FJ\) 表示连续核尺度，以免与算术变量 \(q,Y\) 混用。约定 \(1\le H\le A\le 2X,\ 1\le P,J\le X^{10}\)，
\[
 N_0=AH,\quad U=N_0^2,\quad F=A/H,\quad T_c=UF=A^3H,\qquad
 E(P,J)=\max\{H^{-4},P/U,\min(1,F/(PJ))\}.
\]
先取平方自由 \(a\in[A,A(1+\delta_0)]\) 且 \(P^-(a)>Y\)，令 \(P^-(1)=\infty\)。对固定区间 \(I\subset[1,H]\) 和与 \(m_0,w,\theta,t\) 无关的 \(|\alpha_a|\le1\) 置
\[
 Z=(AH)^{-1}\!\sum_{(a,m_0)=1}\alpha_a
       \sum_{\substack{t\in I\cap\mathbb Z\\(a,t)=1}} e_{m_0}(wt\bar a)e(\theta t/a),
 \quad
 K(P,J)=\sum_{m_0\sim P}\frac1{m_0}\sum_w^*
       \int_{\mathbb R}|Z|^4\Phi_{Y_0}(\theta)\,d\theta ,
 \quad \Phi_y(\theta)=\frac{2y}{y^2+4\pi^2\theta^2}.
\]
\(e(z)=\exp(2\pi i z), e_m(z)=e(z/m)\)，模 1 有唯一一项，\(n\sim P\) 指 \(P\le n<2P\)。上确界
\(\mathcal M=\max(1,\sup_{E\le1} K/E^{1-\eta})\)
取遍上述尺度、行权与区间，始终使用原 \(X,Y,\delta_0\)。固定 \(X\) 时有限。下文混合矩指四个可不同的行，符号 \(+,+,-,-\)，后两行取共轭。

弱界为
\[
 K(P,J)\preceq H^{-4}+P/U+1/J.                                      \tag{1}
\]
对展开后只依赖四元组的任意一有界附加权也成立，此时取整个带权表达式的绝对值。给出核对要点。

1. 令 \(D_0=\operatorname{lcm}(a_i),\ \xi=\sum_i\pm t_i/a_i,\ x_0=D_0\xi\)。非零时
\(\sum_{m_0\sim P}|c_{m_0}(x_0)|/m_0\ll\tau(|x_0|)\)
由 Ramanujan 和的除数展开得到。利用 \(\widehat\Phi_y(\xi)=e^{-y|\xi|}\ge0\)，可补回全部元组归结到无互素限制的全正权实频矩。对 \(|\theta|\le A/2\)，其归一化行 \(\ll\min(1,F/|\theta|)\)，积分代价 \(O(1/J)\)。在 \(A/2<|\theta|\le X^{32}\)，离 \(\theta\) 最近的 \(a\) 倍数若为零则几何和 \(O(1)\)，否则距离不超过 \(V\) 的候选分母数 \(\preceq1+V\)，因每个候选整数只给其除数。从 \(V=A/H\) 向外倍增给总行 \(\preceq1/H\)。窗外质量 \(O(Y_0/X^{32})\) 足够。
2. \(x_0=0\) 时每个素数至少在两分母中出现，故 \(D_0\le4A^2\)。按一顺序和逆序分别记每个原位置加入时的最小公倍数增量比为 \(b_i,b_i'\)，则 \(b_i b_i'\mid a_i\)。反向选 \(t_i\) 时在当前最小公倍数清分母后模 \(b_i\) 固定一个类，解数至多 \(\prod_i(1+H/b_i)\)。因
\(\min(H,b_i)\min(H,b_i')\ge b_i b_i'H/(2A)\)，两序择优给 \(O(A^2H^2/D_0)\)。每个 \(D_0\) 至多对应 \(\tau(D_0)^4\) 组，求和再除 \(N_0^4\) 并计模数质量，得 \(\preceq P/U\)。
3. 模数可在弱界放到 \(X^{30}\)。若 \(J>X^{10}\) 则非零 \(|\xi|\ge(4X)^{-4}\) 给指数衰减，原核仍有 (1)。当 \(E>1,\ P=1\) 或 \(J\ge H^4\) 中任一项成立时，(1) 即 \(\preceq E\)。

对 \(E\le1\)，共享素数的混合矩部分，在实际恢复四行后，对被相应 \(\Phi_{Y_0}\) 控制的附加积分权，其模数 \(m_0\ge2\) 部分满足
\[
 |\mathcal K_{\rm sh}|\preceq
 (\mathcal M^{1/2}+X^{-\kappa\eta}\mathcal M)\,E(P,J)^{1-\eta}.       \tag{2}
\]
关键损失如下。

* 设 \(Z_p\) 限 \(p\mid a\)，\(S=\sum_{p\sim P_1}|Z_p|^2\)，在块内按 \(p>F\) 或 \(p\le F\) 分开。大素数部分在 \(|\theta|\le X^{32}\) 满足 \(\sum|Z_p|\preceq1/H,\ \max|Z_p|\preceq1/A\)。其几何和依据是，对 \(m_0\ge2\) 和单位 \(W\)，
\[
 \sum_{\substack{c\sim C_1\\(c,m_0)=1}}
 \left|\sum_{t\in I_1}e((W\bar c/m_0+\vartheta/c)t)\right|
 \preceq C_1+H_1
\]
当 \(I_1\subset[1,H_1],\ C_1\ge1/2\) 及参数有多项式界。取 \(c y=W+m_0l\) 后把相位减最近整数，得到某 \(n\) 使 \(0\ne W+m_0n\equiv0\bmod c\) 且
\(|n+W/m_0+\vartheta|=c\|y/m_0+\vartheta/c\|\)。按此距离倍增并数非零整数的除数即得，起点 \(C_1/H_1\) 允许小于 1。展开 \((a,t)=1\) 时对 \(v\mid(a,t)\) 用 \(C_1=A/v,H_1=H/v\)，计标记重数 \(\le2/\kappa\)，给第一界。固定 \(p\) 时 \(p\mid v\) 部分总和归一化前 \(\preceq A/p\)，其余取 \(C_1=A/(pv)<H/v\) 给 \(\preceq H\)。
* 大素数块积分 \(\int S\preceq1/(P_1J)+P/N_0\)，其中 \(\int\) 包含单位、模数与实频平均。零差用既约分数唯一性。非零差写 \(a_i=pg u_i,\ (u_1,u_2)=1,\ u_i\sim C_1=A/(pg)\le H\)。固定 \(k=t_1u_2-t_2u_1\ne0\) 有 \(O(H/C_1)\) 解，乘 \(e^{-cJ|k|/(HC_1)}\) 后对 \(k\) 求和为 \(O(H^2/J)\)。所有分母对至多 \(O(A^2/P_1)\)，有限相位用 (1) 的 Ramanujan 界。将点态界与积分界相乘，实轴尾用 \(P Y_0/X^{32}\) 及标记重数，即有 \(\int S^2\preceq E\)，因为 \(1/(N_0P_1J)\le E\) 可由第二、三项的几何均值或 \(E=1\) 得到。
* 小素数块中 \(p\nmid m_0\) 时精确写成 \(Z_p=p^{-1}Z_1(m_0,w\bar p,\theta/p)-\mathbf1_{p\le H}p^{-2}Z_2(m_0,w,\theta)\)，尺度为 \((A/p,H)\) 及 \((A/p,H/p)\)。两行保留对 \(a/p\) 的既约条件，权均含 \(p\nmid a/p\)。第一行核尺度恰除以 \(p\)，第二行不变。\(E_i\le p^{2i} E\)，超出 1 时用 (1)，其余用同一 \(\mathcal M\)。于是 \(\int|Z_p|^4\preceq p^{-2}(1+\mathcal M p^{-2\eta})E^{1-\eta}\)，故 \(\int S^2\preceq (1+\mathcal M X^{-2\kappa\eta})E^{1-\eta}\)。
* 对 \(m_*=\sum_{i<j}\omega((a_i,a_j))\le12/\kappa\)，标出一对行及一共有素数并乘 \(1/m_*\)，在 \(m_*=0\) 处置零。离散 Fourier 展开此权的系数一范数 \(O(1+\kappa^{-1})\)。对每个单位根 \(z\)，独立选 \(x_p=4e^{i\phi_p}\) 使 \(\mathbb E x_p^k=z^{\binom k2}\) 对 \(1\le k\le4\) 成立，角密度相对于均匀测度为 \(1+2\Re\sum_{k=1}^4 z^{\binom k2}4^{-k}e^{-ik\phi}\)，因 \(2\sum4^{-k}<1\) 非负。行乘 \(\prod_{p\mid a}x_p\) 的损失至多 \(4^{2/\kappa}\)，负行入共轭前取共轭因子。先分离四行，再对所标素数用 Cauchy，最后以两份 \(\int S^2\) 和两份 \(K\) 用 Hölder，得到 (2)。模 1 有 \(E(1,J)\ge1/J\)，可把共享指示写成 1 减去下述两两互素选择器并用 (1) 控制。极大 \(J\) 或 \(E>1\) 亦可用同一选择器与正测度上的 Hölder，避免把依赖 \(\theta\) 的权带进 Ramanujan 反演。

### 1.2 反射、局部补偿与上确界

取 \(P>1,\ \tau_0=E(P,J)<1,\ B_0=U\tau_0,\ B_1=X^\nu B_0\)。有 \(P\le B_0\le U,\ PB_0\ge T_c/J\)。令
\[
 G(v)=1-\coth(\pi v)+1/(\pi v),\quad G(0)=1,\quad W_c(y)=1-G(1/y).
\]
对 \(D_1=\prod_i a_i,\ x=D_1\xi\) 的四行展开，用以下核代替原矩核，连同原系数及 \(N_0^{-4}\) 求和记为 \(\mathcal D\)。
\[
 e^{-Y_0|\xi|}\!\!\sum_{\substack{m_0\le X^{30}\\(m_0,D_1)=1}}
 \frac{c_{m_0}(x)}{m_0}
 \left[W_c(m_0/B_1)-W_c(m_0B_1/|x|)\right].                         \tag{3}
\]
\(x=0\) 时第二项为零。模数截断保留到分出两两互素部分后。以下列出连续核和局部补偿中与一致性有关的计算。

1. 对 \(|z|\le1/8\) 令 \(G_z(v)=G(e^z v)\)。原点级数与右半平面无穷远展开给 \(|uG_z''(u)|\ll\min(u^2,u^{-2})\)。两次积分得 \(G_z(v)=\int_0^\infty uG_z''(u)(1-v/u)_+du\)。在实轴 \(G''>0\) 由 \(\sinh^3 x>x^3\cosh x\) 得到，后者取对数求导后归为 \(x(3+2\sinh^2 x)-3\sinh x\cosh x>0\)，左端从零起且导数为 \(4\sinh x(x\cosh x-\sinh x)>0\)。三角核的反演为质量一的非负 \(\mathrm{sinc}^2\) 核，受常数倍相应 Cauchy 核控制。因此 \(e^{-Y_0|\xi|}G_z(\lambda|\xi|)\) 的逆变换绝对值受
\[
 C\int_0^\infty \min(u^2,u^{-2})\Phi_{Y_0+\lambda/u}\,du
\]
控制。\(z=0\) 时逆变换为非负，且 \(\lambda\le Y_0\) 时取 \(1\le u\le2\) 以及平移量 \(\ll\lambda\) 的固定正质量，得到 \(\gg\Phi_{Y_0}\)。若 \(\lambda\le Y_0\)，用 \(1-G_z\) 代替 \(G_z\) 的逆变换则 \(\ll(\lambda/Y_0)\Phi_{Y_0}\)，因缩放后函数的一范数及二阶分布导数的总变差均为 \(O(\lambda/Y_0)\)。
2. 在 (3) 置 \(\lambda=A^4/(m_0B_1)\)，实际 \(z=\sum_i\log(a_i/A)\)。对复参数在零点 Taylor，按四行展开 \(z^k\)，第 \(k\) 项损失至多 \((32\delta_0)^k\)，仅用共同的一有界行权。对 \(m_0\le B_0\)，括号为 \(G_z(\lambda|\xi|)-G(B_1/m_0)\)。其第一项的常数阶为非负，目标块 \(m_0\sim P\) 上 \(\lambda/Y_0\le X^{-\nu}\)。倍增块 \(m_0\sim R_1\le B_0\) 上第二项损失 \(\ll R_1/B_1\)，且 \(E(R_1,J)\le\tau_0 B_0/R_1\)。第一项的高阶使用尺度 \(j_u=J+T_c/(R_1 B_1u)\)，有 \(E(R_1,j_u)\le X^\nu\tau_0(1+u)\)。因 \(\int_0^\infty\min(u^2,u^{-2})(1+u)^{1-\eta}du\ll_\eta1\)，总损失相对 \(\mathcal M\tau_0^{1-\eta}\) 为 \(\preceq X^{-\nu}+\delta_0 X^{\nu(1-\eta)}\)。
3. 对 \(m_0>B_0\)，保留 \(W_c(m_0/B_1)>0\) 的原矩，在目标块有固定正下界。减项用上面的 \(1-G_z\) 界，\(\lambda/Y_0\le X^{-\nu}B_0/R_1\) 对从 \(B_0\) 起的倍增块成立，且 \(E(R_1,J)=R_1/U\)。超过 \(U\) 用 (1)。由此
\[
 c K(P,J)\le |\mathcal D|+O(\mathfrak l_X X^{-\nu}\mathcal M\tau_0^{1-\eta}).
\]
对共享项按相同分段用 (2)，高尺度保留项再用 \(\min(1,B_1/R_1)(R_1/U)^{1-\eta}\le (B_1/U)^{1-\eta}\) 对 \(R_1\le U\)，超出 \(U\) 的代价每块 \(\preceq B_1/U\)。得
\[
 |\mathcal D_{\rm sh}|/\tau_0^{1-\eta}
 \preceq X^\nu(\mathcal M^{1/2}+X^{-\kappa\eta}\mathcal M)+X^{-\nu}\mathcal M .
\]
4. \(A=1\) 由弱界处理。其余在两两互素元组中 \(x\ne0,\ (D_1,x)=1\)，可把模数延至无穷，因 \(|c_m(x)|\le|x|\ll X^4,\ W_c(y)\ll1/y,\ B_1\ll X^5\)，总误差 \(O(X^{-19})\) 足够。设 \(C_b=\sum_{(m,D_1)=1}c_m(x)W_c(m/b)/m\)，放开互素限制记 \(F_b\)。由
\(W_c(y)=\sum_{k\ge1} f(ky)/k,\ f(y)=2y/(\pi(1+y^2))=f(1/y)\)
（对 Cauchy 核作 Poisson 求和），Ramanujan 展开和 Möbius 反演给
\(F_b=\sum_{d\mid |x|}f(d/b)=F_{|x|/b}\)。
又 \(F_b=\sum_{r\mid D_1}\mu(r) C_{b/r}/r,\ C_b=\sum_{s\mid D_1^\infty} F_{b/s}/s\)。
因此差 \(C_{B_1}-C_{|x|/B_1}\) 在每个 \(m\) 上的 Mellin 核为
\[
 \widehat W_c(z)(m/B_1)^{-z}
 \left(1-\prod_{p\mid D_1}\frac{1-p^{-1-z}}{1-p^{-1+z}}\right).
\]
初始 \(0<\Re z<1\) 绝对收敛，\(\widehat W_c(z)=z^{-1}\int_0^\infty -W_c'(y)y^zdy\) 在 \(|\Re z|<1\) 的唯一极点 0 被乘子消去。固定 \(\sigma_0=1-\eta/2\)，在 \(|\Re z|\le\sigma_0\) 每个局部因子与 1 之差 \(\le 2Y^{-\eta/2}/(1-Y^{-\eta/2})\)。一行之积为 \(O(1)\)，其与 1 之差为 \(O(\kappa^{-1}X^{-\kappa\eta/2})\)，因 \(\kappa^{-1}X^{-\kappa\eta/2}=o(1)\)。在 \(R_1<B_1\) 的块移至 \(-\sigma_0\)，其余移至 \(+\sigma_0\)。两线 \(\int|\widehat W_c(z)|\,|dz|\ll_\eta1\) 由 \(-W_c'\) 在对数变量分部积分得出。
5. 在两两互素处把乘子按四行乘积望远镜拆开，一行付小量。延拓后用独立 \(U_p=2e^{i\phi_p}\)，角密度相对均匀测度为 \(1+\cos\phi_p\)，故 \(\mathbb E U_p=1,\ \mathbb E U_p^k=0\) 对 \(2\le k\le4\)。每行乘 \(\prod_{p\mid a}U_p\) 恰恢复两两互素选择器，负行依前述共轭规则，四行费用 \(\le2^{8/\kappa}\)。在 \(R_1\le U\) 时先恢复四行，再用 Hölder 和
\(E(R_1,J)\le X^\nu\tau_0\max(R_1/B_1,B_1/R_1)\)。剩余两侧几何和的衰减指数为 \(\eta/2\)。\(R_1>U\) 时直接用原元组的非零 Ramanujan 块界与 \(\sum_{R_1>U}\min(R_1/B_1,B_1/R_1)^{\sigma_0}\ll_\eta(X^\nu\tau_0)^{1-\eta}\)。故除去延长模数误差，
\[
 |\mathcal D_{\rm pc}|/\tau_0^{1-\eta}
 \preceq X^{\nu(1-\eta)-\kappa\eta/2}(\mathcal M+1).
\]

合并后在整个参数族上取上确界，得到
\[
 \mathcal M\preceq 1+ X^\nu\sqrt{\mathcal M}
       +(X^{-\nu}+X^{\nu-\kappa\eta}+X^{\nu-\kappa\eta/2})\mathcal M .
\]
由于 \(\nu=\kappa\eta/200\) 且 \(\mathfrak l_X=X^{o(\nu)}\)，最后三项可以一次吸收，解二次不等式得 \(\mathcal M\preceq X^{2\nu}\)。因此这里没有取某个未知的 \(O_{\kappa,\varepsilon}(1)\) 随 \(X\) 变化。

### 1.3 恢复宽盒、分子公因子与零实频取点

回到 \(A\le X\) 的 \([A,2A)\)。切成 \(O(X^{3\nu})\) 个窄盒，左端不超过 \(2X\)，尺度可比较，归一化只差常数。四次范数的三角不等式使 \(K\) 至多再乘 \(O(X^{12\nu})\)。由 \(E\ge(2X)^{-4}\)，恢复线性 \(E\) 代价 \(O(X^{4\eta})\)。

去掉 \((a,t)=1\) 时按 \(g=(a,t)\) 分组，取 \(a=g a',t=g t'\)。新尺度 \(A/g,H/g\) 保持 \(Y_0\) 不变，相位及实频精确约去 \(g\)，归一化系数 \(g^{-2}\)，新权仅依赖 \(a'\)。\((m_0,g)=1\) 在取四次绝对值后可以放宽。新 \(E'\le g^4 E\)，四次范数求和只损失 \(\sum_{g\le H}1/g\)。最后取 \(J=1\)，用 \(\widehat\psi\equiv1\) 于 \([-1,1]\) 的 Schwartz 核。因 \(0\le t/a\le H/A\)，
\(Z(0)=\int Z(\theta)\psi(\theta/F)d\theta/F\)，且 \(|\psi(\theta/F)|/F\ll\Phi_F(\theta)\)。对每个固定 \(I\subset[1,H]\) 得到
\[
 \boxed{\;
 \sum_{m_0\sim P}\frac1{m_0}\sum_w^*
 \left|\frac1{AH}\sum_{\substack{a\sim A\\(a,m_0)=1}}\alpha_a
             \sum_{t\in I}e_{m_0}(wt\bar a)\right|^4
 \preceq X^{4\eta+14\nu}\mathcal F(A,H,P),\qquad
 \mathcal F=H^{-4}+P/(AH)^2+A/(PH).
 \;}                                                               \tag{4}
\]
此处 \(t\) 遍历整数，已去掉分子互素条件。对任意固定 \(\varepsilon>0\) 先取 \(\eta\) 小可将损失写成 \(O_\varepsilon(X^\varepsilon)\)。不允许行权、分子前缀依赖模数或单位。


## 2. 固定 \(X\) 的非零频率

本节从相同参数下的 [分项传递](../reciprocal-moment/component.md) 的原始 Poisson 尺度重新结算。取 \(q\sim Q,\ a\sim A,\ b\sim B\)，记
\[
 (\rho,\xi,\beta)=\log_X(Q,A,B),\quad c=\xi+\beta,\quad
 u=1-c,\quad v=1-\rho,\quad t=\rho+c-1,\quad H_0=QAB/X=X^t .
\]
设 \(0<u,v<1/2\) 且
\[
 b_-=3/2-2u-v<\beta<b_+=3v-1.
\]
下列 \(\Delta>0\) 取所用紧区间上的共同下界，必要时为二进盒端点的 \(O(1/L)\) 变动留出余量。
\[
 \min\{\rho-\tfrac12,c-\tfrac12,u,v,t,\beta,\rho-\beta,\xi-t,
             b_+-\beta,\,2(\beta-b_-)\}\ge\Delta .                 \tag{5}
\]
确有 \(\xi-t=v-\beta>1-2v>0,\ \rho-\beta>0,\ b_->0\)。不需要 \(\xi>\beta\)、\(\beta\le c/2\)、\(10u+6v>7\) 或 \(u>\rho/2\)。这里只对开区间内固定正余量作幂节省，不能把同一幂节省推到两个端点。

令 \(\alpha_a\) 支撑在 \(P^-(a)>Y\) 的平方自由数上，\(b\) 任意，允许 \(a,b\) 有公共大素数。权 \(\lambda_{q,b}\alpha_a\) 任取，\(\|\lambda\|_\infty\|\alpha\|_\infty=X^{o(1)}\) 或更小。光滑窗写 \(f_{q,b,z}(y)\)，其中 \(z=a/A\in[1,2]\)，\(y=n/X\)，支撑在 \([1/4,3/4]\)，满足
\[
 \|\partial_y^i\partial_z^j f_{q,b,z}\|_\infty\ll_{i,j}D^{i+j},
       \qquad i\ge0,\quad j=0,1 .                                 \tag{6}
\]
原始双标记的两个对数权在本区间为正，乘上中央窗和对 \(\log e=\log(X(1-y)/q),\,\log j=\log(X y/(Azb))\) 的移动窗，分别用宽 \(D^{-1}\) 的光滑核卷积，按链式法则满足 (6)。这里及以下对 \(X\) 充分大后一致。

### 2.1 CRT 与分组

在首页的整除条件下，写
\[
 W=s^2/(s^2,q),\quad V=r^2/(r^2,b),\quad R=qW,\quad T_0=bV,\quad
 T=aT_0,\quad h=(R,T_0)\mid X,\quad d=(R,X),\quad M=R/d .
\]
对 \((a,M)=1\) 的项令 \(c_0=T_0/h,\ w_0=(X/d)\bar c_0\bmod M\)。有 \((X/d,M)=1,\ (c_0,R/h)=1\)，故 \(w_0\) 为单位。若写全相位的单位 \(w=(X/d)\overline{T/h}\bmod M\)，则 \(w=w_0\bar a\)。由 \(n=Tz_1,\ z_1\equiv (X/h)\overline{T/h}\bmod (R/h)\)，用 \(\widehat f(\theta)=\int f(y)e(-\theta y)dy\) 得
\[
 \sum_{z_1} f_{q,b,z}(Tz_1/X)
   =\frac{Xh}{RT}\sum_{k\in\mathbb Z}
        \widehat f_{q,b,z}\!\left(\frac{kXh}{RT}\right)e_M(k w_0\bar a),   \tag{7}
\]
左边只求上述余类。这里直接使用准确的 \(T=[ab,r^2]\)。未把非平方自由的 \(C=ab\) 项先行删去，未把 \(X\) 当作模 \(R\) 的单位。全集中 \((a,X)>1\) 无须预删。

先固定 \(s,r,W,V,h,d\)。给定 \(s,r\le D\) 后，\(W\mid s^2,V\mid r^2,h,d\mid X\)，选择数 \(\preceq1\)。令
\[
 P=QW/d,\quad H_*=\frac{QABWV}{Xh},\qquad
 Q/D\le P\le QD^2,\quad H_0/D\le H_*\le D^4 H_0 .
\]
因为 \(h\le d\le W(q,X)\le WD\)，以上界均成立。\(M\sim P\)，固定 \(W,d\) 后 \(q\mapsto M\) 单射。固定 \(q,V,h\) 后 \(b\mapsto c_0=bV/h\) 单射，且
\[
 1\le c_0<2BD^2<Q/D\le M
\]
由 (5) 保证，所以 \(b\mapsto w_0\) 也单射。联合 \((q,b)\mapsto(M,\pm w_0)\) 对每个固定符号及固定组单射。所有其余仅依赖 \(q,b\) 的算术限制仍留在 \(\lambda_{q,b}\)。对于 \((a,b)>1\)，式 \(T=a[b,r^2]\) 仅用 \((a,r)=1\)，故没有多余的 \(a\) 与 \(b\) 联合限制。

### 2.2 固定幂截断与任意系数

取
\[
 \gamma=\eta=\Delta/100,\qquad H=\lceil X^\gamma H_*\rceil.
\]
因 \(H_0\ge X^\Delta,\ \xi-t\ge\Delta\) 及 \(D=X^{o(1)}\)，对充分大 \(X\) 有 \(H\le A,\ H/H_*\le2X^\gamma,\ D\le X^{\gamma/2}\)。在 (7) 的 \(|k|>H\) 段，分部积分 \(K\) 次，计入前因子后每个 \(q,b,a,s,r\) 的绝对代价为
\[
 \ll_K D^K (H/H_*)^{1-K}\ll_K D^K X^{-(K-1)\gamma}.
\]
对所有指标求和后除以 \(X\)，上界 \(X^{t-(K-1)\gamma+o(1)}D^{K+2}\)。取固定整数 \(K>1+4/\gamma\) 给 \(O_\Delta(X^{-2})\)。若沿用 \(H=\lceil D^2H_*\rceil\)，仅凭固定阶分部积分给 \(D^{2-K}\)，不足以压掉此处 \(X^t\) 的代价。

其余频率，固定符号 \(\sigma=\pm1\)，将 \(Q/q,B/b,A/a\) 吸收入对应系数。记 \(y_1=|k|/H,\ z=a/A,\ z_0=(q/Q)(b/B)\)，
\[
 \mathscr K_{q,b}(z,y_1)=
 \widehat f_{q,b,z}\left(\sigma(H/H_*)y_1/(z z_0)\right).
\]
在 \([1,2]\times[0,1]\) 上 \(\mathscr K,\partial_z\mathscr K,\partial_{y_1}\mathscr K,\partial_{zy_1}\mathscr K\) 都是 \(O(X^{2\gamma})\)，因为频参至多两次微分无需 \(D\)，对 \(f\) 的 \(z\) 导数只付 \(D\)。从两个上端点积分，写成常数、单前缀与双前缀的积分，后者形如
\[
 \int_1^2\!\int_0^1
   \mathbf1_{z\le z'}\mathbf1_{y_1\le y'}\,
          \partial_{z'y'}\mathscr K_{q,b}(z',y')\,dy'\,dz'.
\]
先固定 \(z',y'\) 再求矩，导数与 \(\lambda_{q,b}\) 合并。新 \(\alpha_a\) 及频率前缀均不依赖 \(M,w_0\)。特别不能对每组 \(q,b\) 分别取最坏前缀再套 (4)。

若还有限制 \(ab\) 落在某个区间内，可用精确离散 Fourier 分离，无须平滑该限制。令 \(n_d=\lfloor X^4\log d\rfloor\)，\(N=\lceil X^6\rceil\)。\(d=a,b\) 时 \(n_a+n_b<N\)。把乘积的整数上下界改为外侧半整数，再取 \(X^4\log\) 即给 \(n_a+n_b\) 的等价整数区间，因为 \(ab\le4X^2\)，与半整数端点的对数距离乘 \(X^4\) 远大于 2。循环群 \(\mathbb Z/N\) 上的区间 Fourier 系数绝对值 \(\ll (1+\min(j,N-j))^{-1}\)，故总损失 \(O(L)\)。端点允许随 \(q\) 变化，此统一上界仍使每个频率的 \(a\) 权独立于 \(q,b\)。

### 2.3 Hölder 结算

记 \(\mathcal T_{\ne0}\) 为将 (7) 的非零频乘原系数和 \(\mu(s)\mu(r)\) 后在允许指标上求和。由单射，组内的四次幂无权和至多为 \(2P\) 乘 (4) 的左边。每个前缀积分、每固定组的贡献除以 \(X\) 至多
\[
 \begin{aligned}
 &\ll X^{2\gamma+\eta+7\nu/2+o(1)}
 \frac{h}{QABWV}\, AH(QB)^{3/4}
       \big(P\mathcal F(A,H,P)\big)^{1/4}\\
 &=X^{2\gamma+\eta+7\nu/2+o(1)}
       \frac{hH}{WV}\left(\frac W{dB}\mathcal F(A,H,P)\right)^{1/4}.
 \end{aligned}
\]
这里 \(o(1)\) 允许外部的 \(X^{o(1)}\) 系数。用 \(hH/(WV)\le2X^\gamma H_0,\ W/d\le D^2,\ \mathcal F(A,H,P)\le D^4\mathcal F(A,H_0,Q)\)，再付 \(s,r\) 的 \(D^2\) 种选择和余下的 \(\preceq1\) 个标签。总计
\[
 \begin{split}
 \frac{|\mathcal T_{\ne0}|}{X}
 &\ll_\Delta X^{-2}+
 X^{3\gamma+\eta+7\nu/2+o(1)}D^{7/2}
       \left(\frac{H_0^4}{B}\mathcal F(A,H_0,Q)\right)^{1/4}\\
 &=O_\Delta(X^{-2})+
 O_\Delta\!\left(X^{3\gamma+\eta+7\nu/2+o(1)}D^{7/2}
   ( X^{-\beta}+X^{-(b_+-\beta)}+X^{-2(\beta-b_-)} )^{1/4}\right)
 \ll_\Delta X^{-\Delta/8}.                                         \tag{8}
 \end{split}
\]
最后的常数与起效阈值允许依赖 (6) 的固定阶常数及振幅族。第二个指数来自 \(2-3\rho-\beta\)，第三个来自 \(3-2\rho-4\xi-2\beta\)。据此对紧区间内的非零频，任意 \(X^{o(1)}\) 个分项再相加仍有固定幂节省，可保守写成 \(O(X^{1-\Delta/10})\)。

### 2.4 还原原窗的费用分层

(8) 可承受 \(X^{o(1)}\) 振幅。原始的删项与光滑化则需在实际分解前或合并后，用固定除数幂或 \(X^{o(\kappa)}\) 控制路径总重。若 \((q,X)>D\)，则 \(m\) 含一个 \(d'\mid X,\ d'>D\)，总数 \(\le X\tau(X)/D\)。两端平方厚尾由 \(2\sum_{d'>D}X/(d')^2\ll X/D\) 支付。中央窗每个端点影响 \(O(X/D+1)\) 个整数。对移动标记的端点 \(E_0\)，只能影响 \(|\log(e/E_0)|\le1/D\) 的路径，对这些 \(e\) 求 \(\lfloor X/e\rfloor\) 的和为 \(O(X/D+X/E_0)\)。若非空，\(E_0\gg X^{v}\)。\(j\) 同理用 \(X^u\)。这些误差合计
\[
 X^{1-\kappa/100+o(\kappa)}\ll_B X L^{-B}\quad(B>0\ \text{固定}).
\]
这个变指数节省不能称作固定幂节省。任意 \(X^{o(1)}\) 的振幅若留在此步，则单靠此计数不能保证任意对数节省。平方自由 \(n\) 上的分解只需在原和中逐点成立。对于 \(p\mid(a,b)\) 的冗余项，\(p>Y\) 且 \(p^2\mid n\)，原和为零，截断产生的差在上述平方厚尾中，零频延长时仍应保留准确的 \([C,r^2]\)。


## 3. 坏整数须用平均除数矩

设 \(P_Y(n)=\prod_{p\le Y} p^{v_p(n)}\)，固定 \(\delta>0\)，令 \(\mathcal B=\{n\le X:P_Y(n)>X^\delta\}\)。取 \(\sigma=\log(1/\kappa)/(2\log Y)\in(0,1/4)\)。精确写
\[
 P_Y(n)^\sigma=(1*g)(n),\qquad
 g(p^j)=\mathbf1_{p\le Y}(p^\sigma-1)p^{\sigma(j-1)},\quad j\ge1
\]
且 \(g\) 乘性非负。于是
\[
 \frac1X\sum_{n\le X} P_Y(n)^\sigma\le
 \prod_{p\le Y}\left(1+\frac{p^\sigma-1}{p-p^\sigma}\right)=:\mathcal P ,
 \qquad
 \sum_{n\le X}\frac{P_Y(n)^\sigma}{n}\le(1+L)\mathcal P .
\]
利用 \(p^\sigma-1\le\sigma p^\sigma\log p\) 及 \(\sum_{p\le Y}\log p/p\ll\log Y\)（PNT 分部求和即可），
\[
 \log\mathcal P\ll\sigma Y^\sigma\log Y
       \ll\kappa^{-1/2}\log(1/\kappa)=o(\kappa^{-1}\log(1/\kappa)).
\]
故
\[
 |\mathcal B|/X+\sum_{n\in\mathcal B}1/n
 \le(2+L)\mathcal P X^{-\delta\sigma}
 \ll \exp[-c\delta\,\ell\sqrt{\log\ell}].                          \tag{9}
\]
这里 \(\kappa^{-1}\log(1/\kappa)\sim\ell\sqrt{\log\ell}\)，\(c>0\) 可取固定小常数。

对固定正整数 \(k\)，\(\tau(n)^k\le\tau_{2^k}(n)\)。逐素数的证明是把 \(k\) 个落在 \([0,j]\) 的整数 \(d_i\) 映到 \(2^k\) 个非负计数，记录 \(h=1,\ldots,j\) 上集合 \(\{i:d_i\ge h\}\) 各取值次数。总和为 \(j\)，且按包含 \(i\) 的集合数相加可恢复 \(d_i\)。因此 \(\sum_{n\le X}\tau(n)^k\le X(1+L)^{2^k-1}\)，调和加权时至多 \((1+L)^{2^k}\)。由 Cauchy 或 Hölder，固定 \(i,j\ge0\) 和任意固定 \(B_1>0\) 有
\[
 \begin{split}
 &\sum_{\substack{1\le n<X\\n\in\mathcal B}}
   \tau(n)^i\tau(X-n)^j
 \le |\mathcal B|^{1/2}
     \left(\sum_{n<X}\tau(n)^{4i}\right)^{1/4}
     \left(\sum_{n<X}\tau(n)^{4j}\right)^{1/4}
 \ll_{i,j,B_1,\delta} X L^{-B_1},\\
 &\sum_{n\in\mathcal B}\tau(n)^i/n\ll_{i,B_1,\delta} L^{-B_1}.       \tag{10}
 \end{split}
\]
若 \(C\mid n\) 且 \(C\in\mathcal B\)，则 \(n\in\mathcal B\)。每个 \(n\) 上有至多 \(\tau(n)\) 个 \(C\)，而 \(\sum_{d\mid C}|(\mu*\mu)(d)|\le\tau_3(C)\le\tau(C)^2\)。因此计入两端所有标记及这类固定除数幂的重数后，坏 \(C\) 在原和中的费用仍为 (10)。

联合零频也能在绝对值下同样舍去坏 \(C\)。写 \(Z_0=[q,C]\)。保留全平方筛的分母，丢去相容限制后
\[
 \sum_{r,s\ge1}\frac{\mu^2(r)\mu^2(s)}{[q,C,r^2,s^2]}
 =\frac1{Z_0}\prod_p(1+3p^{-\max(0,2-v_p(Z_0))})
 \ll\frac{\tau(q)^2\tau(C)^2}{[q,C]} .
\]
又 \(\tau(dm)\le\tau(d)\tau(m)\) 给
\[
 \sum_{q\le X}\frac{(q,C)\tau(q)^k}{q}
 \le\sum_{d\mid C}\sum_{m\le X/d}\frac{\tau(dm)^k}{m}
 \le (1+L)^{2^k}\tau(C)^{k+1}.
\]
乘以 \(1/C\) 和另一固定除数幂后用 (10)，恢复原始前因子 \(X\)，费用依然为 \(O_{B_1,\delta}(XL^{-B_1})\)。此步须在把坏项权放大成 \(X^{o(1)}\) 的上界之前进行。对 (9) 甚至不能擅自乘一个一般的 \(X^{o(\kappa)}\)。
