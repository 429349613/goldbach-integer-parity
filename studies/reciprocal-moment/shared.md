# K₄ 的弱界与共享素数项

本页只处理整数分母、中心 Cauchy 概率核下的四行展开。函数域对照见[迁移说明](../../references/2026-12-24-integer-moment.md)。下述估计不使用 RH、GRH 或真素数分布输入。两两互素部分及此矩到逐偶数 1+1 的传输另需证明。

## 记号与结论

固定 \(\kappa,\nu>0,\ \delta=X^{-3\nu}\)，用 \(\lesssim\) 表示允许 \(X^{o(1)}\) 损失，即对每个固定 \(\varepsilon>0\) 可用相应常数乘 \(X^\varepsilon\) 控制。设 \(1\le H\le A\le X,\ 1\le Q,J\le X^{10},\ N=AH,\ Y=AJ/H\)。每行有各自的固定复权 \(|\alpha_a|\le1\)，支撑在 \(X^\kappa\) 粗、平方自由的 \(A\le a\le A(1+\delta)\)，允许 \(a=1\)。各行的 \(I\subset[1,H]\) 可为不同的固定子区间。令
\[
 Z=\frac1N\sum_{(a,q)=1}\alpha_a
   \sum_{t\in I\cap\mathbb Z,\ (t,a)=1}
      e\!\left(wt\bar a/q+\theta t/a\right),\qquad
 \int F=\sum_{Q\le q<2Q}\frac1q\sum_{w\bmod q}^{*}
 \int_{\mathbb R}F\frac{Y\,d\theta}{\pi(Y^2+\theta^2)} .
\]
权不依赖 \(q,w,\theta\)。模 \(1\) 有一项，有限相位取 \(1\)。令 \(K=\int|Z|^4\)，
\[
 E=E(A,H,Q,J)=\max\left(H^{-4},\ Q/N^2,\ \min(1,A/(QHJ))\right).
\]
固定 \(0<\eta<1\)，取
\[
 M=\max\left(1,\sup_{E\le1}K/E^{1-\eta}\right).
\]
上确界包括上述全部参数、窄区间及权，粗糙度阈值始终是原 \(X^\kappa\)，相对宽度也始终为 \(\delta\)。因 \(\int 1\ll Q,\ |Z|\ll1,\ E\ge X^{-4}\)，对固定 \(X\) 有限。若原宽盒 \([A,2A)\) 经切分产生左端超过 \(X\) 的窄盒，统一把 \(M\) 中的 \(A\le X\) 放宽为 \(A\le2X\) 即可，下文只变绝对常数。

1. 模 \(1\) 也在内时有
\[
 K\lesssim H^{-4}+Q/N^2+1/J. \tag{1}
\]
同一估计适用于四个独立行的 \(++--\) 展开，甚至可先限制任意一部分四元组并乘模长至多 \(1\) 的系数，只要限制和系数不随 \(q,w,\theta\) 改变。这里估计的是先对 \(q,w,\theta\) 求和后的值。(1) 对全区间 \([A,2A)\) 也成立。若 \(E>1\) 或 \(J\ge H^4\)，(1) 直接给出 \(\lesssim E\)。

2. 在 \(E\le U\le1\) 的任意共同目标下，四行展开中至少两分母共享一个素数的整项 \(\mathcal E_{\rm sh}\) 满足
\[
 U^{-(1-\eta)}|\mathcal E_{\rm sh}|
 \lesssim M^{1/2}+X^{-\kappa\eta}M. \tag{2}
\]
这里 \(U\) 允许是另一个参数点的较松目标。固定常数倍的 \(E\le U\) 亦可，越过 \(Q=N^2\) 但 \(Q=O(N^2)\) 的部分用 (1) 直接处理。若在递推中有多个这样的项，须保证总额外代价仍为 \(X^{o(1)}\)，或小于吸收余量。

## 一、弱界

记 \(D=\operatorname{lcm}(a_1,a_2,a_3,a_4)\)，\(x=D\sum_i\epsilon_i t_i/a_i\) 为整数，\(\epsilon=(1,1,-1,-1)\)。与四分母之积的记号可互换，这里专用最小公倍数。对 \((q,D)=1\) 有
\[
 \sum_w^* e(w\bar D x/q)=c_q(x),\qquad
 \widehat\Phi_Y(x/D)=\exp(-2\pi Y|x|/D).
\]
当 \(x\ne0\) 时，\(|x|\ll X^4\)，Ramanujan 反演给
\[
 \sum_{Q\le q<2Q}\frac{|c_q(x)|}{q}
 \le\sum_{\substack{d\mid |x|\\d<2Q}}
 \sum_{Q/d\le l<2Q/d,\ l\ge1}\frac1l
 \ll \tau(|x|)\lesssim1. \tag{3}
\]
限制 \((q,D)=1\) 只会减小此绝对值上界。这里以及下文只需常规 \(\tau(n)\ll_\rho n^\rho\)，由大素数处 \(k+1\le2^k\le p^{\rho k}\) 和逐个小素数处的有限常数即得。

**零分子。** \(x=0\) 时每个 \(p\mid D\) 至少出现在两个分母中，否则模 \(p\) 只有一项不为零，这里要用 \((t_i,a_i)=1\)。故 \(D^2\mid\prod_i a_i\)，\(D\le(2A)^2\)。固定分母与一个排列，按这个排列令 \(D_i\) 为前 \(i\) 项最小公倍数，\(D_0=1,\ b_i=D_i/D_{i-1}\)。反向排列得到每个原位置的 \(b_i'\)。在给定排列中反向选 \(t_i\)，已选 \(t_{i+1},\dots,t_4\) 后，把余下的等式乘 \(D_i\)。若右边不是整数则无解，否则模 \(b_i\) 后所有更早项消失，且 \((D_i/a_i,b_i)=1\)，故 \(t_i\) 固定在一个余类，至多 \(1+H/b_i\) 种。一个排列下所求个数
\[
 \ll H^4\Big/\prod_i\min(H,b_i).
\]
每个素数至少两现且分母平方自由，故同一原位置上 \(b_i b_i'\mid a_i\)。于是
\[
 \min(H,b_i)\min(H,b_i')\ge b_i b_i'\,H/(2A).
\]
两顺序中至少一个满足 \(\prod_i\min(H,b_i)\ge D(H/(2A))^2\)。每个 \(D\) 至多 \(\tau(D)^4\) 个分母四元组。求和得零分子总个数
\[
 \ll A^2H^2\sum_{D\le 4A^2}\frac{\tau(D)^4}{D}\lesssim N^2 .
\]
由 \(c_q(0)=\varphi(q)\)，归一化后成本为 \(\lesssim Q/N^2\)。

**非零分子。** 由 (3) 和 \(\widehat\Phi_Y\ge0\)，去掉全部权和限制，补入零分子，非零部分的归一化成本至多 \(X^{o(1)}\) 倍
\[
 \int_{\mathbb R}\left|
 \frac1N\sum_{A\le a<2A}\sum_{1\le t\le H}e(\theta t/a)
 \right|^4\Phi_Y(\theta)\,d\theta. \tag{4}
\]
这是普通的全正权模 \(1\) 量。取 \(R=X^{32}\)。对 \(|\theta|\le A/2\) 内和归一化后
\(\ll \min(1,A/(H|\theta|))\)，因 \(\Phi_Y\le1/(\pi Y)\)，四次积分为 \(O(A/(HY))=O(1/J)\)。对 \(A/2<|\theta|\le R\)，取最接近 \(\theta\) 的 \(a\) 倍数 \(n\)。若 \(n=0\)，因 \(|\theta|/a>1/4\)，几何和为 \(O(1)\)。若 \(n\ne0\)，当 \(|n-\theta|\le L\) 时至多有 \((1+L)X^{o(1)}\) 个 \(a\)，因为 \(a\mid n\) 且 \(|n|\le R+2A\)。在 \(L=A/H\ge1\) 以内用 \(H\)，在其外至 \(L\asymp A\) 的各倍增环用 \(O(A/L)\)。故这段的未归一化内和绝对值 \(\lesssim A\)，贡献 \(\lesssim H^{-4}\)。\(|\theta|>R\) 的概率质量 \(\ll Y/R\ll X^{-21}\)，用平凡界即可。这证明 (1)。特别 \(Q=1\) 时 \(E\ge1/J\)，模 \(1\) 不需要进入后面的点态估计。

## 二、大共享素数的平方和

记 \(Z_p\) 为该行中 \(p\mid a\) 的部分。只需考虑 \(X^\kappa\le p<2A\)，按 \(P\le p<2P\) 分块，并在每块依 \(p>A/H\) 与 \(p\le A/H\) 分开。以下 \(S_P=\sum_{p\in\mathcal P}|Z_p|^2\)，\(\mathcal P\) 是一个块的大素数部分，\(P\ge1\)，非空时 \(P>A/(2H)\)。对 \(q\ge2\) 有
\[
 \sup_{\substack{Q\le q<2Q,\ q\ge2,\ (w,q)=1\\|\theta|\le R}}S_P
 \lesssim 1/N,\qquad
 \int S_P\lesssim 1/(PJ)+Q/N. \tag{5}
\]
第二式允许模 \(1\)。所有实轴上的 \(\sup\) 一般为假，见下文。

**几何和的分母计数。** 若 \(L\ge1/2,\ h\ge1,\ q\ge2\)，\(L,h,|\xi|,q\) 均以 \(X\) 的固定次幂为界，\(W\) 取模 \(q\) 的单位代表 \(1\le W<q\)，则
\[
 \sum_{\substack{L\le c<2L\\(c,q)=1}}
 \left|\sum_{t\in I'\cap\mathbb Z}e((W\bar c/q+\xi/c)t)\right|
 \lesssim L+h,\qquad I'\subset[1,h]\text{ 为区间}. \tag{6}
\]
事实上取 \(cy=W+q\ell\)，令 \(m\) 为离 \(y/q+\xi/c\) 最近的整数，\(n=\ell-mc\)。于是
\[
 0\ne W+qn\equiv0\bmod c,\qquad
 |n+W/q+\xi|=c\|y/q+\xi/c\|.
\]
后一个绝对值在 \([0,B]\) 的分母数 \(\lesssim 1+B\)，因 \(n\) 在长 \(2B\) 的区间内且 \(W+qn\) 为多项式大小的非零整数。对 \(B=L/h\) 以内用 \(h\)，外部倍增至 \(B\asymp L\) 用 \(O(L/B)\)，求和给 (6)。此处 \(L/h\) 可以小于 \(1\)。

**点态。** 先证 \(\sum_{p\in\mathcal P}|Z_p|\lesssim H^{-1}\)。展开
\(\mathbf1_{(a,t)=1}=\sum_{v\mid(a,t)}\mu(v)\)，令 \(t=vt'\)，故 \(v\le H\)。每个 \(a\) 只有 \(O_\kappa(1)\) 个素因子，先对 \(p\) 求和、再对 \(v\) 及 \(a\) 取三角界。以 \(c=a/v,\ L=A/v,\ h=H/v,\ W=w,\ \xi=\theta\) 用 (6)，归一化前总成本
\(\lesssim\sum_{v\le H}(A+H)/v\lesssim A\)。

固定 \(p\in\mathcal P\) 时，若 \(p\mid q\) 则 \(Z_p=0\)。否则 \(p\mid v\) 的部分按同一式得归一化前 \(\lesssim A/p\)。若 \(p\nmid v\)，取 \(c=a/(pv),\ L=A/(pv),\ h=H/v,\ W\equiv w\bar p\bmod q,\ \xi=\theta/p\)。有候选分母才需考虑，故 \(L>1/2\)，又 \(L<h\)，由 (6) 归一化前至多 \(\lesssim \sum_{v\le H}H/v\lesssim H\)。因 \(A/p<H\)，得到 \(\max_p|Z_p|\lesssim1/A\)。乘上刚证的 \(\ell^1\) 界即给 (5) 的第一式。

**积分。** 写 \(a_i=p b_i\)，\(g=(b_1,b_2)\)，\(u_i=b_i/g\)，\(L=A/(pg)\)，故 \(u_i\in[L,2L)\)，\(1/2<L\le H\)。零差由约分唯一性要求 \((t_1,a_1)=(t_2,a_2)\) 作为有序对相等，每个 \(a\) 的标记重数 \(O_\kappa(1)\)，成本 \(\lesssim Q/N\)。非零差为
\[
 t_1/a_1-t_2/a_2=\frac{k}{pg u_1u_2},\qquad k=t_1u_2-t_2u_1\ne0.
\]
有限模数部分按 (3) 估计。对固定 \(k\)，所有解之差为 \((u_1,u_2)\) 的整数倍，故至多 \(1+H/L\ll H/L\) 个解。Cauchy 平均给出的因子 \(\le e^{-c_0 J|k|/(HL)}\)，其中 \(c_0>0\) 为绝对常数。因此非零差的加权计数
\[
 \ll\frac H L\sum_{k\ne0}e^{-c_0 J|k|/(HL)}
 \ll H^2/J.
\]
最后一步用 \((e^x-1)^{-1}\le1/x\)，没有边界的 \(+1\) 项。因 \(\sum_{p\in\mathcal P}\#\{b:pb\in[A,2A)\}^2\ll A^2/P\)，除以 \(N^2\) 得 (5) 的第二式。

**归一化。** 在窗内相乘，窗外由 \(S_P\ll_\kappa1\)（每行标记重数有界）及 \(QY/R\ll X^{-11}\) 另付。因此排除模 \(1\) 时
\[
 \int S_P^2\lesssim\frac1{NPJ}+\frac Q{N^2}+X^{-11}\lesssim E. \tag{7}
\]
具体地，第二项是 \(E\) 的一项，尾项 \(\le H^{-4}\)。若 \(A/(QHJ)\ge1\)，则 \(1/(NPJ)\le1\le E\)。若 \(A/(QHJ)<1\)，则 \(E\) 至少是其第二、三项的几何均值，故
\[
 E\ge\sqrt{\frac{Q}{A^2H^2}\frac A{QHJ}}=\frac1{\sqrt{AH^3J}},
 \qquad
 \frac{1/(NPJ)}{1/\sqrt{AH^3J}}=\sqrt{\frac{H}{A P^2J}}\le1,
\]
末式只需 \(H\le A,\ P,J\ge1\)。因此 \(E\le U\le1\) 时 \(U^{-(1-\eta)}\int S_P^2\lesssim E/U^{1-\eta}\le U^\eta\le1\)。大素条件 \(p>A/H\) 在 (5) 用到，归一化时无需再次损失。

**窗的必要性。** 取 \(0<\kappa<1\)，存在任意大的二次幂 \(X\)，使 \([X/2,X)\) 有至少 \(X/(\log X)^2\) 个素数。否则逐块求和将得 \(\sum_p1/p<\infty\)，与 \(\prod_{p\le x}(1-1/p)^{-1}\ge\sum_{n\le x}1/n\) 矛盾。对计划原始宽盒，取 \(A=H=X/2,\ q=2,\ w=1\)，权只在 \([A,2A)\) 的素数上取 \(1\)，\(I=[1,H]\)，令 \(\theta\) 为这些奇素数之积的一半。每项相位都为 \(1\)，每个 \(Z_p\) 绝对值 \(\asymp1/A\)，故该块 \(S_A\gg1/(A(\log A)^2)\)。窄盒 \(0<3\nu<1\) 时，在 \([X/2,X)\) 中取一个装有 \(\gg X^{1-3\nu}/(\log X)^2\) 个素数的相对宽度 \(\delta\) 的盒，由 \(O(X^{3\nu})\) 个盒覆盖和抽屉原理即有。按同法取 \(H=A\) 等于所选盒左端，只保留盒内且小于 \(X\) 的素数，仍违反全轴上的 \(A^{-2+o(1)}\) 界。若 \(q=1,\theta=0\) 也会发生相同共振。积分证明只需前述多项式窗。

## 三、小共享素数及递推

现在 \(\mathcal P\) 只含 \(p\le A/H\)。固定 \(p\nmid q\)，写 \(a=pb\)，权缩到 \(b\mapsto\alpha_{pb}\mathbf1_{p\nmid b}\)。它仍是允许的粗、平方自由分母权，且 \(b\in[A/p,(A/p)(1+\delta)]\)。由 \(\mathbf1_{p\nmid t}=1-\mathbf1_{p\mid t}\) 精确得
\[
 Z_p(q,w,\theta)=p^{-1}Z^{(1)}(q,w\bar p,\theta/p)
                 -\mathbf1_{p\le H}p^{-2}Z^{(2)}(q,w,\theta),
\]
其中 \(Z^{(1)}\) 参数是 \((A/p,H,Q,J,I)\)，\(Z^{(2)}\) 参数是 \((A/p,H/p,Q,J,(I/p)\cap[1,H/p])\)。第一项把 \(\theta\) 换成 \(\theta/p\) 后概率核尺度为 \(Y/p\)，第二项的尺度仍为 \(Y\)。两个新行都满足分母下尺度不小于分子上尺度。模 \(p\) 的倍数处原行是零，取四次绝对值上界后可将这些模数补入。单位置换和概率换元不损失常数。

记 \(N_i=N/p^i,\ E_i=E(A/p,H/p^{i-1},Q,J)\)，\(i=1,2\)，只对存在的项考虑。第一、二、三项目标分别至多放大 \(p^{4(i-1)},p^{2i},1\) 倍，所以 \(E_i\le p^{2i}E\)。若 \(E_i\le1\)，则
\[
 p^{-4i}K_i\le M p^{-2i(1+\eta)}U^{1-\eta}.
\]
若 \(E_i>1\)，即 \(Q>N_i^2\)，由 (1) 得 \(K_i\lesssim Q/N_i^2\)，于是
\(p^{-4i}K_i\lesssim p^{-2i}U\)。用 \(|z-z'|^4\le8(|z|^4+|z'|^4)\)，故
\[
 U^{-(1-\eta)}\int|Z_p|^4
 \lesssim p^{-2}(1+M p^{-2\eta}).
\]
又 \(\#\mathcal P\ll P\)，非空时 \(P>X^\kappa/2\)。由 \(S_P^2\le\#\mathcal P\sum_{p\in\mathcal P}|Z_p|^4\)，得到
\[
 U^{-(1-\eta)}\int S_P^2
 \lesssim 1+M X^{-2\kappa\eta}. \tag{8}
\]
这一步依赖原 \(X\) 固定，不能把粗糙度阈值随分母缩小。

## 四、消除重标记并结算

令 \(m=\sum_{i<j}\omega((a_i,a_j))=\sum_p {k_p\choose 2}\)，其中 \(k_p\) 为含 \(p\) 的行数。有 \(0\le m\le m_0=O_\kappa(1)\)。当 \(m>0\)，标出一对行及一个共有素数，每个标记乘 \(1/m\) 即恰好计一次。将 \(m=0\) 处定义为零，并在 \(m=0,\ldots,m_0\) 上离散 Fourier 展开 \(1/m\) 为有限和 \(\sum_z c_z z^m\)，其中 \(z^{m_0+1}=1\)，系数总变差 \(O_\kappa(1)\)。

对每个 \(z\)，为全部可能素数独立选 \(x_p=4e^{i\phi_p}\)，角密度为
\[
 \left(1+2\Re\sum_{k=1}^4 z^{\binom k2}4^{-k}e^{-ik\phi}\right)
 \frac{d\phi}{2\pi}.
\]
因 \(2\sum_{k=1}^44^{-k}<1\)，这是概率密度，且 \(\mathbb E x_p^k=z^{\binom k2}\)（\(1\le k\le4\)）。每个正行权乘 \(\prod_{p\mid a}x_p\)，负行在取共轭前乘其共轭，故四行乘积的期望给出 \(z^m\)。每行按固定的 \(4^{\sup_a\omega(a)}=O_\kappa(1)\) 缩回 \(1\) 有界，且未标记两行不依赖所标的 \(p\)。这避免了将带符号四元组直接用正的重复计数支配。

在固定样本和一对标记行 \(1,2\) 下，按 \(p\) 用 Cauchy，再对总测度用 Hölder，得到每块的贡献绝对值
\[
 \le \left(\int S_{P,1}^2\right)^{1/4}
      \left(\int S_{P,2}^2\right)^{1/4}
      K_3^{1/4}K_4^{1/4}.
\]
行的正负位置无关。由 \(K_i\le M U^{1-\eta}\)（未标记行），(7)、(8) 及 \(U\le1\)，归一化后每块至多
\(\lesssim M^{1/2}(1+MX^{-2\kappa\eta})^{1/2}\)。模 \(1\) 用 (1) 直接控制受限四元组，求和 \(O(\log X)\) 个块并取期望得到 (2)。

因此若其余估计给出
\(M\lesssim 1+M^{1/2}+X^{-\kappa\eta}M\)，取外层损失指数小于 \(\kappa\eta\)，先把最后一项吸到左侧，再解关于 \(\sqrt M\) 的二次不等式，即得固定 \(\eta\) 的 \(M=X^{o(1)}\)。这是共享项的闭合条件，未在本页验证其余估计。即使达到该条件，逐偶数应用仍须另证实际权、核与参数传输。
