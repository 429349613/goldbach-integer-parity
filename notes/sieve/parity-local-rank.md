# 真半素因子矩阵中的局部相关不能靠低秩扣除

2026-12-24 · [本轮总览](parity-scout.md) · [另一种分段秩](../../studies/centered-loss/rank.md)

这是对 SP-01 型设想的限定反测。这里用两条**素因子轴**，不是把同一个反射区间切成许多段。结论不提供真半素数总量的上界。

## 目标与条件

固定 \(0<\eta<1/2\)，设 \(N\) 是充分大的偶数，\(L=\log N\)，\(\rho=\varphi(N)/N\)。若
\[
 \#\{p+qr=N:p,q,r\ {\rm prime},\ q\le r,\ q\ge N^\eta,\ N/3<qr<2N/3\}
 \ge c N/L^2
\]
则存在一对素数轴 \(q\in[Q,2Q),\ r\in[N/(6Q),2N/(3Q)]\)，使
\[
 X(q,r)=L\,1_{\{q\le r,\ N/3<qr<2N/3,\ N-qr\ \text{为素数}\}},
 \qquad \mu=\mathbb E_{q,r} X\gg_{c,\eta}1 .
\]
按 \(q\) 二进分成 \(O(L)\) 盒，每盒两轴的素数个数乘积 \(\ll_\eta N/L^2\)，结论立得。第一盒从 \(N^\eta\) 起。两轴长都 \(\gg N^\eta\)。

在两轴各自均匀概率测度上取 \(Tf(q)=\mathbb E_r X(q,r)f(r)\)，则 \(\|T\|_{\rm HS}^2=\mu L\)。下面给出书面推导，对任意固定 \(0<\kappa<\eta\)，
\[
 \sum_{i>N^\kappa}\sigma_i(T)^2\gg_{c,\eta,\kappa}\rho\mu^2 L .               \tag{3}
\]
若初始质量下界另含 \(\rho^{-1}\)，可用同一取盒方法得 \(\mu\gg1/\rho\)，于是任何秩 \(\le N^\kappa\) 扣项后都留有固定比例的平方能量。只对上述真实源矩阵断言。

## 1　禁余类产生的多尺度迹

固定 \(\kappa<2\delta_0<2\delta_1<\eta\)，取 \(N^{\delta_0}<d\le N^{\delta_1}\) 内与 \(N\) 互素、奇平方自由、\(d/\varphi(d)\le C_1\) 的模数，\(C_1\) 足够大且固定。每个完整二进块 \(Y<d\le2Y\) 的模数个数 \(s\gg\rho Y\)。实际上互素者有 \(\rho Y+O(\tau(N))\)，删奇素数平方倍数最多损失 \(\rho Y\sum_{p\ge3}p^{-2}+O(\sqrt{2Y}\tau(N))\)，其中首和小于 \(1/2\)。对互素者再按 \(d/\varphi(d)=\sum_{e\mid d}\mu_{\rm M}^2(e)/\varphi(e)\) 求和得 \(O(\rho Y+\tau(N)\log^2(2Y))\)，这里 \(\mu_{\rm M}\) 为 Möbius 函数。用 \(\tau(N)=N^{o(1)}\) 和 \(\rho^{-1}=N^{o(1)}\) 后取 Markov 上界即可。

以各模本原特征为列标，令
\[
 U_\chi(q)=\mu_{\rm M}(d)\chi(N)\overline{\chi(q)},\qquad V_\chi(r)=\chi(r).
\]
由于 \(q,r>d\)，本原特征正交给
\[
 \sum_{\chi\bmod d}^*\overline{\chi(N)}\chi(qr)
 =\sum_{e\mid d}\mu_{\rm M}(d/e)\varphi(e)1_{qr\equiv N\bmod e}
 =\mu_{\rm M}(d)
\]
在 \(X\) 的支撑上成立。末步只用了 \(N-qr\) 是大于 \(d\) 的素数。因此对该块有 \(\operatorname{tr}(U_Y^*TV_Y)=s\mu\)，列数至多 \(2Ys\)。

## 2　同时控制所有分母的轴范数

列系数取计数二范数。对任一素轴，设区间长 \(H\)，中点 \(x\)，\(F(n)=\sum c_\chi\chi(n)\)，列相位及共轭吸收到 \(c\) 和重编号中。取 \(D=N^\epsilon\)，\(\epsilon>0\) 足够小使 \(4D^2N^{2\delta_1}<H\)。记 \(\operatorname{sinc}(t)=\sin(\pi t)/(\pi t)\)。取实筛权 \(\lambda_u,\ 1\le u\le D\)，由三角反演
\[
 G_D=\sum_{g\le D}\frac{\mu_{\rm M}^2(g)}{\varphi(g)},\qquad
 y_g=\sum_{g\mid u,\ u\le D}\lambda_u/u
       =\frac{\mu_{\rm M}(g)}{\varphi(g)G_D}.
\]
则 \(\lambda_1=1,\ G_D\gg\log D\)，后者仅需平方自由数的正密度。素轴上全部素数大于 \(D\)。故其平方和至多
\[
 \frac{\pi^2}{4}\sum_{n\in\mathbb Z}
 \operatorname{sinc}^2((n-x)/H)
 \left(\sum_{u\mid n,\ u\le D}\lambda_u\right)^2 |F(n)|^2.
\]
展开两份筛权，固定 \(a=[u,v]\)。在 \(n=am\) 上，\((a,d)>1\) 的特征为零，其余本原特征仅含既约加法频率 \(b/d\)。不同频率乘 \(a\) 后仍互异，模一距离 \(\ge N^{-2\delta_1}\)。平方 sinc 的 Fourier 变换支撑在 \([-1,1]\)，所以 Poisson 求和只留对角。每模内按单位群正交，保留的平方和为
\[
 \frac H a\sum_{(d,a)=1}\frac{\varphi(d)}d\sum_{\chi\bmod d}^*|c_\chi|^2.
\]
此处先做精确展开再乘有符号筛权。相应二次型
\[
 \sum_{(uv,d)=1}\frac{\lambda_u\lambda_v}{[u,v]}
 =\sum_{(g,d)=1}\varphi(g)
 \left(\sum_{e\mid d}\mu_{\rm M}(e)y_{eg}\right)^2
 \le\frac{(d/\varphi(d))^2}{G_D}.
\]
其中 \(y_{eg}=0\) 当 \(eg>D\)，并用了 \(\sum_{e\mid d}1/\varphi(e)=d/\varphi(d)\) 对平方自由 \(d\) 成立。以素数定理除以轴上素数个数，得 \(\|U\|\|V\|\ll_{\eta,\kappa}1\)，对所有二进块联合成立。

## 3　扣任意低秩项

设 \(T_k\) 为最优的前 \(k=\lfloor N^\kappa\rfloor\) 项奇异值截断。每块的迹损失至多
\[
 \sqrt k\|U\|\|V\|\|T\|_{\rm HS}=o(s\mu),
\]
因 \(\kappa/2<\delta_0,\ \mu\gg1\)。剩余块的 Hilbert–Schmidt 范数平方至少为 \(s^2\mu^2/(8Ys)\gg\rho\mu^2\)。这些是同一个压缩矩阵的不交对角块，合计 \(\gg\rho\mu^2 L\)。再用联合轴范数上界即得 (3)。

**限制。** 强迫相关的是确定的局部禁类。式 (3) 无法估计扣除全部局部条件后的带号残差。它也不证明开头的质量下界。有限复算只检查 \(N=10^6\) 的 307 个真位置、50 个分母的禁余类等式，共 15350 次，未验证渐近谱界。
