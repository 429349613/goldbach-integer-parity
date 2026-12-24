# 两两互素分母的局部补偿

在本页用
\[
 f(y)=\frac{2}{\pi}\frac{y}{1+y^2},\quad
 W(y)=\sum_{\ell\ge1} f(\ell y)/\ell=\coth(\pi/y)-y/\pi .
\]
最后一步来自 \(1/(1+x^2)\) 的 Fourier 变换 \(\pi e^{-2\pi|\xi|}\)。将函数按步长 \(y\) 周期化，Fourier 系数绝对可和，在原点求值并删去 \(\ell=0\) 项即得。Ramanujan 和采用 \(c_q(x)=\sum_{w\bmod q}^{*}e(wx/q)\)。

## 结论与量词

对固定 \(0<\eta<1,\ \kappa>0,\ 0<\nu<\kappa\eta/2\)，按协调者的窄盒约定
\(a\in[A,A(1+X^{-3\nu})]\)，取 \(1\le H\le A\le X,\ 1\le J,Q\le X^{10}\)。
分母平方自由且每个素因子大于 \(X^\kappa\)。记
\[
 U=(AH)^2,\qquad
 \tau_R=\max\{H^{-4},R/U,\min(1,A/(RHJ))\},\qquad
 \tau=\tau_Q\le 1,\qquad B=X^\nu U\tau .
\]
\(M\) 为相同参数族内、\(\tau_R\le1\) 时 \(K(R,J)/\tau_R^{1-\eta}\) 的上确界，允许所有一有界复权 \(\alpha_a\)。这里 \(K\) 仍用[总论](README.md)的 \(1/q\) 单位和与概率密度 \(\Phi_Y\)，分母中 \(AH\) 不随盒宽重标。以下只需 \(\Phi_Y\) 非负且积分为一。

固定符号 \((+,+,-,-)\)，记 \(h=\sum_i\epsilon_i t_i/a_i\)，\(D=\prod_i a_i,\ x=Dh\)。写 \(\mathcal A_i=\alpha_i(a_i)\beta_i(t_i)\mathbf1_{(t_i,a_i)=1}\)，第三、四行按复共轭放入，\(\beta_i\) 为总论允许的区间指示。允许各行的权不同。设
\[
 C_b=C_b(x;D)=\sum_{(q,D)=1}\frac{c_q(x)}q W(q/b),\qquad
 \mathcal L=(AH)^{-4}\!\!\sum_{\substack{\mathbf a,\mathbf t\\(a_i,a_j)=1\ (i<j)}}
 \mathcal A_1\mathcal A_2\overline{\mathcal A_3\mathcal A_4}
 \int e(\theta h)\Phi_Y(\theta)\,d\theta\,
 (C_B-C_{|x|/B}).
\]
对 \(A>1\)，每个 \(p\mid a_i\) 只在 \(D\) 中的第 \(i\) 行出现，故 \(x\equiv\epsilon_i t_i D/a_i\not\equiv0\bmod p\)，从而 \((x,D)=1,\ x\ne0\)。有
\[
 \boxed{\quad |\mathcal L|
 \ll_{\eta,\kappa} X^{-\kappa\eta/2+\nu(1-\eta)}
     \bigl(M+X^{o(1)}\bigr)\tau^{1-\eta}.\quad}
\]
例如 \(\nu\le\kappa\eta/4\) 时，\(M\) 项至多花 \(O_{\eta,\kappa}(X^{-\kappa\eta/4})\) 倍目标。若 \(A=1\)，窄盒内只有 \(a=1,\ H=1,\ Q=1\)（因 \(\tau\le1\)），直接 \(K\le1\)。这时不定义 \(x=0\) 的无穷 \(C_B\)。
本结论只结算两两互素的局部补偿。共享素数、对偶主项的符号与原素数反射应用另需证明。

## 一次反射与一个乘子

用 \(F_b\) 表示放开 \((q,D)=1\) 后的 \(C_b\)。由 \(c_q(x)=\sum_{d\mid(q,x)}d\mu(q/d)\) 与 \(W(y)=\sum_{\ell\ge1} f(\ell y)/\ell\)，对非零 \(x\) 有
\[
 F_b=\sum_{d\mid |x|}\sum_{n,\ell\ge1}\frac{\mu(n)}{n\ell}f(\ell nd/b)
     =\sum_{d\mid |x|}f(d/b)=F_{|x|/b}.
\]
绝对收敛来自 \(f(y)\ll1/y\)。最后一步用 \(f(y)=f(1/y)\) 及除数互补。因 \((D,x)=1\)，对每个 \(p\mid D\) 把 \(q\) 中的完整 \(p\) 幂取出，其 Ramanujan 因子为 Möbius 值，故
\[
 F_b=\sum_{r\mid D}\frac{\mu(r)}r C_{b/r},
 \qquad C_b=\sum_{s\mid D^\infty}\frac{F_{b/s}}s.
\]
第二式由第一式乘积反演，\(s\mid D^\infty\) 表示所有素因子均整除 \(D\)，含 \(s=1\)。于是
\[
 C_{|x|/B}
 =\sum_{s\mid D^\infty}\frac{F_{Bs}}s
 =\sum_{s\mid D^\infty,\ r\mid D}\frac{\mu(r)}{sr}C_{Bs/r}.
\]
这里补偿核在每个 \(q\) 上为
\[
 L_D(y)=W(y)-\sum_{s\mid D^\infty,\ r\mid D}\frac{\mu(r)}{sr}W(yr/s),\qquad y=q/B .
\]
这给出了对原限模核的恢复式，毋须逐一丢掉 \(s\) 的分母标签。对任意 \(0<c<1\)，\(W(v)\ll v^{-c}\)，
\(\sum_q |c_q(x)|q^{-1-c}\le\zeta(1+c)\sum_{d\mid |x|}d^{-c}\)，且 \(\sum_{s\mid D^\infty}s^{c-1}<\infty\)，保证换序。

### 极点与两侧衰减

在 \(0<\Re z<1\) 上令 \(\widehat W(z)=\int_0^\infty W(y)y^{z-1}\,dy\)。由
\(W(y)=\coth(\pi/y)-y/\pi\)，
\(W(0+)=1,\ W(y)=\pi/(3y)+O(y^{-3})\) 于无穷远。在零端
\(W(y)=1-y/\pi+O(e^{-2\pi/y})\)。因此
\[
 \widehat W(z)=\frac1z\int_0^\infty -W'(y)y^z\,dy
\]
在 \(-1<\Re z<1\) 亚纯延拓，只有 \(z=0\) 的简单极点，留数为 1。令 \(y=e^u\)，对 \(-W'(e^u)e^{(1+\Re z)u}\) 在 \(u\) 上反复分部积分，由上式的显式双曲函数展开，其任意阶导数在固定闭子带上一致指数衰减。故 \(\widehat W\) 在闭子带上远离零点时沿虚轴方向任意次幂衰减。

Mellin 反演及上述绝对收敛给出
\[
 L_D(y)=\frac1{2\pi i}\int_{(c)}\widehat W(z)y^{-z}
          \left(1-\prod_{p\mid D}\lambda_p(z)\right)\,dz,\qquad
 \lambda_p(z)=\frac{1-p^{-1-z}}{1-p^{z-1}}.
\]
取 \(\sigma=1-\eta/2\)。闭带 \(|\Re z|\le\sigma\) 上
\[
 |\lambda_p(z)-1|\le 2p^{-\eta/2}/(1-p^{-\eta/2}),\qquad
 \lambda_p(0)=1 .
\]
所以整个乘子在零点消掉唯一极点，移线无留数。更明确地，\(\omega(D)\le 4\log(2X)/(\kappa\log X)\)，闭带中乘子绝对值 \(\ll_{\eta,\kappa}X^{-\kappa\eta/2}\)，在 \(|z|\le\sigma/2\) 时再乘 \(O_\eta(|z|)\) 仍成立，由 Cauchy 导数估计得出。因此移线和极点消除均可对所有分母一致执行。按 \(q\in[R,2R)\)，\(R=1,2,4,\ldots\) 取整块一条积分线，\(R<B\) 用 \(-\sigma\)，其余用 \(+\sigma\)。块内
\[
 |(q/B)^{-z}|\le 2^\sigma \min(R/B,B/R)^\sigma .
\]


### 系数分离与尺度和

令 \(\Lambda_a(z)=\prod_{p\mid a}\lambda_p(z)\)。在两两互素条件下，把乘子写成
\[
 1-\prod_{i=1}^4\Lambda_{a_i}
 =\sum_{i=1}^4(1-\Lambda_{a_i})\prod_{j<i}\Lambda_{a_j}.
\]
每项只在一行支付 \(O_{\eta,\kappa}(X^{-\kappa\eta/2})\) 的行范数，其他行 \(O_{\eta,\kappa}(1)\)。为去掉跨行的两两互素约束，对每个可能的素数 \(p\) 独立取
\(U_p=2e^{i\phi_p}\)，角密度 \((1+\cos\phi_p)d\phi_p/(2\pi)\)。于是
\(\mathbb E U_p=1,\ \mathbb E U_p^j=0\ (2\le j\le4)\)。
设 \(V_a=\prod_{p\mid a} U_p\)，则 \(\mathbb E\prod_i V_{a_i}\) 恰为两两互素的指示，且 \(|V_a|\le 2^{\omega(a)}\ll_\kappa1\)。
每个展开项的四行各乘 \(V_a\)，第三、四行进入复共轭之前乘全部相应因子的复共轭，确保展开后出现的是 \(V_a\) 和原 \(\Lambda_a\) 因子。此时乘子展开式只充当在全部元组上的可分离延拓，共享素数的项在期望中为零。

对 \((q,D)=1\)，由 \(D\bmod q\) 的乘法置换，
\[
 c_q(x)=\sum_{w\bmod q}^{*}
   e\!\left(\frac wq\sum_{i=1}^4\epsilon_i t_i\bar a_i\right).
\]
限定 \((q,D)=1\) 正好分配给每行 \((q,a_i)=1\)，\(q=1\) 时按唯一类处理。对固定 \(z\)、随机变量和望远镜项，把上述等式代回并恢复 \(\theta\) 积分。此后在 \(q,w,\theta\) 的正测度上用四次 Hölder，故 \(R\le U\) 的块贡献绝对值至多
\[
 \ll_{\eta,\kappa} X^{-\kappa\eta/2}\min(R/B,B/R)^\sigma
       M\tau_R^{1-\eta}.
\]
这里先恢复四行后才取绝对值，复数 \((q/B)^{-z}\) 只作块上一致界，积分线的 \(\int|\widehat W|\,|dz|\) 有界。因 \(R\le U\le X^4\)，\(\tau_R\le1\)，确实在 \(M\) 定义范围。由 \(Q\le U\tau\le B\) 及
\[
 \min(1,A/(RHJ))\le\max(1,Q/R)\min(1,A/(QHJ))
\]
可知 \(\tau_R\le X^\nu\tau\max(R/B,B/R)\)。所以 \(R\le U\) 的各项只剩
\(\min(R/B,B/R)^{\eta/2}\) 的双侧几何和，得到所述 \(M\) 项，不随粗素数个数额外付费。

对 \(R>U\) 不再动用 \(M\)。对原两两互素元组，\(1\le |x|\le32X^4\)，
\[
 \sum_{R\le q<2R}\frac{|c_q(x)|}q
 \le \sum_{d\mid |x|}\sum_{R/d\le n<2R/d}\frac1n
 \ll d(|x|)\le X^{o(1)}.
\]
最后一步也可直接按任意固定 \(\varepsilon>0\) 取大素数 \(p\) 满足 \(k+1\le2^k\le p^{\varepsilon k}\)，有限小素数各取 \(\sup_{k\ge0}(k+1)p^{-\varepsilon k}\)。原行归一化总质量有界。连同一致乘子界与
\[
 \sum_{R>U}\min(R/B,B/R)^\sigma
 \ll_\eta \min(1,(B/U)^\sigma)
 \le (X^\nu\tau)^{1-\eta}
\]
即得尾项。若外层先对原 \(q\) 和截断在 \(T\)，本引理用的是完整反射，两两互素一侧补回的误差
\(\ll X^{o(1)}(B+32X^4/B)/T\) 可由 \(W(y)\ll 1/y\) 逐个元组直接证明，不能把外截断误认为乘子式内的同一截断。
