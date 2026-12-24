# 对固定偶数检测大素因子时，半素数贡献必须压到多少

2026-12-24。由 [Bado 2612.06464v1](https://hexagonmath.org/2612.06464v1) 第 2–6 页的检测权出发。原文在特定参数下保留部分半素数，[对照算式](../../references/2026-12-24-signed-chen.md)解释为何复用原上筛无法把所有半素数都扣掉。下面额外引入一个可单独检验的带权半素数上界，计算在指定参数族内允许的最佳常数。

**条件性结果。** 若分布水平为 0.845，原参数族最优点要求半素数带的归一化上界严格低于约 1.388269，直接切换上筛只给约 2.655327。与 [SV-24 的窗口](中央陈氏窗的两段上界.md)和[互补长因子](互补长因子的逐偶数消去与只含合数的单侧输入.md)相比，这里增加了带内素因子标记和含小因子补数上的带号和。扩宽区间可以改变条件门槛，所需上界也随之改变。未取得新的逐偶数半素数上界或分布定理。

## 记号与下筛

固定 \(I=(1/3,2/3)\)、\(\delta=|I|=1/3\)，偶数 \(N\to\infty\)，\(L=\log N\)，\(\ell(x)=\log x/L\)。按 (1.1) 令
\[
C_N=\prod_{l>2,\ l\ {\rm prime}}\left(1-\frac{1}{(l-1)^2}\right)
\prod_{l>2,\ l\mid N,\ l\ {\rm prime}}\frac{l-1}{l-2},
\qquad H_N=C_N N/L^2 .
\]
特别地 \(C_N\gg1\)。取固定参数
\[
3/4<\theta<1,\quad v\ge1/2,\quad 0<z<b=1-v\le 2z,\quad
a=(\theta-v)/z>1,\qquad D=N^\theta,\quad Z=N^z .
\]
于是 \(z<b\le v\)，\(1<a<b/z\le2\)，\(s_*=\theta/z>2\)。不声称误差对随 \(N\) 漂移的参数一致。

令 \(R_I(N)\) 数有序素对 \((p,n)\)，其中 \(p+n=N,\ p/N\in I\)，每对单位权。取真素源
\[
\mathcal A=\{N-p:p\ \text{为素数},\ N/3<p<2N/3,\ (p,N)=1\}.
\]
开窗保证 \(n/N\in I\)。如 \(p\mid N\)，则 \(3/2<N/p<3\) 迫使 \(p=N/2\)，删掉的正是可能存在的一组对角素对。余下 \((n,N)=1\)。反射后两种朝向各计一次，不除以二。

定义
\[
w(n)=\ell(n)-\sum_{\substack{Z<r\le N^v\\ r\mid n,\ r\ {\rm prime}}}\ell(r),\qquad
W=\sum_{\substack{n\in\mathcal A\\ P^-(n)>Z}}\mu^2(n)w(n).
\]
每个 \(r\) 仅扣一次。平方自由时，剩下的是 \(q>N^v\) 的素因子对数和。因 \(q_1q_2>N^{2v}\ge N>n\)，至多一个，含 \(v=1/2\)。若有此 \(q\)，则 \(m=n/q<N^b\le Z^2\)。当 \(m>1\)，其最小素因子大于 \(Z\)，故必为素数，且 \(m<q\)。反过来凡 \(n=mq\in\mathcal A\) 且 \(m,q\) 为素数、\(m>Z,\ q>N^v\)，必符合筛选并有唯一分拆。边界 \(r=Z\) 被筛去，\(r=N^v\) 只在扣项内，不能充当大因子。对固定 \(v<1\)，充分大时 \(N/3>N^v\)，于是所有素数 \(n\in\mathcal A\) 全被检测。定义
\[
T=\sum_{\substack{m,q\ {\rm prime}\\m>Z,\ q>N^v,\ mq\in\mathcal A}}\ell(q),\qquad
W-T=\sum_{\substack{n\in\mathcal A\\n\ {\rm prime}}}\ell(n).
\]
特别地
\[
W-T\ \le R_I(N)-{\bf1}_{N/2\ {\rm prime}}
\ \le\ \frac{W-T}{1-\log(3)/L}.
\]
小 \(N\) 如不满足 \(N/3>N^v\)，精确恒等式右侧加 \(n>N^v\) 限制，下界方向仍有效。\(T\) 要在真实乘积窗内取，不能直接把 \(q>N^v\) 换成 \(m<N^b\)。

### 逐 N 分布输入与直接下筛

设 \(R_d=\max_{0\le y\le N}|\pi(y;d,N)-\pi(y)/\varphi(d)|\)。本窗只需
\[
E_\theta=\sum_{\substack{d\le D\\(d,N)=1}}\mu^2(d) R_d=o(N/L^2).
\tag{D}
\]
原文 (1.4) 换参数后蕴含 (D)。以下均在满足它的同一批 \(N\) 上。设 \(X=|\mathcal A|\sim\delta N/L\)。用两次前缀差精确处理开窗，再删可能的中点，则平方自由 \((d,N)=1,\ d\le D\) 时
\[
\#\{n\in\mathcal A:d\mid n\}=X/\varphi(d)+O(R_d+1).
\]
对 \(j=1\) 或素数 \(Z<j\le N^v,\ (j,N)=1\)，写 \(S_j=\#\{n\in\mathcal A:j\mid n,\ P^-(n)>Z\}\)。因 \(j\) 无小素因子，筛除的素数恰为不整除 \(N\) 且 \(\le Z\) 的素数，密度 \(1/(l-1)\)。固定 \(j\) 时筛层级 \(D/j\)，参数 \(s_j=(\theta-\ell(j))/z\in[a,s_*]\subset(1,\infty)\)。依 (2.5)–(2.8) 采用 \(\bar F=F/(2e^\gamma),\ \bar f=f/(2e^\gamma)\)。筛积
\[
V_N(Z)=\prod_{l\le Z,\ l\nmid N,\ l\ {\rm prime}}\left(1-\frac{1}{l-1}\right)
=(1+o(1))\frac{2e^{-\gamma}C_N}{zL}
\]
由 Mertens 公式得出，\(l>Z\) 且 \(l\mid N\) 的因子数至多 \(1/z\)，遗漏的修正积趋于 1。故下筛 \(S_1\) 的主项为 \(4\delta H_N(\bar f(s_*)-o(1))/z\)，上筛 \(S_r\) 的主项为
\(4\delta H_N(\bar F(s_r)+o(1))/(z(r-1))\)，筛误差对上述紧区间一致。

两种筛的显式余项涉及 \(d=je,\ e\mid\prod_{l\le Z,\ l\ {\rm prime}}l,\ (e,N)=1,\ je\le D\)。若 \(j>1\)，它是模数唯一超过 \(Z\) 的素因子，\(j=1\) 时没有这种因子。故所有 \(S_1,S_r\) 合计每一模数至多一次，乘 \(0\le\ell(r)\le1\) 后总成本仍为 \(O(E_\theta+D)=o(\delta H_N)\)，沿用原文较粗的 \(O(E_\theta+DL)\) 亦可。无需假设带任意系数的抵消。

对非平方自由项仍有 \(0\le w(n)\le1\)，故去掉 \(\mu^2\) 的损失至多 \(\sum_{k>Z}N/k^2\ll N^{1-z}=o(\delta H_N)\)。由 \(\ell(n)\ge1-\log(3)/L\)，
\[
W\ge(1-\log(3)/L)S_1-
\sum_{\substack{Z<r\le N^v\\r\ {\rm prime},\ r\nmid N}}\ell(r) S_r-O(N^{1-z}).
\]
Mertens 公式与分部求和给出素数权 \(\ell(r)/(r-1)\) 在 \(\ell(r)\in[z,v]\) 上弱收敛到 \(dt\)，总质量有界，删 \(r\mid N\) 损失 \(O_z(1/Z)\)。所以
\[
\frac{zW}{4\delta H_N}\ge \bar f(s_*)-
\int_z^v\bar F((\theta-t)/z)\,dt-o(1).
\]
因 \(s_*-1>a>1\)，利用 \((s\bar f(s))'=\bar F(s-1)\) 和 \(x\bar F(x)=1\) 于 \(1\le x\le a<2\)，积分为
\[
z\int_a^{s_*-1}\bar F(x)\,dx
=z\left(s_*\bar f(s_*)-\log a\right).
\]
故 \(W/(4\delta H_N)\ge g-o(1)\)，其中
\[
g=\frac{1-\theta}{z}\bar f(\theta/z)+\log\!\frac{\theta-v}{z}.
\]

## 真素对接口与尚缺的估计

在同一批 \(N\) 上额外要求
\[
T\le(\kappa+o(1))\,2\delta H_N\log(b/z).
\tag{T}
\]
则
\[
R_I(N)\ \ge\ 2\delta H_N\left[2g-\kappa\log(b/z)-o(1)\right].
\]
固定严格余量 \(2g-\kappa\log(b/z)>0\) 才由此式保证 \(R_I(N)\gg N/L^2\)。等号时无法判正。要推出逐充分大偶数结论，(D) 与 (T) 必须逐充分大偶数成立。平均或子序列输入只覆盖相应范围。未用 RH 或 Dirichlet GRH。

## 一、直接下界全域优化

本节沿用上文真素源、开窗和 (D)。只比较这一族直接下筛所容许的 \(\kappa\)，不比较改动半素权之后的实际真值。下文将素数指标 \(r\) 的字母改用作带宽比。

置 \(r=b/z,\ s=\theta/z,\ \lambda=(1-\theta)/\theta\)。有 \(1<r\le2,\ a=r-\lambda s\in(1,2),\ s\ge2\theta r,\ s-1-a=v/z-1>0\)。因此 (2.11) 后积分确为
\(\int_z^v\bar F((\theta-t)/z)\,dt=\theta\bar f(s)-z\log a\)，直接下界 \(W/(4\delta H_N)\ge g-o(1)\) 满足
\[
 g=\lambda s\bar f(s)+\log(r-\lambda s),\qquad K=2g/\log r .
\]
若 \(T/(2\delta H_N\log r)\le\kappa+o(1)\)，严格余量要求 \(\kappa<K\)。

1. 固定 \(r\)，由 \(s>2\) 及延迟微分方程，
\[
 \partial_s g=\lambda\big(\bar F(s-1)-1/a\big)<0 .
\]
当 \(s-1\le3\)，有 \(\bar F(s-1)=1/(s-1)<1/a\)。当 \(s-1>3\)，有 \(\bar F(s-1)\le1/2<1/a\)。后一个界从 \([2,3]\) 的 \(\bar F(x)=1/x,\ \bar f(x)=\log(x-1)/x\) 出发，在相继单位区间用 \((x\bar F)'=\bar f(x-1),\ (x\bar f)'=\bar F(x-1)\) 归纳即得。降低 \(s\) 至 \(2\theta r\) 保持 \(a>1\)，故唯一最优 \(b=v=1/2\)。
2. 此时 \(1/(2\theta-1)<r\le2,\ s=2\theta r<4\)，故 \(s\bar f(s)=\log(s-1)\)，
\[
 K=2+2\frac{\lambda\log(2\theta r-1)+\log(2\theta-1)}{\log r}.
\]
分子严格递增且小于 \((1-\theta)(\frac43\log3-2)<0\)，分母正且严格递增，故唯一最优 \(r=2,\ z=1/4\)。最优值
\[
 K_*(\theta)=\frac{2}{\log2}\left[\log(4\theta-2)+\frac{1-\theta}{\theta}\log(4\theta-1)\right].
\]
3. 方括号对 \(\theta\) 的导数为
\(4/(4\theta-2)-\log(4\theta-1)/\theta^2+4\lambda/(4\theta-1)>2-(16/9)\log3>0\)。
\(K_*\) 的两端极限为 \(2/3,2\)。令 \(K_*(\theta_c)=1\)，则
\[
 787593556118405/10^{15}<\theta_c<787593556118406/10^{15}.
\]
这条临界线仅是上述直接下界配给定帽的门槛，不能由此否定其他方法。

有理复算采用 \(y=(x-1)/(x+1)\)，\(1\le x\le3\)。以 \(2\sum_{j=0}^{39} y^{2j+1}/(2j+1)\) 为下界，上界加 \(2y^{81}/(81(1-y^2))\)。分母为正，取反向端，实际用 Python 3.14 的 fractions.Fraction 算得以下闭包，表中两端均除以 \(10^{17}\)。

| \(\theta\) | \(K_*\) 下界整数 | 上界整数 |
| --- | ---: | ---: |
| \(787593556118405/10^{15}\) | 99999999999999600 | 99999999999999601 |
| \(787593556118406/10^{15}\) | 100000000000000392 | 100000000000000393 |
| \(169/200\) | 138826918228534769 | 138826918228534770 |

## 二、真支撑上的切换上界及其缺口

固定 \(m\in \mathbb P\cap(N^z,N^b)\)，\((m,N)=1,\ u=\log_N m\)。
以原文 (2.6) 作用于 \(S_m((D/m)^{1/2})\)，此时筛参数为 2，且 \(q>N^v>(D/m)^{1/2}\)。总余项按 \(d=me\) 先合并，一模最多 \(\lfloor\theta/z\rfloor\) 个标签，因 \(m>N^z\) 为素数。故
\[
 T\le 4\delta H_N\left(\int_z^b\frac{1-u}{\theta-u}\frac{du}{u}+o(1)\right),\quad
 K_{\rm sw}=\frac{2}{\theta}\left(1+\frac{(1-\theta)\log((\theta-z)/(\theta-b))}{\log(b/z)}\right)>2.
\]
在最优点和 \(\theta=169/200\)，同一有理算法给 \(2.65532653849021311\le K_{\rm sw}\le2.65532653849021312\)。
固定 \(\theta<1\) 时 \(K_{\rm sw}>2>K_*\)，\(\theta\uparrow1\) 两者同趋 2。切换上界没有给出所需严格帽，不能从这一组估计断言一切方法都不可能。

## 三、把半素带主项剥离至一个不相交的带号和

本节使用原文 (1.4) 的加强精度，即固定 \(\theta\) 后对每一固定 \(A\) 有 \(E_\theta(N)\ll_A N/L^A\)。此处保留 \(b\le2z\)，不能直接把支撑不交的结论推广至第六节。

设 \(\mathcal M=\mathbb P\cap(N^z,N^b)\) 并删去整除 \(N\) 的素数。记 \(\omega_{\mathcal M}(h)=\sum_{m\mid h,m\in\mathcal M}1\)。在相同分布假设下，
\[
 \boxed{\ T=2\delta H_N\log r-\frac{\mathcal B}{L}+o(H_N)\ },\quad
 \mathcal B=\sum_{2\le e<N^{1-\theta}}\log e
 \sum_{\substack{h>N^\theta\\p=N-eh\in\mathbb P,\ p/N\in I,\ (p,N)=1}}
 \mu(h)\omega_{\mathcal M}(h).
\]
这里 \(1-\theta<b-z\le z\)，所以 \(\omega_{\mathcal M}(h)=\omega_{\mathcal M}(eh)\)。\(\mathcal B\) 仅见含小因子 \(e<N^{1-\theta}\) 的补数，与 \(W,T\) 的支撑不交。它在求和点上没有预先选入任何素数补数或半素带成功点。此为有条件的换序等式，未证明抵消。

**硬端与真幂。** 暂把 \(LT\) 换成 \(\sum_{p,m\mid n,\ m\in\mathcal M}\Lambda(n/m)\)。若 \(q=n/m\) 为素数且 \(q\le N^v\)，必有 \(N^b/3<m<N^b\)。这段仍有 \(q>N^v/3>(D/m)^{1/2}\) 对充分大 \(N\) 成立。用第二节切换筛及 \(\sum_{N^b/3<m<N^b,\ m\in\mathbb P}1/(m-1)=o(1)\)，其贡献为 \(o(LH_N)\)。若 \(n/m=q^j,\ j\ge2\)，除以 \(L\) 后总计至多
\(\ll L\sum_{m<N^b}\sqrt{N/m}\ll L N^{(1+b)/2}=o(H_N)\)，不要求幂底与 \(m\) 互素。

**按真实模数切分。** 用 \(\Lambda(k)=\sum_{d\mid k}\mu(d)\log(k/d)\)，令 \(h=md,\ e=n/h\)。在 \(h>D,\ m\nmid d\) 上 \(\mu(d)=-\mu(h)\)，合并标签得 \(-\mathcal B\)，其中 \(e=1\) 的系数为零。凡 \(m\mid d\) 均有 \(m^2\mid n\)，上下两段一共至多
\[
 \ll L\max_{n<N}\tau(n)\sum_{m>N^z}^{\lfloor\sqrt N\rfloor}N/m^2\ll N^{1-z+o(1)}=o(LH_N).
\]
所以对 \(h\le D\) 只须处理平方自由 \(h=md,\ (d,mN)=1\)。固定 \(m,d\)，\(\log((N-p)/(md))\) 随 \(p\) 单调，有界变差和上确界之和 \(O(L)\)。用 (1.3) 分部求和，相同模先收集，最多 \(\lfloor\theta/z\rfloor\) 个标签，合计误差 \(O_z(L(E_\theta(N)+D L))=o(LH_N)\)，含删 \(p\mid N\) 的成本。留下
\[
 \sum_{m\in\mathcal M}\frac1{\varphi(m)}
 \int_{NI}\ \sum_{\substack{d\le D/m\\(d,mN)=1}}
 \frac{\mu(d)}{\varphi(d)}\log\frac{N-y}{md}\ d\pi(y).
\]

**中心的常数。** 对偶数 \(Q=mN,\ X=D/m\ge N^{\theta-b},\ Y=(N-y)/m\)，有
\[
 \sum_{d\le X,\ (d,Q)=1}\frac{\mu(d)}{\varphi(d)}\log(Y/d)
 =\prod_{\ell\mid Q}(1-1/\ell)^{-1}
   \prod_{\ell\nmid Q}(1-1/(\ell-1)^2)+o(1)
 =2C_N\frac{m-1}{m-2}+o(1).
\]
新增的素数 \(m\nmid N\) 使欧拉积乘以 \((1-1/m)^{-1}/(1-1/(m-1)^2)=(m-1)/(m-2)\)。连同 \(1/\varphi(m)\) 恰得 \(2C_N/(m-2)\)。左侧系数为 \((\mu/\mathrm{id})*a_Q\)，其中 \(a_Q\) 乘性，对 \(j\ge1\)，
\(a_Q(\ell^j)=\ell^{-j}\) 若 \(\ell\mid Q\)，否则为 \(-\ell^{-j}/(\ell-1)\)。故 \(\sum a_Q\) 正是上式欧拉积。绝对和 \(\sum|a_Q|\ll \log Q\) 由 Mertens 乘积即得，
\(\sum|a_Q(t)|\sqrt{t}\ll\exp(O(\sqrt{\log Q}))\)，因非整除素数给收敛乘积，而 \(\sum_{\ell\mid Q}\ell^{-1/2}\ll\sqrt{\omega(Q)}\)。故 \(t>\sqrt X\) 的卷积尾及延长欧拉积成本为 \(O(L^2 X^{-1/4}N^{o(1)})\)。当 \(t\le\sqrt X\)，令 \(U=X/t\)，由经典素数定理的 Möbius 形式和分部求和，
\[
 \sum_{j\le U}\frac{\mu(j)}{j}\log\frac{Y}{tj}
 =1+O_A((1+|\log(Y/X)|)\log^{-A}U).
\]
常数来自 \(\sum\mu(j)/j=0,\ -\sum\mu(j)\log j/j=1\)，用 \(1/\zeta\) 在 1 的值和导数。因 \(\theta-b>0,\ |\log(Y/X)|=O(L)\)，取 \(A>3\) 足够一致。再用 \(m>N^z\)、\(\sum_{m\in\mathcal M}1/(m-1)=\log r+o(1)\) 及 \(\int_{NI}d\pi(y)\sim\delta N/L\)，得到所列主项。\(N\) 的大素因子删去只损 \(O_z(N^{-z})\) 的倒数和。

## 四、最先未证处与反向成本

第一层假设 \(E_\theta\) 仍须独立证明，在 \(\theta>3/4\) 未由本稿得到。即使给定这层假设，足够的第二层输入为同批 \(N\) 上
\[
 \liminf\frac{\mathcal B}{2\delta H_N L\log r}>1-K .
\]
在 \(\theta=169/200,\ v=1/2,\ z=1/4\)，例如下界 \(-0.38826\) 即可。反向由第二节仅得 \(\liminf\ge 1-K_{\rm sw}\)，约为 \(-1.65533\)。若沿子序列原窗无一对，则 \(T=W\)，第一节强迫相应 \(\limsup\le1-K\)。即使取全水平的形式极限，也须严守不等号及取极限的先后。

尝试逐 \(e\) 套分布的首个失效式是把
\(\sum_{h>N^\theta,\ N-eh\in NI\cap\mathbb P}\mu(h)\omega_{\mathcal M}(h)\)
当普通模 \(e\) 的素数计数。固定 \(e\) 后，权依赖商 \(h\)，沿该剩余类可变。原假设只给无该权的前缀，逐点分部求和须付权总变差。反向固定 \(h\) 便超出 \(D\)，拆回 \(m,d\) 仍是 \(md>D\)。直接取绝对值丢掉带号结构，用 \(\omega_{\mathcal M}(h)\le1/z\) 和平凡计数 \(N/e\) 只给 \(O_z(NL^2)\)。即使用 Brun–Titchmarsh 对 \((e,N)=1\) 的全体 \(e<N^{1-\theta}\) 给 \(\pi(N;e,N)\ll N/(L\varphi(e))\) 也只给 \(O_z(NL)\)。这里 \(e\) 未必平方自由，不可径直在该变量使用 \(E_\theta\) 的全部余项和。所需为有固定常数的 \(H_N L\) 尺度。没有把无权分布、平均 \(N\) 或已知 Dirichlet 零点实部当成此处的带号相消。此处停止。

## 五、有限核验

取最优支撑和 \(\theta=169/200\)，用整数幂比较确定 \(D\) 与带端点。独立在全窗枚举 \(m,k\)，并按 \(m,d,e\) 与 \(e,h\) 两种次序复算。记 \(A\) 为 \(md\le D\) 上含重复因子的完整 \(\mu(d)\log e\) 和，\(U\) 为 \(md>D,\ m\mid d\) 处的对应和，\(P\) 为硬端误收的素数及真幂的 \(\Lambda\) 和。把所有对数按唯一分解转为素数指数向量后，逐坐标核准 \(A-\mathcal B+U=LT+P\)。以下 \(P\) 项数按 \((m,k)\) 计，\(\mathcal B\) 列按 \(\log e\) 汇总。第三个样本的中点 1000033 是素数，前两个中点分别有因子 29 和 3。素数中点的补数也是素数，不可能含带内因子，故不进入这条恒等式。

| \(N\) | \(\lfloor D\rfloor\) | \(T\) 项数 | \(P\) 项数 | \(\mathcal B\) |
| ---: | ---: | ---: | ---: | --- |
| 1048582 | 122295 | 2294 | 715 | \(64\log3+34\log5\) |
| 1499994 | 165499 | 6339 | 1652 | \(96\log5\) |
| 2000066 | 211048 | 4047 | 1036 | \(-18\log3+\log5\) |

## 六、扩大半素数区间后所需的额外上界

以 Bado 2612.06464v1 第 3–6 页 (2.6)–(2.11)、(3.3) 为筛输入。固定 v=1/2、1/6<z<1/4、2<θ/z≤4、θ>1/2+z、θ<1，假设同 N 的 (1.4) 换 θ。此处允许 θ=3/4，所需筛参数区间仍合法。真素源与开窗同第一节，剔除 p|N；按 4|I|H_N 归一。粗数中非平方自由的总量 ≤Σ_{j>N^z}N/j²≪N^{1−z}，足以吸收有界重数和权值。用 (2.5) 与引理 2.1 的同一计算，得到

\[
 W/(4|I|H_N)\ge g-o(1),\quad
 g=\frac{1-\theta}{\theta}\log\frac{\theta-z}{z}+\log\frac{\theta-1/2}{z}.
\]

有 q>√N 时 m=n/q<√N，且 3z>1/2，所以除了 m=1 和更宽区间的 T（m 为素数且 m>N^z）外，只需计 m=rs，N^z<r<s 为素数。记该污染为 E。置 D=N^θ，w=log_N m，按 m 筛 n/m 至 Y_m=(D/m)^{1/2}<√N，q 均保留，每项权上界 1−w。筛参数恒 2，(2.6) 的主项给出

\[
 \frac E{4|I|H_N}\le
 \sum_m\frac{1-w}{(\theta-w)\varphi(m)}+o(1)
 =C+o(1),\quad C=\int_{z<t<u,\ t+u<1/2}
 \frac{1-t-u}{tu(\theta-t-u)}\,dt\,du .
\]

每个 d=me≤D 中超过 N^z 的素因子最多 ⌊θ/z⌋ 个，选两枚即定 m，余项重数至多 6，无任意系数联合估计。由 (2.9) 付清。可删 (m,N)=1 作上界，m/φ(m)=1+o(1) 一致，Mertens 两次分部求和或分块逼近三角形给积分，等号只指去掉互素限制后的和。对角线无质量，严格端点不计。T 仍要求 q>√N，未把带内所有素 m 自动计成真素 q。

用 tu≥z(t+u−z) 和 w=t+u，取

\[
 F(w)=\frac{1-w}{(\theta-w)(w-z)}
 =\frac{1-z}{\theta-z}\frac1{w-z}+\frac{1-\theta}{\theta-z}\frac1{\theta-w}.
\]

两项凸，在 [2z,1/2] 用端点弦线压住 F。固定 w 的 t 长度 (w−2z)/2，故

\[
 C\le\frac1{2z}\int_{2z}^{1/2}(w-2z)F(w)\,dw
 \le C_*=\frac{(1/4-z)^2}{3z}\{F(2z)+2F(1/2)\}.
\]

若另有 T≤(κ+o(1))·2|I|H_N log((1/2)/z)，原开窗素补数计数除以 4|I|H_N 至少 g−C_*−κ log((1/2)/z)/2−o(1)。三组有理证书如下，末列为用独立有理算法得到净值的严格下界。

|θ|z|κ|C_*|净值下界|
|---|---|---|---|---|
|3/4|1/5|1023/1000|23/252|39/100000|
|169/200|17/80|303/200|156035/4280668|6/100000|
|373/500|19/100|1|3894040/27988691|97/100000|

这些点不参加第一节 b≤2z 的极值竞争。**原有半素数上界的覆盖范围不随 z 扩宽时不能据此获益。** 对固定 θ 且整个 [z,1/4] 满足 2<θ/x≤4、θ>1/2+x（若在上端取等，此比较不用），有 ∂_x g(θ,x)=−(1−x)/[x(θ−x)]。用同一上筛支付新加素 m∈(N^z,N^{1/4}] 的归一成本恰为

\[
 \int_z^{1/4}\frac{1-x}{x(\theta-x)}\,dx
 =g(\theta,z)-g(\theta,1/4).
\]

这只说明该上界账本抵消，并无真项取等之说。θ=3/4 时原 θ−v>1/4 的要求不成立，仅有公式的连续端点；新增 E 仍须支付。更宽区间的真半素数上界与分布假设都未证，故没有推出无条件 1+1。

## 复算与判断

在仓库根运行 `py -3.14 -I -B tools/log_cofactor_check.py`。脚本以整数乘积比逐点核对第五节的对数恒等式，用 \(-\log(1-u)\) 的正项级数与有理尾界独立复算阈值。三组大样本共 111807 个删去中点后的真素数源。把负号改正号、去掉标记重数、漏掉 \(U\)、漏掉真幂或漏掉端点层，在三组样本上都能检出。另检了 4 至 256 的全部偶数。这只验证有限部分。

局部数学审查核对了参数极值、变换和扩窗代价。整理时订正了第三节中心关于 \(m\) 的局部因子，原稿少写的 \((1-1/m)^{-1}\) 对渐近主项的影响可吸收。独立价值审查把结果定位为工具，与 SV-24、SV-41 有重合。若仍用 \(T\) 的同等上界反推 \(\mathcal B\)，则没有新输入。下一步需要独立估出同一带上的带号下界，或实质减少真素源上的总损失。没有给出完整端点证明或 Lean 形式化。
