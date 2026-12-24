# Z0001 附件：非平衡三素数小角的逐偶数上界

**范围。** 纸面证明，使用经典筛法、素数定理、Siegel–Walfisz、乘法大筛与普通 Bombieri–Vinogradov（BV），不依赖超半分布、RH、GRH、函数域结论。所附代码只验定积分的不等式与有限组合，不验证解析定理。未给出 Goldbach 正性。其余同轮报告独立列出审查状态。

## A. 定义与精确切角

任意充分大偶数 $N$，$I=[N/3,2N/3]\cap\mathbb Z$，$L=\log N$，$H=N/3$，$\theta\in[1/5,1/4)$ **固定**，$y=N^\theta$，$U=1_{P^-\ge y}$。令
\[
 \mathfrak S(N)=2\prod_{\ell>2}\left(1-\frac1{(\ell-1)^2}\right)
                  \prod_{\ell\mid N,\ \ell>2}\frac{\ell-1}{\ell-2},
 \qquad X=\mathfrak S(N)H/L^2 .
\]
两个乘积均取素数。所有 $o(1)$ 对所选固定 $\theta$ 在偶数 $N\to\infty$ 下成立，不对 $N$ 取平均。
$B(N)$ 数 $m\in I$ 且 $p=N-m$ 为素数、$U(m)=1,\Omega(m)=3,P^+(m)>\sqrt m$ 的数。于是
\[
 B(N)\le(4I_\theta+o(1))X,\qquad
 I_\theta=\int_{\substack{\theta\le a\le b\\a+b\le1/2}}
       \frac{da\,db}{ab(1-a-b)}
 =\int_{2\theta}^{1/2}\frac{\log((t-\theta)/\theta)}{t(1-t)}\,dt .
\]
后一式用 $t=a+b$，$a\in[\theta,t/2]$。特别 $B/X\le8(1/4-\theta)^2/\theta^2+o(1)$，因为三角形面积为 $(1/4-\theta)^2$。

该计数的切换侧为**不先要求** $N-m$ 素的集合 $\mathcal M$：
$m=uvr\in I$，其中 $u\le v$、$u\ge y$、$r>uv$，$u,v,r$ 均为素数。分解唯一，$u=v$ 允许，$r=uv$ 不可能。$r>\sqrt{m}$ 等价于 $r>uv$。设 $A=uv$。则
\[
 y^2\le A<\sqrt{2N/3},\qquad
 \sqrt{N/3}<r\le 2N/(3y^2).
\]
与 $A$ 相关的精确素数区间为
$J_A=[\max(\lceil N/(3A)\rceil,A+1),\lfloor2N/(3A)\rfloor]$，下界大于上界时为空。

## B. 未筛大小

有 $|\mathcal M|=(I_\theta+o(1))H/L$。先对 $r$ 应用带经典误差的素数定理；$r$ 端点均为 $\gg N^{1/2}$，计非空行即可。整点开闭的误差总计 $O(\sqrt N)$；PNT 误差总计 $o(N/L)$，因为 $\sum_{u,v\ge y,\ uv\le\sqrt N}1/(uv)=O_\theta(1)$（此处 $u,v$ 为素数）。积分后设 $w=Ar$，得
\[
 \int_{N/3}^{2N/3}
   \sum_{\substack{u\le v,\ u\ge y\\uv<\sqrt w}}
      \frac{1}{uv\log(w/(uv))}\,dw+o(N/L).
\]
置 $a=\log u/L,b=\log v/L$，则被积和内 $\log(w/(uv))=L(1-a-b)+O(1)$，$1-a-b\ge1/2$。Mertens 素倒数定理给 $\sum_{N^s\le u\le N^t}1/u\to\log(t/s)$（固定正 $s<t$）；故限制在 $[\theta,1/2]^2$ 的素数倒数积测度弱收敛至 $da\,db/(ab)$。边线 $a=b$ 与 $a+b=1/2$ 的极限测度为零，$uv<\sqrt w$ 的边界移动 $O(1/L)$ 可用固定宽 $\varepsilon$ 夹逼后令 $\varepsilon\downarrow0$。这既处理了重复 $u=v$，也说明没有漏乘 $1/2$：已经规定 $u\le v$。

## C. 在所需筛模上证明乘积 BV

取 $\mathcal P=\{\ell:\ell\text{ 素},\ell\nmid N\}$，$P(y)=\prod_{\ell\in\mathcal P,\ell<y}\ell$。给任意固定 $C>0$，存在 $D_0(C)$，令 $D=\sqrt N/L^{D_0}$，则
\[
 \sum_{\substack{d\le D\\d\mid P(y)}}\max_{(a,d)=1}
 \left|\#\{m\in\mathcal M:m\equiv a\bmod d\}
               -\frac{|\mathcal M|}{\varphi(d)}\right|\ll_C N/L^C .
\]
**不是**对任意 $d$ 断言上述不带互素修正的主项。这里 $d$ 平方自由且每个素因子严格小于 $y$，而 $uvr$ 每个素因子都 $\ge y$；所以所有样本均与 $d$ 互素。

1. **去诱导特征。** 正交并去主特征，绝对值后上界为
\[
 \sum_{1<k\le D} \left(\sum_{\substack{d\le D,\ k\mid d\\d\mid P(y)}}\frac1{\varphi(d)}\right)
          \sum_{\chi\bmod k}^{*}\left|\sum_{m\in\mathcal M}\chi(m)\right|.
\]
每个本原特征向一个倍模只诱导一个特征；因前述互素性没有额外的删点项。非零括号必有 $k\mid P(y)$，写 $d=ke$，则 $(k,e)=1$。利用 $\sum_{e\le D}1/\varphi(e)\ll\log(2D)$ 得括号 $\ll L/\varphi(k)$。该基础界由 $e/\varphi(e)=\sum_{g\mid e}\mu^2(g)/\varphi(g)$ 及 $\sum_g \mu^2(g)/(g\varphi(g))<\infty$ 即得。此后可对本原特征和按非负性扩大到所有 $1<k\le D$。
2. **小导子 $k\le L^J$。** 固定 $J$。对每行 $J_A$，Siegel–Walfisz 及分部求和给非主本原 $\chi$ 的素数和 $\ll_{C',J}(N/A)L^{-C'}$，任取固定 $C'$。这用到端点 $\gg\sqrt N$，把 $\log N$ 换成端点对数只改变常数。乘 $|\chi(A)|\le1$ 并求 $A$ 得 $O(N L^{-C'})$。再计 $\#\{\chi\bmod k\}^*\le\varphi(k)$ 及第 1 步 $L$，共 $O(N L^{J+1-C'})$。取 $C'>C+J+2$。
3. **大导子与精确区间切割。** 在二进块 $k\in[K,2K)$，$A\in[M,2M)$，$r\in[R,2R)$ 中，非空块满足 $MR\asymp N$，$M,R\ll N^{3/5}$。$M,R$ 取 2 的幂；$K$ 的首末块可截断。将每一行的 $J_A\cap[R,2R)$ 精确分解成极大对齐二进整数子区间。每种长度至多两段，因为仅父区间碰到两端时才需分裂。在固定长度层，令 $J$ 跑过该层的互不相交区间，$\alpha_J(A)$ 为 $A=uv$ 符合上述条件并在该行选中 $J$ 的指示，$\beta_J(r)=1_{r\in J,\ r\ {\rm prime}}$。则
\[
 \sum_J\|\alpha_J\|_2^2\le2M,\qquad
 \sum_J\|\beta_J\|_2^2\le R .
\]
这一层的特征和是 $\sum_J A_J(\chi)B_J(\chi)$，两因子分别为 $\sum_A\alpha_J(A)\chi(A)$ 与 $\sum_r\beta_J(r)\chi(r)$。对 $k,\chi,J$ 一次 Cauchy，再分别用标准乘法大筛
$\sum_{k<2K}(k/\varphi(k))\sum_{\chi\bmod k}^*|\sum a_n\chi(n)|^2\ll (4K^2+\text{区间长度})\sum|a_n|^2$。由于 $1/\varphi(k)\le (k/\varphi(k))/K$，含第 1 步 $L$ 的本层总价
\[
 \ll \frac{L}K\sqrt{(4K^2+M)(4K^2+R)\,MR}
 \ll L\left(N/K+\sqrt N K+N^{4/5}\right).
\]
$K,M,R$ 与长度层一共至多 $O(L^4)$ 种组合。取 $J,D_0>C+7$，可付清全部余项。这里 $J$ 在第 2 步表示固定的阈值指数，与第 3 步局部区间记号无关。无任何不同 $N$ 的平均，也没有把 $r>uv$ 的行依赖删去。

## D. 奇异级数与上下筛

对 $\mathcal A=\{N-m:m\in\mathcal M\}$，只筛 $\mathcal P$ 中小于 $y$ 的素数，主密度 $g(\ell)=1/(\ell-1)$；$\ell\mid N$ 直接不筛。上筛计数包含所有 $B(N)$ 的真素数。另一侧 $\mathcal A'=\{N-p:p\in I,\ p\ {\rm prime}\}$，以普通 BV 对中央窗两端、任意既约剩余类使用同一水平（令 $D_0$ 充分大）。取 $|\mathcal A'|$ 为基数时，PNT 误差乘 $\sum_{d\le D}1/\varphi(d)=O(L)$ 可吸收。$\ell\mid N,\ \ell<y$ 若能整除 $N-p$ 则 $\ell=p$，这与 $p\ge N/3>y$ 矛盾。故对 $\mathcal A'$ 筛成的**恰是**真实 $U$ 总量 $M_y$。

两侧具有相同的 Euler 积
\[
 D_N(y)=\prod_{\ell<y,\ \ell\nmid N}(1-1/(\ell-1))
   =(1+o(1))\,\mathfrak S(N)e^{-\gamma}/\log y .
\]
因子 2 来自 $\ell=2\mid N$；省略 $\ell\mid N,\ \ell\ge y$ 的修正是 $1+O((\log N)/y)$。筛维数条件用
$D_N(z_1)/D_N(z_2)\le(\log z_2/\log z_1)(1+K_0/\log z_1)$，对全部 $2\le z_1\le z_2$ 一致：添回被 $N$ 禁用的奇素只会增大比值，再用 Mertens 与收敛积。不能在 $N$ 含很多小素因子时声称删素后的双边对数均值误差仍统一。

具体可使用 [Li–Liu，arXiv:2606.05224，§2，Lemmas 2.2、2.5](https://arxiv.org/pdf/2606.05224#page=7) 所列 Rosser–Iwaniec 线性筛形式，而不需其额外假设或超半分布结果。对本题 $s=\log D/\log y\to1/(2\theta)>2$，最终 $y\le\sqrt D$。先固定其 $0<\eta<1/8$，每组有界余项权可由上面的绝对 BV 支付，组数只依赖 $\eta$；先令 $N\to\infty$ 再令 $\eta\to0$。以 $F(s)=2e^\gamma/s,\ f(s)=2e^\gamma\log(s-1)/s$ 的有效段，得到
\[
 B(N)\le(4I_\theta+o(1))X,\qquad
 M_y\ge(4\log(1/(2\theta)-1)+o(1))X .
\]
取 $\theta=1/4$ 时本附件的下筛推导不适用，且 $f(2)=0$；$B=0$ 由几何直接成立。

## E. 有理证书及准确逻辑地位

取 $\theta=1/5$。置 $t=(2+x)/5$：
\[
 4I_{1/5}=20\int_0^{1/2}\frac{\log(1+x)}{6+x-x^2}\,dx .
\]
$\log(1+x)$ 取交错展开 23 项上界与 24 项下界；$1/(6+x-x^2)$ 取 $6^{-1}\sum_{k=0}^8(-(x-x^2)/6)^k$ 上界与 $k\le9$ 下界，各截断均非负。逐单项式积分，用有理数得到
\[
 0.3487101<4I_{1/5}<0.348711,\qquad
 8\log(3/2)-4I_{1/5}>2.89501 .
\]
对 $m>1$，$y\le m<y^5$，令 $V_j=U\sum_{d\mid m,\Omega(d)=j} h_m(d)\prod_\ell\binom{v_\ell(m)}{v_\ell(d)}$，$h_m(d)=1_{d<\sqrt m}+\tfrac12 1_{d=\sqrt m}$。由编号子集的互补配对，$\Omega=3$ 时 $V_1+V_2=3$，$\Omega=4$ 时 $V_1=4,V_2=3$（均在粗糙支撑）。故 $\lambda V_2=3U1_{\Omega=4}-U1_{\Omega=3,P^+>\sqrt m}$，$3\,1_{\mathbb P}=2U-V_1-\lambda U+\lambda V_2$。设 $O_y=\sum_{p\in I,\ p\ {\rm prime}}(V_1+\lambda U)(N-p)$，$r_I$ 为中央有序双素数计数。舍去四素数非负项，给出充分大偶数上的**无条件比较**与**条件推论**：
\[
 3r_I\ge 2.89501 X-O_y,\qquad
 \limsup_{2\mid N\to\infty}O_y/X<2.89501\quad\Longrightarrow\quad r_2(N)\gg X.
\]
阈值小数是在较精确实数前留出的严格间距，并非把未知 $o(1)$ 直接设成零。$O_y$ 仍是**未获上界**的真素支撑联合观测；事实上 $O_y=2M_y+3T_4-B-3r_I$，$T_4$ 为中央真实四素计数。因此这条预算本身不排除零表示权，也不作为新破奇偶证明。相对 SV-18、SV-30，此处只单独上筛不平衡小角，而不是将全部三素主区取绝对值。相对 SV-40，$O_y$ 不是普通的一阶标记，但也必须防止把精确恒等式误当成独立估计。代码 bad_angle.py 仅认证常数和有限检查；本附件不是 Lean 证明。