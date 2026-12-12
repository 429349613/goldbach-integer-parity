# 全域真实 Beta 模型的迹类与去极点估计

**证据等级为纸面证明。** 令 \(N\) 为充分大偶数，\(L=\log N,\ \alpha=1/L,\ \beta=1/8\)。以下分解采用李–刘原稿的奇异级数、两条 Hardy 边界以及弧长 \(dt\)。设模型按 \(T_N=G_N-D_N-M_N\) 的号记，写
\[
                     M_N=-P_N+R_N .
\]
其中 \(P_N\) 是 \(\zeta(1-w)\) 主部 \(-1/w\) 去掉负号所得的正算子，\(R_N\) 采用 \(Z(w)=\zeta(1-w)+1/w\)。对每个充分大偶数，无条件有
\[
 \begin{array}{c|cc}
   &\text{迹范数}&\text{算子范数}\\ \hline
 P_N&\displaystyle\sim\frac{\pi e^{-2}}4 L^2&\asymp L\\
 R_N&\asymp L&\ll\mathfrak S(N)
 \end{array}
 \qquad
       {\rm tr}\,R_N\sim\frac{\pi\gamma_{\!E} e^{-2}}2L.                \tag{1}
\]
每个 \(P_N,R_N\) 都是原条带 Hardy 空间的算子。于是模型 \(M_N\) 是迹类，在原题本模局部 Dirichlet GRH 下 \(\|T_N\|_1\ll L^2\)。这里 \(R_N\) 的迹渐近是它的有符号迹；没有将它当作正算子。原文命题 6.5 给 \(G_N,D_N\) 的正迹界 \(O(L^2)\)，对 Beta 模型给 Hilbert–Schmidt 上界。本页补足模型的迹范数，并保留极点的真实符号。[李–刘原稿，命题 5.3、6.5](<https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=40>) · [Meng 原稿，§5 的绝对行积分问题](<https://hexagonmath.org/pdf/2611.00966v1#page=15>)

## 原 Hardy 核、Euler 系数与四个边界块

写 \(s=a+iu,\ z=b+iv,\ w=s+\bar z,\ c=a+b\)，\(a,b\in\{\alpha,\beta\}\)。完整的环境核在这四个块上由
\[
 M_N(s,z)=\sigma_N(\pi/N)^w E_N(w)\zeta(1-w) H(s)\overline{H(z)},
 \quad H(s)=\frac{\Gamma((3/2-s)/2)}{(1+s)\Gamma((3/2+s)/2)},
 \quad E_N(w)=\prod_{p\nmid 2N}\left(1+\frac{p^{-w}}{p-2}\right)
             =\sum_{m\ge1} a_m m^{-w}
                                                                    \tag{2}
\]
给出。\(a_m\ge0\) 支于与 \(2N\) 互素的奇平方自由数，\(a_1=1\)。Gamma 商在闭条带上有绝对常数上界：在虚部取模后用 Beta 积分比较 \(|\Gamma(x+it)/\Gamma(x+a+it)|\le\Gamma(x)/\Gamma(x+a)\)，\(x=(3/2-a)/2\)。因此 \(|H(a+iu)|\ll (1+|u|)^{-1}\)。复参支撑在 \(\Re w>0\)，正则化的 \(Z\) 在 \(w=0\) 可去。原文命题 5.3 的积分使用弧长，无 \(1/(2\pi)\) 因子。取 \(r>0\)，\(r^s H(s)\) 全纯且在条带内的竖线平方积分一致有界，是该 Hardy 空间中的真实向量。用它们张成的秩一算子在两边界迹空间的正交补上为零。[原边界的环境算子与 Gamma 界](<全真实算子的双边界有限秩证书.md>)

写 \(E_*(c)\) 为保留全部 \(p>2\) 的同一 Euler 积。与 \(\zeta(1+c)\) 逐因子比较有 \(E_*(c)\ll1/c\)，\(0<c\le1/4\)。\(C_2=\prod_{p>2}(1-(p-1)^{-2})\)，\(\sigma_N=2C_2\prod_{p\mid N,p>2}(p-1)/(p-2)\)。对每个 \(p\mid N,p>2\)，用加权算术几何均值得
\[
 \frac{p-1}{p-2+p^{-c}}\le p^{c/(p-1)},\qquad
       (\pi/N)^c\sigma_N E_N(c)\ll N^{-c/2}/c.                         \tag{3}
\]
因此应当保留 \((\pi/N)^c\)，特别是右线 \(c=1/4\) 时 \(\sigma_N E_N(c)\) 本身可以随 \(N\) 增长。另有逐对数单位段的无条件界
\[
       \sup_{x\ge0}\sum_{x\le\log m\le x+1}a_m\ll1,\qquad
       \sum_{m\ge X} a_m/m\ll X^{-1}\quad(X\ge1).                       \tag{4}
\]
事实上 \(a_m\le m^{-1}\prod_{p\mid m,p>2}(1+2/(p-2))\)，后面乘积的自然均值从上有界，因为将它按平方自由除数展开后有 \(\prod(1+2/[p(p-2)])<\infty\)。二倍分段即得两式。

## 消去极点后绝对可求和的秩一差

对实部小于 1 的 \(w\)，解析延拓给
\[
 Z(w)=\sum_{n=1}^\infty
          \left(n^{w-1}-\int_n^{n+1}x^{w-1}dx\right).
                                                                    \tag{5}
\]
先在 \(\Re w<0\) 将收敛的积分相减，再对每项用一阶导数即可续到 \(\Re w<1\)。定义 \(h_{x,m}(s)=(\pi x/(Nm))^s H(s)\)，并写 \(h_{x,m}^{(a)}\) 为边界 \(a\) 上的分量。对 \(n\le x\le n+1\)，
\[
 \|h_{n,m}^{(a)}\|_2\ll(\pi n/(Nm))^a,\qquad
 \|h_{x,m}^{(a)}-h_{n,m}^{(a)}\|_2
         \ll (\pi n/(Nm))^a\sqrt{\log(x/n)}.
\]
后一式由 \(v=\log(x/n)\in[0,\log2]\)，\(e^{av}-1\ll v\)，以及 \(\int_{\mathbb R}|e^{iuv}-1|^2/(1+u^2)du=2\pi(1-e^{-|v|})\) 得到。于是 (5) 的第 \(n,m\) 个未加系数的算子贡献
\[
    n^{-1}h_{n,m}\otimes h_{n,m}
        -\int_n^{n+1}x^{-1}h_{x,m}\otimes h_{x,m}\,dx
\]
在 \((a,b)\) 边界块上的迹范数至多 \(C(\pi/(Nm))^c n^{c-3/2}\)。为证，把两秩一项的差拆成左向量差、右向量差以及标量 \(n^{-1}-x^{-1}\) 的三项；前两项至多 \(Cn^{c-1}\sqrt{(x-n)/n}\)，末项至多 \(Cn^{c-2}(x-n)\)，并乘共同模数因子。两个全频边界的平移差已经在 \(L^2\) 范数中支付。因 \(c\le1/4\)，\(n\) 上一致可和。再乘 \(\sigma_Na_m\) 并在 \(m\) 上求和，由 (3) 每个边界块为 \(O(1/c)\)。故 \(R_N\in\mathcal S_1\)，\(\|R_N\|_1\ll L\)。上述级数在全四块的迹范数收敛，并等于 (2) 中的正则化原核。这里的主部按全域同一个 \(-1/w\) 消掉，不依赖频率分块端点。

若用频率矩形作另一种复核，对整数 \(X\ge1\)，部分求和的确切符号是
\[
 \zeta(1-w)=\sum_{n\le X}n^{w-1}-X^w/w
                +(w-1)\int_X^\infty\{x\}x^{w-2}\,dx .
\]
取 \(Z\) 时中项变成 \(-(X^w-1)/w=-\int_0^{\log X} e^{wt}dt\)。它花费 \(O(X^c\log X)\)，而完整主部以 \(1/w=\int_0^\infty e^{-wt}dt\) 花费 \(1/c\)。在两个频率尺度 \(D_1,D_2\ge1\) 取 \(X=\lceil2+D_1+D_2\rceil\)，对积分中的 \(w-1\) 分成 \(s,\bar z,-1\) 三个可分项，余项标量积分为 \(O(X^{c-1})\)，恰可支付 \(1+D_1+D_2\)。低频单位段与各正、负二倍段按同一规则，\(\sum_{D_1,D_2}^{\rm dyad}(D_1D_2)^{-1/2}X^c\log(2X)\ll1\)。这也可得到同一正则化迹界。

## 正则模型的乘子与原极点

再将 (5) 中一格的差积分一次，
\[
   Z(w)=(1-w)\int_1^\infty(1-\{x\})x^{w-2}\,dx .
\]
对 \(x=m e^y\) 换元，得到有界的非负密度
\[
 \frac{E_N(w) Z(w)}{1-w}
       =\int_{\mathbb R}e^{wy}\rho_N(y)\,dy,\qquad
 \rho_N(y)=e^{-y}\sum_{m e^y\ge1}\frac{a_m}{m}(1-\{m e^y\})
        \ll \min(1,e^{-y}).                                            \tag{6}
\]
利用 (4)，\(0<c\le1/4\) 时 \(e^{cy}\rho_N(y)\) 的上确界一致有界；其积分也对每个固定 \(N,c>0\) 有限。于是 (6) 去掉 \(1-w\) 的双变量函数，作为 \(u-v\) 的 Fourier 卷积核，在整条 \(L^2(\mathbb R)\) 上的算子范数绝对有界（普通 Fourier 归一只附绝对常数 \(2\pi\)）。恢复 \(1-w=1-s-\bar z\) 时，每一项在两端仍有有界乘子：\(H(s)\) 与 \(sH(s)\) 都一致有界，\((\pi/N)^{i(u-v)}\) 的两个因子是酉乘子。四块相加给
\[
                  \|R_N\|_{\rm op}\ll\sigma_N,qquad
                  \|R_N\|_{\rm HS}\ll\sqrt{\sigma_N L}.                 \tag{7}
\]
这个算子范数结论在原条带两条线的完整频率范围内成立。

极点项采用 \(1/w=\int_0^\infty e^{-wt}dt\)。在 (2) 的其余因子不动时，这给正秩一积分
\[
          P_N=\sigma_N\sum_m a_m\int_0^\infty
                         h_{e^{-t},m}\otimes h_{e^{-t},m}\,dt .
\]
积分的正迹级数有限，由 (3) 在每条线加一枚 \(1/(2a)\) 即得。另写 \(v=t+\log m\)，极点的乘子密度是
\[
 p_N(v)=1_{v\ge0}\sum_{m\le e^v}a_m .
\]
在实部和为 \(c\) 的块，其绝对标量乘子为 \(\sigma_N(\pi/N)^c e^{-cv}p_N(v)\)。用 \(q=1/(L+v)\) 和 (3) 作 Rankin 估计，
\[
       \sigma_N p_N(v)\le e^{qv}\sigma_N E_N(q)
                      \ll e^{q(v+L)}/q\ll L+v .
\]
所以标量上界是 \(O((L+v)e^{-c(L+v)})\ll1/c\)，\(c\ge2/L\)，经 Plancherel 及有界 Gamma 乘子得 \(\|P_N\|_{\rm op}\ll L\)。

## 精确迹及量级核验

设 \(I(a)=\int_{\mathbb R}|H(a+iu)|^2du\)。正极点的迹可在其正秩一积分内计算；正则模型的迹则可在 (5) 的迹范数收敛的差级数内计算。差核对角的绝对积分由同一份两因子 Cauchy 界上托，故对角计算没有额外的可积性假设。两式是
\[
 \begin{split}
    {\rm tr}\,P_N&=\sum_{a=\alpha,\beta}
        \sigma_N(\pi/N)^{2a} E_N(2a)\,I(a)/(2a),\\
    {\rm tr}\,R_N&=\sum_{a=\alpha,\beta}
        \sigma_N(\pi/N)^{2a} E_N(2a)\,I(a) Z(2a).
 \end{split}                                                           \tag{8}
\]
\[
  2C_2 E_*(c)/\zeta(1+c)\longrightarrow
        2C_2(1-1/2)\prod_{p>2}(1-1/p)(1+1/(p-2))=1 .
\]
此处的局部乘积与一阶导数分别由 \(O(p^{-2})\)、\(O((\log p)/p^2)\) 绝对控制（相对于因子 1）。对 \(N\) 不同引入的有限因子均大于等于 1，(3) 的 AM–GM 界表明它们的积至多
\[
       \exp\!\left(c\sum_{p\mid N,\ p>2}\frac{\log p}{p-1}\right)
                    \le \exp\!\left(O(c\log(2L))\right).
\]
后式把 \(p\le L\) 用 Chebyshev 分部求和，其余用 \(\sum_{p\mid N}\log p\le L\)。于是对任意固定 \(\lambda>0\)，在 \(c=\lambda/L\) 处一致有 \(\sigma_N E_N(c)\sim L/\lambda\)。又因 \(|(1+it)H(it)|=1\)，由一致支配及连续性 \(I(1/L)\to\pi\)，同时 \(Z(2/L)\to\gamma_{\!E}>0\)。右线用 (3) 为幂次小量。代入 (8) 即得 (1) 的两个迹渐近，以及 \(\|R_N\|_1\gg L\)。另外 \(\|M_N\|_1={\rm tr}\,P_N+O(L)\)，\({\rm tr}(M_N)_+\le\|R_N\|_1\) 由正迹的变分式成立。

极点的算子范数也确为 \(L\) 阶。选足够大的绝对常数 \(C\)，则
\[
  \sigma_N\sum_{\log m>CL}a_m m^{-1/L}
       \le e^{-C/2}\sigma_N E_N(1/(2L))<L/4,
\]
而 \(\sigma_NE_N(1/L)>L/2\) 对充分大 \(N\) 成立。因此 \(\sigma_N p_N(v)\ge L/4\) 在 \(CL\le v\le2CL\)。左左块的乘子在该段处处 \(\gg_C L\)。在左线取固定长度的光滑频窗，除去已知且非零的 Gamma 商与分母、并以酉相位平移，使对应物理包络的平方质量有一固定正份额在 \([CL,2CL]\) 内。例如可取固定非零光滑频率函数的 Fourier 变换平移至 \(3CL/2\)，原函数支于 \([-1,1]\)，该段上 \(H(1/L+iu)\) 与倒数一致有界。由正乘子的二次型得到 \(\|P_N\|_{\rm op}\gg L\)。可只在左边界作环境试验，因为前述正秩一构造在原 Hardy 迹正交补为零。

正则项的算子范数中，\(\sigma_N\) 的依赖也不能对所有 \(N\) 去掉。取 \(N=\prod_{p\le Y}p\)，于是 \(a_m\ne0, m>1\) 必有 \(m>Y\)。在左线选一个支于 \((-\delta,\delta)\) 的固定实非负、非零光滑测试，对 \(H(s)\) 及已知 \((\pi/N)^{iu}\) 做有界的倒乘和相移，使双积分中的两份测试成为固定函数。\(\delta>0\) 足够小，则 \(\Re Z(2/L+i(u-v))\ge\gamma_E/2\)，故 \(m=1\) 项给 \(\gg\sigma_N\)。对于 \(m>Y\)，光滑紧支双积分包含频率 \(\log m\) 的相位，在 \(u\) 上反复分部；由于 \(Z\) 在 \(w=0\) 的固定邻域解析，积分绝对值 \(\ll_j (1+\log m)^{-j}\)，常数一致。用 (4) 付完 \(m\) 尾并乘回 \(\sigma_N\)，费用 \(o(\sigma_N)\)。实际环境试验的范数一致有界，得该无穷列上 \(\|R_N\|_{\rm op}\gg\sigma_N\)。这项下界只针对单独的真实模型。

**文献核对。** 李–刘命题 6.5 对正算术 Gram 与正对角同时给正迹和 HS 界，对延拓的 Beta 模型给 HS 界。Meng 的 §5 针对特定核行不取权的绝对积分；单行的绝对积分发散不与迹类矛盾。另查了 Yilin Liu 的四页 R 反例稿，主题为带极性的小平移与 Maier 矩阵；未在这三篇中找到 (1) 所列的正则模型迹及算子范数定理。这里只报告核过的范围。以上分量界没有决定原冻结正部阈值。[李–刘原稿](<https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf>) · [Meng v1](<https://hexagonmath.org/pdf/2611.00966v1>) · [Yilin Liu v1](<https://hexagonmath.org/pdf/2611.00788v1>)
