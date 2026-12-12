# 谱假设 C 的真实二阶矩与一维素数前缀

2026-12-02。对象为原题库 。以下为纸面推导。我们取得完整算子二阶矩的算术公式，未证明 C 对所有充分大偶数成立。

## 1. 最优的两矩上界

把两个真实 Hardy 向量记为 \(J a=a_0v_{f_0}+a_1v_{f_1}\)，其中 \(a\in\mathbb R^2,\ |a|=1\)。记 \(T=T_N\)、\(\sigma=\mathfrak S(N)\)、\(t=\sigma/(4U)>0\)。在 \(v=Ja\) 的完整谱测度 \(d\nu_v\) 下置 \(n=\|v\|^2,\ m=\langle Tv,v\rangle,\ b=\|(T-t)v\|^2\)。于是
\[
 H(v)=\int (x-t)_+\,d\nu_v(x)\le\frac{m-tn+\sqrt{nb}}2.                 \tag{1}
\]
利用 \(2(x-t)_+=(x-t)+|x-t|\) 及 Cauchy–Schwarz 即得。在任意给定的可行 \(n>0,m,b\) 下，这个上界可以取到。对 \(b>0\) 在 \(t\pm\sqrt{b/n}\) 放置质量 \(n(1\pm (m-tn)/\sqrt{nb})/2\)；\(b=0\) 时取单点 \(t\)。这只陈述对一般正谱测度的最优性。

逐点还成立 \((x-t)_+\le(x-t+s)^2/(4s)\) 对所有 \(s>0\)。因此一个充分条件是
\[
 \exists s>0:\quad\lambda_{\min}\left(\operatorname{Re}\,J^*(T-t+s)^2J\right)\le s\sigma.       \tag{2}
\]
对固定 \(a\)，以 \(s\) 优化其右移平方上界恰得 (1)（\(b=0\) 用极限，C 本身该情形自动成立）。选实系数取复 Hermitian 矩阵的实对称部分。设 \(P\) 为 \(\operatorname{ran}_{\mathbb C}J\) 的正交投影。则 (2) 的矩阵由 \(P(T-t+s)J\) 的 Gram 与 \((1-P)TJ\) 的 Gram 相加而成。只计算平面内压缩会漏掉后一项。例如在 \(\mathbb C^2\oplus\mathbb C^2\) 上取 \(T=\left(\begin{smallmatrix}0&rI\\rI&0\end{smallmatrix}\right)\)、\(J a=(a,0)\)，其中央压缩为零而所有单位方向的 \(H(v)=(r-t)_+/2\)。

## 2. 完整算子的一维算术表达式

在固定充分大、满足局部 GRH 的偶数 \(N\) 上，使用原文的 Fourier–Laplace 模型 \(H=L^2(w_N(\tau)\,d\tau)\)，\(w_N(\tau)=e^{2\alpha\tau}+e^{2\beta\tau}\)，\(\alpha=1/\log N,\ \beta=1/8\)。设 \(f=a_0 f_0+a_1 f_1\)，支撑于 \([3/8,5/8]\)，关于 \(1/2\) 对称，在此段外延零。对 \(h\in C_c^\infty((0,\infty);\mathbb R)\) 令 \(D h=h/2-u h'\)，Riesz 列为 \(v_h(\tau)=\sqrt u\,D h(u)/(\sqrt{2\pi}\,w_N(\tau))\)，\(u=e^{-\tau}/N\)。每个物理原子
\[
 d_x(\tau)=\sqrt{2\pi}\,x e^\tau 1_{\tau\le-\log x}\quad (x>0)
\]
的 Fourier–Laplace 变换为 \(x^{-s}/(1+s)\)，且精确有 \(\langle d_x,v_h\rangle=\sqrt{x/N}\,h(x/N)\)。最后一式由 \((u^{-1/2}h(u))'=-u^{-3/2}D h(u)\) 积分得到。

令 \(r_j\) 为 \(j\bmod N\) 的最小非负剩余，\(\ell=\lfloor y\rfloor\)，\(\{y\}=y-\ell\)；约定 \(\Lambda(0)=0\)。定义有限有符号测度在每个紧段上的限制
\[
 d\Delta_f(y)=\frac1N\sum_{j\ge1\atop(j,N)=1}\Lambda(j)f(r_j/N)
 [\Lambda(r_j)-\Lambda(N-r_j)-1_{j<N}\Lambda(r_j)]\,\delta_{j/N}(dy)
   -f(\{y\})[1_{\ell\ge1}\mathfrak S(\ell N)-\mathfrak S((\ell+1)N)]\,dy.       \tag{3}
\]
在 \(\ell=0\) 时把 \(1_{\ell\ge1}\mathfrak S(\ell N)\) 定为零。设 \(E_f(Y)=\int_0^Y\sqrt{y}\,d\Delta_f(y)\)，则对几乎处处 \(Y>0\) 有
\[
 (T v_f)(-\log(NY))=\frac{\sqrt{2\pi}}Y E_f(Y).                              \tag{4}
\]
从而 (2) 的实 Gram 矩阵第 \(i,k\) 项为
\[
 \int_0^\infty F_{i,s}(Y) F_{k,s}(Y)\,w_N(-\log(NY))\,\frac{dY}{Y},\qquad
 F_{i,s}(Y)=\frac{\sqrt{2\pi}}Y E_{f_i}(Y)+(s-t) v_{f_i}(-\log(NY)).           \tag{5}
\]
它既含前两维，也含整个补空间。正整数 \(j<N\) 的原子只留下 \(-\Lambda(j)\Lambda(N-j)f(j/N)/N\)；对 \(j\ge N\) 则保留同余剩余及其反射之差。含 \(\Lambda\) 的项包括素数幂。

**(3)–(4) 的证明。** 先取任意上述实测试 \(h\)，计算 \(\langle Tv_f,v_h\rangle\)。一对紧支光滑权的 Mellin 公式允许对 \(P,D\) 分别由正实部轮廓移至绝对收敛域并反演，正如李–刘 (2.31)–(2.34)。两端权分别给 \(n\mapsto f(n/N)\)、\(j\mapsto h(j/N)\)。奇特征正交性在 \((nj,N)=1\) 时给 \(1_{n\equiv j}-1_{n\equiv-j}\)，并须减去对角 \(1_{n=j}\)。中央 \(n\) 在两个剩余类中各至多一个，分别是 \(r_j,N-r_j\)，且它们上的 \(f\) 值相同，正好得到 (3) 的离散部分。

模型部分把原文引理 7.2 的两个相同权换成 \(f,h\)。在正整数 \(k\) 上求和的系数为 \(\mathfrak S(kN)\)，相乘的卷积值为
\[
 \int_0^\infty h(y)[f(y+k)+f(y-k)-f(k-y)]\,dy.
\]
两差项对连续 \(k>0\) 积分的和等于 \((\int f)(\int h)\)，与和项积分抵消。因此 Mellin 变换仍在密度级数的 \(w=1\) 极点为零。紧支及光滑性给竖线衰减；两差项可在 \(0^+\) 取非零值，但对 \(\operatorname{Re}w>0\) 的 Mellin 变换无碍。按引理 7.2 的同一移线与反演得到实际模型对。对每个 \(y>0\)，第一项恒为零；第二项仅 \(k=\ell\ge1\) 可能有值；第三项仅 \(k=\ell+1\) 可能有值。中央镜像性给出 (3) 的连续密度和符号。[模型的 Mellin 移线与原算子，§§5、7](<https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=45>)

因此 \(\langle Tv_f,v_h\rangle=\int h\,d\Delta_f\)。把右侧与 (4) 代入内积作比较，Stieltjes 分部积分给两者相等：\(\int E_f(y)y^{-3/2}Dh(y)dy=\int h\,d\Delta_f\)。原算子保持实物理向量（或对复测试再取实虚部）。局部可积函数与全部导数测试的积分相等，说明实际列与 (4) 只可能差 \(c/Y\)：此为齐次分布方程 \((Y F(Y))'=0\) 的全体解。当 \(0<Y<3/8\) 时 (3) 完全空，\(c/Y\) 在该段靠近零处没有有限 Hardy 范数，故 \(c=0\)。在此论证中不对无穷尺度作任何未获控制的算术求和；(4) 的全域平方可积性由实际列 \(Tv_f\in H\) 保证。

Fu 已给出一般测试向量的有限 Gram 逼近和素数幂双和，截断后的算子范数误差 \(O((\log N)^{-16})\)。其原式仍保留测试向量两次。本文用中央 Riesz 向量使其中一个索引精确化成一个剩余及其反射，同时把延拓模型的列算为 (3)。这使整个二阶泄漏能够通过一个变量作测量。Fu 的实际素数相关 · 整体误差

## 3. 可精确消去的一整段补空间贡献

在每个区间 \(I_k=[k+5/8,k+1+3/8]\)，\(k\ge0\)，(3) 无质量，故 \(E_f\) 为常数；两个冻结权在该区间的 Hardy 向量也为零。令 \(c_k=(E_{f_0}(k+5/8),E_{f_1}(k+5/8))^\mathsf T\)。该段对完整 (5) 的贡献恰为
\[
 2\pi\, c_kc_k^{\mathsf T}\int_{I_k}w_N(-\log(NY))\frac{dY}{Y^3}.
\]
它是至多秩一的正矩阵。对任一指定 \(k\)，可取 \(a\perp c_k\) 将此段完全归零，符合冻结题给出的逐模数择向量量词。特别可取 \(k=0\)，整个 \([5/8,11/8]\) 随即消失。不同 \(k\) 的向量未必平行。尚须控制其余无穷多物理尺度及每个中央小段内部的有符号素数前缀。

## 4. 在真实列上截去无穷远端

给定 \(L=\log N\)、固定 \(\delta>0\)，取 \(B=N^{(3+\delta)\log L}\)。对两个固定权的一切单位实方向，有
\[
 \int_B^\infty |(T v_f)(-\log(NY))|^2 w_N(-\log(NY))\,\frac{dY}{Y}=o(1) .       \tag{6}
\]

在约化剩余群上设 \(c(r)=f(r/N)[\Lambda(r)-\Lambda(N-r)]\)。它严格为奇函数，主特征系数为零。取正交字符展开 \(c=\sum_\chi \widehat c(\chi)\chi\)，Parseval 和 Cauchy 给
\[
 \sum_\chi |\widehat c(\chi)|\le \left(\sum_{r\bmod N}^{*}|c(r)|^2\right)^{1/2}\ll_f (NL)^{1/2}.
\]
用了 \(\sum_{n\le N}\Lambda(n)^2\le L\sum_{n\le N}\Lambda(n)\ll NL\)。每个非主特征的局部 GRH 显式公式给 \(\sum_{j\le X}\Lambda(j)\chi(j)\ll X^{1/2}\log^2(2NX)\)。非本原特征从诱导特征还原时，删掉 \(p\mid N\) 的素数幂至多 \(O(\log N\log(2X))\)。对 \(\sqrt j\) 分部求和，再除以 \(N^{3/2}\)，故 (3) 的离散前缀绝对值至多 \(O_f(Y\sqrt L\log^2(2N^2Y)+L)\)。最后一个 \(L\) 来自有限中央对角修正。[GRH 下非主特征的截断显式公式](<https://link.springer.com/article/10.1007/s00208-026-03383-y>)

模型部分以完整格 \(k\) 积分 \(A_k=\int_0^1\sqrt{k+x}f(x)\,dx\)，则 \(A_k\ll_f\sqrt{k+1}\)，\(A_{k+1}-A_k\ll_f (k+1)^{-1/2}\)。系数 \(\mathfrak S(kN)-\mathfrak S((k+1)N)\) 作和分部，连同尾部不足一格，得 \(O_f(\sqrt Y\log\log(3NY))\)，这里 \(\mathfrak S(n)\ll n/\varphi(n)\ll\log\log(3n)\)。代入 (4)，用 \(w_N(-\log(NY))\ll Y^{-2/L}\)，令 \(v=\log(Y)/L\)，则 (6) 的积分
\[
 \ll_f L^6\int_{\log B/L}^\infty(2+v)^4e^{-2v}dv
 \ll_f L^6(2+\log B/L)^4e^{-2\log B/L}=o(1).
\]
Meng 在一般核的远区也使用 GRH 截断，并指出中段仍需有符号抵消。这里直接对两支指定中央列得到 (6) 的尺度及短余项，未取得任意固定 \(B=N^C\) 的消尾。[Meng，§§4–5](<https://aixiv.online/abs/2611.03571>)

## 5. 有限模数测量

数值脚本 直接计算全部真素数幂，模型逐格积分。表中使用精确首矩的有限求和表达 \(m=\sigma-G(f)\)，以 \(Y\le B\) 的部分平方范数代入 (1)，对方向数值优化，再除以 \(\sigma\)。真实全域最优两矩上界大于或等于这个部分积分所得的最小值。数字为浮点测量，没有区间算术保证；即便数字小于 \(1/4\)，仍须支付 \(Y>B\) 的部分。

| 偶数 \(N\) | \(B=16\) | \(B=64\) | \(B=384\) |
|---|---:|---:|---:|
| 32768 | .152935 | .183805 | .203412 |
| 65536 | .094345 | .115853 | |
| 90090 | .033766 | .057913 | |

各数在 \(j/N\) 的跳点切开积分；\(B=64\) 一行取每个相邻整数的间隔分两格。独立检查包括：对 \(N=32768\) 从 (4) 单侧再与 \(v_{f_i}\) 积分所得首矩，与直接哥德巴赫有限和所得首矩，各项差至多 \(7.1\times10^{-8}\)。冻结权常数测得 \(U=600.2493927\)。同一 \(N\) 仅取 \(B=64\)，未移位的 \(s=t\) 单项充分条件所用 Gram 最小特征值已是其目标 \(t\sigma\) 的约 7.46 倍；允许移动平方中心在这个实例中明显更有利。
