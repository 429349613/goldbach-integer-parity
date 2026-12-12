# 谱 C 的同编号零点与真对角之间有可检出的导子缺量

**证据等级**　局部 Dirichlet GRH 下的纸面推导。以 \(N>e^{10}\) 为偶数，\(L=\log N\)，\(f\) 是两枚冻结权的任意实欧氏单位组合，\(\int f^2=1\)。令
\[
 F(z)=\int_0^\infty f(v)v^{z-1}\,dv,\quad s=a+iu,\quad
 a\in\{1/L,1/8\},\quad A(s)=N^{-s}F(1/2-s).
\]
各奇特征以本原诱导 \(\chi^*\) 的零点计数，重数为 \(r\) 的零点在同编号项中计 \(r\) 次。以下核 \(K\) 进入真实算术因子 \(-L'/L\)，对应真对角以正号记作 \(D_f\)，在算子中扣除。暂取掉两者共有的 \(1/(1+s)\)，最后还原。真实算术因子的符号 · [两层的编号及近侧素数和](<真实二阶远端的导子高度与交叉零点裁剪.md>)

在含所有小素数因子的 primorial \(N=\prod_{p\le y}p\) 上，只要该模数满足局部 GRH，就有
\[
 \left\|\frac{D_{\rm equal}(1/L+iu)-D_f(1/L+iu)}{1+1/L+iu}\right\|_
 {L^2(|u|\le C(\log L)^2)}
 \gg \log L. \tag{1}
\]
常数对整个冻结单位圆一致。\(D_{\rm equal}\) 可取为下述完整同编号项，也可取规定宽度的微窗版本。这个下界落在左 Hardy 边界的低带。它检验一种具体的抵消方案。完整的算术列还包含不同编号零点和其他项，(1) 没有给完整正谱下界。

**截断的适用范围。** 本文 (1) 和不同编号正主项使用 Perron 截止 \([N^{1/4},N^{1/2}]\)。改用 \([5N/8,11N/8]\) 或 \([5N/8,N]\) 后，中央算术项全部移入短素数和。此时同编号和不同编号两项在本文的中央测试上各自精确为零。末节给出这一重新分配及相应频宽。

## 单层迹和显式剩余

对 \(m\ge1,\ h=L/(4m)\) 定义
\[
 K(w)=\frac{e^{Lw/4}}{w}\Big(\frac{e^{hw}-1}{hw}\Big)^m,\qquad
 D_{\rm equal}(s)=-\underset{\chi\ {\rm odd}}{\operatorname{avg}}
 \sum_{\gamma}N^{-i\gamma}F(1/2-i\gamma)K(-s+i\gamma),
\]
其中平均为 \(2/\varphi(N)\) 乘上和。这是近侧系数展开后的同编号项。置
\[
 \ell_N=\underset{\chi\ {\rm odd}}{\operatorname{avg}}\log q_{\chi^*},
 \quad G_N(z)=\underset{\chi\ {\rm odd}}{\operatorname{avg}}
                 \frac{L'}{L}(z,\chi^*),\quad
 \Psi(s)=\tfrac12\big[\psi(3/4+s/2)+\psi(3/4-s/2)\big].
\]
则对两条边界的所有 \(u\) 有
\[
 D_{\rm equal}(s)
 =A(s)\,[\,\ell_N-\log\pi+\Psi(s)+G_N(1/2+s)\,]+O_f(N^{-1/8}+N^{-a-1/4}L).
 \tag{2}
\]

为证明 (2)，令 \(W(y)\) 是随机变量 \(L/4+U_1+\cdots+U_m\) 的分布函数，其中 \(U_j\) 独立均匀于 \([0,h]\)。它在 \(y<L/4\) 为零，在 \(y>L/2\) 为一。若 \(\Re w<0\)，则 \(-K(w)=\int_0^\infty W(y)e^{wy}dy\)。取
\(H_s(t)=-N^{-it}F(1/2-it)K(-s+it)\)。按 \(\widehat H(x)=(2\pi)^{-1}\int H(t)e^{-itx}dt\) 的约定，
\[
 \widehat H_s(x)=N^{-s}e^{-sx}
 \int f(v)v^{-1/2-s}W(\log(Nv)+x)\,dv . \tag{3}
\]
特别地 \(x\ge0\) 时这就是 \(A(s)e^{-sx}\)。在 \(\Re s>1/2\) 先用 Weil 显式公式，此时 \(H_s\) 在所需条带内解析。公式的素数项为
\(-\sum_{n\ge2}\Lambda(n)[\chi^*(n)\widehat H_s(\log n)+\bar\chi^*(n)\widehat H_s(-\log n)]/\sqrt n\)。
全奇族对共轭封闭，所以测试公式中互换 \(\chi^*\) 与其共轭不影响平均。正频支由绝对收敛的 Euler 级数恰给 \(A(s)G_N(1/2+s)\)。负频支支撑于 \(n\le (5/8)N^{3/4}\)，对 \((n,N)=1\) 由奇特征正交仅留 \(n\equiv \pm1\bmod N\)，在此范围中素数幂全不出现。

若 \(p^e\Vert N\)，则本原诱导的平均值为
\[
 \underset{\chi\ {\rm odd}}{\operatorname{avg}}\bar\chi^*(p^k)
 =\frac{1_{p^k\equiv1\;({\rm mod}\ N/p^e)}-1_{p^k\equiv-1\;({\rm mod}\ N/p^e)}}
 {\varphi(p^e)} .
\]
局部 \(p\) 分量须为主特征，其余分量按奇性正交即得。上述负频范围内该值非零要求 \(p^e\gg N^{1/4}\)，从而 \(\varphi(p^e)\gg N^{1/4}\)。以 \(\sum_{k\ge1}p^{-k(1/2-a)}\ll1\) 及 \(\sum_{p\mid N}\log p\le L\) 计，负频的非约化项合计为 \(O_f(N^{-a-1/4}L)\)。这里先在 \(\Re s>1/2\) 写出有限的负频和，再在 \(0<a\le1/8\) 作此估计。局部 GRH 保证 \(G_N(1/2+s)\) 在 \(\Re s>0\) 无极点。零点和、Gamma 积分在该半平面局部一致收敛，因此整条恒等式可从 \(\Re s>1/2\) 延拓回来。直接在 \(a=1/L\) 沿实线调用通常要求整条带解析的测试公式，会遗漏 \(t=-is\) 的极点。[Dirichlet 双测试显式公式，第三章定理 7](<https://sites.unimi.it/molteni/research/papers-pdf/Explicit%20formulae%20for%20L-functions%20and%20generators%20of%20the%20class%20group.pdf#page=39>) · [固定模数显式公式文献卡](<../../references/Fiorilli与Miller的固定模数零点迹.md>)

导子项为 \(A(s)(\ell_N-\log\pi)\)。Gamma 实轴积分中的乘子是 \(\tfrac12[\psi(3/4+it/2)+\psi(3/4-it/2)]\)。轮廓下移到 \(\Im t=-1/4\)，只越过 \(H_s(t)\) 的极点 \(t=-is\)，留数为 \(iA(s)\)，故原积分的主项是 \(A(s)\Psi(s)\)。新线上 \(|N^{-it}|=N^{-1/4}\)，\(\Re(-s+it)=1/4-a\ge1/8\)，核的模由平均指数表达式界为 \(8N^{(1/4-a)/2}\)。\(F\) 竖直速降而 digamma 仅按对数增长，余积分一致为 \(O_f(N^{-1/8})\)。这也说明所有 \(m\) 共用同一误差。两支素数项和 Gamma 项合在一起给 (2)。

真对角为
\[
 D_f(s)=\frac1{\sqrt N}\sum_{(n,N)=1}
            \frac{\Lambda(n)^2f(n/N)}{n^{1/2+s}}
       =N^{-s}[L F(1/2-s)+F'(1/2-s)]
         +O_f(N^{-1/2-a}(1+|u|)L^3). \tag{4}
\]
在 \(n\asymp N\) 上以 \(\Lambda(n)\log n\) 替代 \(\Lambda(n)^2\) 时，素数幂总误差在缩放前 \(O(\sqrt N L^2)\)，用 Chebyshev 界即得。剔除 \(p\mid N\) 的各幂至多 \(O(L^3)\)。其余用局部假设含有的 \(\zeta\)-RH 以及 \(\psi(x)-x=O(\sqrt{x}\log^2(2x))\)，对光滑权分部求和，得到 (4)。故显式的 \(\log N\) 主形从 (2) 与 (4) 之间消去，剩下包括真 \(G_N\) 和实际导子缺量的函数。

若只取 \(|\gamma-u|\le16m/L\)，外面的核满足
\(|K(-s+i\gamma)|\le (L/(16m))2^{-m}\)。零点按重数在单位高度段的个数 \(O(\log(2N(2+|\gamma|)))\) 及 \(F\) 的速降给 \(\operatorname{avg}_{\rm odd}\sum_\gamma |F(1/2-i\gamma)|\ll_f L\)。微窗删项因而至多 \(O_f(L^2 2^{-m}/m)\)。取任意 \(A>0\) 及 \(m\ge(A+3)\log_2 L\) 即可支付 \(O_f(L^{-A})\)。

## 低频里能独立读出的缺量

以下固定 \(a=1/L\)。记 \(F_a(u)=F(1/2-a-iu)\)。核心恒等式为
\[
 \int_{\mathbb R}|F_a(u)|^2 G_N(1/2+a+iu)\,du=0. \tag{5}
\]
事实上 \(F_a\) 是 \(x\mapsto f(e^x)e^{(1/2-a)x}\) 的 Fourier 变换，后者支于 \([\log(3/8),\log(5/8)]\)。所以 \(|F_a|^2\) 的 Fourier 支撑包含在 \([-\log(5/3),\log(5/3)]\)，严格短于第一个 Euler 频率 \(\log2\)。先把 \(G_N\) 的实部换到 \(r>1\)，而保持 \(|F_a|^2\) 固定。对绝对收敛的各个素数幂项积分均得零。在 \(\Re r>1/2\)，局部 GRH 对 \(G_N(r+iu)\) 的竖直对数界与冻结权的速降保证该积分关于 \(r\) 全纯，故 (5) 成立。

把 (2) 与 (4) 的差乘以 \(N^s\overline{F_a(u)}\) 再对 \(du\) 积分。由 (5) 得
\[
 \int_{\mathbb R} N^s\overline{F_a(u)}[D_{\rm equal}(s)-D_f(s)]\,du
 =-(L-\ell_N)\int_{\mathbb R}|F_a|^2du + O(1). \tag{6}
\]
误差包括 \(\Psi,\log\pi,F'\) 的显式积分。它们在冻结单位圆上有一致常数界。Plancherel 给
\(\int |F_a|^2du=2\pi\int f(v)^2v^{-2a}dv\)，有一致正常数下界。

式 (6) 可以只保留 \(|u|\le C(\log L)^2\)，新增误差 \(o(1)\)。冻结 bump 在对数坐标是 Gevrey-2，\(F_a,F'_a\ll e^{-c\sqrt{|u|}}\)，常数对两权单位圆及 \(0<a\le1/8\) 一致。这是对中央两个平端点作 Cauchy 导数估计，再分部积分 \(k\asymp\sqrt{|u|}\) 次的直接结果。利用局部 GRH 与单位段零点计数，\(|G_N(1/2+a+iu)|\ll a^{-1}(L+\log(2+|u|))\)，对 \(C\) 取足够大即可。\(D_f\) 的 (4) 误差在与 \(\bar F_a\) 配对后亦可积。微窗的额外误差同理适用。[冻结权的 Gevrey-2 导数及 Fourier 衰减](<冻结谱C的单边界低频检验向量.md>) · [对数导数界的推导](<全真实算子的双边界有限秩证书.md>)

若 \(N=\prod_{p\le y}p,\ y\ge5\)，每个 \(p\mid N\) 的局部角色在全奇族下均匀，因为其余因子上的符号正负各半。模 \(p\) 的主特征概率为 \(1/(p-1)\)，其本原导子在该素数少一个因子 \(p\)。故
\[
 L-\ell_N=\sum_{p\le y}\frac{\log p}{p-1}=\log y+O(1)
 =\log L+O(1).
\]
用素数定理及分部求和可得第二、三个等号。此处 \(p=2\) 贡献 \(\log2\)。最后，将 (6) 在低带上的左侧视为 \((D_{\rm equal}-D_f)/(1+s)\) 与一个已知测试函数的配对。该测试范数至多 \(N^a\|(1+\bar s)F_a\|_2=O(1)\)。于是 Cauchy–Schwarz 给出 (1)。在全局 Dirichlet GRH 下整个 primorial 族同时合格。一般偶数也保留 (6) 中其实际的 \(L-\ell_N\)。

## primorial 上的系数及其余算术项的同一投影

沿上面的 primorial 族，\(\sigma(N)/(N/\varphi(N))=\prod_{p>y}(1-(p-1)^{-2})\to1\)。Mertens 乘积给 \(N/\varphi(N)\sim e^{\gamma_{\rm E}}\log y\)，其中 \(\gamma_{\rm E}\) 是 Euler 常数。因此 (6) 的左侧除以 \(\sigma(N)\int |F_a|^2\) 有一致极限
\[
 -e^{-\gamma_{\rm E}}=-0.561459\ldots .
\]
在 \(a=1/L\) 时 \(\int|F_a|^2=2\pi(1+O(1/L))\)。对冻结单位圆极化后，这给出同一投影的实对称矩阵主项 \(-2\pi e^{-\gamma_{\rm E}}\sigma(N) I_2\)。它描述两权的该项，尚须保留所有其他算术项。[primorial 上的奇异级数](<含全部小素因子的谱C子列与交叉预算.md>)

具体地，设 \(\mathcal A_f(s)\) 是完整纯算术列乘回 \(1+s\)。在绝对收敛的半平面写 \(r_j=j\bmod N\)，则
\[
 \mathcal A_f(s)
 =\frac1{\sqrt N}\sum_{(j,N)=1}
    \frac{\Lambda(j) f(r_j/N)[\Lambda(r_j)-\Lambda(N-r_j)]}{j^{1/2+s}} .
\]
对固定测试 \(\bar F_a(u)\)，先在绝对收敛区对 \(\mathcal A_f(b+iu)\) 做 Fourier 反演，再在 \(\Re b>0\) 用局部 GRH 下的特征对数导数表示延拓到 \(b=a\)。反演只保留 \(j/N\in[3/8,5/8]\)，故 \(j=r_j\)。删去有序对角项给出精确等式
\[
 \int_{\mathbb R}N^s\bar F_a(u)[\mathcal A_f(s)-D_f(s)]\,du
 =-\frac{2\pi}N\sum_{\substack{j<N\\(j,N)=1}}
   \Lambda(j)\Lambda(N-j) f(j/N)^2(j/N)^{-2a}. \tag{7}
\]
因此其余算术项 \(\mathcal A_f-D_{\rm equal}\) 的同一投影等于 (7) 的右侧加 \((L-\ell_N)\int |F_a|^2+O(1)\)。其中包括局部对数导数分解中的 Euler 多项式和不同编号的零点配对。该投影的符号仍取决于真实中央计数。它也说明上述 \(-0.561459\ldots\) 的系数自身不能作为中央计数的下界。

## 奇异级数有界时，不同编号的真实零对必须补上主项

固定 \(0<\delta<1\)，改取 \(N=2\prod_{y^\delta<p\le y}p\)。充分大时每个局部角色仍由其他素因子独立平衡奇性。由素数定理及 Mertens 公式，
\[
 L\sim y,\qquad L-\ell_N=(1-\delta)\log L+O_\delta(1),\qquad
 \sigma(N)\longrightarrow 2C_2/\delta ,
\]
其中 \(C_2=\prod_{p>2}(1-(p-1)^{-2})\)。最后用 \(\sum_{y^\delta<p\le y}p^{-1}=\log(1/\delta)+o(1)\)。经典二线性式上筛给中央真素数配对 \(O(\sigma(N)N/L^2)\) 个，高次素数幂配对总权除以 \(N\) 至多 \(O(N^{-1/2}L^3)\)。冻结权有一致上界，因而 (7) 是 \(O_\delta(1)\)。[Goldbach 配对逐偶数上筛，原文 §7](<https://arxiv.org/html/2309.08522v1#S7>)

更具体地写 \(z=1/2+s\)，\(c_\chi=(2/\varphi(N))\sum_r\Lambda(r)f(r/N)\bar\chi(r)\)（只取奇特征）。则 \(\mathcal A_f(s)=\sum_\chi(c_\chi/\sqrt N)(-L'/L)(z,\chi)\)。对这个模 \(N\) 的对数导数使用上述 \(K\) 作 Perron 平移，得到
\[
 (-L'/L)(z,\chi)=\sum_{n\le\sqrt N}\Lambda(n)\chi(n)n^{-z}[1-W(\log n)]
                    +\sum_{\rho_\chi}K(\rho_\chi-z).
\]
这里取全部零点，包括平凡零，以及非本原 Euler 因子在 \(\Re\rho=0\) 的零。没有主特征。公式由在 \(\Re w>1-\Re z\) 积分 \((-L'/L)(z+w,\chi)K(w)\) 得到，\(w=0\) 的留数是 \((-L'/L)(z,\chi)\)，零点留数是 \(-K(\rho_\chi-z)\)。平移时取避开零点的高度，再向负实部送远，指数 \(N^{\Re w/4}\) 支付左侧。取 \(m\asymp_A\log L,\ h=L/(4m)\ge4\)，核的高度衰减足以使水平段消失并让全部余零求和收敛。

短 Euler 和在乘 \(c_\chi\) 后对 \(\chi\) 的和恒为零，因为 \(n\le\sqrt N<3N/8\)，两个剩余类 \(\pm n\) 都不遇中央 \(r\)。每个特征的非本原 Euler 零在任一单位高度段计重至多 \(O(L)\)，由各 \(p\mid N\) 的零等距 \(2\pi/\log p\) 得到。在这些零上 \(|K(\rho-z)|\ll N^{-1/8}(1+|\Im\rho-u|)^{-2}\)。本原奇特征平凡零为 \(-1,-3,\ldots\)，更向左的指数可求和。由角色 Parseval，\(\sum_\chi|c_\chi|/\sqrt N\ll_f\sqrt L\)，以上两类零的共计费用为 \(O_f(N^{-1/8}L^{3/2})\)。

再用光滑显式公式将 \(c_\chi/\sqrt N\) 换为 \(-(2/\varphi(N))\sum_{\gamma'}N^{-i\gamma'}F(1/2-i\gamma')\)。单特征误差为 \(O_f(L/(\varphi(N)\sqrt N))\)。非平凡零核总模至多 \(O(a^{-1}(L+\log(2+|u|)))\)，由单位段计数及核的平方衰减得出。剔除所有同编号对后，记余下的原始双和为 \(D_{\rm distinct}(s)\)，带有上述展开给出的负号。于是逐点
\[
 \mathcal A_f-D_{\rm equal}
    =D_{\rm distinct}+O_f(N^{-1/8}L^{3/2}
       +L a^{-1}(L+\log(2+|u|))/\sqrt N).
\]
若外层只取 \(|\gamma-u|\le16m/L\)，令 \(m\ge(A+6)\log_2L\) 且 \(m=O_A(\log L)\)。窗外首个单位段内每项 \(\ll (L/m)2^{-m}\)，后面各单位段 \(j\ge1\) 由 \((2/(hj))^m/j\) 求和，乘内层速降的零点和 \(O_f(L)\) 后，其与 \(\bar F_a\) 的积分损失 \(O_{A,f}(L^{-A})\)。

在该族上，只要对应模数满足局部 GRH，对 \(a=1/L\) 有
\[
 \int_{|u|\le C(\log L)^2}
 N^s\bar F_a(u)\,D_{\rm distinct}(s)\,du
   = (1-\delta)\log L\int_{\mathbb R}|F_a(u)|^2du + O_\delta(1).
\]
由 (6)、(7) 及上述平移直接相减。截带时，全算术列由 \(\sum |c_\chi|/\sqrt N\) 和局部 GRH 的对数导数界给多对数增长，故 Gevrey 尾仍能支付。等式中的主项为正，实际内积可取实部。它确定了奇异级数有界、目标模数固定时，一族不同编号零点之间共同贡献的量级与符号；同一编号与真对角留下反向同量级的项。三项合起来之后在这个测试上的量级才降至 \(O_\delta(1)\)。

## 把 Perron 起点移到中央窗的右端

令 \(X_0=5N/8,\ X_1=c_1N\)，其中 \(c_1=1\) 或 \(11/8\)。取 \(m\ge2,\ h=\log(X_1/X_0)/m\)，并改用
\[
 K_{\rm new}(w)=\frac{X_0^w}{w}
      \left(\frac{e^{hw}-1}{hw}\right)^m,\qquad
\]
这里 \(W\) 是从 0 上升到 1 的分布函数，短素数和的乘子是 \(1-W(\log n)\)。它在全部冻结中央整数上取 1。外侧 \(n<X_1\) 若 \(n>N\)，其剩余 \(n-N<3N/8\)，与镜像剩余都不遇冻结权。故用真正的 \(c_\chi\) 平均后，这个短 Euler 和精确给 \(D_f(s)\) 减中央的有序素数幂配对函数
\(\frac1{\sqrt N}\sum_{(n,N)=1}\Lambda(n)\Lambda(N-n)f(n/N)n^{-1/2-s}\)，后者只在中央支撑求和。

同编号的 Weil 核仍由 (3) 给出。现有 \(\widehat H_s(x)=0\) 于 \(x\le0\)，因为 \(Nv\le X_0\)。所以导子项和负频素数项全消失。当 \(x\ge\log(8c_1/3)\)，正频核等于 \(A(s)e^{-sx}\)。因此在 \(X_1=11N/8\) 时仅 \(n=2,3\) 须另看，在 \(X_1=N\) 时仅 \(n=2\) 须另看。这些固定素数的奇特征本原平均若不为零，必须有 \(p^e\Vert N,\ N/p^e\mid p\pm1\)，其绝对值至多 \(1/\varphi(p^e)\ll1/N\)。从 \(\Re s>1/2\) 开始，平均后的正频项是 \(A(s)G_N(1/2+s)+O_f(N^{-a-1})\)，有限修正可逐项延拓到 \(\Re s>0\)，误差界在指定的两条边界成立。

记 \(G_N^{\rm mod}(z)=\operatorname{avg}_{\chi\ {\rm odd}}(L'/L)(z,\chi)\)，保留模 \(N\) 的非本原 Euler 因子。对 \(p^e\Vert N\)，只有 \(p^k\equiv\pm1\bmod (N/p^e)\) 可能进入 \(G_N-G_N^{\rm mod}\)。当 \(N/p^e\le2\) 时两符号的系数相消。其余项有 \(p^k\ge N/p^e-1\)，由几何级数和 \(1/\varphi(p^e)\le2/p^e\)，有
\[
 |G_N(1/2+s)-G_N^{\rm mod}(1/2+s)|
 \ll \sum_{p^e\Vert N}\frac{\log p}{p^e}(N/p^e)^{-1/2-a}
 \ll L N^{-1/2-a}.
\]
这估计对全部高度一致。\(G_N^{\rm mod}\) 在绝对收敛区只含两个约化类 \(n\equiv\pm1\bmod N\)，第一个可能的素数幂至少为 \(N-1\)。于是其同编号算术贡献的物理尺度 \(Y=nv\) 从 \(3(N-1)/8\) 才开始。在指定 Hardy 边界应按解析延拓或分布解释该无限级数。

Gamma 积分可直接求为
\[
 G_{\infty,f}(s)=-\int_0^\infty
    \frac{e^{-3x/2}\widehat H_s(x)}{1-e^{-2x}}\,dx. \tag{8}
\]
由 digamma 积分公式，常数项乘 \(\widehat H_s(0)=0\)，剩余余弦项乘 \((\widehat H_s(x)+\widehat H_s(-x))/2\)，再将积分变量除以 2，得 (8)。对 \(0<x<1\) 有贡献的 \(v\) 落在 \([(5/8)e^{-x},5/8]\)，此段长度 \(O(x)\)。因此
\[
 |\widehat H_s(x)|\ll_f N^{-a}e^{-ax}\min(x,1),
 \qquad |G_{\infty,f}(s)|\ll_f N^{-a}.
\]
上述常数独立于 \(u,m\)。置 \(Y=ve^x\)，(8) 的完整物理表达式是
\[
 -N^{-s}\int_{5/8}^{\infty}W(\log(NY))\,Y^{-s-3/2}
       \left(\int_{3/8}^{5/8}\frac{v f(v)}{1-v^2/Y^2}\,dv\right)\frac{dY}{Y}.
\]
下端由冻结权的平坦零点保证可积。合起来，新同编号项是 \(A(s)G_N^{\rm mod}(1/2+s)+G_{\infty,f}(s)+O_f(N^{-a-1}+L N^{-1/2-2a})\)。

对之前 (6)、(7) 的**同一个全轴测试**，不必估计尾部是否互消。对每一个单独的外零点，直接反演得到
\[
 \int_{\mathbb R}N^s\bar F_a(u)K_{\rm new}(-s+i\gamma)\,du
 =-2\pi N^a\int_{\log X_0}^\infty W(y)e^{(-a+i\gamma)y}
          (e^y/N)^{1/2-a}f(e^y/N)\,dy=0 .
\]
中央支撑与右侧积分只在权为零的端点相遇。有限零和先逐项成立，带核衰减的极限也成立。具体地，固定 \(N,m\) 时，单位段零数为 \(O(L+\log(2+|\gamma|))\)，核在 \(|\gamma-u|>2/h\) 后有 \(m+1\) 次方衰减，测试 \(\bar F_a\) 则速降。因此同编号项和不同编号项的这一投影各自为零；(7) 的全部投影转入短 Euler 和减 \(D_f\)。

新核若利用 \(|(e^{hw}-1)/(hw)|\le2/(h|\Im w|)\) 来付 \(2^{-m}\) 尾，需要 \(|\gamma-u|\ge4/h\asymp m\)，故 \(m\asymp_A\log L\) 时给 \(O_A(\log L)\) 的截窗。从前面起点 \(N^{1/4}\) 得到的 \(O_A(\log L/L)\) 截窗不能照搬。全轴精确零是改变 Perron 原型后的陈述，另乘一个依赖 \(\gamma-u\) 的截窗会改变 Fourier 支撑，必须重新支付误差。若只截最终配对中的高度 \(|u|\le C(\log L)^2\)，Gevrey 测试尾可使误差 \(o(1)\)：对 \(|\gamma-u|\le4/h\) 用核的粗界 \(1/a\) 和单位段计数，外面以 \(m+1\) 次方衰减求和，所得零和只按 \(L,\,1/a,\,m,\,\log(2+|u|)\) 的固定次幂增长。

## 延晚截断且减去 Cauchy 极点后的整函数

设 \(X_i=NR_i,\ 1<R_0<R_1,\ R_1=o(N)\)。以下用 \(X_0,X_1\) 定义上一节的 \(W,K\)，并令 \(z=1/2+s,\ \Phi(\xi)=N^{1/2-\xi}F(1-\xi)\)。把同编号零点的试验函数改为
\[
 H_{\rm reg}(t)= -[\Phi(1/2+it)-\Phi(z)]K(it-s).
\]
这恰是原同编号试验加上 \(\Phi(z)K(it-s)\)。每一个外层零点行的异编号内和在原有负号之内加一次 \(\Phi(z)\)，才保持原来的完整列不变。这份转移没有小量估计，须留在异编号部分。

**紧支 Fourier 核。** \(it=s\) 的极点可去，整个 \(H_{\rm reg}\) 在任一固定水平条带上按 \(O_{N,m,s}((1+|t|)^{-m-1})\) 衰减。相同 Fourier 约定下，
\[
 \widehat H_{\rm reg}(x)
 =N^{-s}e^{-sx}\int f(v)v^{-1/2-s}
       [W(\log(Nv)+x)-W(x)]\,dv . \tag{9}
\]
它支于 \([\log(8R_0/5),\log X_1]\subset(0,\infty)\)。故这一次可直接在两条 Hardy 边界应用 Weil 公式。所有导子项、负频项精确消失，所剩是一个有限算术和，
\[
 {\rm Same}_{\rm reg}
 =\Gamma_{\rm reg}(s)
   -\sum_{n\le X_1}\frac{\Lambda(n)}{\sqrt n}
      \Big(\underset{\rm odd}{\operatorname{avg}}\chi^*(n)\Big)
                 \widehat H_{\rm reg}(\log n). \tag{10}
\]
Gamma 项由 (8) 代入新核得到，等于
\[
 \Gamma_{\rm late}(s)+\Phi(z)\int_{\log X_0}^\infty
       \frac{e^{-3x/2}e^{-sx}W(x)}{1-e^{-2x}}\,dx .
\]
\(\Gamma_{\rm late}\) 仍是上一节的物理 Gamma 函数，积分下限改成 \(R_0\)。当 \(Y\ge R_0\ge1\) 时，其内函数 \(\int vf(v)/(1-v^2/Y^2)dv\ll\|f\|_2\)。Mellin–Plancherel 与 \(\int_{R_0}^\infty Y^{-3-2a}dY/Y=R_0^{-3-2a}/(3+2a)\) 给
\[
 \|\Gamma_{\rm reg}\|_{L^2(du)}
 \ll N^{-a}\|f\|_2[R_0^{-3/2-a}+X_0^{-3/2-a}] .
\]
在第二项用 \(\|\Phi(z)\|_2\ll N^{-a}\|f\|_2\)。这些估计无需边界分母 \(1+s\)。

**全部本原诱导修正。** (9) 中的分布函数差绝对值至多 1，故对每个固定 \(n\) 用 Mellin–Plancherel 得
\(\|\widehat H_{\rm reg}(\log n)\|_{L^2(du)}\ll N^{-a}n^{-a}\|f\|_2\)。
普通约化类只贡献 \(n=jN\pm1,\ 1\le j\ll R_1\)。若 \(\log X_1\ll L\)，这些项的总范数至多
\[
 \ll N^{-a}\|f\|_2\, L\, N^{-1/2-a} R_1^{1/2-a}.
\]
对非约化 \(n=p^k\) 写 \(p^e\Vert N,\ M=N/p^e\)。平均本原系数为上文的 \((1_{p^k\equiv1}-1_{p^k\equiv-1})/\varphi(p^e)\)，两模数均为 \(M\)。\(M\le2\) 时此项为零；否则初次可能有 \(p^k\ge M-1\)。用几何和、\(\varphi(p^e)\ge p^e/2\)、\(\sum_{p\mid N}\log p\le L\)，全体非约化项的范数至多
\[
 \ll N^{-a}\|f\|_2
 \sum_{p^e\Vert N}\frac{\log p}{p^e}(N/p^e)^{-1/2-a}
 \ll N^{-a}\|f\|_2 L N^{-1/2-a}.
\]
若分开处理旧的 \(\Phi(z)\operatorname{avg}G^*\) 和同编号项，则对 \(n\le C R_1\) 还可用 \(M\le C R_1+1\)，把后一估计中的 \(L N^{-1/2-a}\) 换成 \(L R_1^{1/2-a}/N\)。在 (10) 中无须引进或舍弃未知的族平均对数导数。

**两种尺度。** 对 \(R_0=L^B,\ R_1=L^{2B}\)，任给 \(A\) 可选固定 \(B>2A/3\)，得到完整正则化同编号列 \(O_f(L^{-A})\)。对 \(R_0=N^\delta,\ R_1=N^{2\delta},\ 0<\delta<1/2\)，(10) 给
\[
 \|{\rm Same}_{\rm reg}\|_{L^2(du)}
 \ll_f L\,N^{-\min(3\delta/2,\,1/2-\delta)} .
\]
例如 \(\delta=1/5\) 得 \(O_f(LN^{-3/10})\)。这是**完整零点和**的幂次节省。两类截止留下的实际短 Euler 和，分别包括中央素数及其两侧一直到物理 \(Y\le R_1\) 的同余进展；还须处理其中的真实素数配对。

若要截外层零点，取 \(m\asymp_A\log L\)，并只留 \(|\gamma-u|\le4/h\)。对 \(|\gamma-u|>4/h\)，核平方积分的平方根 \(\ll X_0^{-a}\sqrt h\,2^{-m}\)，与 \(\operatorname{avg}\sum_\gamma|\Phi(1/2+i\gamma)|\ll_f L\) 合用即可支付 \(H_{\rm reg}\) 第一项的尾。第二项乘有速降的 \(\Phi(z)\)，把外零的单位段计数与核在 \(4/h\) 外的 \(m+1\) 次方衰减合用，代价同样为 \(2^{-m}\) 乘 \(L,1/h,h\) 的固定次幂。前一方案 \(4/h=O_{A,B}(1)\)，后一方案 \(4/h=O_{A,\delta}(\log L/L)\)。两种截窗在这个 \(m\) 下支付的是 \(O_f(L^{-A})\)。尤其不能在第二种微窗里仅靠 \(2^{-m}\) 断言还保留 \(N^{-3/10}\) 的误差。
