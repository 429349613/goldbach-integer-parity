# FI 四次型正对照的参数与双线性边界

**证据等级：两篇已审原刊的定理，附参数代入与端点反例的纸面推导。** Friedlander–Iwaniec 对 \(a^2+c^4\) 的原文以命题 3.5 控制筛余项，以命题 4.1 控制双线性和，由命题 2.1 得到素数渐近。下面给一组能同时满足全部范围的参数，并说明即使在这一成功数列上，若将分布水平径直取为门槛 \(x^{2/3}\)，双线性条件也会在一个具体区间失败。[四次型原刊，Annals 148 (1998), 945–1040](<https://annals.math.princeton.edu/articles/13033>) · [配套渐近筛原刊，1041–1065](<https://annals.math.princeton.edu/articles/13036>)

## 1. 无条件输入与所需参数

写 \(a_n=\#\{(a,c)\in\mathbb Z^2:a^2+c^4=n\}\)、\(A(t)=\sum_{n\le t}a_n\)、\(A_d(t)=\sum_{d\mid n,\,n\le t}a_n\)。令 \(r_d(t)=A_d(t)-g(d)A(t)\)。原式 (3.16) 给
\[
 pg(p)=1+\chi_4(p)(1-1/p),\qquad
 p^2g(p^2)=1+(1+\chi_4(p))(1-1/p)\quad(p\text{ 奇}),\qquad g(4)=1/4.
\]
在全整数表示计重下，(3.18) 给 \(A(x)=4\kappa x^{3/4}+O(x^{1/2})\)，\(\kappa=\int_0^1\sqrt{1-t^4}\,dt\)。原版 (3.15) 的陈述少了前面的 4，其证明在 \(d=1\) 时直接给 \(2\times2\kappa\)，与 (3.18)、(4.2) 一致。以下均用原定义 (3.17) 的相对余项。命题 3.5 给每个 \(t\le x\)、每个 \(\epsilon>0\) 的统一界
\[
   \sum_{d\le K\,;\ d\ {\rm cubefree}} |r_d(t)|\ll_\epsilon K^{1/4}x^{9/16+\epsilon}.
\]
模数容许素数平方。命题 2.1 需要这个和在 \(K=D L^2\) 处至多为 \(A(x)L^{-2}\)，其中 \(L=(\log x)^{2^{24}}\)、\(x^{2/3}<D<x\)。其余密度、增长、二次矩及小模粗界为 (2.1)–(2.8)，原文在命题 3.5 之后逐项核对。§3 到命题 3.5 结束。[四次型 §§2–3，(3.15)–(3.19)](<https://arxiv.org/pdf/math/9811185#page=17>)

写 \(R\) 为原文双线性长度 \(N\)，设 \(\Pi=\prod_{p<P}p\)，端点 \(P\) 可选为非素数，以兼容 §4 用 \(p\le P\) 的写法。取 \(\beta(n,C)=\mu(n)\sum_{c\mid n,\ c\le C}\mu(c)\)，原刊 (4.3) 的和为
\[
 \mathcal B(x;R,C)=\sum_m\left|\sum_{\substack{R<n\le2R,\ mn\le x\\ (n,m\Pi)=1}}\beta(n,C)a_{mn}\right|.
\]
命题 4.1 给 \(\mathcal B\ll_{\eta,J}A(x)(\log x)^{4-J}\)，其量词为任意固定 \(\eta,J>0\)，某个充分大的 \(b=b(\eta,J)\)，所有 \(x^{1/4+\eta}<R<\sqrt x/(\log x)^b\) 和 \(1\le C\le R^{1-\eta}\)。这里 \((\log\log x)^2\le\log P\le\log x/(\log\log x)^2\)。相比之下，命题 2.1 的 (2.13)–(2.15) 要求所有 \(1\le C\le x/D\)、所有 \(\sqrt D/\Delta<R<\sqrt x/\delta\)，并可任选一项 \(2\le P\le\Delta^{1/(2^{35}\log\log x)}\)。[四次型命题 2.1](<https://arxiv.org/pdf/math/9811185#page=10>) · [四次型命题 4.1 与 (4.7)–(4.8)](<https://arxiv.org/pdf/math/9811185#page=19>)

一组合规参数是
\[
 D=x^{18/25},\quad \Delta=x^{1/100},\quad \delta=(\log x)^b,\quad
 \eta=1/100,\quad J=2^{26}+5,\quad \log P=2(\log\log x)^2+o(1).
\]
可将 \(P\) 取为最近的半整数。命题 3.5 的幂次为 \(9/16+9/50+\epsilon=297/400+\epsilon<3/4\)（例如 \(\epsilon=1/500\)），足以吸收所有这些固定对数幂。所需内长下端为 \(x^{.35}>x^{.26}\)，且 \(C\le x^{.28}<x^{.3465}<R^{.99}\)；上端与命题 4.1 相同。所选 \(P\) 同时满足两处范围。于是 \(\sum_{p\le x}a_p\log p=(4/\pi)A(x)(1+O(\log\log x/\log x))\)。对于正整数 \(a,c\) 的 \(\Lambda(a^2+c^4)\) 计数，原文定理 1 的首项为 \((4\kappa/\pi)x^{3/4}\)。有符号坐标计数与正坐标计数相差的因子 4 已在此恢复。[四次型定理 1](<https://arxiv.org/pdf/math/9811185#page=2>)

## 2. 把 \(D\) 放在 \(x^{2/3}\) 时的实际双线性和

取 \(R=C=\lfloor x^{1/3}\rfloor\)，保持上述 \(\delta,\Delta,P\)。若形式上将 \(D\) 改为 \(x^{2/3}\)，则 \(\sqrt D/\Delta<R<\sqrt x/\delta\) 且 \(C\le x/D\)。对每个 \(R<n\le2R\) 的真约数均有 \(c\le n/2\le R\)。由 \(\sum_{c\mid n}\mu(c)=0\) 得
\[
 \sum_{c\mid n,\ c\le R}\mu(c)=-\mu(n),\qquad \beta(n,R)=-\mu^2(n).
\]
因此 (4.3) 每个内和同号，保留 \(n=p\) 素数就给
\[
 \mathcal B(x;R,R)\ \ge\sum_{R<p\le2R}\{A_p(x)-A_{p^2}(x)\}.
\]
每个 \(p>P\)；减去 \(A_{p^2}\) 正好实现 \((p,m)=1\)。两个模都在 \(4R^2\) 内，命题 3.5 给合计误差 \(O_\epsilon(x^{35/48+\epsilon})\)。由模 4 素数定理与分部求和，\(\sum_{R<p\le2R}g(p)=(\log2+o(1))/\log R\)，而 \(\sum_{R<p\le2R}g(p^2)\ll1/R\)。取 \(\epsilon<1/48\)，故这条行实际至少为 \((\log2+o(1))A(x)/\log R\)，超过 (2.11) 所需的 \(A(x)(\log x)^{-2^{26}}\)。这里只使用余项分布及普通素数定理。配套论文 §1 在 (B1)–(B3) 后已说明截断系数与内长过于接近会抵消莫比乌斯符号；上述量化给出四次型本身的一条失败行。[配套原刊 §1，见印刷页 1045](<https://arxiv.org/pdf/math/9811186#page=5>)

## 3. 配套论文的平方自由处理与同一端点

配套原刊定理 1 从平方自由支撑出发；§9 定理 2 使用立方自由模的 (R3)，通过 \(\widetilde a_j=\mu^2(j)a_j\) 处理一般非负序列。§10 定理 3 又允许采用对内变量增加小素数预筛的 (B*)。其系数写作 \(\mu(mn)\sum_{c\mid n,c\le C}\mu(c)\)，因而外变量 \(m\) 也必须平方自由。这比上文 (4.3) 少了若干项。[配套原刊，§9 定理 2](<https://arxiv.org/pdf/math/9811186#page=19>) · [§10 定理 3](<https://arxiv.org/pdf/math/9811186#page=23>)

用上文已验证的独立分布水平 \(D_0=x^{18/25}\)。配套原刊 (9.4)–(9.12) 单用分布、增长及二次矩便给
\[
 \widetilde A(x)\sim G A(x),\quad G=\prod_p(1-g(p^2))>0,\qquad
 \widetilde g(p)=\frac{g(p)-g(p^2)}{1-g(p^2)},\qquad
 \sum_{d\le D_0}^{\rm squarefree}|\widetilde A_d(x)-\widetilde g(d)\widetilde A(x)|
 \ll\widetilde A(x)(\log x)^{-2^{22}}.
\]
此处没有调用正在测试的双线性条件。在 \(C=R\) 时，每个平方自由 \(m\) 的内和符号为 \(-\mu(m)\) 或其值为零；非平方自由 \(m\) 贡献为零。仍只保留素数 \(n=p\)，(B) 与 (B*) 两个绝对和各至少为 \(\sum_{R<p\le2R}\widetilde A_p(x)=(G\log2+o(1))A(x)/\log R\)，因为 \(\widetilde g(p)=g(p)+O(p^{-2})\)。所以即使强制整个乘积平方自由，端点反例仍然成立。[配套原刊，(9.5)–(9.12)](<https://arxiv.org/pdf/math/9811186#page=21>)

## 4. 平方坐标与另一类筛序列的区别

四次型 §3 的 (3.14) 是 \(Z(b)=\#\{c\in\mathbb Z:c^2=b\}\)，正平方取 2，零取 1，负数取 0。转到高斯整数并按原文选取方向，§6 的实际条件为 \(\operatorname{Re}(w\bar z_j)=c_j^2\ (j=1,2)\)，因此 \(\Delta_G=\operatorname{Im}(\bar z_1z_2)\) 与 \(i\Delta_Gw=c_1^2z_2-c_2^2z_1\) 产生特定的平方同余。§8 引理 8.4 的主项含 Jacobi 符号，§17 引理 17.1 及 (17.16) 将它转为依赖 \(z=r+is\) 方向的符号 \([z]=i^{(r-1)/2}(s/|r|)\)。因此命题 4.1 是该表示序列上对指定系数的无条件估计。应用到 \(a_n=\Lambda(N-n)\) 时，必须另外证明相应的分布及双线性行。[四次型 §6，(6.1)–(6.4)](<https://arxiv.org/pdf/math/9811185#page=29>) · [§17 的符号](<https://arxiv.org/pdf/math/9811185#page=72>)
