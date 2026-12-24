# 固定总和的双端中心粗糙因子盒

[总论](README.md) · [尾部证明](tails.md)

本节建立非负计数上界。它容许任意因子重数，不用 RH、GRH 或素数对猜想。它不判定原和的带号抵消。

## 命题

取充分大偶数 \(N\)，\(L=\log N\)，\(1\le a,b\le N^{0.002}\) 为整数，
\(g=(a,b)\)，\(A=a/g,\ B=b/g\)。若 \(g\nmid N\) 则无解。以下令 \(M=N/g\)。约定 \(y\) 粗为所有素因子均 \(\ge y\)，\(3\le y\le N^{0.0001}\)。设 \(I,J\subset [N^{0.49},N^{0.51}]\) 为任意两区间，各自对数长度至多 \(\Delta\)，其中 \(0<\Delta\le1\)。记

\[
 \mathfrak S(N)=2\prod_{p>2}\left(1-\frac1{(p-1)^2}\right)
 \prod_{\substack{p\mid N\\p>2}}\frac{p-1}{p-2},
 \qquad H(t)=t/\varphi(t).
\]

数正整数有序四元组
\[
 T=\#\{(u,v,w,x):\, auv+bwx=N,\ u\in I,\ w\in J,\quad
 uvwx\text{ 为 }y\text{ 粗},\ (uvwx,Nab)=1\}.
\]
则一致有

\[
 \boxed{\displaystyle
 T\ll \frac{gN}{ab}\frac{\Delta^2\mathfrak S(N)}{(\log y)^4}
        H(A)^3 H(B)^3+N^{0.81}.}
 \tag{1}
\]

这蕴含用 \(H(a)^3H(b)^3\) 和 \(N^{0.90}\) 的版本。同时覆盖 \(\Delta=L^{-12}\) 和 \(\Delta=1\)。再限制任一端落在中央窗，或进一步限制 \(v,x\)，上界仍有效。若采用 \(P^->y\)，把下文筛集中的 \(p<y\) 一律换为 \(p\le y\) 即可。

## 一、有限上筛

下文用两次相同的上筛。设 \(\mathcal P\subset\{p:p<y\}\)，在有限多重集中每个 \(p\) 对应一件坏事，所有 \(p\mid d\) 同时坏的个数为
\(X\rho(d)+r_d\)，其中 \(d\) 是这些素数组成的平方自由数，\(\rho\) 积性，\(0<\rho(p)<1,\ \rho(p)\le3/p\)。
用 \(R=N^{0.002}\)，\(\mathcal D=\{d\le R:\ d\mid\prod_{p\in\mathcal P}p\}\)。没有坏事的个数至多
\[
 \ll X\prod_{p\in\mathcal P}(1-\rho(p))
        +\sum_{d,e\in\mathcal D}|r_{[d,e]}|.
 \tag{2}
\]
这里 \([d,e]\) 是最小公倍数。

证明如下。置 \(h(p)=\rho(p)/(1-\rho(p))\)，积性延拓于平方自由数，\(G=\sum_{r\in\mathcal D}h(r)\)。定义实权
\[
 \lambda_d\rho(d)=G^{-1}\sum_{\substack{r\in\mathcal D\\d\mid r}}
             \mu(r/d)\mu(r)h(r).
\]
于是 \(\lambda_1=1\)，且 \(|\lambda_d|\le1\)。后者由
\[
 G\ge\prod_{p\mid d}(1+h(p))
 \sum_{\substack{t\in\mathcal D\\ t\le R/d,\ (t,d)=1}}h(t)
\]
及 \(h(d)/\rho(d)=\prod_{p\mid d}(1+h(p))\) 得到。对每个元素，取所有素因子都坏的 \(d\in\mathcal D\) 上 \(\lambda_d\) 之和的平方，逐点支配幸存指标。展开后用 \(1/\rho((d,e))=\sum_{r\mid(d,e)}1/h(r)\) 及 Möbius 反演得
\[
 \sum_{d,e\in\mathcal D}\lambda_d\lambda_e\rho([d,e])
 =\sum_{r\in\mathcal D}\frac1{h(r)}
       \left(\sum_{\substack{d\in\mathcal D\\r\mid d}}\lambda_d\rho(d)\right)^2
 =G^{-1}.
\]
在无截断的全部平方自由乘积上，以 \(h(r)/\prod_{p\in\mathcal P}(1+h(p))\) 作概率权，\(\log r\) 的期望是
\(\sum_{p\in\mathcal P}\rho(p)\log p\le6\log y\)。
确实，对 \(n=\lfloor y\rfloor\)，
\(\sum_{p\le n}\log p/p\le(\log(n!)+\sum_{p\le n}\log p)/n\le2\log n\)。
因为 \(\log R\ge20\log y\)，截掉部分的概率至多 \(3/10\)，从而 \(1/G\ll\prod(1-\rho(p))\)。这证明 (2)，尤其没有用随 \(y\) 增长的隐含常数。

## 二、约分和完整逆元图

若 \(p\mid(M,B)\)，从 \(Auv+Bwx=M\) 和 \((A,B)=1\) 得 \(p\mid uv\)，违反 \((uv,Nab)=1\)。交换两端亦然，故可设 \((M,AB)=1\)。这一步对公共素数幂同样有效，先消掉的是整个 \(g\)。

固定 \(w\in J\) 为 \(y\) 粗且 \((w,Nab)=1\)。置
\[
 q=Bw,\qquad C\equiv M\overline A\bmod q.
\]
有 \((A,q)=(M,q)=1\)，从而 \(C\) 是单位。原解必有 \(uv\equiv C\bmod q\)，特别是 \(u,v\) 自动与 \(q\) 互素。反过来满足该同余的每个正整数对 \((u,v)\) 唯一确定整数 \(x=(M-Auv)/q\)。取 \(U=\inf I,\ W=\inf J\)，可令两区间均非空。将 \(v\) 扩至 \(1\le v\le Y=N/(aU)\)，允许 \(x\le0\)，并在此扩大集上仅保留下节所需的小素数禁类。记 \(D_I\) 为 \(I\) 的实长度。则
\[
 D_I\ll U\Delta,\quad |J|_{\rm length}\ll W\Delta,\quad
 D_I,Y\ll N^{0.51},\qquad N^{0.49}\le q\le N^{0.512}.
\]

先计每个 \(d\le R^2,\ (d,q)=1\) 及任意 \(i,j\bmod d\) 的类。令 \(F,G_0\) 分别为 \(u\in I,\ u\equiv i\bmod d\) 及 \(1\le v\le Y,\ v\equiv j\bmod d\) 的整数集合。断言
\[
 \#\{(u,v)\in F\times G_0:\,uv\equiv C\bmod q\}
 =\frac{\varphi(q)}{q^2}\frac{D_IY}{d^2}
 +O\big(N^{0.276+o(1)}\big).
 \tag{3}
\]
为了核查不完整区间及零频项，记 \(e_q(t)=\exp(2\pi i t/q)\)，
\(\widehat F(h)=q^{-1}\sum_{u\in F}e_q(-hu)\)，另一集合类同。
按模 \(q\) 的多重计数作 Fourier 反演，左端恰为
\[
 \sum_{h,k\bmod q}\widehat F(h)\widehat G_0(k)
 \sum_{z\bmod q}^{*}e_q(hz+kC\bar z).
\]
双零频贡献为 \(\varphi(q)|F||G_0|/q^2\)，用两条进度各自的 \(O(1)\) 端点误差替换后费用 \(\ll (D_I+Y+1)/q\ll N^{0.02}\)。

对 \(h\ne0\bmod q\)，步长 \(d\) 的几何级数给出
\(\left|\widehat F(h)\right|\ll1/|hd|_q\)，其中 \(|\cdot|_q\) 是最小绝对剩余。因 \(d\) 与 \(q\) 互素，
\[
 \sum_{h\ne0\bmod q}|\widehat F(h)|(h,q)^{1/2}
 \ll \sum_{r\mid q}r^{1/2}\sum_{\substack{1\le l\le q/2\\r\mid l}}\frac1l
 \ll\tau(q)\log(2q).
\]
对 \(G_0\) 亦同。完整和由 [Iwaniec–Kowalski，推论 11.12，式 (11.16)](https://people.math.ethz.ch/~kowalski/ik-ant-exp-sums.pdf#page=14) 控制为
\(\le \tau(q)\sqrt q\,(h,k,q)^{1/2}\)，此处使用了 \((C,q)=1\)，模数可含任意素数幂。若两个频率都非零，用上述两条加权和控制。若恰有一个为零，零频系数至多 \((D_I+Y+2)/q\)，另一频率仍用加权和。合计
\[
 \ll \sqrt q\,\tau(q)^3\log^2(2q)
    \left(1+\frac{D_I+Y+2}{q}\right)
 \ll N^{0.256+0.02+o(1)}.
\]
这证明 (3)。特别地，无须 \(\gcd(d,C)=1\)。

## 三、局部因子、奇偶与累计误差

固定上节 \(w\)，令 \(\mathcal P=\{p<y:p\nmid ABw\}\)。对每个 \(p\in\mathcal P\)，坏事为 \(p\mid uvx\)，等价于
\[
 uv(M-Auv)\equiv0\bmod p
\]
因为 \(q\) 在模 \(p\) 下可逆。对 \((u,v)\bmod p\) 数好类，先要求两者非零。若 \(p\mid M\)，这已经够了。若 \(p\nmid M\)，每个非零 \(u\) 还要删去一个非零 \(v\)。于是
\[
 1-\rho(p)=
 \begin{cases}
 (1-1/p)^2,&p\mid M,\\
 (1-1/p)(1-2/p),&p\nmid M .
 \end{cases}
 \tag{4}
\]
若 \(2\in\mathcal P,\ 2\nmid M\)，没有好类，故原行为空。若 \(2\mid M,\ 2\in\mathcal P\)，保留率为 \(1/4\)。若 \(2\notin\mathcal P\)，已在删去的素数中，不能再强加奇模公式。其他情形均有 \(0<\rho(p)<1,\ \rho(p)\le3/p\)。

由 CRT，\(d\mid\prod_{p\in\mathcal P}p\) 的同时坏类共 \(d^2\rho(d)\) 个。对这些类加 (3)，在 (2) 中可以用
\[
 X=\frac{\varphi(q)}{q^2}D_I Y,\qquad
 |r_d|\ll d^2 N^{0.276+o(1)}
 \quad(d\le R^2).
\]
每个 \(w\) 所付的展开费用至多
\(R^2(R^2)^2N^{0.276+o(1)}=N^{0.288+o(1)}\)。
即使把全部 \(w\le N^{0.51}\) 都加上，亦至多 \(N^{0.798+o(1)}\)。

主项中用 (4) 除以 \((1-1/p)^3\)。当 \(p\nmid M\) 时商为 \(1-1/(p-1)^2\le1\)，当 \(p\mid M\) 时商为 \(p/(p-1)\)。后一种在奇素数上有 \(p/(p-1)\le (p-1)/(p-2)\)。因 \(M\mid N\)，遗漏的 \(p\mid N\) 不会使上界增大。又因 \(w\) 粗，漏筛的 \(p<y\) 全在 \(AB\) 中。因此
\[
 \prod_{p\in\mathcal P}(1-\rho(p))
 \ll \mathfrak S(N) H(A)^3 H(B)^3
           \prod_{p<y}(1-1/p)^3
 \ll \frac{\mathfrak S(N) H(A)^3 H(B)^3}{(\log y)^3}.
 \tag{5}
\]
这里用到孪生素数常数的 Euler 乘积收敛于正数，以及
\(\prod_{p<y}(1-1/p)^{-1}\ge\sum_{n<y}1/n\ge\log y\)。
这也处理 \(p\mid g\) 但 \(p\nmid M\) 的情形，局部分类一律按 \(M\) 计算。

## 四、单独筛 \(w\) 和汇总

对 \(J\) 内正整数就 \(p<y\) 的整除事件使用 (2)，此时 \(\rho(p)=1/p\)，各 \(r_d=O(1)\)，故粗数个数
\[
 \ll W\Delta/\log y+R^2 .
\]
用这一上界时已可舍掉 \(w\) 与 \(Nab\) 的互素限制，因为上节的单行估计只对原来合格的 \(w\) 求和。由
\(X\le D_IY/(Bw)\ll gN\Delta/(abW)\)
及 (5) 得
\[
 T\ll
 \frac{gN\Delta}{abW}
 \frac{\mathfrak S(N) H(A)^3 H(B)^3}{(\log y)^3}
 \left(\frac{W\Delta}{\log y}+R^2\right)
 +N^{0.798+o(1)}.
\]
利用 \(H(t)\le\tau(t)\)、\(\mathfrak S(N)\ll\tau(N)\) 及通常的除数界，含 \(R^2\) 一项至多 \(N^{0.514+o(1)}\)。这就得到 (1)。证明只对非负计数放宽支撑，在任何一步都没有取任意系数的均值。每个分解按实际有序重数计入，重复素因子与平方因子无需另作密度假设。
