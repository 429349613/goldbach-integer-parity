# 同一偶数下的双整数耦合与真反射缺量

以下有两层比较，一层直接与真反射比，一层只比较两份弱耦合。**弱耦合允许改变配对，保持两端每个整数的边际和真实素性**。它能把双素质量清零，同时保持半程三主项，并把相对基准的全部双标记损失移到一个事先指定的条件下，即两个标记除数各自都要碰齐若干个互不相交的素数带。真反射没有改变配对的自由。

## 1. 对象与结论

沿用 [SV-57](../halfmark/README.md)。令 \(X\) 为充分大偶数，\(L=\log X,\ I=(X/3,2X/3)\)，
\[
 P(x)=1_{\mathbb P}(x)\log x/L,\quad
 U(x)=\mu^2(x)\sum_{d\mid x}\mu(d)(\log(\sqrt x/d))_+/L,\quad
 Z=\mu U=U-P,\quad C=U+Z.
\]
设 \(S=\mathfrak S(X), B=S X/(3L^2), B_J=S|J|/L^2\)。记
\([f,g]_{K,J}=\sum_{m\in J,n\in I}K(m,n)f(m)g(n)\)，
\(R(m,n)=1_{m+n=X}\)。\(J\subset I\) 任意移动子区间，默认只截第一端。\(O_*(X)\) 表示对任意固定 \(A\) 为 \(O_A(XL^{-A})\)，不是按短窗长度计误差。

固定 \(0<\delta<1/4\)，正整数 \(k\)，常数 \(D,C_0>0\)。可以任取一个 \(1\le W\le L^{C_0}\)，允许依赖于 \(X\)。下面构造两份对称双随机矩阵 \(K_0,K_1\)，满足

* 两端每个整数边际均为 1，\(m+n\equiv X\bmod W,\ |m+n-X|\ll X/L^D\)。设 \(y=\exp((\log L)^2)\)。若 \(m(X-m)\) 有不大于 \(y\) 的素因子，该行两矩阵均逐点等于 \(R\)。当 \(m,n\) 都是真素数时 \(K_1(m,n)=0\)，包括中点自环。
* 对 \(K_0,K_1\)，任意 \(c_{de}\) 满足 \(|c_{de}|\le L^H\tau(de)^H\)，固定 \(H\)，下列各行的和与 \(R\) 之差都是 \(O_*(X)\)。记 \(D_d(x)=1_{d\mid x}\)，\(c_{de}\) 用来乘每对行，允许每对另选 \(J\)。
\[
 \begin{array}{c|c}
 (D_d,D_e)&de\le X^{1-\delta}\\
 (\mu D_d,D_e)&de^2\le X^{1-\delta}\\
 (P,D_e),(U,D_e),(Z,D_e)&e\le X^{1/2-\delta}
 \end{array}                                                     \tag{1}
\]
  交换左右同时交换截窗端也成立。这里没有给任意的一对 Type II 系数的结论。
* \(K_0,K_1\) 的 \([U,U],[P,U],[U,P]\) 各为 \(B_J+O_\eta(BL^{-\eta})\)，\(0<\eta<3/2-\sqrt2\)，沿用 SV-57 的书面真反射小因子尾界。两弱耦合间这三项之差均为 \(O_*(X)\)。而
\[
 [P,P]_{K_0,J}=B_J+O_*(X),\quad [P,P]_{K_1,J}=0,\qquad
 [Z,Z]_{K_1,J}-[Z,Z]_{K_0,J}=-B_J+O_*(X).                    \tag{2}
\]
  故 \(K_1\) 还能满足 \([C,C]_{K_1,J}=O_\eta(BL^{-\eta})\)。方程 (2) 是同一个 \(X\) 的差。无权素数在中央窗去权另损 \(O(B/L)\)。
* 仅在 \(K_1-K_0\) 意义下，任一端是普通除数和，长度 \(\le X^{1-\delta}\)，另一端可为任意除数有界函数。带 \(\mu\) 或 \(\lambda\) 的除数和也成立，条件为观察的每个 \(d\) 至少漏掉第 2 节的一个带。全格内的裸 \(\mu,\lambda,\mu^2\) 乃至 \(\mu\) 的三个值各自配任何另一端的行，若符号端取整格则保持精确。**没有假设真反射满足两端任意带号乘积的独立性。**

## 2. 原始短多项式

对任意固定 \(k\)，选足够小的 \(b=b(\delta)>0\)，
\(b_i=b4^{1-i},\ {\cal B}_i=(X^{b_i},X^{4b_i}]\) 中只取素数，\(1\le i\le k\)。令 \(a=b_k\)。以下所有因子只用不同的素因子，重复幂仍由整除指标处理。

若一带素因子个数 \(u\) 在 \(x\le X\) 时不超过 \(M\ge2\)，取
\[
 T(u)=\left[
   \frac{T_r^{\rm Ch}((M+1-2u)/(M-1))}
        {T_r^{\rm Ch}((M+1)/(M-1))}
 \right]^2,\qquad r=\lceil\sqrt M\log(4/\epsilon)\rceil .
\]
这里 \(T_r^{\rm Ch}\) 是第一类 Chebyshev 多项式。由
\(\operatorname{arcosh}((M+1)/(M-1))=2\operatorname{artanh}(1/\sqrt M)\)
知 \(T(0)=1,\ 0\le T(u)\le\epsilon\ (1\le u\le M)\)。在整数点用 Newton 展开，次数截到 \(\min(2r,M)\)，则 \(\binom uj\) 系数绝对值至多 \(2^j\)。将它展开成选择 \(j\) 个不同素数的整除指标。

对 \(p\le X^a\) 用各带 \((X^{a2^{-j-1}},X^{a2^{-j}}]\)，\(j\ge0\)，直到没有素数。用 \(M_j=\lceil 2^{j+1}/a\rceil,\ \epsilon_j=(j+2)^{-2}\) 作上式，乘积为 \(F_0\)。对每个 \({\cal B}_i\) 用 \(M_i'=\lceil1/b_i\rceil,\epsilon=1/16\) 作 \(T_i\)。这里有一个重要的技术点。Newton 展开得到的多项式在独立素数模型中可能取到 \(u>M_i'\)，不能直接用有限区间上的界求均值。以下采用能控制整个整数半轴的截断选择。

记 \(v_i=\sum_{p\in{\cal B}_i}p^{-1}=\log4+o(1)\)，以独立概率 \(1/p\) 选素数，计数为 \(Y_i\)。取 \(c_i=\mathbb E T_i(Y_i)\)，其中 \(T_i\) 始终指上述 Newton 多项式。对任意整数 \(u\ge0\)，系数界给 \(|T_i(u)|\le3^u\)。故
\[
 \mathbb E[3^{Y_i}1_{Y_i>M_i'}]\le 2^{-M_i'}\mathbb E 6^{Y_i}
 \le 2^{-M_i'}e^{5v_i}.
\]
取 \(b\) 充分小，\(\Pr(Y_i=0)=1/4+o(1)\) 给出 \(0<c_i<1/2\)。于是
\[
 G_i=(T_i-c_i)/(1-c_i),\qquad F=F_0\prod_i G_i,\qquad h_0=\mu F .       \tag{3}
\]
在 \(1\le x\le X\) 有 \(|F|\le F_0\le1\)，中央素数处 \(F=1\)。大带的常数项仍为 1，非恒定项的系数至多 \(2^{j+1}\le4^j\)。所有带互不相交，支撑指数
\[
 \sum_{j\ge0}a2^{-j}O(\sqrt{M_j}\log(j+2))
   +\sum_{i\le k}4b_i O(\sqrt{M_i'})
    \ll\sqrt a+\sqrt b\le\delta/4.
\]
故 \(F=\sum_{r\mid x,\ r\le X^{\delta/4}}f_r,\ |f_r|\le\tau(r)^2\)，仅平方自由 \(r\) 出现。

**平均。** 对小带独立地以 \(1-\epsilon_j\) 的概率把该带所有素数列为禁因子。\(F_0(x)\) 至多是 \(x\) 避开全部禁因子的概率。给定任意禁素子集，一维 Selberg 上筛给 \(O(X\prod_{p\ {\rm 禁}}(1-1/p))\)。对选择再平均，用每带 \(\prod (1-1/p)^{-1}=O(1)\) 及 \(\sum_j\epsilon_j<\infty\)，得 \(\sum_{x\le X}|F(x)|\ll_{\delta,k} X/L\)。\(k=1\) 给所需的 \(O_\delta\)。下节格内的同一论证用二维上筛，先禁 \(p\le y\) 的两端坏类，随机选择只用于 \(y<p\le X^a\)，得
\[
 |E|^{-1}\sum_{x\in E}F_0(x)\ll_{\delta,k} 1/(LV),\qquad
 V=\prod_{p\le y}(1-1/p).                                           \tag{4}
\]
两次上筛均可将 Selberg 权截至 \(X^{1/10}\)。截断分母占全积比例是独立概率 \(\nu_p/p\) 选各禁素时乘积不超过截点的概率，其中 \(\nu_p\le2\) 为所禁类数。平均对数至多 \(2\log y+aL+O(1)<L/20\)，故比例至少一半。展开平方的取整费 \(X^{1/5+o(1)}\) 可吸收。格内先在固定 \(W\) 的进展上筛，除去 \(p\mid W\)，不收第二次局部因子。

## 3. 预筛格与逐格正交

对 \(I\cap\mathbb Z\) 作关于 \(X/2\) 对称的连续分块 \(B_0\)，每块 \(\asymp X/L^D\) 点，中央块自反。每块取模 \(W\) 的允许类 \(u\)，即 \((u(X-u),W)=1\)。记
\[
 E=\{x\in B_0:x\equiv u\bmod W,\ P^-(x(X-x))>y\},\quad E^*=X-E,
 \quad \nu_p=1+1_{p\nmid X},\quad
 \beta=W^{-1}\prod_{p\le y,p\nmid W}(1-\nu_p/p).
\]
\(V^{-1}\asymp(\log L)^2\)，\(\beta\gg V^2/W\)。记 \(\ell=|J\cap B_0|\) 为截块长度，取实长或整数点数所差 \(O(1)\)。一致有
\[
 \#(J\cap E)=\ell\beta+O_*(X),\qquad
 \sum_{x\in J\cap E}P(x)=\sum_{x\in J\cap E}U(x)+O_*(X)
     =\ell\beta/(LV)+O_*(X).                                      \tag{5}
\]
下式同时控制每个 \(d\) 自选移动区间。以下 \(\sum_d^{\rm miss}\) 限于至少漏一带的 \(d\)，特别包含 \(\omega(d)<k\) 或 \(d\le X^{\sum_i b_i}\)。
\[
 \begin{split}
 &\sum_{d\le X^{1-\delta}}\tau(d)^H\sup_J
 \left|\sum_{x\in J\cap E,\ d\mid x}h_0(x)\right|=O_*(X),\\
 &\sum_{d\le X^{1-\delta}}^{\rm miss}\tau(d)^H\sup_J
 \left|\sum_{x\in J\cap E,\ d\mid x}\mu(x)h_0(x)\right|=O_*(X).
 \end{split}                                                       \tag{6}
\]
\(\lambda h_0=\mu h_0=\mu^2 F\) 逐点成立。第一行去掉预筛与格仍成立，且可另乘 \(e(\alpha_d x)\)，每个 \(d\) 相位任取。

### 3a. 取整、平方与无符号行

将预筛按不同素数作 Bonferroni，截到 \(j=\lceil(\log L)^2\rceil\)。每项为 \(b'\mid x,\ c'\mid X-x\)，其中 \(b'c'\) 平方自由，与 \(W\) 互素，且 \((c',X)=1\)，重合禁类只记入第一端。包括一个余项层，模数和项数各为 \(\le \exp(O((\log L)^4))=X^{o(1)}\)。余项层的密度至多 \((O(\log\log y))^{j}/j!\)，任意对数节省。若须乘除数有界权，可以先用 Cauchy 和普通除数矩，因为余项层的计数函数至多 \(\tau(x)\tau(X-x)\)，且其支撑大小已为 \(O_*(X)\)。这同时支付不可整除、端点和预筛误差。在格中有平方因子的点数至多 \(X\sum_{r>y}r^{-2}=O_*(X)\)，乘任意固定除数矩仍可忽略。故处理第二行 (6) 及 (5) 的 \(U\) 时可去 \(\mu^2\)。

在 \(d\mid x,\ r\mid x\) 的行，CRT 只在 \(([d,r],\prod_{p\le y}p)=1\) 时有贡献，密度为 \(\beta/[d,r]\)。此处 \([d,r]\) 表最小公倍数。展开 (3) 后按 \(d,r\) 求和的取整总费 \(\ll X^{1-3\delta/4+o(1)}\)，主项绝对和的除数损失至多对数幂。若 \(d\) 漏掉 \({\cal B}_i\)，该带的全部素数与其他因子、\(d\)、预筛互素，其局部和恰为 \(\mathbb E G_i(Y_i)=0\)。这证明第二行 (6)，允许 \(d\) 有重复因子。对 \(U\)，同样用 CRT 和分部求和处理移动折线，取整费 \(X^{1/2+o(1)}\)。主项来自
\[
 \sum_{t\le z,\ P^-(t)>y}\frac{\mu(t)}t\log(z/t)
 =\sum_{P^+(e)\le y}\frac1e
    \sum_{r\le z/e}\frac{\mu(r)}r\log\frac z{er}
 = V^{-1}+O_A(L^{-A}),\quad z=\sqrt x.
\]
约定 \(1\) 允许入光滑和与粗糙和。\(e\le X^{1/4}\) 由经典 Möbius 素数定理分部求和，内和为 \(1+O_A(L^{-A})\)。其余用内和有界及 Rankin 指数 \(1/\log y\)，因 \(\sum_{P^+(e)\le y}e^{-1+1/\log y}\ll V^{-1}\)。素数行只须排除 \(p\le y,\ p\nmid WX\) 的第二端禁类，素数 BV 给密度
\[
 \frac{1}{L\varphi(W)}
 \prod_{p\le y,p\nmid WX}(1-1/(p-1))=\frac{\beta}{LV}.
\]
高次素数幂对每个模至多 \(O(\sqrt X L^2)\)，此处模数共 \(X^{o(1)}\) 个。这就给出 (5)。

### 3b. Möbius 行

对固定 \(\epsilon>0,H,A\)，使用
\[
 \sum_{q\le T^{1/2-\epsilon}}\tau(q)^H
  \max_{(a,q)=1,\ z\le T}
  \left|\sum_{u\le z,\ u\equiv a\bmod q}\mu(u)\right|
 \ll_{\epsilon,H,A}T(\log T)^{-A}.                                \tag{7}
\]
依据 [Granville–Shao 定理 1.1](https://arxiv.org/pdf/1706.05710#page=2)，取 \(f=\mu,g=1,\ f1_{\mathbb P}=-1_{\mathbb P}\)，两者在其 \(\mathcal C\) 中。素数 BV 为经典输入，\(\mu\) 的小模 Siegel–Walfisz 由 [Davenport 一致指数和](https://arxiv.org/pdf/math/0606087#page=2) 的加性正交，大模由平凡计数。该文定理控制去主特征的差。补回主特征时用
\[
 \mu(u)1_{(u,q)=1}=\sum_{v\mid q^\infty,\ v\mid u}\mu(u/v).
\]
对 \(z\gg T/\log^M T\)，\(v\le\sqrt z\) 用素数定理并取 \(\sum_{v\mid q^\infty}1/v=q/\varphi(q)\)，长尾用 \(z^{-1/4}\prod_{p\mid q}(1-p^{-1/2})^{-1}=z^{-1/4}T^{o(1)}\)。主特征另除 \(\varphi(q)\) 后可求和。用步长 \(T/\log^M T\) 的端点网格提升到最大前缀，小段直接计数，取充分大 \(M\) 且预增节省指数。最后 Cauchy 和 \(\sum_q\tau(q)^{2H}(T/q+1)\ll T(\log T)^{O_H(1)}\) 吸收权。

更一般地，格内的真反射和
\[
 \sum_{de^2\le X^{1-\delta}}\tau(de)^H\sup_J
 \left|\sum_{x\in E\cap J,\ d\mid x,\ e\mid X-x}\mu(x)\right|
 =O_*(X).                                                         \tag{8}
\]
在格内 \(d,e\) 均为 \(y\)-粗。若 \((de,X)>1\) 或 \((d,e)>1\)，必有 \(p>y,\ p\mid X,\ p\mid x\)，这些点总数 \(\ll XL/y\)，除数矩吸收。其余按 3a 展开，取 \(t=db'\)，非平方自由 \(t\) 贡献零。令 \(x=tu\)，
\(\mu(tu)=\mu(t)\mu(u)1_{(u,t)=1}\)，再用上面的 \(v\mid t^\infty\) 展开。\(u/v\) 落在模 \(q=Wc'e\) 的一个既约类，因 \((t,q)=1\)，\((X,c'e)=1\)。固定 \(d,b',v\) 后将 \(e,c'\) 的系数合到 \(q\) 上，重数不超过除数幂。对 \(v\le X^{\delta/8}\) 有
\[
 T=X/(tv)\gg X^{3\delta/4},\qquad q^2\le T X^{-\delta/2}.
\]
于是可对每个固定三元组应用 (7)，再用 \(\sum_{t\le X}\tau(t)^{O_H(1)}(t/\varphi(t))/t\ll L^{O_H(1)}\) 汇总，已含 \(t=db'\) 的重数。对较大 \(v\)，平凡进展计数的连续项用
\(\sum_{v\mid t^\infty,v>X^{\delta/8}}1/v\le X^{-\delta/16+o(1)}\)，再对 \(d,b',c',e\) 取调和和。每项的 \(+1\) 用
\(\#\{v\le X:v\mid t^\infty\}\le X^{\delta/8}\prod_{p\mid t}(1-p^{-\delta/8})^{-1}=X^{\delta/8+o(1)}\)，连同 \(\#\{d,e:de^2\le X^{1-\delta}\}\ll X^{1-\delta}\) 及预筛项数可吸收。

在 (8) 取 \(e=1\)，将 \(F\) 的支撑合入 \(d\mapsto[d,r]\)，余量改为 \(3\delta/4\)，同一最小公倍数的重数至多除数幂，得到 (6) 第一行。没有预筛和格时，(7) 的位置直接用 Davenport，\(x=tvw\) 后仍为任意线性相位，故也有前述全窗加强版。以上估计均未用 RH 或 GRH。

## 4. 精确中心化与模型

给定格 \(E\)，在 \(\sigma=\pm1\) 上分别置
\[
 a_{E,\sigma}=\frac{\sum_{x\in E,\mu(x)=\sigma}F(x)}
                    {\sum_{x\in E,\mu(x)=\sigma}(1-F_0(x))},\qquad
 h(x)=\mu(x)\big(F(x)-a_{E,\mu(x)}(1-F_0(x))\big).
\]
\(\mu=0\) 或非预筛格点取 \(h=0\)。分子用 (6) 的 \(d=1\) 两式，分母由 (8)、平方尾及 (4) 为 \((1/2+o(1))|E|\)。故 \(a_{E,\sigma}=O_A(L^{-A})\) 对任意 \(A\)，格内 \(|h-h_0|=O_A(L^{-A})\)。精确校正后的 \(h\) 按格及符号改变，原始短多项式是 (3)。由 \(|F|\le F_0\) 知 \(|h|\le1\)，且每个格内的素数处 \(h=-1\)。每个 \(\mu\) 扇区皆有 \(\sum h=0\)，包括 \(\lambda\) 的扇区，因为 \(h\) 在非平方自由处为零，其他处 \(\lambda=\mu\)。

在 \(E\times E^*\) 上取
\[
 K_0(m,n)=|E|^{-1},\qquad K_1(m,n)=|E|^{-1}(1-h(m)h(n)).
\]
对 \(m\) 落在格内但 \(n\notin E^*\) 取零，格外行保留 \(R\)。每格 \(|E|=|E^*|\)，所以两矩阵均非负、对称、行列和恰为 1，且确有上述同余与距离性质。真素对的两素均超过 \(y\)，故必在格中，所有格中任意素数与素数的乘积权都为零。格外可能有单端大素数，保留真反射也不可能出现双素。

记 \(\langle f\rangle_E\) 为格均值。两模型相差的精确公式为
\[
 [f,g]_{K_1-K_0,J}
   =-\sum_E |E|\,\langle1_J f h\rangle_E \langle g h\rangle_{E^*}.      \tag{9}
\]
由 (6) 可在一端对所有 \(d\) 的绝对误差求和。另一端即使对每个 \(d\) 另选 \(\ll L^H\tau(x)^H\) 的函数，其格绝对均值也至多固定对数幂。故同样准许双标记的任意联合系数 \(|c_{de}|\le L^H\tau(de)^H\)，只要每对满足至少一端的消失条件，另一端也是除数和。系数不需要分离。若两端之一在 (9) 乘 \(\mu\) 且有缺带，先按消失端分两组。移动端点和折线可由逐行最大区间及有界变差吸收。

### 4a. 与真反射比较

(1) 中无号行，先排除 \((d,e)>1\)。真边的损失已在 (8) 处理。格内独立配对若两端共享某个 \(p>y\)，每格总质量至多
\(\sum_{y<p\le X}(X/p)^2/|E|\ll X^2/(y|E|)\)，全体格求和仍 \(O_*(X)\)，任意固定除数矩由边际及 Cauchy 吸收。其余 \(d,e\) 粗且互素，真边用 CRT 加 3a 得 \(\ell\beta/(de)\)，格内独立用两端分别的 \(\ell\beta/d,\ |B_0|\beta/e\) 除以格长也得同式。取整一行至多 \(X^{o(1)}\)，总共 \(X^{1-\delta+o(1)}\) 行，密度尾按 \(1/(de)\) 结算。对独立乘积的误差也可逐端作差，另一端的计数除以格长至多 1。带号第一端用 (8) 与独立模型 (6) 第一行的 \(F=1\) 版本，独立另一端按 \(X/(e|E|)\) 汇总。

真素数第一端、\(e\le X^{1/2-\delta}\) 时，\(e\) 必粗，\((e,X)>1\) 则真边空，模型所多的质量由 \(\sum_{p\mid X,p>y}1/p\le L/y\) 及加权调和和吸收。其余真边多一项 \(x\equiv X\bmod e\)，3a 的素数 BV 用到 \(Wc'e\le X^{1/2-\delta+o(1)}\)，同一模的表示数至多除数幂，按 (7) 的 Cauchy 方式吸收，高次幂费 \(\ll X^{1-\delta+o(1)}\)。真主项 \(\ell\beta/(LV\varphi(e))\)，独立主项分母改 \(e\)，相对差 \(O(L/y)\)。\(U\) 行在格内去平方后由第一组无号行及移动折线推出，因为 \(d\le\sqrt X\)。\(Z=U-P\)。格外三矩阵相同。最后用 (9) 把独立模型换到 \(K_1\)。

### 4b. 半程主项和藏在双侧的差

(5) 中 \(\langle P\rangle_E=\langle U\rangle_E+O_A(L^{-A})=1/(LV)+O_A(L^{-A})\)。合并所有允许类时
\[
 \sum_{u\ {\rm 允许}}\beta
   =\prod_{p\le y}(1-\nu_p/p)
   =V^2 S(1+O(L/y)).
\]
最后一步包括 \(p>y,\ p\mid X\) 的尾，不能只保留某个固定小轮的奇异级数。格外 \(P P=0\)，其余 \(UU,PU,UP\) 用 [SV-57 尾界 (A)](../halfmark/tails.md) 取 \(z=(\log L)^2/L\)，以 \(|P|\le2|U|\) 支付 \(O_\eta(BL^{-\eta})\)。这一步显式依赖原稿的书面估计，本文未独立重证。格内 (6) 给 \(\langle U h\rangle_E=O_A(L^{-A})\)，而 \(P h=-P,\ Zh=Uh+P\)。代入 (9) 得 (2)。

把 \(U\) 的除数展开按 \(d\) 是否碰齐所有 \({\cal B}_i\) 分为 \(U_{\rm hit}+U_{\rm miss}\)，\(Z_\bullet=\mu U_\bullet\)。由 (6) 第二行，
\[
 [Z_{\rm hit},Z_{\rm hit}]_{K_1-K_0,J}=-B_J+O_*(X),\quad
 [Z_\alpha,Z_\beta]_{K_1-K_0,J}=O_*(X)
 \quad(\alpha,\beta\ {\rm 至少一项为\ miss}).
\]
这一句对任何固定 \(k\) 成立，但不可把 \(k\) 换成趋于无穷而不重算常数。既有估计若能直接分辨上述碰齐区域，仍需逐行核对其系数、误差与模型基准。未核对的既有区域不能宣称自动通过。

## 5. 反推真反射的全局检验

**模型距离。** 令 \(M=[P,P]_{K_0,I}=B+O_*(X)\)，只在本节取全窗。由 (4)、(9) 有
\[
 M\le\sum_{m,n}|K_1-K_0|(m,n)
   =\sum_E |E|\langle|h|\rangle_E\langle|h|\rangle_{E^*}
   \ll_{\delta,k}B .
\]
所以抹去素对所需扰动确是素对尺度。这个估计没有说 \(K_0\) 距离真反射也这么小。

**一条有独立含义的检出行。** 记 \(p_E=\langle P\rangle_E,\ s_E=\langle h^2\rangle_E\)。有
\(p_E\le s_E\ll_{\delta,k}1/(LV)\)。格外 \(h=0\)。故
\[
 [P,h]_{K_0}=0,\qquad
 [P,h]_{K_1}=\sum_E |E|p_E s_{E^*}\ge M.
\]
在真反射上证明该指定短权的素数源相关 \(<M\) 就能检出此模型。这里要求 \(\mu(n)F(n)\) 乘 \(1_{\mathbb P}(X-n)\) 并保留预筛，(6) 和 (8) 都不给这一行。即使检出，也容许对方换权。

**不漏任何余项的投影。** 在各格取
\(\gamma_E=\langle Zh\rangle_E/s_E\)，\(H(x)=\gamma_E h(x)\)，格外 \(H=0\)，\(T=Z-H\)。由 (4)–(6) 知 \(\gamma_E\asymp_{\delta,k}1\)。每格严格有 \(\langle Th\rangle_E=0\)。因此 \(K_1-K_0\) 对含 \(T\) 的任意整格乘积行都为零，而
\[
 [P,H]_{K_1}=M+O_*(X),\qquad [P,T]_{K_1}=O_\eta(BL^{-\eta}).
\]
反射上准确的单边预算为
\[
 [P,P]_R=[P,U]_R-[P,H]_R-[P,T]_R .
\]
要正比例下界，最后两项的**带号总和**需有统一小于 \(B\) 的余量。只求存在时只需小于精确的 \([P,U]_R\)。\(T\) 对 \(h\) 的正交只在格的均匀边际成立，不能据此把 \([P,T]_R\) 当零。

**双侧精确缺量。** 写 \(\Delta(f,g)=[f,g]_{R-K_0}\)，则
\[
 \Delta(f,g)=\sum_E\sum_{x\in E}
 (f(x)-\langle f\rangle_E)(g(X-x)-\langle g\rangle_{E^*}).
\]
精确阈值为
\[
 [P,P]_R=M+\Delta(Z,Z)+2\Delta(P,U)-\Delta(U,U),\quad
 \Delta(Z,Z)=\Delta(H,H)+2\Delta(H,T)+\Delta(T,T).
\]
后一个等号不能擅去交叉项。两份已付差由 SV-57 和 (5) 控到 \(O_\eta(BL^{-\eta})\)。正比例目标需要 \(\Delta(Z,Z)\ge-(1-c)B\) 对某个固定 \(c>0\)，存在性只须超过 \(-M-2\Delta(P,U)+\Delta(U,U)\)。在弱模型 \(K_1\) 替代 \(R\) 后后一个阈值取等。投影给出了可检出该模型的一条新行，未给出排除全部零模型的算术界。

## 6. 压力测试与停止边界

1. **强制反射的检验。** 任取一素数 \(r\ge5,\ r\nmid W,\ r\le L^{C_0+2}\)，充分大 \(X\) 时可取且 \(r\le y\)。用 (5) 的计数行改模 \(Wr\)，每个 \(E\) 内 \(r-\nu_r\) 个允许类等分至任意对数精度。故 \(K_0\) 在格内只让约 \(1/(r-\nu_r)\) 的质量过 \(m+n\equiv X\bmod r\)。\(K_1\) 在此项上的修正为 \(O_{\delta,k}(B)\)，而格内总质量 \(\asymp SX V^2\gg B\) 且两者比值趋于无穷。真反射百分之百过。可以将事先指定的若干模数并入 \(W\)，但乘积预算有限。更直接地，若 \(m+n\ne X\)，
   \[
      \sum_{p\le2L,\ p\mid m+n-X}\log p\le\log|m+n-X|\le L.
   \]
   在真边上此和为 \((2+o(1))L\)。把全体这些加性同余精确加入非负模型，立即强制真反射。它们与只看 \(d\mid m,e\mid n\) 的行不同。以上模型不能否定利用这套联合相位的路径，也不能当作真整数无表示例。
2. **终端与任意系数。** 取 \(f=g=P\) 就正好损失 \(M\)，故 (6) 不允许把剩余端任意测试移到两边。若取 \(f=g=h\) 则 (9) 给负的 \(-\sum_E|E|s_E s_{E^*}\)。带号行在 \(d\) 已碰齐各带时不再有零因子。标记具有任意长外系数或两个端点逐点联动时均未给界。
