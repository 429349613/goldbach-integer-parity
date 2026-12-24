# 半素模数上中央素数矩与短扭 \(L\) 值空间的分离

设 \(N=2q,\ q\) 为奇素数趋于无穷，固定非零实光滑 \(f\) 支撑在 \((3/8,5/8)\)。在全部非主特征模 \(q\) 的向量空间取内积 \(\langle u,v\rangle=(q-1)^{-1}\sum_{\chi\ne1}u_\chi\overline{v_\chi}\)。定义
\[
 P_\chi=(2q)^{-1/2}\sum_{p\ne q,\ p\ {\rm prime}}(\log p)f(p/(2q))\chi(p),\quad
 (Ju)_\chi=\chi(-1)u_\chi,\quad S(u)=\langle Ju,u\rangle.
\]
当 \(f\ge0\) 关于中央对称时，\(S(P)\) 加回显式主特征项就是 \(2q\) 的真实中央素数对权，尺度为一。以下处理的误差趋于零。对 \(X\le q^{1/3-\epsilon}\)，令 \(E\) 是 \(L(1/2,\chi)\chi(h),\ h\le X\) 的线性张成，\(\Pi\) 为正交投影。在**全局 Dirichlet GRH**下，对每个上述素数 \(q\) 有
\[
 \|\Pi P\|\ll_f\sqrt{\log(2X)/\log q},\quad
 \|\Pi JP\|\ll_f(\log q)^{-1/2},\qquad
 S(P)=S((1-\Pi)P)+O_{f,\epsilon}((\log q)^{-1/2}).               \tag{1}
\]
若 \(X\le(\log q)^A\)，对任一固定 \(A\) 可无条件得到 (1)，常数容许依赖 \(A\)。这一删除估计表示，短扭中心 \(L\) 值的已知奇偶偏差不承担真实反射的主要带号质量。剩余空间的符号仍待估。本文取便于独立验证的误差阶。

## 短扭 \(L\) 值的两个二次型

令 \(Q_\chi=L(1/2,\chi)\sum_{h\le X}a_h\chi(h)\)，\(C_d=\sum_{d\mid h}a_h/\sqrt h\)，
\[
 K[a]=\sum_d\varphi(d)|C_d|^2
 =\sum_{h,k} a_h\bar a_k\,\frac{(h,k)}{\sqrt{hk}} .
\]
由 Möbius 反演和 Cauchy，
\[
 \Big(\sum_h|a_h|\Big)^2\le K[a]\sum_{d\le X}\frac{d}{\varphi(d)}
   \bigg(\sum_{e\mid d}e^{-1/2}\bigg)^2\ll X K[a] .
\]
后一乘法函数在素数幂上递增、递增量非负，其 \(p\) 处值为 \(1+O(p^{-1/2})\)，所有 \(p^j\) 上至多 \((1-p^{-1})^{-1}(1-p^{-1/2})^{-2}\)。与 \(\mu\) 卷积后，除以指标的级数绝对收敛，得到有界均值。

Bettin 推论 2 在约去 \((h,k)\) 后可用，两奇偶公式的误差总和为 \(O(K[a] X^{3/2}\log(q)/\sqrt q)\)。相减给 \(S(Q)=-(\pi/2+o(1))K[a]\)。相加给无符号主型，核为 \((h,k)(hk)^{-1/2}[\log(q(h,k)^2/(hk))+c]\)，其中 \(c=\gamma-\log(8\pi)\)。写 \(v_d=\sqrt{\varphi(d)}C_d\)，对 \(\sum_{d\mid(h,k)}J_{1+2s}(d)=(h,k)^{1+2s}\) 在 \(s=0\) 求导（\(J_\nu\) 为 Jordan 函数）。对数核即
\[
 (\log q+c)K[a]+2\sum_d\varphi(d)\sum_{p\mid d}\frac{\log p}{p-1}|C_d|^2
 -2\operatorname{Re}\sum_d\varphi(d)\bar C_d\sum_{r\le X/d}\Lambda(r) C_{dr}.
\]
最后的对称非负系数矩阵作用于 \(v\)，用权 \(1/\sqrt{\varphi(d)}\) 做 Schur 估计。行上界为
\[
 \sum_{r\le X/d}\frac{\varphi(d)}{\varphi(dr)}\Lambda(r)+\sum_{r\mid d}\Lambda(r)
 \ \le\ \log(X/d)+O(1)+\log d .
\]
用到 \(\varphi(dr)\ge\varphi(d)\varphi(r)\) 和 \(\sum_{r\le z}\Lambda(r)/\varphi(r)=\log z+O(1)\)，后式与经典 Mertens 和的差绝对收敛。正对角修正 \(\sum_{p\mid d}\log(p)/(p-1)\ll \log\log(3X)\)，可在 \(\log^2(3X)\) 分素数。于是 \(\|Q\|^2\asymp (\log q)K[a]\)，并有 \(|S(Q)|\ll \|Q\|^2/\log q\)，对系数同时成立。[Bettin 原文，定义及推论 2](<https://arxiv.org/pdf/1607.05595#page=6>) · 文献及符号归一

## 真实素数列的混合内积

记 \(b_h^+=\langle P,L\chi(h)\rangle,\ b_h^-=\langle JP,L\chi(h)\rangle\)，其中 \(L\chi(h)\) 代表上一节的单列。Hurwitz 公式及完全角色正交给
\[
 b_h^\pm=\frac1{\sqrt2\,q}\sum_{p\ne q}(\log p) f(p/(2q))
      \zeta(1/2,\{\pm p\bar h/q\})+O_f(q^{-1/2}).                 \tag{2}
\]
\(\bar h\) 为模 \(q\) 的逆。被扣的主特征中心值为 \((1-q^{-1/2})\zeta(1/2)\)。实际和式中 Hurwitz 第二参数从不为零。

令 \(x=p/q\)。将 \(p\) 按模 \(h\) 分类后，Hurwitz 自变量为 \(\{(\pm x+j)/h\}\)，其中 \(j\equiv\mp p\bar q\bmod h\)。约化类的素数主项用 \(1/\varphi(h)\) 积分。非约化类若有真素数则该素数整除 \(h\)，在当前中央窗及 \(h<q^{1/3}\) 不可能出现。对 \(3/4\le x\le5/4\)，只有一类在 \(x=1\) 处有单边平方根奇性。对其余类，试验权的上界与总变差对 \(j\) 求和为 \(O_f(h)\)：按从奇端的格距 \(k\) 排列，分别至多 \(O_f(1+\sqrt{h/k})\)。这来自 \(\zeta(1/2,u)=u^{-1/2}+\zeta(1/2,1+u)\) 及后项在 \(0\le u\le1\) 的有界导数。

对奇类在 \(|p-q|\le h\sqrt q\) 留孔。真正可出现的指标是 \(p=q\pm hv,\ 1\le v\le\sqrt q\)，孔内的绝对代价在 (2) 的归一后 \(O_f(q^{-1/4}\log q)\)。该类的主积分在同孔内为 \(O_f(q^{-1/4}h/\varphi(h))\)。孔外总变差 \(O_f(q^{1/4})\)。对模 \(h\) 的进展使用全局 Dirichlet GRH 给出的 \(O(\sqrt q\log^2(2qh))\) 端点误差，再作分部求和，(2) 的逐 \(h\) 替换误差为 \(O_f(\log^C q(q^{-1/4}+h/\sqrt q))\)。若 \(X\le\log^A q\)，取孔宽 \(hq/\log^D q\)，用 Siegel–Walfisz 的任意固定负对数幂误差，\(D\) 再按所需精度选择，可将每项误差改为 \(O_{f,A,B}(\log^{-B}q)\)。这里不使用等差列内二素数的渐近式。

按互素条件作 Möbius 反演并用 Hurwitz 乘法公式，主积分为
\[
 B_h^\pm=\frac1{\sqrt2}\frac{\sqrt h}{\varphi(h)}
   \sum_{e\mid h}\frac{\mu(e)}{\sqrt e}I_e^\pm,\qquad
 I_e^\pm=\int_{3/4}^{5/4} f(x/2)\zeta(1/2,\{\pm x/e\})\,dx .    \tag{3}
\]
零测点按单边可积处理。对 \(e\ge2\)，正侧有 \(I_e^+=\sqrt e\, A_f+O_f(1)\)，\(A_f=\int f(x/2)/\sqrt x\,dx\)。负侧有 \(I_e^-=O_f(1)\)，因 \(\{-x/e\}=1-x/e\ge3/8\)。\(e=1\) 可按同式纳入有界误差。

在对偶 \(C_d\) 坐标中，主积分的系数变为 \(U_d^\pm=\sum_{h\mid d}\mu(d/h)\sqrt h\,B_h^\pm\)。对非平方自由 \(d\) 为零，因为 \(\sqrt h B_h^\pm\) 只依赖 \(\operatorname{rad}(h)\)。对平方自由 \(d\)，
\[
 U_d^\pm=(\sqrt2\,\varphi(d))^{-1}\sum_{e\mid d}\mu(e)\sqrt e\,I_e^\pm .
\]
故 \(U_d^-=O_f(d^{-1/2+o(1)})\)，\(U_d^+=(A_f/\sqrt2)\mu(d)+O_f(d^{-1/2+o(1)})\)。分别平方后除以 \(\varphi(d)\) 再求和，得到 \(O_f(1)\) 与 \(O_f(\log(2X))\)。之前每个 \(h\) 的误差在配对任意 \(a\) 后至多
\[
 O_f\!\left(\sqrt{K[a]}\log^C q\,(\sqrt X\,q^{-1/4}+X^{3/2}q^{-1/2})\right)
   =o(\sqrt{K[a]}).
\]
结合上一节的范数下界，由对偶性得到 (1) 的两个投影估计。最后
\[
 S(P)-S(P-\Pi P)=2\operatorname{Re}\langle JP,\Pi P\rangle-S(\Pi P).
\]
第一项绝对值至多 \(2\|\Pi JP\|\|\Pi P\|\)，第二项用 Bettin 给出的统一比值上界。结论不依赖已知或假定某一个 Goldbach 对。该计算只对 \(N=2q\) 的素导子族执行，也未控制主特征与补空间相加后是否严格为正。
