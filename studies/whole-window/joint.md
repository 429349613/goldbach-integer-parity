# 同一个偶数的局部因子与近反射零素对模型

## 1. 要检验的推理

设 \(X\) 为充分大的给定偶数，\(I=(X/3,2X/3),\ L=\log X,\ S=\mathfrak S(X),\ B_I=SX/(3L^2)\)。两端均取真实整数、真实质因子与真实素数指示。下面构造两张对称非负表 \(\mathsf M_0,\mathsf M_1\) 在 \(I^2\) 上。对函数 \(f,g\)，记 \(\mathsf M_i[f,g]=\sum_{m,n}\mathsf M_i(m,n) f(m)g(n)\)。有
\[
 \mathsf M_0[\mathbf1_{\mathbb P},\mathbf1_{\mathbb P}]\sim B_I,\qquad
 \mathsf M_1[\mathbf1_{\mathbb P},\mathbf1_{\mathbb P}]=0.                   \tag{1}
\]
两表的支撑保持每个素数处的整除次数相容性，并给出相同的短除数主项。改变表的总变差可控制为 \(O_\delta(B_I)\)。还可令真素数乘 Möbius、Möbius 乘 Möbius、Liouville 乘 Liouville 三个未截断的相关在两表之间**精确不变**。

**必须保留的差别。** 表的支撑只有 \(|m+n-X|\le X^{1-c_\delta}\)，允许 \(m+n\ne X\)。这是对估计输出的反向检验，绝非真实反射线上的整数反例。它不检验以相位、行序或多个不同总和同时联动的更强输入。若把所有单点相容性和所有误差都当作额外条件，需另作检验。

固定 \(0<\delta<1/4\)，取 \(D=X^{1-\delta},\ \eta=\delta/32\)，把 \(I\) 等分为 \(\lceil X^\eta\rceil\) 个长度 \(H\asymp X^{1-\eta}\) 的区间，反射 \(x\mapsto X-x\) 配置对称。为边界无歧义，改取最接近的奇数为区间数，正中格关于 \(X/2\) 对称，其余端点按镜像唯一归属。写 \(J_m\) 为 \(m\) 所在格的镜像格。

这份模型中，短权指 \(d\le D\) 和 \(|a_m(d)|\le\tau(d)^K X^{o(1)}\)，\(K\) 固定，外系数中允许真实的整个 \(m\) 随意出现，不能再依赖 \(n\)。对 \(i=0,1\) 将有
\[
 \sum_{m\in I}\sum_{d\le D}\tau(d)^K
 \left|\sum_{\substack{n\in J_m\\d\mid n}}\mathsf M_i(m,n)
  -\frac{\mathbf1_{(m,d)=(X,d)}}{\varphi(d/(d,X))}\right|
 \ll_{\delta,K} X^{1-c_\delta}.                                     \tag{2}
\]
其估计对象是模型内的近反射。真实的逐点反射只有一个 \(n=X-m\)，在绝对值放到每一行时一般不可能满足 (2)。在使用者先对 \(m\) 求和再取绝对值的输入中，(2) 可验证整个系数族。两边都取观察 \(q\mid m,\ d\mid n\) 时，有更易比较的联合结论
\[
 \sum_{q,d\le D}\tau(qd)^K\left|
 \mathsf M_i[\mathbf1_{q\mid\cdot},\mathbf1_{d\mid\cdot}]
 - |I|\frac{\mathbf1_{(q,d)\mid X}}{[q,d]}\right|
 \ll_{\delta,K}X^{1-c_\delta}.                                      \tag{3}
\]
即使 \(qd>X\) 也在内。加入两端平方自由限制时，主系数改为
\[
 \mu^2(q)\mu^2(d)\mathbf1_{(q,d)\mid X}
 \prod_p(1-(2-\mathbf1_{p^2\mid X})/p^2)
 \prod_{p\mid qd}\frac{p-1-\mathbf1_{p\parallel X}}{p^2-2+\mathbf1_{p^2\mid X}} . \tag{4}
\]
任意移动矩形窗可以将上面 \(|I|\) 换为原反射线在窗内的长度。矩形可依赖 \((q,d)\)。允许有界分离变差的权，因此两端的对数权、对数正部和原标记窗均包含在内。

使用输入为 ζ 的 RH 及其两个经典推论 \(M(t)\ll_\epsilon t^{1/2+\epsilon}\) 与 \(\pi(t)=\operatorname{li}(t)+O(\sqrt t\log t)\)。[定理核验范围](https://math.mit.edu/~drew/grh/)、[Möbius 部分和](https://arxiv.org/abs/0705.0723)、[素数定理误差](https://arxiv.org/abs/2312.05628)。只用 ζ，不用 Dirichlet 特征的临界线输入。不把这些引文当成本模型已经形式化的证据。

## 2. 全部素数幂的联合分布

对素数 \(p\) 令 \(k=v_p(X),\ i=v_p(m),\ j=v_p(n)\)，并记 \(a_p=1-1/p\)。按下式给权
\[
 W_p(i,j)=
 \begin{cases}
 p^i/a_p,& i=j<k,\\
 p^k(1-2/p)/a_p^2,& i=j=k,\\
 p^k/a_p,&\min(i,j)=k,\ i\ne j,\\
 0,&\text{其余}.
 \end{cases}                                                       \tag{5}
\]
它等于取 \(x\) 为均匀 \(p\)-进整数时 \((v_p(x),v_p(X-x))\) 的概率除以 \(a_p^2p^{-i-j}\)。当 \(i<k\) 时另一端必为 \(i\)。两端都不小于 \(k\) 时先除 \(p^k\)，第一位数字排掉 0 和 \(X/p^k\bmod p\)，或其中一个数字被指定为零。由此也有 \(\sum_j a_p p^{-j} W_p(i,j)=1\)。条件于 \(i\) 后，\(p^r\mid X-x\) 的概率为
\[
 \mathbf1_{\min(i,r)=\min(k,r)}/\varphi(p^{(r-k)_+}).
\]
定义
\[
 R_X(m,n)=\prod_p W_p(v_p(m),v_p(n)),\qquad
 \mathsf M_0(m,n)=H^{-1}\mathbf1_{m\in I,n\in J_m}\, R_X(m,n).
\]
因 \(X\) 偶，\(W_p(0,0)>0\)，它们的乘积恰好是 \(S\)。余因子均为有限个修正。令
\[
 R_X(m,n)=S\sum_{a\mid m,b\mid n}r_X(a,b)
\]
为逐素数取二重有限差分的整除展开，局部先除以 \(W_p(0,0)\)。当 \(p\nmid X\) 时除 \((0,0)\) 外，只有 \((1,0),(0,1),(1,1)\) 三项非零，分别为 \(1/(p-2),1/(p-2),-p/(p-2)\)。当 \(p\mid X\) 时非零指数至多 \(k+1\)，且绝对值 \(\ll p^{\min(i,j)}\)。因此对任意固定 \(K\ge0,\ 0\le \sigma<1/2\)，
\[
 S\sum_{a,b\ge1}\frac{|r_X(a,b)|\,\tau(ab)^K}{(ab)^{1-\sigma}}
 \ll_{\sigma,K} X^{o(1)} .                                         \tag{6}
\]
说明：一般素数的局部增量为 \(O_K(p^{-2+2\sigma})\)，特殊素数为 \(O_{\sigma,K}(p^{-1+2\sigma})\)，后者按最大指数分组并对几何级数求和。\(S,\ C^{\omega(X)}\) 均为 \(X^{o(1)}\)。

固定 \(\eta=\delta/32\)。在 (2) 左边对两表先将 \(R_X\) 限于 \(a,b\le X^\eta\)。若另乘一个模长不超过常数的函数，截断的总误差仍是 \(O(X^{1-c_\delta})\)。确实，
\[
 \#\{m,n:\ a\mid m,\ b\mid n,\ m\in I,\ n\in J_m\}
 \ll \frac X{\max(a,b)}
  \left(\frac H{\min(a,b)}+1\right)
\]
利用了表的对称性。除 \(H\) 后第一项在尾部用 (6) 的 \(\sigma=1/4\) 得 \(X^{1-\eta/4+o(1)}\)，第二项当 \(\min(a,b)\le H\) 可并入第一项。其余 \(\min(a,b)>H\)，以 \(\min(a,b)\le X\) 和 \(ab>H^2\) 代入 (6)，得 \(X^{2+o(1)}H^{-3/2}\)。原始 \(m,n\) 所有除数权重数为 \(X^{o(1)}\)。

在短的 \((a,b)\) 上按 \(n\equiv0\bmod[b,d]\) 计数，\(H^{-1}\) 归一后的单项取整误差 \(O(1/H)\) 支付后总共
\[
 \ll \frac{X D}{H}X^{\eta+o(1)}\ll X^{1-\delta+2\eta+o(1)},
\]
因为 \(S\sum_{a,b\le X^\eta}|r_X(a,b)|/a\ll X^{\eta+o(1)}\)。延长主项用
\(\sum_{d\le D}\tau(d)^K/[b,d]\ll X^{o(1)}\tau(b)^{K+1}/b\)，或直接用 \((b,d)=\sum_{l\mid(b,d)}\varphi(l)\)。取 \(m\) 上 \(a\) 倍数的个数 \(\le X/a\)。乘回局部条件概率即得 (2) 的 \(i=0\) 式。

## 3. 联合任意权与平方自由

(2) 的证法对 \(d\le D'=DX^{2\eta}\) 仍有固定幂余量，允许在每行对任意 \(n\)-子区间取上确界，此时条件概率乘以落在该区间的 \(J_m\) 长度比例。取整估计与尾部绝对值均一致。每个 \(m\) 还有 \(X^{o(1)}\) 个 \(q\mid m\)，故可再按 \(q\) 截 \(m\) 的区间并选 \(n\) 窗。

置 \(g=(X,d)\)。要求 \((m,d)=g\) 就是 \(g\mid m,\ (m/g,d/g)=1\)，用 Möbius 反演展开。在长度 \(V\) 的任意 \(m\) 窗，得
\[
 \sum_{q\mid m}\frac{\mathbf1_{(m,d)=g}}{\varphi(d/g)}
 = V\,\frac{\mathbf1_{(q,d)\mid X}}{[q,d]}
    +O\big(\tau(d)/\varphi(d/g)\big).
\]
主项由逐素数积分 (5) 或同余组 \(x\equiv0\bmod q,\ x\equiv X\bmod d\) 确定。取整误差总共 \(\ll D'X^{o(1)}\)，因 \(\sum_{d\le D'}1/\varphi(d/(d,X))\ll X^{o(1)}\)。对任意 \(n\) 窗 \(J\)，行平均因子 \(|J\cap J_m|/H\) 在 \(m\) 上变差至多 2，且与 \(\mathbf1_J(X-m)\) 只在至多两格上不同。积分替换总共 \(\ll H X^{o(1)}\)，这里用 \(\sum_{q,d\le X}1/[q,d]\ll(1+L)^3\)。这就给出 (3) 和移动矩形窗，经两次分部求和还允许分离变差有界的权。

加入 \(\mu^2\) 时在两个坐标展开平方筛，限 \(s,r\le X^\eta\)，分别换 \(q,d\) 为 \([q,s^2],[d,r^2]\le D'\)。每个新的标号对应原标号与平方筛变量至多 \(X^{o(1)}\) 组。丢掉的大平方在 \(m\) 或 \(n\) 坐标的投影各 \(\ll X^{1-\eta}\)，用 (2) 的 \(d=1\) 边际总误差和非负性支付。主密度上的大平方尾由
\[
 \sum_{q,d\ge1,\ s,r\ {\rm sf}}
   \frac{\tau(qd)^K(qd)^{-1/L}(sr)^{1/4}}{[q,d,s^2,r^2]}
 \ll_K (1+L)^{O_K(1)}
\]
得到。在 \(p\nmid sr\) 时局部非平凡项总计 \(O_K(p^{-1-1/L})\)，其余 \(O_K(p^{-3/2})\)。原 \(q,d\le X\)。最后数模 \(p^2\) 余类，未选端排 \(0,X\)，已选一端或相容两端都余 \(p-1-\mathbf1_{p\parallel X}\) 类，给 (4)。

## 4. 有界局部化与符号消去

取 \(\sigma_0=\eta/4\)。需要一个非负函数 \(F(n)\le1\)，素数处为 1，具有
\[
 F(n)=\sum_{a\mid n,\ a\le X^{\sigma_0}} f_a,\quad |f_a|\le\tau(a),\qquad
 \mathsf M_0[F,F]\ll_\delta B_I.                                    \tag{7}
\]
这里给一份独立构造。取 \(s_j=s_0 2^{-j}\) 至 \(s_j L\ge\log 2\) 的全部指标，\(s_0>0\) 为足够小的常数。在 \(X^{s_j/2}<p\le X^{s_j}\) 数不同素因子 \(K_j\le M_j=\lceil2/s_j\rceil\)。取
\[
 F=\prod_j P_j(K_j),\quad
 P_j(k)=\left(\frac{T_{d_j}((M_j+1-2k)/(M_j-1))}
 {T_{d_j}((M_j+1)/(M_j-1))}\right)^2,\quad
 d_j=\lceil (j+4)\sqrt{M_j}\rceil .
\]
\(T_d\) 为 Chebyshev 多项式。\(P_j(0)=1\)，在 \(1\le k\le M_j\) 时 \(0\le P_j(k)\le4e^{-4(j+4)}\)。总支撑指数至多 \(2\sum_j d_j s_j\ll\sqrt{s_0}<\sigma_0\)。对各素数整除指示约化幂次并作有限差分，因每个支撑除数的全部子集都可行，系数 \(\le 2^{\omega(a)}\)。

若最小素因子落在第 \(j\) 带则 \(F\ll2^{-4j}\)，另有全部 \(p>X^{s_0}\) 的一项。于是 (7) 的平均界也可不用独立模型：对 \(Y=X^{s_i/2},Z=X^{s_j/2}\)，用两端短上筛得
\[
 \mathsf M_0[\mathbf1_{P^->Y},\mathbf1_{P^->Z}]
 \ll S X/(\log Y\log Z)+O(X^{1-c_\delta}).
\]
具体地，取联合坏事件，在 \(p\le\min(Y,Z)\) 同时禁 \(0,X\)，在其余一侧禁一个类。用总筛积截断 \(X^{1/100}\) 的 Selberg 平方上筛，各交项按 (3) 取密度，容斥与重数至多为固定除数幂。按概率 \(\nu(p)/p\) 选取的素数积的平均对数 \(\le 2s_0 L+O(1)\)，故截断分母保留固定比例，局部积由 Mertens 给所述上界。分带求和即得 (7)。

在 \(\mathsf M_0\) 乘任意一项
\(\mu(m)\mu(n)F_i(m)F_j(n)\)，其中 \(F_i,F_j\) 可取 \(F\) 或 \(1-F\)。则 (2) 的左边以主项 0 计算仍有固定幂节省，且允许 \(D'\) 与每行独立截窗。确实，\(R_X\) 长尾只用有界性。短段先固定 \(m\)，在 \(n\) 端展开 \(F_j\)。给定 \(b,d,e\) 令 \(z=[b,d,e]\le X^{1-\delta+4\eta}\)，其中 \(e\le X^{\sigma_0}\)。对任意子区间 \(J\) 有
\[
 \left|\sum_{n\in J,\ z\mid n}\mu(n)\right|\ll X^{o(1)}(X/z)^{1/2}.
\]
非平方自由 \(z\) 给零，其余用互素 Möbius 部分和，上界为 \(O_\epsilon((X/z)^{1/2+\epsilon})\prod_{p\mid z}(1-p^{-1/2-\epsilon})^{-1}\)。这来自与 \(z\) 的素因子组成的整数指示做卷积。除以 \(H\) 后至多 \(z^{-1}X^{-\delta/2+3\eta+o(1)}\)。又
\(\sum_{d,e\le X}\tau(de)^K/[b,d,e]\ll X^{o(1)}/b\) 对 \(b\le X^\eta\) 成立，逐次用第 2 节的单变量和。最后由 (6) 得证。加入有界个这样的项并保留非负性，(2)–(4) 都不变。

## 5. 保住三条标量相关，删去全部素数对

写 \(P=\mathbf1_{\mathbb P}\)，\(A=\mu^2 F,\ B=\mu^2(1-F)\)。由上一节单边上筛及 (2)–(4)，
\[
 \mathsf M_0[A,1]\ll X/L,\quad \mathsf M_0[B,B]\gg X,\quad
 \mathsf M_0[P,A]\le\mathsf M_0[A,A]\ll B_I,\quad
 \mathsf M_0[P,B]\gg X/L.
\]
第二式用双端平方自由密度 \(\ge\prod(1-2/p^2)>0\)。最后一式先用 (2) 对 \(s^2\mid n\) 作短平方筛。除至多一个 \(p=X/2\) 外，\(m\) 素且 \(s\le X^\eta\) 时主系数为 \(\mathbf1_{(s,X)=1}/\varphi(s^2)\)，延长后积 \(\prod_{p\nmid X}(1-1/(p(p-1)))\) 一致有正下界。尾部用边际误差与 \(\sum_{s>X^\eta}X/s^2\)，再减去 \(\mathsf M_0[P,A]\)。因此可定义
\[
 \alpha=\frac{\mathsf M_0[P,A]}{\mathsf M_0[P,B]},\qquad
 \beta=\frac{2\alpha\mathsf M_0[A,B]-\mathsf M_0[A,A]}{\mathsf M_0[B,B]} .
\]
它们分别为 \(O_\delta(S/L),O_\delta(S/L^2)\)。取
\[
 D_*(m,n)=F(m)F(n)-\alpha(F(m)(1-F(n))+(1-F(m))F(n))
                  +\beta(1-F(m))(1-F(n)),
\]
\[
 \mathsf M_1(m,n)=\mathsf M_0(m,n)(1-\mu(m)\mu(n)D_*(m,n)).
\]
由于 \(D_*\) 是 \(1,-\alpha,-\alpha,\beta\) 的凸组合，\(\mathsf M_1\) 非负。在素数对上一律为零。直接展开可得
\[
 (\mathsf M_1-\mathsf M_0)[P,\mu]=
 (\mathsf M_1-\mathsf M_0)[\mu,\mu]=
 (\mathsf M_1-\mathsf M_0)[\lambda,\lambda]=0,
\]
这里 \(\lambda\) 为 Liouville 函数，\(\mu\lambda=\mu^2\)。总变差由 \(\mathsf M_0[A,A]+2\alpha\mathsf M_0[A,B]+|\beta|\mathsf M_0[B,B]\ll B_I\) 控制。这是三条指定标量相关，未声称精确保持任意逐行符号约束。

对不相等且不整除 \(X\) 的两个中央素数，\(R_X=S(1+O(1/X))\)。相同素数只可能在中央格，若不整除 \(X\) 则权为零。\(p=X/2\) 的特殊行可用 (2) 以 \(1+O(X^{1-c_\delta})=o(B_I)\) 支付。用 RH 素数定理在每格中数素数，去掉重复对的费用至多 \(O(S X/H)\)，即得基线的 (1)。

## 6. 能检验到哪里

(3)–(4) 的误差按 \(X\) 的固定次幂支付，因此允许从除数权中选择**任意一个固定正比例的未观察长度**。对留出短标记 \(e,j\) 的行，可对 \(q,C\) 使用完整联合系数并限制原三个窗口，零频的 Möbius 相消仍按整体系数作。同一数上所有 \(q\mid m\) 的真实分解、平方自由、粗糙性都没有伪造。模型具有与任意固定正比例余量相适配的一份依赖于 \(\delta\) 的构造，不主张 \(\delta\to0\) 一致。任何结论都不能省掉「近反射」：在模型里 \(n\) 是同一格内的另一点，实际问题要求精确的 \(n=X-m\)。

模型并不满足每一个来自精确反射的等式。例如对真实反射有 \(\sum_n\mathbf1_{n=X-m}=1\)，而在近反射上该行不成立。也没有把前面 K4 证明过程中的每条振荡估计当作对这张表的直接观测。这里排除的是只用这些估计交付的主项与误差、并且误差容许模型精度的最后一步推理。即使两表的误差都有幂节省，也不意味着每个指定幂次相同。
