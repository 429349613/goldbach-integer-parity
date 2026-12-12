# 有限 Ramanujan 和与同一长素数两类真反射的集中

**无条件纸面定理。** 置 \(L=\log X,\ R=X^{.4602},\ Q=X^{.52969},\ U=X^{.00503},\ V=X^{.00508},\ Z=UV\)，所以 \(RQZ=X\)。设 \(\mathcal M=\{rq\}\)，其中 \(r,q\) 为各自在 \(R,Q\) 尺度的固定相对长度区间内的素数。令 \(\mathcal K_1\) 是 \(Z\) 尺度的一个素数区间，\(\mathcal K_2\) 是 \(a b\) 的集合，\(a,b\) 分别在尺度 \(U,V\) 的两个素数区间；这些区间也都具有固定相对长度。同一分解由不同的大小范围唯一读出。取 \([X,2X]\) 内一个中心区间 \(\mathcal I\)，使全部候选 \(N-mk\) 均在 \([1,3X]\) 内且与 \(X\) 同阶。

对每个固定 \(A>0\)，除去 \(O_A(X/L^A)\) 个中心后，对每个其余偶数 \(N\in\mathcal I\)，又只需去掉 \(O_A(|\mathcal M|/L^A)\) 个 \(m\)。每个剩余 \(m=rq\) 同时满足
\[
 \#\{k\in\mathcal K_i:N-mk\ \text{为真素数}\}\gg |\mathcal K_i|/L
 \qquad(i=1,2).
\]
两个反射共享同一枚真素数 \(q\) 与同一枚 \(r\)，即共同商恰为 \(q\)。双素标签在整个 \(\mathcal K_2\) 中选取，达到下界的标签可依赖 \(N,m\)。例如取 \(X\le N\le1.03X,\ r/R\in[1,1.02],\ q/Q\in[.29,.30]\)，三个标签区间分别是 \([U,1.01U],[V,1.01V],[Z,1.01Z]\)。两类反射都在 \([N/4,3N/4]\)，并满足[原标签与共同商窗](<同一商窗内的单素与双素乘积标签.md>)的尺度。下述证明只用素数指数和、Siegel–Walfisz 定理和唯一分解。

## 一项有限比较的全频率估计

取 \(Y=\lfloor3X\rfloor,\ P=L^D\)，其中固定的 \(D\) 随所需对数精度选择。写 \(e(t)=\exp(2\pi it)\)，定义
\[
 c_j(n)=\sum_{a\bmod j}^{*} e(an/j),\qquad
 B_P(n)=\sum_{j\le P}\frac{\mu(j)c_j(n)}{\varphi(j)},\qquad
 G(n)=\mathbf1_{1\le n\le Y}\big(\Lambda(n)-B_P(n)\big).
\]
对任意 \(B>0\)，取 \(D\) 充分大，则
\[
 \sup_{\alpha\in\mathbb R/\mathbb Z}|\widehat G(\alpha)|\ll_B XL^{-B},
 \qquad \sum_{n\in\mathbb Z}|G(n)|^2\ll XL .
 \tag{1}
\]
这里 \(\widehat G(\alpha)=\sum_nG(n)e(n\alpha)\)。设 \(D_Y(t)=\sum_{1\le n\le Y}e(nt)\)。距既约分数 \(a/j,\ j\le P\) 至多 \(P^3/X\) 时，令 \(\beta=\alpha-a/j\)。对模 \(j\) 的单位余类用 Siegel–Walfisz 定理及分部求和；非单位贡献仅来自整除 \(j\) 的素数的幂。得到 \(\widehat{\mathbf1_{[1,Y]}\Lambda}(\alpha)=\mu(j)D_Y(\beta)/\varphi(j)+O_B(XL^{-B})\)。采用的 Siegel–Walfisz 精度可依赖 \(B,D\)，从而吸收 \(1+X|\beta|\) 和余类数。有限比较和有同一项；其余既约分数与该频率的距离 \(\gg P^{-2}\)，由几何和及 \(\sum_{j\le P}\sum_{a\bmod j}^*|\mu(j)|/\varphi(j)\le P\) 得误差 \(O(P^3)\)。

在这些小分母邻域之外，所有 \(D_Y\) 的绝对值都 \(\ll X/P^3\)，故比较和 \(\ll X/P^2\)。Dirichlet 逼近取分母上限 \(\lceil X/P^3\rceil\)，所得既约分母 \(j>P\)，且 \(|\alpha-a/j|\le1/j^2\)。Vaughan 估计给素数和 \(\ll(X/\sqrt j+X^{4/5}+\sqrt{Xj})L^4\)。这证明 (1) 的第一式。第二式中 \(\sum_{n\le Y}\Lambda(n)^2\ll XL\)；比较和的平方展开，对角为 \(Y\sum_{j\le P}\mu(j)^2/\varphi(j)\ll X\log(2P)\)，异频项由间距 \(P^{-2}\) 合计 \(O(P^4)\)。[素数指数和，Montgomery–Vaughan 定理 17.1](<https://personal.science.psu.edu/rcv4/571s25/montgomery-vaughanII.pdf>) · [该定理的文献卡](<../../references/蒙哥马利与沃恩第二卷的素数指数和及二元均方.md>)

## 整数中心二矩与不重复的大素因子

对任一支 \(\mathcal K\)，令 \(C(t)=\sum_nG(n)G(n+t)\)。Parseval 和 (1) 给
\[
 \sum_{t\in\mathbb Z}|C(t)|^2=\int_0^1|\widehat G(\alpha)|^4d\alpha
    \ll_B X^3L^{1-2B}, \qquad \max_t|C(t)|\le C(0)\ll XL .
\]
因此对任何固定 \(J>0\)，先选足够高的 \(B\)，只有 \(O_J(X/L^J)\) 个有号位移满足 \(|C(t)|>X/L^J\)。对中心先在全体整数求非负平方和，得到无端点误差的恒等式
\[
 \sum_{m\in\mathcal M}\sum_{N\in\mathbb Z}
       \left|\sum_{k\in\mathcal K}G(N-mk)\right|^2
 =\sum_{m\in\mathcal M}\sum_{k,k'\in\mathcal K}C\big(m(k-k')\big).
 \tag{2}
\]
同一个非零 \(t=m(k-k')\) 唯一决定 \(m\) 和有号差 \(k-k'\)：其绝对值的全部大于 \(C_0Z\) 的素因子正是 \(r,q\)，其中固定 \(C_0\) 取到超过两支的最大标签与最大差。固定该差之后，\((k,k')\) 至多有 \(|\mathcal K|\) 种。记 \(M=|\mathcal M|,\ K=|\mathcal K|\)。对角、非零好位移、非零坏位移在 (2) 中的绝对贡献分别至多
\[
 O(MKXL),\qquad MK^2 X/L^J,\qquad O_J(X^2 K L^{1-J}).
 \tag{3}
\]
素数定理给 \(M\asymp RQ/L^2,\ K_1\asymp Z/L,\ K_2\asymp Z/L^2\)，故 \(MK\gg X/L^4\)、\(K\gg Z/L^2\)。将 (3) 除以 \(XMK^2\)，取足够大的 \(J\)，能省任意预定对数幂。限制回 \(N\in\mathcal I\) 的偶数只会缩小 (2) 的左边；此时每个 \(G(N-mk)\) 的截断恒为一。两支取并，先对中心、再对 \(m\) 用 Markov 不等式，即得题头两级例外量。在好对上，\(\left|\sum_{k\in\mathcal K}(\Lambda-B_P)(N-mk)\right|\le K/L^A\)，其中 \(A\) 也可预先指定。

## 标签平均、统一正下界与素数幂

对每个 \(j\le P\)，充分大 \(X\) 时 \(j\) 与 \(m,k\) 互素。单素标签的单位余类计数由 Siegel–Walfisz 给到任意对数精度。对双素标签先固定 \(a\)，把 \(b\) 放入相应的单位余类，再对 \(a\) 求和。两支的每单位类计数均为 \(K/\varphi(j)+O_C(KL^{-C})\)，其中 \(C\) 可在 \(D\) 固定后任取。因
\[
 \frac1{\varphi(j)}\sum_{v\bmod j}^*c_j(N-mv)
    =\frac{\mu(j)c_j(N)}{\varphi(j)},
\]
所有 \(N,m\) 都有
\[
 K^{-1}\sum_{k\in\mathcal K} B_P(N-mk)
       =S_P(N)+O_A(L^{-A}),\qquad
 S_P(N)=\sum_{j\le P}\frac{\mu(j)^2c_j(N)}{\varphi(j)^2}.
\]
对每个偶数 \(N\)，有 \(S_P(N)>.49\)。把平方自由 \(j\) 唯一写为 \(d b\)，其中 \(d\mid\operatorname{rad}(N)\)、\((b,N)=1\)。每项成为 \(\mu(b)/(\varphi(d)\varphi(b)^2)\)。固定 \(d\le P\) 后，\(b=1\) 的主项与其余项的绝对上界给出
\[
 \sum_{\substack{b\le P/d\\(b,N)=1}}\frac{\mu(b)}{\varphi(b)^2}
 \ \ge\ 2-\prod_{\ell\ge3,\ \ell\ {\rm prime}}
             \left(1+\frac1{(\ell-1)^2}\right)
 \ \ge\ 2-\exp(\pi^2/24)>.49 .
\]
最后用了 \(\sum_{j\ge1}(2j)^{-2}=\pi^2/24\)。保留 \(d=1\) 已够证明正下界。

若要在带权主项中写完整的 \(\mathfrak S(N)\)，还须支付上述级数的尾。对 \(X\le N\le2X\)，由 \(|c_j(N)|\le\sum_{h\mid(j,N)}\varphi(h)\) 和每个 \(h\le2X\) 的倍数占 \(O(1/h)\)，得到平均 \(\ll\tau(j)\)。故全级数的绝对尾在中心平均下 \(\ll\sum_{j>P}\tau(j)/\varphi(j)^2\ll P^{-1+o(1)}\)。其 Euler 积即通常的二素奇异级数。提高 \(D\) 并用 Markov，可在另 \(O_A(X/L^A)\) 个例外以外把 \(S_P(N)\) 换成 \(\mathfrak S(N)\)，误差 \(O_A(L^{-A})\)。正性论证对全部偶数使用的是有限 \(S_P\)。

最后，固定 \(m,k\)，当 \(N\) 遍历 \(\mathcal I\) 时，\(N-mk\) 为真正高次素数幂的 Mangoldt 总权 \(\ll\sqrt X L^2\)。求和两变量后至多 \(MK\sqrt X L^2\)；同样的两级 Markov 可使每一好对的此项至多 \(K/L^A\)，额外例外仍省任意对数幂。于是两支的真实素数对数总权均 \(\gg K\)，每枚素数的权至多 \(\log(3X)\)，得到题头无权下界。中心例外依赖区间及标签盒，本文的结论允许例外中心。
