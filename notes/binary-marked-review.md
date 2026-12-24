# 固定二元移位的标记次数与 Part58

2026-12-12。对 [IP-18 有限对照](../references/2026-12-12-signed-divisors.md) 的独立检查。以下限于 $\mathbb F_2[T]$，$h=T^2+T$，所有因子首一，$n>2$。记 $\mathcal I_j$ 为 $j$ 次不可约集，$\mathcal M_j$ 为 $j$ 次首一集，$m=P+h$，$\ell(m)$ 为最小不可约因子次数。计数基准 $B_n=2^n/n^2$。有限对照可检验单项识别能力，下面检查同一观测在全体真素数上的量级。

**结论。** 对任何固定线性粗糙下限 $\ell(m)\ge cn$（$c>0$），任取 $o(n)$ 个位于 $[\alpha n,\beta n]$ 的标记次数（$0<\alpha<\beta<1$），对应的真素数来源数量为 $o(B_n)$，即使把不同的标记不可约因子分别计数也成立。这个结论包括 $n/3$ 附近的次线性窄带。移除粗糙限制后，单个 $k\sim n/3$ 的普通标记数却渐近为 $3B_n$。两者的差来自小因子层。

## 1. 先转换真实四因子和

核对 Part III 的本地版本 b043e1b，相关声明在 [Part58WallDefs](https://github.com/429349613/fq-char2-superpoly-chowla/blob/b043e1b/lean/SuperPolyChar2/Part58WallDefs.lean)、[Part58WallQuad](https://github.com/429349613/fq-char2-superpoly-chowla/blob/b043e1b/lean/SuperPolyChar2/Part58WallQuad.lean) 和 [Part58SingleWallReduction](https://github.com/429349613/fq-char2-superpoly-chowla/blob/b043e1b/lean/SuperPolyChar2/Part58SingleWallReduction.lean)。

令 $L=\lfloor9n/20\rfloor$，$U(F)=\sum_{a\mid F,\ \deg a\le L}\mu(a)(n-\deg a)$，$V=\Lambda-U$。严格区域 $ab+h=cd$ 的权为 $\mu(a)\mu(c)\deg b\deg d$，其中 $\deg a,\deg c>L$ 且 $\deg a+\deg c>n$。直接限定 $ab=P$ 不可约，必有 $a=P,b=1$，故权逐项为零。另一侧相同。

可改走混合式。以 $[A,B]=\sum_{F\in\mathcal M_n}A(F)B(F+h)$ 记相关，由本地声明 **normalized_remainder** 和 **below_wall_limits**，
\[
 [\Lambda,V]=[\Lambda,\Lambda]-[\Lambda,U]=T_>(n)+o(2^n).
\]
其中 $T_>$ 为上述严格区域的和。丢掉来源和补数的真素数幂（指数至少 2）均只产生 $o(2^n)$。确实，真素数幂的数量至多 $n2^{n/2}$，移位为双射，且 $|V|\le n(1+\tau(F))$。一致地 $\tau(F)=2^{o(n)}$，因为次数至多 $\lfloor\frac12\log_2 n\rfloor$ 的不可约因子种类为 $O(\sqrt n)$，各给至多 $n+1$ 个选择，其余因子按重数仅有 $O(n/\log n)$ 个，每个至多贡献一比特。于是
\[
 \frac{T_>(n)}{2^n}=\frac{1}{B_n}\sum_{P\in\mathcal I_n}\frac{V(P+h)}n+o(1).
\]
此换式保留了难度。若只用已知的 $[\Lambda,U]$ 主项，右侧即回到素数对计数。要用标记，需以原始除数展开估计各部分，不能假定这个差已有符号。

## 2. 一个无需零点输入的双根筛上界

整数 $k>z\ge2$ 且 $8z\le n-k$。定义
\[
 M(n,k,z)=\sum_{P\in\mathcal I_n\atop \ell(P+h)>z}
       \sum_{r\in\mathcal I_k}1_{r\mid P+h}.
\]
则
\[
 \boxed{M(n,k,z)\le \frac{8\,2^n}{k(z+1)^2}.}
\]

**推导。** 固定 $r$，写 $P=rB+h$，$B$ 遍历 $N=n-k$ 次首一多项式。对每个 $1\le\deg Q\le z$ 的不可约 $Q$，$B$ 模 $Q$ 要避开 $0,h/r$，因 $Q\nmid r$。两个一次模都整除 $h$，各只需避开一个类，故置 $p_Q=1/2$。其余模上的两个类不同，置 $p_Q=2/|Q|$。以 $\mathcal M_N$ 上均匀测度定义
\[
 f_Q(B)=\frac{p_Q-1_{\{Q\mid B(rB+h)\}}}{\sqrt{p_Q(1-p_Q)}} .
\]
对所有由这些 $Q$ 构成的平方自由 $d$，$\deg d\le4z$，令 $f_d=\prod_{Q\mid d}f_Q$，包括 $f_1=1$。任意两项所需的最小公倍式次数至多 $8z\le N$，首一层到对应剩余环均匀满射。中国剩余定理给独立坐标，故这些 $f_d$ 两两正交且平方均值为 1。

令 $E$ 为避开上述全部坏类的事件。$f_d$ 在 $E$ 上恒为 $\prod_{Q\mid d}\sqrt{p_Q/(1-p_Q)}$。对 $1_E$ 做正交投影得到
\[
 \Pr(E)^2 J\le\Pr(E),\qquad
 J=\sum_{\deg d\le4z}\prod_{Q\mid d}\frac{p_Q}{1-p_Q},
\]
此处 $d$ 只遍历上面的平方自由乘积。若各 $Q$ 以概率 $p_Q$ 独立入选，乘积次数期望至多 $2z-1$，因为 $j|\mathcal I_j|\le 2^j$。由 Markov 不等式，$J$ 至少为未截断乘积的一半。又
\[
 J\ge\frac{4}{2}\prod_{2\le\deg Q\le z}(1-2/|Q|)^{-1}
 \ge 2\left(\prod_{2\le\deg Q\le z}(1-1/|Q|)^{-1}\right)^2
 \ge\frac{(z+1)^2}{8}.
\]
第一步的因子 4 来自两个一次模。最后一步加入两个一次因子后，Euler 展开至少含所有 $0$ 至 $z$ 次首一多项式，每个次数贡献 1，去掉两个一次因子除以 4。于是每个 $r$ 至多有 $8\,2^{n-k}/(z+1)^2$ 个 $B$。再用 $|\mathcal I_k|\le 2^k/k$ 即得。该计数没有假定 $m$ 平方自由。

## 3. 对固定粗糙层的后果

取 $z=\lfloor\delta n\rfloor$，其中 $0<\delta<\min(c,\alpha,(1-\beta)/8)$。对标记次数集 $J_n\subset[\alpha n,\beta n]$，逐个次数相加得
\[
 \sum_{P\in\mathcal I_n\atop\ell(m)\ge cn}
 \#\{r\mid m:r\text{ 不可约},\ \deg r\in J_n\}
 \le \frac{8}{\alpha\delta^2}\frac{|J_n|}n B_n .
\]
这一层上 $\Omega(m)\le1/c$，故 $|V(m)|/n\le1+2^{\lfloor1/c\rfloor}$。任何一致有界的带符号权，包括 $\mu,\lambda,V/n$，在 $|J_n|=o(n)$ 时的标记贡献都是 $o(B_n)$。这也控制了仅要求存在标记的子集。若额外乘以随 $n$ 增大的权，或没有线性粗糙条件，须重新核算。存在重因子时，在此粗糙层上其总数还可由 $\sum_{j\ge cn}^{n/2}|\mathcal I_j|2^{n-2j}=O_c(2^{n-cn})$ 控制。无粗糙限制时不能无条件删去小素因子的平方。

对 IP-18 的特殊端点 $n=3k,\ell(m)\ge k$，奇数个因子的合数只能为 $k+k+k$。平方自由者即使忽略真素数来源，也至多有 $\binom{|\mathcal I_k|}3\le 2^n/(6k^3)=o(B_n)$ 个。实际 [Part53ActualU3Twins.shifted_u3_identity](https://github.com/429349613/fq-char2-superpoly-chowla/blob/b043e1b/lean/SuperPolyChar2/Part53ActualU3Twins.lean) 使用 $\ell(m)>\lfloor n/3\rfloor$，故连这一端点也没有。它精确给出
\[
 2\,\#\mathrm{twins}=\#\mathrm{roughShift}-\#\mathrm{squareShift}-\mathrm{signedShift}.
\]
把该层上带符号和的正负直接当作输入，会重新遇到真素数对问题。

## 4. 不加粗糙限制时的区别

对 $k\sim n/3$，按 [Part58BVPrime.squarefree_prime_bv](https://github.com/429349613/fq-char2-superpoly-chowla/blob/b043e1b/lean/SuperPolyChar2/Part58BVPrime.lean) 及 Part52PrimeDiscrepancy.discrepancy，取 $R=L$，在与 $h$ 互素的 $k$ 次不可约模上取 $-h$ 类，其余模取 1 类，故包括小 $n$ 在内均满足互素要求。充分大时所有 $k$ 次不可约模皆与 $h$ 互素。取误差幂 $A=2$，非负绝对误差的子和仍受控，故
\[
 \sum_{P\in\mathcal I_n}\sum_{r\in\mathcal I_k}1_{r\mid P+h}
 =\frac{|\mathcal I_n||\mathcal I_k|}{2^k-1}+o(B_n)
 \sim 3 B_n .
\]
最后一步由 $2^j=\sum_{e\mid j}e|\mathcal I_e|$ 给出。

独立复核给出了更强的定性结论。固定 $D\ge2$，取 $W=\prod_{2\le\deg Q\le D}Q$，遍历不可约 $Q$。一次模均整除 $h$，不可能整除 $P+h$。当 $n$ 足够大时，每个 $e\mid W$ 与每个标记 $r$ 给出的 $re$ 均平方自由、与 $h$ 互素且次数不超过 $L$，并可从 $re$ 唯一恢复 $r$。在这些模上用同一个 BV 估计并对 $e$ 容斥，得
\[
 \lim_{n\to\infty}\frac{M(n,k,D)}{B_n}
 =3\prod_{2\le\deg Q\le D}\left(1-\frac1{|Q|-1}\right)
 \le \frac{12}{D+1}.
\]
末步使用第 2 节的一次 Euler 乘积估计。先让 $n\to\infty$，再让 $D\to\infty$，由单调性可知任意 $z(n)\to\infty$ 均有 $M(n,k,z(n))=o(B_n)$，这里将 $M$ 的计数定义扩展到任意非负截断。该结论定位普通标记主项的来源，不能据此断言全体上的带号主项大小。第 2 节的显式界还允许同时处理增长的标记次数集。

## 5. 研究分支的附加核对

本地跟踪的独立研究分支 **ce6f569** 中，[Part62BinaryPrimeShift](https://github.com/429349613/fq-char2-superpoly-chowla/blob/ce6f569/lean/SuperPolyChar2/Part62BinaryPrimeShift.lean) 给出 $n(|\mathbb E_P\mu(m)|+|\mathbb E_P\lambda(m)|)\to0$。这是未限制粗糙度、未标记的全素数结果。[Part62Composite](https://github.com/429349613/fq-char2-superpoly-chowla/blob/ce6f569/lean/SuperPolyChar2/Part62Composite.lean) 的 **composite_minus_wall** 已经把合数带符号和 $C_f(n)=\sum_{P\in\mathcal I_n,\ m\text{ 可约}} f(m)$ 与严格区域相接，$C_f(n)/B_n-T_>(n)/2^n\to S$，其中 $f=\mu,\lambda$。因此本节之前的窄带上界也能用于该接口。将 $C_f$ 中满足 $\ell(m)\ge cn$ 且带有任意上述窄带标记的项全部删掉，归一化下极限保持不变。这个处理仍留下其他合数的带符号和，尤其不能丢弃小因子部分。此分支与主线 b043e1b 分开记录。

**接续建议。** 若目标是固定线性粗糙层上的主尺度，就考察正比例宽的次数带，明确与其余层的重叠和权。若坚持单次数，则需保留小因子层及其真实符号，并解释如何消去其余项。[Part52Main.full_cancellation_binary](https://github.com/429349613/fq-char2-superpoly-chowla/blob/b043e1b/lean/SuperPolyChar2/Part52Main.lean) 的分母为对应粗糙层总数，其陈述未附加标记条件。[Part54CActualTransitionEnd.actual_chen_transition](https://github.com/429349613/fq-char2-superpoly-chowla/blob/b043e1b/lean/SuperPolyChar2/Part54CActualTransitionEnd.lean) 控制的是过渡误差。两者都没有给出上述带标记的估计。

双根筛常数采用独立复核提出的一次模改进。本笔记为纸面推导，未新增 Lean 声明，未重新构建 Part III。未证明严格下极限不等式。

## 6. 用平方自由模分布定量控制增长的标记带

**结论。** 固定 $0<\alpha<\beta<9/20$，取任意非负整数 $z$ 和次数集合 $J_n\subset[\alpha n,\beta n]\cap\mathbb Z$。充分大时一致地有
\[
 \sum_{k\in J_n} M(n,k,z)\ll_{\alpha,\beta}
 \frac{|J_n|}{z+1}\, B_n .
\]
这里的 $M$ 按第 4 节扩展。特别是 $k\sim n/3$ 时可取单点。与第 2 节相比，本节另用主线 **Part58BVPrime.squarefree_prime_bv**，不需要研究分支的 Part62、带权 BV 假设或额外零点假设。第 2 节仍适用于超出 $9n/20$ 的中央次数。

**先处理截断有余量的情形。** 设 $2\le z<\alpha n$，$\beta n+4z\le L$。令 $W$ 为全部 $2\le\deg Q\le z$ 的首一不可约式的积，置 $p_Q=1/(|Q|-1)$。在辅助概率空间上令 $X_Q$ 相互独立且 $\Pr(X_Q=1)=p_Q$，取值为 0 或 1。定义
\[
 F_Q=\frac{p_Q-X_Q}{1-p_Q},\quad
 H=\sum_{\substack{d\mid W\\\deg d\le 2z}}\prod_{Q\mid d}F_Q,\qquad
 J=H(0),\qquad J_\infty=\prod_{Q\mid W}(1-p_Q)^{-1}.
\]
每个 $F_Q$ 均值为 0，平方均值为 $p_Q/(1-p_Q)$。不同 $d$ 所对应的乘积正交，故 $\mathbb E H^2=J$。又 $J/J_\infty$ 是按各 $p_Q$ 独立选取因子后总次数不超过 $2z$ 的概率。由
\[
 \sum_{j=2}^z \frac{j|\mathcal I_j|}{2^j-1}
 \le\frac43(z-1)
\]
和 Markov 不等式，$J\ge J_\infty/3$。第 2 节的 Euler 乘积比较给 $J_\infty\ge(z+1)/4$。

在 0、1 输入上，$G=(H/J)^2$ 是所有坐标为零这一事件的上界。记 $X_a=\prod_{Q\mid a}X_Q$，将 $G$ 展开为 $\sum_{e\mid W}c_e X_e$，其中重复幂按 $X_Q^2=X_Q$ 合并。则
\[
 c_e=0\quad(\deg e>4z),\qquad |c_e|\le 9\cdot 3^{\omega(e)} .
\]
确实，$H$ 中 $X_a$ 的系数绝对值至多为
\[
 \prod_{Q\mid a}(1-p_Q)^{-1}
 \prod_{Q\mid W/a}\left(1+\frac{p_Q}{1-p_Q}\right)=J_\infty.
\]
除以 $J$ 后至多为 3。平方时满足 $\operatorname{lcm}(a,b)=e$ 的有序因子对有 $3^{\omega(e)}$ 个。

**转回真素数。** 令 $X_Q=1_{Q\mid P+h}$。对每个标记 $r\in\mathcal I_k$ 和上式中出现的 $e$，模数 $m'=re$ 平方自由、与 $h$ 互素、次数至多 $L$。唯一次数超过 $z$ 的因子是 $r$，故即使跨所有 $k\in J_n$ 也不会重复同一模数。用 $G$ 上估筛余，记 $\Delta(m')$ 为模 $m'$ 的 $-h$ 类的第 4 节绝对误差。由 $\varphi(re)= (2^k-1)\varphi(e)$ 和 $1/\varphi(e)=\mathbb E X_e$（期望仍取辅助模型），得到
\[
 \sum_{k\in J_n} M(n,k,z)
 \le \frac{|\mathcal I_n|}{J}\sum_{k\in J_n}\frac{|\mathcal I_k|}{2^k-1}
    +9\sum_{m'}3^{\omega(m')}\Delta(m').
\]
第一项不超过 $24|J_n|B_n/(\alpha(z+1))$。这里没有对真素数假定独立性。

**去掉误差的除数权。** BV 取 $A=24$，在所有与 $h$ 互素的模数上取 $-h$ 类，其他模数上取 1 类，故所需子和一致满足 $\sum_{m'}\Delta(m')=o(2^n/n^{24})$。逐模按全部首一式的精确余类计数、$\varphi(m')\ge |m'|/2^{\omega(m')}$ 得
\[
 \sum_{m'}9^{\omega(m')}\Delta(m')
 \le 2^{n+1}\sum_{\deg b\le L}\frac{\tau_{18}(b)}{|b|}
 \le 2^{n+1}(L+1)^{18}.
\]
此处 $b$ 首一，$\tau_{18}$ 计 18 个首一因子的有序乘积分解，平方自由时等于 $18^{\omega(b)}$。放宽到每个因子次数各自至多 $L$ 得最后一界。Cauchy–Schwarz 遂给总误差 $o(2^n/n^3)$，对于非空标记带可吸收，空带直接为零。

**其余截断与用途。** 取 $0<\delta<\min(\alpha,(9/20-\beta)/4)$。若 $\lfloor\delta n\rfloor<z\le n$，用单调性将 $z$ 缩至 $\lfloor\delta n\rfloor$，只损失依赖 $\alpha,\beta$ 的常数。$z>n$ 计数为零，$z=0,1$ 用第 4 节的无筛 BV 上界逐次相加即可。因此只要 $z\to\infty$ 且 $|J_n|=o(z+1)$，这些标记在 $C_\mu,C_\lambda$ 中的总贡献均为 $o(B_n)$，无论按标记重复计数或只取并集。若 $z=o(n)$，第 3 节对 $V/n$ 的一致有界性不再由此推出，不能直接照搬到该权。
