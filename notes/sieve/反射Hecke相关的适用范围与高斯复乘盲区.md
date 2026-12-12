# 反射 Hecke 相关的适用范围与高斯复乘盲区

**证据等级。** 全窗反射界来自已刊定理。下面的对数预筛幂省、在 \(4\mid N\) 上对全体指定高斯 CM 行保持精确相等的 0/1 构造、以及非 CM 比较权的分层结论为纸面推论。它们都没有给出真实五次根半素数层或三素因子层的带号渐近。

## 原始定理和可用形式

设 \(N\) 是待表示的偶数，\(M\) 是尖点新形式 \(\phi\) 的级，\(t_\phi\) 是原文所用权或谱参数，\(\lambda_\phi\) 是单位归一的 Hecke 系数。Blomer–Grimmelt–Li–Rydin Myerson（BGLRM）期刊 PDF 的 §3 从 **\(4\mid M\)、中心特征 \(\chi_{-4}\)** 的全纯或 Maaß 尖点 Hecke 新形式开始。在定理 3.3 令 \(\sigma=-1,\ f=N\)，得到
\[
 \sum_{\substack{n\equiv N\!\!\pmod{\Delta}\\n\equiv b\!\!\pmod q}}
    \Lambda(n)\lambda_\phi((N-n)/\Delta)G(n)
 \ll [q\Delta(1+|t_\phi|)M Z(1+N/X)]^{A} X^{1-\eta}.              \tag{1}
\]
\(A,\eta>0\) 为原文绝对常数，\((q,\Delta)=1\)。\(G\) 支撑于 \([X,2X]\)，有 \(|G^{(j)}|\ll_j(Z/X)^j\)，而其支撑内 \(N-n\in[\Xi,2\Xi]\)，\(X/Z\ll\Xi\ll X+N\)。中央尺度 \(X,\Xi\asymp N\) 满足这些要求，必要时用固定个光滑片。移动的对数短窗上可取 \(Z\) 为固定次对数。若 \(q\Delta(1+|t_\phi|)MZ\le N^{\eta/(2A)}\)，仍有固定幂节省。全纯情形用 \(|\lambda_\phi(n)|\le\tau(n)\) 去掉 \(\Lambda\) 中真素数幂，费用 \(O(N^{1/2+o(1)})\)，剩下真素数的权为 \(\log p\)。[出版 PDF pp. 1182–1183](<https://link.springer.com/content/pdf/10.1007/s00039-023-00635-w.pdf#page=10>) · [BGLRM 文献卡](<../../references/2023-blomer-grimmelt-li-rydin-myerson.md>)

原刊 §3 同时称这些特征值为实数。对一般非平凡中心特征，这句解释不成立。例 \(4.7.b.a\) 中 \(a_3=-8\sqrt{-15}\)，\(\lambda_\phi(3)=a_3/27\) 为非零纯虚。未分歧素数处正确的伴随关系给 \(\overline{\lambda_\phi(\ell)}=\overline{\chi(\ell)}\lambda_\phi(\ell)\)。§4.1 的四次绝对矩在全纯情形可直接由 Deligne 界控制；某个括注的反例没有驳倒 (1) 的模长估计。本文对其带除子应用选用原论文 §2 已落实的 Gaussian CM 实系数族，对所有复杂中心特征的扩展没有逐式重证。需要一个确定的非 CM 实例时，取平凡中心特征的 Ramanujan \(\Delta_{\rm Ram}\) 等，Assing–Blomer–Li 定理 1.3 直接给 \(\sum_{p\in I}\log p\,\lambda_\phi(N-p)\ll_\phi N^{1-c}\)，对导子的依赖为多项式，其命题 9.1 容纳光滑权。该定理本身只取 \(q=\Delta=1\)。[同特征的具体系数](<https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/4/7/b/a/>) · [ABL 文献卡](<../../references/2022-assing-blomer-li-uniform-titchmarsh.md>)

## 可叠加到 (1) 的真实局部筛

以下取 (1) 适用的全纯形式、\(q=1\)，并设 \(\Delta,(1+|t_\phi|)M,Z=N^{o(1)}\)。令 \(j=(N-p)/\Delta\)，可同时要求 \(P^-(j)>(\log N)^C\)，对每个固定 \(C>0\) 仍有 \(O_C(N^{1-c_C})\)（某个 \(c_C>0\)）。证明给出三项费用。

1. 固定 \(e\mid j\)，写 \(j=ev\)。新形式 Hecke 乘法关系反演为
   \[
   \lambda_\phi(ev)=\sum_{d\mid(e,v)}\mu(d)\chi(d)
                   \lambda_\phi(e/d)\lambda_\phi(v/d).
   \]
   把 \(d\mid v\) 代回 (1)，新除子为 \(\Delta e d\)。\(q=1\) 时不需假设 \((e,\Delta)=1\)。若原另有限定 \(p\bmod q\) 且 \((q,\Delta e)=1\)，该进程也可直接保留，并付 (1) 中原有的 \(q^A\)。不要把 \(\Delta=e\) 直接用在想测 \(\lambda_\phi(m)\mathbf1_{e\mid m}\) 的地方，二者的 Hecke 自变量不同。
2. 写 \(L=\log N,\ z=L^C\)。取邻接两层 Bonferroni，深度 \(K=\lfloor cL/(C\log L)\rfloor\)，其中 \(c>0\) 充分小。开出的 \(e\le z^{K+1}=N^{c+o(1)}\) 均平方自由。每个 \(d\mid e\)，\(\Delta e d\le N^{2c+o(1)}\)。项数连同 \(\tau\) 权不超过 \(N^{c+o(1)}\)，总付 \(N^{1-\eta+(2A+1)c+o(1)}\)。
3. 对带符号的和，用下一层非负项上包截断**绝对误差**。用 \(|\lambda_\phi(j)|\le\tau(j)\) 并丢掉素性，\(\sum_{j\le N/\Delta,\ e\mid j}\tau(j)\ll \tau(e)NL/e\)。故余项至多
   \[
   N L^{O(1)}
   \frac{(2\sum_{\ell\le z,\ \ell\ {\rm prime}}1/\ell)^{K+O(1)}}{(K+O(1))!}
    \le N^{1-c/C+o(1)} .
   \]
   若深度已超过筛素数个数则无余项。两边的幂次均有正余量。这一证明对 \(z=N^{1/5}\) 只能取固定很小的深度，不能据此声称同样消去。

## 可精确通过全部高斯复乘行的 0/1 对手

设 \(4\mid N\)，主窗 \(I_0=[3N/8,5N/8]\)。给定 \(0<\delta<1/2\)，考虑所有由 \(\mathbf Q(i)\) 的 Hecke 特征诱导的高斯 CM 尖点新形式，级 \(M\le N^\delta\)，允许任意权；除子为任意 \(\Delta\le N^\delta\)。若 \(r\equiv3\bmod4,\ r\nmid M\)，在局部惰素数上 \(\lambda_\phi(r)=0\)，Hecke 递推进一步给 \(\lambda_\phi(r^{2a+1})=0\)。因而只要 \(v_r(j)\) 为奇数，就有 \(\lambda_\phi(j)=0\)。原文的权一形式来自高斯理想的范数；奇赋值不能是该惰素理想范数的赋值。[BGLRM §2.2 的范数展开](<https://link.springer.com/content/pdf/10.1007/s00039-023-00635-w.pdf#page=8>)

以 \(A(x)=1_{\mathbb P}(x)\) 起步，得到以下同一中央 0/1 填充。它在所有如下线性读数上一项不差：
\[
 \sum_{x\in I_0}A(x)c(x){\bf1}_{\Delta\mid N-x}\lambda_\phi((N-x)/\Delta).
 \tag{2}
\]
可同时任选 \(\phi,\Delta\) 及任意 \(c(x)\)，包括 \(\log x\)、进程、窗和固定的合数层掩码。填充的所有占据点都是 \(N^{1/5}\)-粗；普通总质量还能逐个保留在预给定的有限个分箱与固定模余类内（非空分箱长度 \(\ge N/L^B\)，\(B\) 固定）。构造后中央无任何互补对。

* 每个中央无序真素数对中，两个奇端模 4 分别为 1 和 3；没有奇中点。删除模 4 为 1 的端 \(x\)。此时 \(m=N-x\) 是大于 \(N^\delta\) 的惰素数，故所有 (2) 的局部值皆为零。由二线性式上筛，每个分箱内删去的点最多 \(O(\mathfrak S(N)H/L^2)\)，其中 \(H\) 为箱长。
* 补点取新合数 \(x'=uv\in I_0\)，其中 \(u,v\) 是素数，\(N^{.22}<u<N^{.24}\)，\(v=x'/u\gg N^{.75}\)。二者均大于 \(N^{1/5}\)，排列唯一。给每个待补的相容余类 \(a\bmod Q\) 添上模 4 条件，使 \(x'\equiv1\bmod4\)。可视 \(4\mid Q,(a,Q)=1\)。取固定 \(\max(\delta,.25)<b_1<b_2<1/2\)，以 \(r\equiv3\bmod4,\ N^{b_1}<r<N^{b_2},\ r\nmid NQ\) 标记 \(r\mid N-x'\)。
* 一个分箱内未筛的这类 \(uv\) 有 \(\asymp H/L\) 个（先定 \(u\) 作 \(v\) 的中央短段 PNT）。将最大余类版的受限素数乘积分布定理用于 \(Qr\)，在小素数轴限制上述指数带、长轴含全部可取的 \(v\)，对箱端点相减，就给总标记量 \(\gg_Q H/L\)。主项乘 \(\sum_r 1/(r-1)\to\frac12\log(b_2/b_1)\)，乘积与 \(Qr\) 自动互素，\(r\) 带与两个素因子带不相交。若还要求 \((uv,N)=1\)，逐个排除整除 \(N\) 且 \(>N^{.22}\) 的素数，费用 \(N^{.78+o(1)}\)。\(r^2\mid N-x'\) 的全整数费用 \(\ll N^{1-b_1}+\sqrt N\)；每点至多 \(1/b_1\) 个大标记。这些渐近在固定有限个给定类上同时成立。所余候选数远大于待补量，因为 \(\mathfrak S(N)\ll\log\log N\)。[受限乘积定理 3.2 的原文与应用](<../../references/2017-liu-park-song-restricted-products.md>)
* 为每个删点在同箱同类补入一个不同的 \(x'\)。其 \(N-x'\) 为合数，且所标惰素数 \(r>N^\delta\) 恰出现一次，不能被 \(\Delta\) 删去，也不整除这些形式的级。故每个补点在 (2) 的局部值也全为零。新补点都为 \(1\bmod4\)，其合数伙伴均为 \(3\bmod4\) 的空槽，没有制造任何互补对。

因此高斯 CM 家族能有高度一致的真实全窗消去，同时存在逐大 \(4\mid N\) 完全同读数的无对填充。这里保留的是有限的普通计数边缘及全部 (2)，未主张普通计数边缘也能配任意权。其它虚二次域的 CM 形式有其它惰素数集，此处按 \(\mathbf Q(i)\) 定义家族。

## 非 CM 系数与五次根形状

对真实的 \(p\) 样本，半素数层要求同时出现 \(m=rq\)、\(p=N-rq\) 素；互异时其 Hecke 权为 \(\lambda_\phi(r)\lambda_\phi(q)\)。即使固定 \(r\)，长轴 \(q\) 仍承受 \(q\) 与 \(N-rq\) 双重素性。三因子层再多一个真因子。BGLRM 命题 3.1–3.2 和定理 3.4 把因子分解或光滑性放在被移位前的一侧，Hecke 系数在移位后的另一侧；它们未提供真实各层分别趋零。只保留整个 Hecke 和的相消也容许若干层相互抵消。

比较序列可得到严格相反方向的校准。固定有平凡中心特征的非 CM 全纯新形式 \(\phi\)，例如一级的 \(\Delta_{\rm Ram}\)。取的 \(b_m=V(W)^{-1}{\bf1}_{(N-m,P(W))=1}\)，\(W=\exp((\log N)^\beta),\,0<\beta<1/2\)。对固定五次根粗度、每一个素数阶数 \(j\in\{1,2,3,4\}\) 及固定凸对数因子形状，分别有
\[
 \sum_{m\in J:\,P^-(m)>N^{1/5},\ \Omega(m)=j,\ {\rm shape}}
 b_m\lambda_\phi(m)=O_{\phi,D}(N/(\log N)^D)\qquad(D>0).               \tag{3}
\]
先剔除含大素数平方的 \(m\)，因子数固定且 \(V(W)^{-1}\ll L^\beta\)，费用 \(\ll N^{4/5}L^{O(1)}\)。固定其余 \(j-1\) 个排序素因子的乘积 \(t\)，以末素数 \(r\asymp R=N/t\gg N^{1/5}\) 求和，乘法权为 \(\lambda_\phi(t)\lambda_\phi(r)\)，其中 \(|\lambda_\phi(t)|\le 2^{j-1}\)。形状与径向窗在该轴截出区间。对 \(N-tr\) 的原有预筛按 \(K\asymp(\log L)^2\) 的 Bonferroni 展开；合模 \(e\le W^{K+1}=N^{o(1)}\)。排除 \(\ell\mid N\) 处的空禁类后，每个合模是关于 \(r\) 的一个既约进程。Jiang–Lü–Thorner–Wang 定理 1.1 在所有这些进程的绝对误差中给 \(O_{\phi,D}(RL^{-D})\)，**无主项**。对下一层绝对余项可用 \(|\lambda_\phi(r)|\le2\) 与普通 BV，费用由 \((C\log L)^K/K!\) 及任意次对数余项支付。最后 \(\sum_t 1/t=O(1)\)。JLTW 的常数依赖固定形式，不据此在这里变化导子。[JLTW 定理 1.1](<../../references/2023-jiang-lu-thorner-wang-prime-bv.md>) · [比较权和形状的移动截面](<反射窗口的比较序列.md>)

例如把 \(b_m\) 在五次根粗的四个层上分别乘 \(0,2,0,2\)，清掉所有 \(m\) 为素数的位置，所得比较权相对 \(b\) 的该 Hecke 总和改变量仍为任意次对数小。全域 \(b_m\lambda_\phi(m)\) 本身也有同一对数精度的零均值：预筛展开后对每个小模使用 ABL 推论 7.6 在光滑 \(m\) 窗估计（这些模与 \(Z\) 只花 \(N^{o(1)}\)），绝对尾以 \(\tau(m)\) 上包。对每个 \(e\le N^{o(1)}\)，双曲线分解给 \(\sum_{m\le N,\ e\mid N-m}\tau(m)\ll NL\tau(e)/e+\sqrt N\)，足以支付 Bonferroni 高层。故这个比较模型的全窗 Hecke 读数与真全窗的幂省界在任意预先固定的**对数精度**下相合。未从 (3) 得到模型有同一幂省，也没有由此构造能逐点配平所有非 CM 行的 0/1 填充。
