# 置换类型中可同时保留的标记统计

本节只处理类型模型及其与整数的代数对照。

## 原目标与下界的单位

逐个充分大偶数 \(N\)，\(I=(N/3,2N/3)\)，\(L=\log N\)，
\([f,g]=\sum_{m\in I\cap\mathbb Z} f(m)g(N-m)\)，
\(B_I=\mathfrak S(N)N/(3L^2)\)。有序、全窗、保留中点一次，公共因子不预删。源为双端全整数，含 \(P\) 的位置才限制为真素数，未预选成功对。记
\[
 U(x)=\frac{\mu^2(x)}{L}\sum_{d\mid x}\mu(d)(\tfrac12\log x-\log d)_+,\quad
 Z=\mu U,\quad P(x)=1_{\mathbb P}(x)\log x/L=U-Z .
\]
同一 \(N\) 下 \([P,P]=[P,U]+[U,P]-[U,U]+[Z,Z]\)。沿用 SV-57 书面结果的口径，前三个括号各为 \(B_I+o(B_I)\)。单位权有序对数与 \([P,P]\) 差 \(o(B_I)\)，正性本身等价。主尺度正比例下界还缺 \([Z,Z]/B_I\ge-1+\epsilon\) 的统一正余量。只证存在时，超过前三项给出的**精确**抵消阈值即可。以下以 1 对应 \(B_I\)，检验双侧观测在宽松类型模型中能否排除极小值。

## 模型、精确盲区与系数

令 \(n\ge3\)，\(c=(c_i)\) 为 \(S_n\) 的循环计数，\(\sum i c_i=n\)，\(z_c=\prod i^{c_i}c_i!\)。均匀置换的类型概率为 \(1/z_c\)，用质量 \(\lambda(c)=n/z_c\) 与 \(\langle f\rangle=n\mathbb E_n f\)。双端记 \([f,g]_W=\sum_{c,b}\lambda(c)\lambda(b)W(c,b)f(c)g(b)\)。基线 \(W=1\)，总质量 \(n^2\)。模型里的 \(P\) 是单圈单位指标，\(\langle P\rangle=1\)。这不是整数的真反射支撑。

循环子多集 \(a\) 的长度为 \(|a|=\sum i a_i\)，\(M_a(c)=\prod_i {c_i\choose a_i}\)，\(s_a=(-1)^{\sum a_i}\)，\(s=s_c\)。标记计重，同长度的不同圈可以分别选。记
\[
 Q_d(c)=\sum_{|a|=d}s_a M_a(c),\qquad
 \sum_d Q_d(c)t^d=\prod_i(1-t^i)^{c_i},\qquad sQ_d=Q_{n-d}.
\]
配对互补标记并在 1 处求导，得
\[
 U=\sum_{d<n/2}(\tfrac12-d/n)Q_d,\quad Z=sU,\quad
 (1-s)U=-\sum_d(d/n)Q_d=P .
\]
中点项系数零。由 \(\mathbb E_m s=[t^m]\exp(-\sum_{j\ge1}t^j/j)=[t^m] (1-t)\)，有 \(\mathbb E_n Q_d=1,-1,0\) 分别对应 \(d=0,1,\ge2\)。故 \(\langle U\rangle=1\)，\(\langle Z\rangle=0\)。

取循环计数实多项式 \(F\)，变量 \(c_i\) 权重 \(i\)，加权次数 \(\le D\le n-2\)，\(|F|\le1\)，单圈处为 1。写 \(h=sF\)，\(W=1-h\otimes h\)。任意 \(G\) 有严格的取圈公式
\[
 \mathbb E_n M_a(c)G(c)=z_a^{-1}\mathbb E_{n-|a|}G(a+c').
\]
把 \(F(a+c')\) 展成 \(\sum_{|k|\le D}b_k(a)M_k(c')\)，得到两种行的完整响应
\[
 u_a=\langle h M_a\rangle
 =\frac{n s_a}{z_a}\sum_{|k|\le\min(D,n-|a|)}
       \frac{b_k(a)s_k}{z_k}[t^{n-|a|-|k|}] (1-t),
 \qquad
 v_a=\langle h sM_a\rangle=\frac n{z_a}\mathbb E_{n-|a|} F(a+c').
\]
尤其 \(u_a=0\) 对 \(|a|\le n-D-2\) 全部成立。剩余 1 并不消去。未乘 \(F\) 时取 \(F=1\)、标一枚长 \(n-1\) 的圈即得 \(u_a=n/(n-1)\)。更一般地，若 \(F\) 只有 \(c_1\) 且恰为 \(D\) 次，标一枚长 \(n-D-1>1\) 的圈，展开式最高项的剩余为 1，其余均消去，故这条通用界不能多放一个单位。

任取两张**独立任意联合系数表** \(\alpha_{ab},\beta_{ab}\)，允许复数、依赖两边被标记的完整子类型。普通联合行及双侧带号联合行相对基线的差分别精确等于
\[
 -\sum_{a,b}\alpha_{ab}u_a u_b,\qquad
 -\sum_{a,b}\beta_{ab}v_a v_b .
\]
混合行换成 \(u_av_b\) 或 \(v_au_b\) 即可。等式无需将系数拆成秩一。任意两张表若相乘，先按实际并集重排标记，重叠按 \({r\choose i}{r\choose j}=\sum_k {r\choose k}{k\choose i}{i\choose i+j-k}\) 逐圈长合并，符号指数按模 2 相加，再用同一判据。单张表各自短不保证乘积也短。对每个基行，只要有一端是普通标记且长度 \(\le n-D-2\)，另一端甚至允许取整个类型的任意函数。系数若读到被保护端的未标记余部，短标记正交不再自动成立。双侧都另乘 \(s\) 时，不能笼统套用此盲区。

因此 \(\langle h\rangle=0\)，边际与总量保持，\(0\le W\le2\)，单圈对权恰为零。若 \(\lceil n/2\rceil-1\le n-D-2\)，则 \(\langle Uh\rangle=0,\ \langle Ph\rangle=-1,\ \langle Zh\rangle=1\)。从而
\[
 [U,U]_W=[P,U]_W=[U,P]_W=1,\qquad [P,P]_W=0,\qquad [Z,Z]_W=-1 .
\]
反过来任何非负耦合若满足这三个主项，必有 \([Z,Z]\ge-1\)。此下界取到，重优化后仍是 \(-1\)。以 \(1-\tau h\otimes h\)，\(-1\le\tau\le1\)，可实现 \([P,P]=1-\tau\) 的整个 \([0,2]\) 区间。对保留的每项基线容许非负半径也仍然容许零目标。普通行盲区不包含任意双侧带号标记，也不包含按目标强制的整数加法支撑。

## 任意正比例余量的集中构造

对任意 \(0<\delta\le1\)，取 \(T=\lfloor\delta^2 n/16384\rfloor\ge24\)。若余量参数大于 1 可以先取 1。以下门槛对每个固定 \(\delta>0\) 都最终满足，也明确了 \(\delta\) 随 \(n\) 变化时的条件。无需假设固定的最小正比例。

令 \(b_j=T2^{-j}\)，取 \(j\ge0,\ b_j\ge1\)，带 \(B_j=(b_j/2,b_j]\cap\mathbb N\)，\(K_j=\sum_{i\in B_j} c_i\)，\(M_j=\lfloor n/\min B_j\rfloor\ge2\)。令 \(\mathcal T_d\) 为第一类 Chebyshev 多项式，取
\[
 d_j=\Big\lceil \tfrac{(j+3)\log 2}{4}\sqrt{M_j}\Big\rceil,\quad
 R_j(k)=\left[
 \frac{\mathcal T_{d_j}((M_j+1-2k)/(M_j-1))}
      {\mathcal T_{d_j}((M_j+1)/(M_j-1))}\right]^2,\qquad
 X=\prod_j R_j(K_j).
\]
有 \(R_j(0)=1\)，当 \(1\le k\le M_j\) 时 \(0\le R_j(k)\le4e^{-4d_j/\sqrt{M_j}}\le\epsilon_j=2^{-j-1}\)。这里用 \(\operatorname{arcosh}((M+1)/(M-1))=2\operatorname{artanh}(1/\sqrt M)\ge2/\sqrt M\)。单圈处 \(X=1\)。加权次数满足
\[
 D\le2\sum_j b_j d_j
 \le 2\sqrt{2nT}\sum_{j\ge0}2^{-j/2}(1+(j+3)\log(2)/4)
 <32\sqrt{nT}\le\delta n/4 .
\]
因此全部长度 \(\le(1-2\delta)n\) 的普通标记都在精确盲区，实际可用上限为 \(n-D-2\)。半程普通行也在内。

**集中不需要独立 Poisson 假设。** 令 \(w(c)=\prod_j\epsilon_j^{1_{K_j>0}}\)，故 \(0\le X\le w\)。仅用长度 \(\le T\) 的圈定义 \(g_r=\sum_{|c|=r}w(c)/z_c\)，其中求和限于这些圈。则
\[
 \sum_{r\ge0}g_r=\prod_j(1+\epsilon_j(e^{H_j}-1))\le e^{e-1}<6,
 \qquad H_j=\sum_{i\in B_j}i^{-1}\le1 .
\]
从 \(r g_r\) 删除一个带标号的点所在的圈，添圈不增 \(w\)，故 \(r g_r\le\sum_{i\le\min(r,T)}g_{r-i}<6\)。全由短圈组成的边界项 \(g_n\) 因而 \(\le6/n\)。另记 \(p_k\) 为 \(S_k\) 无长度 \(\le T\) 的圈的概率，\(p_0=1\)，\(p_k=0\) 当 \(1\le k\le T\)，且 \(kp_k=\sum_{i=T+1}^kp_{k-i}\) 给出 \(p_k\le1/(T+1)\) 对所有 \(k>0\) 成立。故
\[
 a=\mathbb E_n X\le\sum_{r=0}^n g_r p_{n-r}\le 6/n+6/(T+1)\le12/(T+1)<1/2 .
\]
置 \(F=(X-a)/(1-a)\)，则 \(-1\le F\le1\)，单圈仍为 1，\(\mathbb E_n F=0\)，\(\mathbb E_n|F|\le2a\)（将 \(|X-a|\) 以上端点弦线控制）。于是 \(v_\varnothing=0\)，裸符号对任意另一端函数的全部读数不变，包括 \([s,s]\) 和 \([P,s]\)。概率尺度的全变差为
\[
 \tfrac12(\mathbb E_n |F|)^2\le288/(T+1)^2 .
\]
乘 \(n^2\) 回到主项单位后为 \(O(\delta^{-4})\)，不能写成 \(o(1)\)。任何固定边际的零单圈对耦合，相对基线在单圈与其补集构成的四格上分别改变 \(-1,+1,+1,-1\)，主项单位的全变差至少 2。上面的 \(n^{-2}\) 概率阶对固定 \(\delta\) 最优。小 \(n\) 或 \(\delta^2 n\) 未过门槛时，\(F=1\) 仍给普通盲区和极小值，不由此声称同时保持裸符号与集中。下面还给出要求盲区到 \(n-2\) 时的精确冲突。

## 一项能检测全部这些扰动的双侧统计

有一个比对固定 \(h\) 测 \([h,h]\) 更统一的检验。对 \(r=D+1\le n-2\)，置
\[
 T_r=s\sum_{d=1}^r(d/n)Q_d,\qquad
 V_r=\sum_{k=0}^{n-r-1}(1-k/n)Q_k .
\]
按互补子集精确分拆
\[
 P=V_r+T_r .
\]
所有 \(V_r\) 项的长度都在普通盲区，\(\langle V_r\rangle=1\)，\(\langle T_r\rangle=0\)。于是 \(\langle hT_r\rangle=-1\)，\([T_r,T_r]_W=-1\)，基线为 0。这个检验不含裸符号项，且不必预知 \(F\) 的系数。若已有全部所述普通短行对任意另一端的联合读数，则**任何**可行耦合均满足
\[
 [P,P]=[P,V_r]+[V_r,P]-[V_r,V_r]+[T_r,T_r]=1+[T_r,T_r].
\]
故相对于该强观测族，零条新增观测不够，一条双侧有号观测即识别目标。若前三项相对 1 的误差上界分别为 \(e_1,e_2,e_3\)，充分余量为 \([T_r,T_r]>-1+e_1+e_2+e_3\)。只对固定扰动检验时，任一矩阵 \(K\) 的响应为 \(-\sum \lambda(c)\lambda(b)K(c,b)h(c)h(b)\)，须非零且超过容差。单独杀掉一个 \(h\) 不能推断一般耦合的正性。

再看双侧有号非空标记的**聚合方式**。有 \(\langle hsQ_d\rangle=\langle hQ_{n-d}\rangle=0\) 对 \(d>D+1\) 全部成立。故按两端总长度任意联合加权的 \(sQ_d\otimes sQ_e\)，只在 \(d,e\le D+1\) 能改变读数。中心化后 \(d=0\) 或 \(e=0\) 也不改变。即使所有其余聚合行精确匹配，\([Z,Z]\) 在两端均非空的小长度角仍完整损失 1。若改为依赖标记内部各圈构成的任意系数，必须回到 \(v_a v_b\)，不能把总长度消去逐项套用。例如有一端标记避开所有 \(F\) 所读的圈长且 \(|a|\le n-D\)，则 \(v_a=0\)，因为 \(\mathbb E_{n-|a|}F=\mathbb E_nF\) 由取圈公式逐项成立。若标记碰到了这些圈长，一般没有这层消去。

**端点校正与裸符号反测。** 利用 \(\sum Q_d=0\) 将线性系数整体平移 \(r/n\)，另有
\[
 P=A_r-H_r,\qquad
 A_r=\sum_{k<n-r}\frac{n-r-k}{n}Q_k,\qquad
 H_r=s\sum_{d<r}\frac{r-d}{n}Q_d .
\]
在相同强观测下 \([P,P]=1+[H_r,H_r]\)，只需有号标记到 \(r-1\)，代价是允许裸符号项。若连裸符号对任意另一端的读数都已保持，则 \(H_r\) 中 \(d=0\) 可直接删掉。特别当普通行精确保持至 \(n-2\)、另一端任意时，令 \(r=1\)，强制
\[
 [P,P]=1+[s,s]/n^2 .
\]
故此时额外保持裸符号双相关 0 就排除了**一切**零单圈对耦合。不能无条件把“每个固定正比例余量”加强为“只剩两个点，仍同时保持裸符号”。

## 可搬到整数的等式与首次失效处

固定 \(0<\theta<1/2\)，对 \(x\in I\) 令
\[
 V_\theta(x)=\frac{\mu^2(x)}L\sum_{\substack{d\mid x\\d<x^{1-\theta}}}\mu(d)\log(x/d),
 \qquad
 T_\theta(x)=\frac{\mu(x)}L\sum_{\substack{e\mid x\\e\le x^\theta}}\mu(e)\log e .
\]
平方自由时取互补除数，非平方自由时两边皆零，故 \(P=V_\theta+T_\theta\) 精确成立，等号端点给 \(T_\theta\)。逐个 \(N\) 恒有
\[
 [P,P]=[P,V_\theta]+[V_\theta,P]-[V_\theta,V_\theta]+[T_\theta,T_\theta].
\]
相应的平移版为 \(P=U_{1-\theta}-\mu U_\theta\)，此处 \(U_t(x)=\mu^2(x)\sum_{d\mid x}\mu(d)(t\log x-\log d)_+/L\)。取 \(\theta=1/2\) 恰好回到半程原式。若 \(\theta<1/2\)，\(V_\theta\) 与 \(U_{1-\theta}\) 的除数上限都超过半程。SV-57 没有交付上式前三项各为 \(B_I+o(B_I)\) 或其所需联合下界。即使假定这些主项，最后一项的统一下界仍待证。整数真实支撑要求 \(x+y=N\)，含逐对 CRT、素幂、共同因子、端点、素源及权帽，不能按 \(1-h\otimes h\) 在所有类型对间随意重配。单端余因子的 PNT 消去不能推出固定反射上的乘积分解，也不能支付任意联合系数重排后的全部误差。这里没有将模型的实际检测阈值移植为整数定理。
