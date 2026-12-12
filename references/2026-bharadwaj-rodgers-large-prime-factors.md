# Bharadwaj–Rodgers：分布良好序列的大素因子

Abhishek Bharadwaj、Brad Rodgers，*Large prime factors of well-distributed sequences*，arXiv:2402.11884，发表于 *Canadian Mathematical Bulletin*，2026 年 4 月 17 日在线刊出。已核期刊原文的条件 (A)–(C)、命题 2、定理 7、引理 8 和定理 11。[期刊原文](<https://doi.org/10.4153/S0008439526101982>) · [作者预印本](<https://arxiv.org/abs/2402.11884>)

**分布条件。** 对一条非负序列 \(a_n\)，令 \(A(x)=\sum_{n\le x}a_n\)，\(A_d(x)=\sum_{n\le x,\ d\mid n}a_n\)。原文要求 \(A(x)=x^{\alpha+o(1)}\)，且对每个固定 \(c<\vartheta,\ B>0\)，有 \(\sum_{d\le x^c}|A_d(x)-g(d)A(x)|\ll_{c,B}A(x)/\log^B x\)。乘法密度还须满足 \(\sum_{p\le x}g(p)\log p=\log x+O(1)\)、\(g(d)\ll C^{\Omega(d)}/d\)，并另有一条对所有 \(d\le x\) 的同余上界。文中 \(\sigma\) 可取至 \(\min(\alpha,\vartheta)\)。命题 2 取**固定**整数平移 \(p-a\)，从 BV 得到 \(\sigma=1/2\)（对非零 \(a\)）。[期刊原文 §1.2](<https://doi.org/10.4153/S0008439526101982>)

**与固定反射行的区别。** 给定大偶数 \(N\)，令 \(r\asymp N^{0.47}\) 为素数，\(p=N-ru\) 为中央窗中的真素数。要在同一行考察 \(e\mid u\)，须在模 \(re\) 的剩余类 \(N\) 上数 \(p\)。普通 BV 在对 \(r\) 取平均后提供 \(e\le N^{0.03-\varepsilon}\)，相对 \(u\asymp N^{0.53}\) 的水平至多可逼近 \(3/53\)。例外 \(r\) 的控制来自该平均；命题 2 的固定平移也没有给这族随 \(N,r\) 变化的行提供一致常数。即使另证引理 8 所需的一致性，单一素因子占比 \(1\) 仍在上述测试支撑以外。已有真实素数行下筛给出了小素因子被排除的余因子；严格的五次根粗度与余因子本身为素数均需要另一个输入。[短行的筛限与真实素端](<../notes/sieve/同一复合长商上的真素数多角碰撞.md>)

**检验原公理能否检测素数。** 取 \(a_n=1+\lambda(n)\)，其中 \(\lambda\) 为 Liouville 函数。此序列在每枚素数上为零。完全乘法性给
\[
 A_d(x)=\lfloor x/d\rfloor+\lambda(d)\sum_{m\le x/d}\lambda(m).
\]
经典零点自由区给 \(\sum_{m\le y}\lambda(m)\ll_B y/\log^B(2y)\)。任给固定 \(c<1\)，将上式对 \(d\le x^c\) 求和即可用 \(g(d)=1/d\) 满足任意对数精度的分布条件。\(A(x)\sim x,\ 0\le a_n\le2\) 给出指数和同余上界，素数的 Mertens 公式给出密度条件。因此这条完全没有素数质量的序列也满足定理 7 的全部条件。它检验的是该论文的分布公理；固定反射行还包含 \(N-ru\) 的真实素性。
