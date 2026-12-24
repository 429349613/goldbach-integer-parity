# 双侧合数权的小因子尾部，允许因子数随最小因子变化

2026-12-24。问题取自 [研究台讨论 #12979 第二部分](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/12979)。下文独立估计其中一部分绝对值尾项。没有使用帖中未核实的素数对恢复式。

**后续工作。** [全层尾界与半程权恢复式](../../studies/halfmark/README.md) 处理了本文截断以外的因子层。保留此文的固定层推导与精度作为对照。

固定大偶数 \(N\)，\(L=\log N\)，\(I=(N/3,2N/3)\)。记
\[
 \mathfrak S(N)=2\prod_{p>2}\left(1-\frac1{(p-1)^2}\right)
 \prod_{p>2,\ p\mid N}\frac{p-1}{p-2},\qquad B_I=\frac{\mathfrak S(N)N}{3L^2}.
\]
素数乘积一律只遍历素数。对平方自由且有正偶数个素因子的 \(m\) 取
\[
 C_N(m)=\frac1{2L}\sum_{d\mid m}\mu(d)|\log(m/d^2)| ,
\]
其余取零。设 \(n=N-m,\ j=\omega(m),\ k=\omega(n)\)，令 \(u=\log_N\min(P^-(m),P^-(n))\)。

**局部结论。** 任意固定整数 \(K_0\ge 4\)，\(0<z\le1/2\)，对每个充分大偶数都有
\[
 \frac1{B_I}\sum_{\substack{m\in I\cap\mathbb Z,\ u\le z\\
 j+k\le K_0+\lfloor\log(1/u)/20\rfloor}}
 |C_N(m)C_N(n)|\ll_{K_0}\sqrt z.
 \tag{1}
\]
对固定 \(j,k\le K\)，同一尾部有更精细的 \(O_K(z(1+\log(1/z))^{2K})\) 界。任一结论均允许两端共享素因子。这里 \(\log_N x=\log x/L\)，其余对数为自然对数。

## 1. 按最小素因子取差

配对 \(d\mid m/P^-(m)\) 和 \(dP^-(m)\)。系数反号，两个绝对值之差的模至多 \(2\log P^-(m)\)，故
\[
 |C_N(m)|\le 2^{j-1}\log_N P^-(m).
\]
分层 \(t<u\le2t,\ t=z2^{-i-1},\ i\ge0\)。记 \(\lambda=\log(1/t)\)，\(J=K_0+\lfloor\lambda/20\rfloor\)。该层 \(j+k\le J\)，乘积权至多 \(2^J\cdot 2t\)。非空层有 \(t\ge\log 2/(2L)\)，所以 \(J=O_{K_0}(1+\log L)\)。

## 2. 对同一反射边筛除剩余小因子

令 \(Y=N^{1/(40J)}\)，登记所有 \(p\le Y\) 且 \(p\mid mn\) 的不同素数之积 \(d\)。则 \(d\le N^{1/40}\)，\(\omega(d)\le J\)，其素因子全大于 \(N^t\)。模 \(d\) 只须考虑 \(m\equiv0,N\pmod p\) 逐素拼出的至多 \(2^{\omega(d)}\) 个类。公共素因子只记一次。对每个类，余下 \(p\le Y,\ p\nmid d\) 禁止
\(\nu(p)=1+{\bf1}_{p\nmid N}\) 个类。因 \(2\mid N\)，总有 \(\nu(p)<p\)。

这里给出所需上筛的细节以跟踪 \(J\)。令 \(P\) 为余下筛素数之积，\(g(p)=\nu(p)/p,\ h(p)=g(p)/(1-g(p))\)，在平方自由数上乘性延拓，\(R=N^{1/8}\)，\(G=\sum_{r\mid P,r\le R}h(r)\)。给 \(a\mid P,\ a\le R\) 取
\[
 \rho_a=\frac{\mu(a)}{G}\prod_{p\mid a}(1-g(p))^{-1}
         \sum_{\substack{s\mid P,\ s\le R/a\\(s,a)=1}} h(s).
\]
有 \(\rho_1=1,\ |\rho_a|\le1\)，后者由把每个 \(s\) 与 \(a\) 的各个因子相乘再与 \(G\) 比较。平方展开 \((\sum_{a\mid mn}\rho_a)^2\) 给上界。二次型主项为
\[
 \sum_{a,b}\rho_a\rho_b g([a,b])
 =\sum_{r\mid P,\ r\le R}\frac1{h(r)}
       \left(\sum_{r\mid a}\rho_a g(a)\right)^2
 =1/G.
\]
第一步用 \(1/g((a,b))=\sum_{r\mid(a,b)}1/h(r)\)，第二步由反演得内和 \(\mu(r)h(r)/G\)。每类余项至多 \(O(\sum_{a,b\le R}2^{\omega([a,b])})=O(R^2\log^2 R)\)，由 \(2^{\omega(a)}\le\tau(a)\) 即得。

对各 \(p\mid P\) 以概率 \(g(p)\) 独立选取，所得积 \(r\) 的分布与 \(h(r)\) 成正比。由 Mertens 公式，\(\mathbb E\log r\le 2\log Y+O(1)<(\log R)/2\) 一致成立，故 \(G\ge\frac12\prod_{p\mid P}(1-g(p))^{-1}\)。补回删去的 \(p\mid d\) 至多损失 \(3^J\)。比较 \(\prod_{p\le Y}(1-\nu(p)/p)\) 和 \(\prod_{p\le Y}(1-1/p)^2\)，对 \(p\mid N\) 取合并后的局部因子，其余奇素数的比值为 \(1-1/(p-1)^2\)，于是每个类的计数至多
\[
 \ll\frac{N\mathfrak S(N)}{d L^2}3^J J^2+R^2\log^2 R .
\]
奇异级数的截断尾部在上界方向只需补一个绝对常数。所有类的加权余项至多 \(O(t\,4^J N^{11/40} L^2)\)，除以 \(B_I\) 后为 \(O_{K_0}(t)\)。

## 3. 均匀加总

由 Mertens，\(\sum_{N^t<p\le Y}1/p\le\lambda+O(1)\)，当 \(N^t<2\) 仍成立。依不同素因子展开并舍去互异限制，归一主项至多
\[
 \ll t\,12^J J^2 \sum_{i\le J}\frac{(2\lambda)^i}{i!}.
\]
把 \(2\lambda+C\) 代入有限指数和至多多付 \(e^C\)。固定层数时改用 \(J=2K\) 便给第二个结论。对于 (1)，先分离 \(K_0\) 个额外标签。由指数级数的卷积，截到 \(K_0+l\) 的和不超过分别截到 \(K_0,l\) 的两和之积。取 \(l=\lfloor\lambda/20\rfloor\)。若 \(l\ge1\)，则
\[
 12^l\sum_{i\le l}(2\lambda)^i/i!\le(l+1)(24e\lambda/l)^l
 \le(l+1)\exp(\lambda\log(480e)/20).
\]
若 \(l=0\) 左端为 1。因 \(\log(480e)/20<1/2\)，连同依赖 \(K_0\) 的固定次多项式在内，每层为 \(O_{K_0}(t^{1/2})\)。几何求和得 (1)。

**剩余问题。** \(j+k>K_0+\lfloor\log(1/u)/20\rfloor\) 时，上面的 \(2^{j+k}\) 成本未付。不能在 (1) 中无界增大 \(K_0\)。即使证明完整尾界，还需要独立核实恢复式并给出带符号合数配对的严格正下界。[复算](../../tools/forum_checks.py) 只验有限代数，含局部因子、筛权平方和及最小因子差分。
