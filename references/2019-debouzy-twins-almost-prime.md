# Debouzy：固定移位 \(+2\) 与半素数因子的指数区间

**分布假设。** 写 \(\psi(y;d,2)=\sum_{n\le y,\ n\equiv 2\bmod d}\Lambda(n)\)。猜想 0.1 要求对每个固定 \(0<\delta<1\) 和 \(A>0\)，有
\[
 \sum_{\substack{d\le X^{1-\delta}\\(d,2)=1}}
 \max_{y\le X}\left|\psi(y;d,2)-\frac{y}{\varphi(d)}\right|
 \ll_{\delta,A}\frac{X}{(\log X)^A}.
\]
这里各个奇模数都只考察剩余类 \(2\bmod d\)。[猜想 0.1，式 (1)](<https://arxiv.org/pdf/1907.06393v1#page=1>)

**因子区间的结论。** 取应用所需的固定区间 \(0\le\beta<\gamma<1\)，记 \(S_2=\prod_{\ell>2,\ \ell\ {\rm prime}}\ell(\ell-2)/(\ell-1)^2\)。定理 0.2 在上述假设下给出
\[
 \sum_{2\le n\le X}\Lambda(n)\Lambda(n+2)
 +\frac{1}{\gamma-\beta}\sum_{2\le n\le X}\Lambda(n+2)
 \sum_{\substack{d_1d_2=n\\ n^\beta\le d_1\le n^\gamma}}
       \frac{\Lambda(d_1)\Lambda(d_2)}{\log n}
 =2S_2X+o_{\beta,\gamma}(X).
\]
内和按有序分解计数，区间约束施于第一因子 \(d_1\)。§2.4 用 Bernstein 多项式逼近因子指数上的连续函数，再从两侧逼近区间指标。定理 2.20 将式中每一处 \(\Lambda(t)\) 换成 \(\mathbf1_{t\ {\rm prime}}\log t\)，保留相同主项。[定理 0.2](<https://arxiv.org/pdf/1907.06393v1#page=1>) · [§2.4，式 (75)–(78)](<https://arxiv.org/pdf/1907.06393v1#page=42>) · [定理 2.20](<https://arxiv.org/pdf/1907.06393v1#page=55>)

**与固定反射中心的关系。** Debouzy 固定差 \(2\)，对全部 \(n\le X\) 累加；可借鉴的是从带权因子矩恢复指定指数区间的做法。对给定偶数 \(N\) 数中央窗内的 \(p+m=N\) 时，条件 \(d\mid m\) 将素数端限制在 \(p\equiv N\bmod d\)。相应的局部化须在同一 \(N\) 上估计中央区间内的素数前缀误差，并保留依赖 \(N\) 的奇异乘积。Ramaré 的一般渐近筛允许把中央窗指标同时放入真实序列和参考序列。[Ramaré 文献卡](<2010-ramare-bombieri-sieve.md>) · Ramaré，定理 1
