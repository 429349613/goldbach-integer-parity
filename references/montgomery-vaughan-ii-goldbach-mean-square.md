# "Multiplicative Number Theory II: Primes and Sieves, §18.2–18.3"

Hugh L. Montgomery, Robert C. Vaughan

作者网站公开书稿

https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf

已读原文定理 18.4、18.7、引理 18.12 和式 (18.31)–(18.33)

## 原文范围

定理 18.4 对普通 \(\psi_2(n)=\sum_{m<n}\Lambda(m)\Lambda(n-m)\) 证明 \(\sum_{n\le X}|\psi_2(n)-\mathfrak S_2(n)n|^2\ll_A X^3(\log X)^{-A}\)。定理 18.7 加上 Dirichlet GRH，把右侧换为 \(X^{5/2}(\log X)^5\)。两条均对目标整数取平方平均。[定理 18.4](<https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf#page=131>) · [定理 18.7](<https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf#page=138>)

引理 18.12 在 GRH 下给出每个模 \(q\) 特征的加法扭转前缀误差 \(\ll(\sqrt X+X\sqrt{|\beta|})\log^2(2qX)\)。式 (18.32) 通过 Gauss 和把主特征项变为 \(\mu(q)V(\beta)/\varphi(q)\)，其中 \(V\) 是整数几何和。这个可变上限的引理允许对复值光滑权作分部求和，适用于分别处理和式与差式。[引理 18.12](<https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf#page=142>) · [式 (18.32)](<https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf#page=144>)

## 应用

原题库的 \(b(m/N)\) 需要另行做 Mellin 分离，并核对 \(N-m\) 与 \(N+m\) 在两种实际支撑上具有相同积分。文献证据为作者公开书稿原文。对该冻结权的估计为另列的条件纸面推论。加权证明

固定因子带的密度一比较另用作者讲义第 17.2 节定理 17.1。在有理逼近分母远离两端时，三个项均允许任意固定对数节省。中央区间真素数指示通过去素数幂和分部求和取得同样结论。[定理 17.1 原文](<https://personal.science.psu.edu/rcv4/571s25/montgomery-vaughanII.pdf#page=77>)
