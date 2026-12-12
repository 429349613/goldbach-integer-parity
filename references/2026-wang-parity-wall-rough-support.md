# "Where the twin-prime parity wall stands: the weakest target, multiplicative rigidity, and the limits of expansion on rough support"

Liang Wang

Zenodo 23766118 v1.0，2026-10-29，自存档预印本（未审），是 23736249 的续篇

https://zenodo.org/records/23766118

LaTeX 源 main.tex 第 1–306 行（摘要、§1、§2 刚性与弱目标、§3 文献位置、§4 粗糙轴），以及 §5–7 的定理标题；§5 条件定理与 §6 稀疏化证明未读

作者把“粗糙孪生对上 λλ≡−1”的极端构型称为 counterfeit，写作 \(\nu\omega\)，\(\omega=1-\lambda(n)\lambda(n+2)\)，满足筛公理。它就是仓库 ν 在孪生问题上的版本。论文的结论都是**定位**型：(i) 弱目标 \(\mathsf E(\eta)\) 是存在一个偶的 \(x^\eta\)-粗糙对。有限 \(\mathbb F_2\) 秩计算显示，核心上的极值完全积性函数只有 \(\chi_3,\chi_4\)（定理 rigidE，数值 X≤10⁶）。(ii) 多项式族给出的关系总和为零（定理 family，用 Hilbert 不可约），所以筛法存在性论证产生不了非零关系。(iii) 固定 z 时由 Tao 两点定理可得一半质量（命题 fixedz），z 慢增时用对角线论证（命题 slow）。(iv) 命题 distance 给出 \(\mathbb D(\lambda,\chi;[z,x])^2=\log(\log x/\log z)\)。【文献：原文源码】

**对 ν♯_k（Goldbach，单点 λ(N−p) 在粗糙移位素数上）**：没有排除机制。
1. 全文只讨论孪生两点 λλ，不含素数变量和固定和 N−p。作者自己也把它与“筛公理可满足的伪造测度”判为同一个对象（命题 noleverage，启发式）。
2. 命题 distance 在我们的参数下：z=N^{1/k} 时距离²=log k。k=o(log N) 时这个值有界或缓增，所以不能用“伪装距离”区分 λ 与特征。这说明 ν♯_k 落在作者所说 ρ→1 的“墙内”。【纸面梗概】
3. 表 4 的 Remark：u 有界时 λ 在粗糙数上的单点均值 m(u)≠0。这正是 ν♯_k 必须取 k→∞ 的原因（b-grind 的 c_k），也解释了为什么 Calzado 的粗糙限制 BV 能看见 ν（见 [Calzado 卡](<2026-calzado-weighted-sieve.md>)）。

旁证价值：独立给出“唯一剩余目标是单个偶粗对”“三条件（固定间隔、x^η 粗糙、Ω 奇偶）同时要求”。这与仓库塌缩 (f)（二元 Chowla/扭相关）一致。lit-rough 汇总
