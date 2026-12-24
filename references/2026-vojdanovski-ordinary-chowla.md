# Vojdanovski（Hexagon:2612.02033v2）：全阶普通 Chowla 相关性审读

2026-12-15。核读 Vlado Vojdanovski，[Hexagon:2612.02033v2](https://hexagonmath.org/2612.02033)（2026-12-14，98 页 [PDF](https://hexagonmath.org/pdf/2612.02033v2)），*Ordinary Chowla correlations of all orders*。重点核查：是否形式化、实际依赖假设、主证明架构、高危承重步骤及对本地逐偶数二元哥德巴赫的适用性。本次核读了第 1–15、28–29、38–48、55–56、64–71、79–80、97–98 页，未逐行审完 98 页全文。

## 12 月 24 日补记

下文关于 Pouly 的状态限于当时的 v1。[12 月 20 日 v2](https://zenodo.org/records/25441937) 已订正定理 8.1 的尺度和截断，另报 Lean 接入。固定正斜率仿射式的量词没有改成逐目标反射。另见[反射逆定理的版本对照](2026-12-24-reflection-inverse.md)。

## 1. 形式化状态

- **未形式化。** 全文 98 页及 Hexagon 论文页均无任何 Lean / Isabelle / Coq 形式化声明，亦无附带代码仓库或机器检验日志（全文搜索 `lean` 仅命中两处 `Boolean cube`）。
- 同期顺着该文思路推广到修正 Elliott 猜想的 Brice Pouly，[Hexagon:2612.02133v1](https://hexagonmath.org/2612.02133)（2026-12-14，52 页，明确标注在 OpenAI 语言模型实质辅助下写作）同样无形式化。
- 作为对照，同期 Scott D. Hughes，[arXiv:2612.15815v1](https://arxiv.org/abs/2612.15815)（2026-12-09，45 页，*Two-point Chowla and multiplicative functions at shifted primes*）处理的是**两点**普通 Chowla 与移位素数（$O(x(\log x)^{-1+\eta})$ 与 $O(x(\log x)^{-1/2+\eta})$，沿用 Lü–Wang–Wu 行列式/放大器路线），并声称在显式列出的文献假设下给出 Lean 证明（本文未复现）。

## 2. 作者主张与真实假设边界

论文主张证明全阶普通（非对数平均）Chowla 猜想（Theorem 1，p. 1）：对任意固定 $k\ge 1$、$a_j>0$ 与两两不成比例的仿射型 $a_j n+b_j$ 及周期函数 $c$，
\[
 \sum_{1\le n\le x} c(n)\prod_{j=1}^k \lambda(a_j n+b_j) = o(x) \qquad (x\to\infty),
\]
且可将任意 $\lambda$ 换为 $\mu$ 的奇数正幂（并可并入偶次幂）。无收敛速率。

**注意：Theorem 1 并非完全无条件，它依赖 Dirichlet GRH。** 结构分为两半：
1. **正文 Theorem 2（pp. 1–39，无 $L$-函数零点假设）**：宣称证明“全阶普通 Chowla $\iff$ 对任意固定 $s\ge 2$ 有局部 Gowers 一致性 $\lim_{H\to\infty}\limsup_{x\to\infty}\frac{1}{x}\sum_{x\le n<2x}\|\lambda(n+\cdot)\|_{U^s[H]}=0$”，使用 GTZ 逆定理（`[5]`）与 Tao–Teräväinen 素数一致性（`[19]`）。
2. **附录 Appendix A，Theorem A.1（pp. 40–97，依赖 Dirichlet GRH）**：宣称对任意慢增长的 $H=H(X)\to\infty$（$H\le X$）证明上述局部 Gowers 一致性。其零点输入精确位于 **Section A.20（p. 70）**，调用 Dirichlet $L$-函数无右半平面零点（原文引 OpenAI 2026-12-11 预印本 `[12, Corollary 1.2]` 的 Dirichlet 情形）做 Mellin 移线至 $\Re z = 1/2 + 1/\log(bYQ)$，得到 $Q\ge(\log Y)^{B_0}$ 时 $|D_\psi(t)| = |\sum_{p\in[Q,2Q)}\psi(p)p^{it}| \ll \mathbf{1}_{\psi=\chi_0}\frac{N}{1+|t|} + N^{1-c/2}$。该输入本身落在本库 [Dirichlet GRH 五条定理](2026-dirichlet-grh.md) 覆盖的 Dirichlet 零点范围之内。

## 3. 有效性审读与四处高危未审承重墙

从已核读章节看，该稿架构严肃、技巧高度专业，并非民科文字：
- **已抽检且逻辑自洽的局部**：Section 1–2（pp. 8–14）中引入带时间坐标 $t=n/N$ 的普通极限律 $dM=(dt/t)d\mu_t$，使得膨胀算子精确满足 $(D_d)_*M=K_d(z)M$；Lemma 3（p. 9）借 $[Q,2Q)$ 除数后验对称性证明隐藏任意有限位不改变条件期望 $M_i$，且在 $t$-依赖律下仍精确成立；Section 2（pp. 10–13）在假设 Proposition 4 与 Proposition 5 的前提下，通过低熵字典 + Hoeffding 不等式消去 $K_p$ 耦合，逻辑闭环清晰。

但**目前不能将其当作已证实定理使用**，存在四处未经独立同行审验、且历史风险极高的核心承重墙：
1. **保原始零流形复杂度的素数算术级数逼近（Theorem A.10，pp. 55–63）**：Part A.I 的无限次尺度爬升（从任意慢增长 $H(X)\to\infty$ 爬到 $(\log\log X)^{12}$，Theorem A.2）完全依赖 Theorem A.10：将各素数算术级数 $b+pt$ 上独立选择的 cost-1 局部 nilsequence 加权平均后，能以 $e^{-r}$ 误差被**同一固定原始零流形与观测量列表**上的全局 cost-1 凸组合逼近（不涨流形与 Lipschitz 复杂度）。此处依赖核维数归纳与高阶 Gowers 逆定理交互，任何隐含常数或复杂度膨胀都会破坏无界迭代。
2. **高阶非交换 nilsequence 相角同步与微分方程排除（Part A.VI，Theorem A.16–A.17，pp. 79–97）**：将 Walsh（2023）/ Pilatte（2026）的一维相角同步构型法推广到任意维非交换过滤幂零群（归纳至一维交换子群、有理右因子公共分母清理、中心同余提升出实微分方程并由素数比值 Fourier 界导出矛盾）。篇幅近 20 页，最易在坏顶点删边密度、公共分母多项式界及跨层传递的量化指数上出现漏洞。
3. **普通极限律下的公共低熵恢复字典（Part I，Proposition 4，pp. 15–29）**：需构造跨整个素数段 $p\in[P,2P)$ 共用、滑动字典对数规模严格 $o(m_P)$ 的单一观测 $C_P$，经多层素数对区间迭代、熵极小化与复合/素数行顺序拟合完成，误差耦合链很长。
4. **未见公开独立复核或形式化**：作为 98 页宣称解决全阶普通 Chowla 的预印本，仅凭 v2 上传（2026-12-14）尚无社区逐行审稿报告或机器检验，本库应将其标记为**高关注但未验真**。

## 4. 与本地整数二元哥德巴赫的边界

即便 Theorem 1 与 Theorem A.1 最终全部通过严格审验，也**不能直接推进本地逐偶数 $1+1$**：
- 结论是对固定仿射型移位乘积的**全局平均** $\sum_{n\le x}\prod \lambda(a_j n+b_j)=o(x)$，且**无收敛速率**；
- 本地主战场需要的是**逐个固定偶数 $N$**、在**真素数支撑** $p<N$ 上对反射补数 $N-p$ 的带符号和或粗糙层控制（量级 $N/(\log N)^2$）。全局无速率 Chowla 既不给素数稀疏支撑上的抵消，也不区分单个偶数 $N$ 的极端偏离。
- 可借鉴的纯方法论线索仅有两处：Part A.I 中通过熵极小化 $\sum w_p H(Y_p|\omega)+\theta H(\omega)$ 解耦素数行交叠（Lemma A.4）以及 $A\mapsto A-\theta UC$ 的迭代降范数框架（§A.18）。
