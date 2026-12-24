# 怎样追踪前人工作和最新进展

每次发起新研究、接续攻关或重估现状时，先在[文献卡](references/README.md)找到旧基线。按[六站范围](references/watch.json)分别查四个核心来源 [arXiv](https://arxiv.org/search/)、[Hexagon Math](https://hexagonmath.org/search)、[Zenodo](https://zenodo.org/)、[研究台](https://www.goldbach.tech/)，以及两个社区来源 [公开讨论](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions)和 [GitHub](https://github.com/)。编号要包含平台与版本。讨论核到具体回复、编辑和撤回，仓库核到公开提交和发布版本。

按[分站接续说明](references/updates/README.md)记录。针对一条线索的查询用 `daily.py receipt`，完整窗口用 `increment.py record`。只有后者的连续成功区间计入日期进度。无法访问或未查全时写明缺口。以下有日期的历史记录只说明当时的核验范围。

## 检索和判断

| 检索目的 | 查什么 | 核对什么 |
|---|---|---|
| 前人怎么处理 | 沿引用逆查原论文、专著与已刊版本，查等价名字和相邻问题 | 精确对象、定理编号、证明所用假设 |
| 近一年有什么变化 | 各站按相关性与更新时间检索。优先查上次记录后新稿、修订和回帖，另查最近 12 个月 | 改进的是指数、常数、权重、模数范围还是量词 |
| 结论是否可靠 | 按标题、作者、编号查修正、撤稿、反例、公开评审及后续引用。查看平台版本史，交叉核对期刊、DOI 和可用的公开证明 | 勘误是否改变所用推理，代码验证覆盖了哪个定理、是否仍含假设 |

至少覆盖这三组意图。检索式从公开的数学对象构造，不把研究草案发给搜索引擎。站内检索受限时，补用 `site:arxiv.org` 和 `site:hexagonmath.org`，点击原站的版本页和全文。用 `Goldbach exceptional set`、`Chen theorem almost primes`、`prime producing sieves Type II`、`reflected Liouville correlation` 等词轮换，不能只搜 Goldbach。

记录日期、检索范围、平台编号与版本、定理或页码、读到的深度、假设、相比旧结果的增量及不适用之处。同题不同站点按作者、标题和定理交叉定位，保留各自版本链接。摘要只作线索，预印本注明作者主张。遇到撤稿保留警示，并检查依赖它的推导。无法核实的环节写明范围，不把搜索无命中当成新颖性证明。

新资料写进 `references/` 的专题卡；把影响的记录 ID、条件变化和复核日期写回卡片。重复检索时以正文版本及修订日期决定是否重新核对，一份旧的离线索引不能说明近期没有新结果。

## 2026-12-12 的示范核对

这是对若干相关路线的抽查。下列预印本仅核对所列位置，未逐行复验全文。

### 已形式化的基础输入

[RH 与 Dirichlet GRH 的五条定理](references/20261212-429349613-RH与狄利克雷GRH的Lean定理及引用范围.md)已核对研究台公告、社区说明和 MIT 公开核验记录。引用早期的条件定理时，核查哪些前提可由这五条提供，余下条件单独列出。

### 陈氏筛和素因子结构

- [陈景润 1973 年的工作](references/20261212-429349613-陈景润的大偶数一加二定理.md)是这里的历史基准。素数加一个至多有两个素因子的数，仍允许第二项是半素数。本次按已有书目及[陈景润论文目录](https://mathshistory.st-andrews.ac.uk/Extras/Chen_Jingrun_publications/)对照，未重读原证明。
- [Li–Liu，arXiv:2606.05224v2](https://arxiv.org/abs/2606.05224v2)，[第 2 页，定义 (1.6) 和定理 1.1](https://arxiv.org/pdf/2606.05224v2#page=2)。作者考虑 $N=p+rq$，其中 $p,q$ 是素数且 $r=1$ 或为满足 $r\le q^{0.9}$ 的素数。改进在两个因子的相对大小，仍需分离 $r=1$ 的贡献。
- [Aquila，Hexagon:2612.01170v1](https://hexagonmath.org/2612.01170v1)，2026-12-11，[第 1 页定理 1](https://hexagonmath.org/pdf/2612.01170v1#page=1)。作者给出 $p<N^{0.915}$ 的表示计数下界，补数平方自由，最多含两个素因子，每个至少为 $N^{0.093}$。这限制了素数所在区间和补数的小因子，仍允许补数有两个素因子。与上一项的约束不同，两份下界不能直接取交。关联 SV-12、SV-39。

### 其他常见迁移

- [Ford–Maynard，arXiv:2407.14368v1](https://arxiv.org/pdf/2407.14368v1#page=1)，引言及 Type I、II 输入。对照 SV-12 时要逐项写出权重、系数类和区间。某个参数域中的筛法结论不会自动给出固定 $N$ 的反射双线性估计。
- [Lichtman，arXiv:2611.28392v1](https://arxiv.org/pdf/2611.28392v1#page=2)，第 2 页定理 1.1 讨论 $\mu(n)\mu(n+1)$ 的和。对平移的抵消和对每个指定偶数 $N$ 反射的抵消使用不同的变量关系，后者还涉及素数支撑。
- [Pintz–Althöfer，arXiv:2610.15559v1](https://arxiv.org/pdf/2610.15559v1#page=2)，第 2 页定理 1 以固定无零半平面为输入，给出例外集 $E(X)\ll_\varepsilon X^{7/12+\varepsilon}$ 这一层推论。使用时需单列对无零区域的依赖。即使有该界，也容许稀疏例外。

### 撤稿核对

[arXiv:2611.09007 的版本页](https://arxiv.org/abs/2611.09007)显示 v2 于 2026-11-21 撤回。仅凭检索标题会得到错误印象。这里不把该稿用作证明依据。
