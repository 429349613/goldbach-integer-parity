# 反射、带号合数与函数域半程权的先例对照

2026-12-24，按逐个指定充分大偶数、中央开三分之一、有序素数对比较。以下是选题记录和原文核对，不作首创判断。研究判断由“先攻反射协方差”改为“先检验半程除数权的单侧相消”。原因是反射分解已有直接先例，函数域的短标记则能与一份具体的整数合数权对齐。

本轮推导见[半程除数权与双侧合数恢复](../studies/halfmark/README.md)。

## 反射与零点相关

- Languasco–Perelli，[A pair correlation hypothesis and the exceptional set in Goldbach’s problem](https://www.research.unipd.it/bitstream/11577/122141/1/%5B3%5D.pdf#page=2)，1996，pp. 350–351，(4)、(5)、定理 2–3。已有同模跨特征、高斯和加权的零点相关。注意 GRH 以外的相关假设和例外集量词。
- Pintz，[arXiv:1804.05561v1](https://arxiv.org/pdf/1804.05561v1#page=17)，定理 1 与 (6.5)。在固定目标上先按同分母合并分子，保留目标相位，得到两特征的广义 Ramanujan 和。定理所取 \(P_0\le X^{4/9-\varepsilon}\)，且要选择主弧参数，不能当作全部临界分母都已支付。
- [讨论 #4351](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/4351#discussioncomment-19985601) 给出块质量与反射协方差的差分恒等式。[Catigeart 在 #7367 的投影](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7367#discussioncomment-20227293)在特殊目标 \(2k^6\) 上已明确使用反射对称与反对称能量差。[同帖模类计算](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7367#discussioncomment-20242981)还提示，完整网格上许多模数的负相关可能只是同一个计数的重复表达。把 \(Jf(a)=f(N-a)\) 作用在完整余类空间，零延拓后有 \(\langle E,JE\rangle=\|(E+JE)/2\|^2-\|(E-JE)/2\|^2\)。已知总能量并不控制差值。
- [Li–Liu 2612.01076v1](https://hexagonmath.org/pdf/2612.01076v1#page=6)，定理 1.2，在指定 GRH 前提下逐目标给出加权渐近与谱二次型的等价。[Zhou 等 2612.01454v1](https://hexagonmath.org/pdf/2612.01454v1#page=5) 引理 2.1 给全分子去主项光滑平方积分。取 \(\Delta=1/(h\sqrt Y)\)，每模付 \(O(\sqrt Y\log^2Y)\)，加至 \(\sqrt Y/\log^3Y\) 付 \(O(Y/\log Y)\)，加至 \(\sqrt Y\) 只能直接得 \(O(Y\log^2Y)\)。两文问题和系数不同。带积分相位、主项交叉项和不完整分子不能用零偏移的协方差代替。
- 本地[缩阶分母带](../notes/sieve/同一偶数的两项单边均值与缩阶分母带.md)里有一端是三素因子列。有限样本拟合与逐偶数谱界分开。上述先例已经足以排除“保留反射相位本身是新方法”这一判断。

## 双侧合数与短除数

1. [Goldston–Yıldırım III](https://arxiv.org/pdf/math/0209102#page=4) 定理 2.1 的非零移位截断相关有 \(O(R^2)\) 取整成本。\(R=\sqrt N\) 时达到主尺度，先退到 \(\sqrt N/\log^{10} N\) 可使其变小。本次对反射、可变 \(N\) 和短子窗直接从 CRT 重算，未把混合相关的小移位结论套给 \(N-p\)。
2. [#8265 第四节](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8265) 曾讨论另一种合数权恢复。其参数和支撑不等于本次对象，未核其完整 Lean 工程。[#12979 第二部分](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/12979) 明确提出平方自由偶层的带号配对恢复和小因子尾界。本次采用该帖的权和窗口，恢复式的提出归原帖。
3. [研究台双侧粗合数题](https://www.goldbach.tech/api/v1/tasks/L-goldbach-rough-two-sided-composite-recovery) 当日主站 proved，AI4S resolved。[固定源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ae08760b13a07afc0f434c5f0a858f4a1fb72867/lean/Conjectures/Goldbach/RoughTwoSidedCompositeRecovery.lean) 的入口显式依赖 Bound、Level、Leak、Transfer，且使用不同权。只核原始题面和源码，未重放。
4. [Wakid 2612.04274v1](https://hexagonmath.org/pdf/2612.04274v1#page=9)，第 4 节和引理 5.1。本文借用其小光滑块、Rankin 权及频带乘积方法。原文在另一端是真素数时筛 \(v(N-auv)\)。本次另一端也有除数展开，重点是同时处理四个粗糙变量、共同因子、移动截点与最小因子标记。证明另用 [Iwaniec–Kowalski 推论 11.12](https://people.math.ethz.ch/~kowalski/ik-ant-exp-sums.pdf#page=14) 和 [Vaughan 讲义第 3 页](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=3)。
5. 本地主仓已有[两截点补偿权](../notes/spectral/真素数前缀的双侧合数余项与三素因子负质量.md)、[有界层删除](../notes/spectral/固定因子数的互补除数消去与冻结近段.md)及 [SV-56](../notes/sieve/composite-tail.md)。前两者针对另一组权与主项，后者同权但限制两端总因子数。

## 函数域的可迁移部分

Du–Shen–Wang，[联合预印本 v2](https://hexagonmath.org/pdf/2612.03481v2) 与 [固定源码](https://github.com/OurGoldbachProofs/finite-field-twin-primes-goldbach/blob/ccb4f4160929102332f1be715db558f71ec56f77/papers/main.tex#L278-L297)。主定理与辅助论证的形式化范围按[仓库说明](https://github.com/OurGoldbachProofs/finite-field-twin-primes-goldbach/tree/ccb4f4160929102332f1be715db558f71ec56f77)分别理解。

- 把归一次数换成 \(\log p/\log m\)，在平方自由支撑把标记子集与互补子集配对。乘以 \(\log m/\log N\) 后，半程权的 \(1-\mu\) 分量就是加权素数，\(1+\mu\) 分量就是上述偶层合数权。重复因子必须按所研究的权另算。
- [引理 6.5](https://github.com/OurGoldbachProofs/finite-field-twin-primes-goldbach/blob/ccb4f4160929102332f1be715db558f71ec56f77/papers/main.tex#L2036-L2058) 的剥离式也成立于整数。若 \(m=qr\)，\(q\) 素且 \(r\le D<\sqrt m\)，不超过 \(D\) 的除数恰是 \(r\) 的除数，故 \(-\sum_{d\mid m,d\le D}(\mu*\mu)(d)=-\mu(r)=\mu(m)\)。这里不用平方自由。其余因子区间仍需估计。
- [命题 2.3](https://github.com/OurGoldbachProofs/finite-field-twin-primes-goldbach/blob/ccb4f4160929102332f1be715db558f71ec56f77/papers/main.tex#L393-L411) 的关键是带行、相位与外权限制的单侧消去和空标记分支的双侧输入。其 \(b_1(A,J)\) 不允许依赖 \(E\)。整数工作仅尝试一组显式标记合并后的和，未得到任意行集与最大频率的一致估计。
- 定理 6.2 依赖固定次数型和乘性有界权。定理 6.8 的 \(10217/19551\) 是参数区域面积比。注 6.10 说明残区仍有零双素模型。整数可用 \(\Lambda=\mu*\log\) 与多面体分割，Cartier、Pellet、无进位子空间正交和函数域谱界都需要独立替代。

## 检索记录

2026-12-24 另查 arXiv 的 Goldbach、truncated divisor sums、parity、Kloosterman 关键词及上述原文。Atom 服务遇 429 和超时，改用 arXiv 搜索页与论文直链。Hexagon Math 按 Goldbach 和原题名核至 Wakid v1，Zenodo 按标题 Goldbach 与 Möbius、parity 交叉检索，看到 [H1 材料](https://zenodo.org/records/25423772) 等相邻结果。原题和评论按 GitHub 讨论与主站区分。这些检索不足以确认优先权。没有把外部预印本未核实的中心相关当成新证明的输入。
