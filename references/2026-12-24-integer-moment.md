# 双标记、逆元分数四次矩与精确反射的对照

2026-12-24 · [整数逆元四次矩](../studies/reciprocal-moment/README.md) · [整片带号估计](../studies/double-mark/README.md) · [全窗检验](../studies/whole-window/README.md)

## 函数域起点

Du–Shen–Wang [联合预印本 2612.03481v2](https://hexagonmath.org/pdf/2612.03481v2) 及[对应源文件](https://github.com/OurGoldbachProofs/finite-field-twin-primes-goldbach/blob/ccb4f4160929102332f1be715db558f71ec56f77/papers/main.tex#L1650-L1907)。本次只迁移双端子集与补集的符号、定理 6.2 第一部分的四行安排和[引理 6.5](https://github.com/OurGoldbachProofs/finite-field-twin-primes-goldbach/blob/ccb4f4160929102332f1be715db558f71ec56f77/papers/main.tex#L2036-L2058)的短除数剥离。函数域次数直接给出乘积分母的大小。整数的实数部分需要额外的连续正核、窄区间分离、平方因子筛和极长实频尾。函数域的几何单值群、无进位加法、Weil 界和次数多面体面积都没有直接移作整数输入。

同稿[关于零双素模型的两则注记](https://github.com/OurGoldbachProofs/finite-field-twin-primes-goldbach/blob/ccb4f4160929102332f1be715db558f71ec56f77/papers/main.tex#L2267-L2279)已经提示，仅有大面积的局部消去仍不够。本次的置换构造保留任意固定正比例余量下的联合子集统计，另两份表直接用整数，但都明确放宽了精确反射条件。

## 同类估计及范围

- [Pascadi，arXiv:2611.34917](https://arxiv.org/abs/2611.34917) 的三线性逆元分数估计使用谱方法，需把目标高度、频率长度与两组分母的比例一并代入。这里的矩直接同时对全部模数及单位分子求和，限制频率权是共同区间。不能直接将本矩换成任意三线性系数。
- [Pouly，2612.06619v1](https://hexagonmath.org/2612.06619v1) 允许逐模移动余类与区间，给出平衡卷积的分布。另见[固定余类稿](https://hexagonmath.org/2612.06563v1)、[Li 的比值矩阵](https://hexagonmath.org/2612.05833v1)。对象与归一化均需区分。本次的整数界没有以这些预印本的中心估计为黑箱。
- [Hughes，arXiv:2612.15815v1](https://arxiv.org/abs/2612.15815v1) 的仿射式正首项、固定高度，以及[Lichtman，arXiv:2611.28392](https://arxiv.org/abs/2611.28392) 的固定移位均未给出这里的大高度负斜率、指定偶数和完整粗糙支撑。相关固定移位结果不能直接解除最后的奇偶相关。
- [完整 Kloosterman 和](https://people.math.ethz.ch/~kowalski/ik-ant-exp-sums.pdf#page=14)使用 Iwaniec–Kowalski 推论 11.12。[Granville–Shao](https://arxiv.org/pdf/1706.05710#page=2) 的乘性函数 BV 条件和 [Green–Tao 式 (1.3)](https://arxiv.org/pdf/math/0606087#page=2) 只在相应的整数格模型中使用。ζ-RH 的使用另见[定理范围](2026-dirichlet-grh.md)及[局部表](../studies/whole-window/joint.md)。
- Zenodo 的检索交叉包括[固定系数分布范围说明](https://zenodo.org/records/20673441)和[Liouville 相关归约](https://zenodo.org/records/19674175)。仅作入口，不将所列归约的前提视为已证。这次查新不作优先权判断。

## 研究台与整数尺度

以官方公开题面及主站单题记录为准。12 月 24 日复核[双侧粗合数恢复](https://www.goldbach.tech/api/v1/tasks/L-goldbach-rough-two-sided-composite-recovery)，主站状态 proved。该题带有四个显式前提，权为短除数和的正部，不能从题目状态推出这些输入。另核[五次根层的两条正权](https://www.goldbach.tech/api/v1/tasks/L-goldbach-rough-fifth-two-positive-weights-semiprime-null)和[中央粗 Chen 质量](https://www.goldbach.tech/api/v1/tasks/L-goldbach-central-rough-chen-mass)，均为 open。这里的全因子乘积权对每个不同素因子取一次，允许高幂但单列纯幂。没有将它当作上述任一题的解答。

[合数恢复讨论 #12979](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/12979) 与[半程权背景](2026-12-24-halfmark-transfer.md)是先前单侧相消的来源。该输入在此只用于说明剩余双标记为什么重要。全窗乘积权的上界和低模主系数不依赖它。
