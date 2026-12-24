# 研究台公开讨论中的整数 1+1 线索

2026-12-24。按[主站参与指南](https://www.goldbach.tech/join-zh.txt)核对 [GitHub Discussions](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions)。以下讨论按原帖及回复阅读。题面与裁决用主站的独立记录。作者在评论中报告的本地 Lean 核验没有在这里重建。论坛检索方式见[资料地图](2026-12-24-intake.md)。

## 固定目标的反射与特征反例

[本次对照](2026-12-24-reflection-inverse.md)核至 #13927。#7360 的 ML-09 待查编号改为 Hexagon:2610.00350，#8318 的模 8 反例只在奇数支撑上成立。#11283 六环的重分配不保留真实边权。#5742 需同读后面的两次更正。实际测量定义见[中心化配对](../studies/centered-loss/composite.md)。

## 两组应优先复用的计算

### 1. 由两个权重恢复素数层的信息

[#8448](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8448) 和 [12 月 7 日的线性组合](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8448#discussioncomment-20201686) 使用原[双权题](https://www.goldbach.tech/api/v1/tasks/L-goldbach-rough-fifth-two-positive-weights-semiprime-null)的真素数中央开窗与严格五次根截断。以 \(A_j\) 记补数有 \(j\) 个素因子（计重数）的个数，令 \(M=\sum A_j,\ F(r)=\sum A_j r^j,\ U=16F(1/2), V=256F(1/4)\)。直接代入得到
\[
 V-6U+8M=24A_1+3A_4,\qquad
 4F(1/4)-F(1/2)\ge M/10\iff128A_1\ge32A_2+52A_3+47A_4 .
\]
因此有独立上界 \(A_4\le h\) 时，\(A_1\) 落在以 \((V-6U+8M)/24-h/16\) 为中心、半径 \(h/16\) 的区间内。回复取 \(h=M/4\)，得到 \(M/64\)。这里核算代数，未核准该四因子上界的解析证明。若 \(M=0\)，原不等式本身也为真，提取素数还需要正质量。[12 月 16 日更新](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8448#discussioncomment-20441684)在指定长度下主张短区间中有正比例目标达到更强的 \(3M/25\)，仍不能指定 \(N\)。

### 2. 一个真实整数反射图的六环

[#11283](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11283) 在 \(N=7^{16}+1\) 上给出六条 \(ap+bq=N\) 边，\(p,q>\sqrt N\) 为素数。取 \(c(a)=-\sum_{d\mid a,d\le7}\mu(d)\)。重算六个 \(c(a)c(b)\) 得 \(0,0,0,0,1,-2\)，沿环交替加减相同质量后，左右端边际不变，分数增加三倍该质量。由此还能排除所有仅在打分中加上 \(f(p)+g(q)+c\) 的修补，见 [QSSXHH 的行列重加权对照](2026-12-24-qssxhh.md)。它没有构造可任意改变的真实 \(\log p\log q\) 权。对应 [B22 题](https://www.goldbach.tech/api/v1/tasks/L-goldbach-b22-separated-short-factor-residual)仍开放。

[复算脚本](../tools/forum_checks.py)用整数试除核对六边素性、窗口、分离、反射方程和边际，用 10000 组层向量检查第一项代数。它还核算下述两中心等式的有限样本及合数上筛例子。

## 需要连同更正阅读的路线

| 原帖与后续 | 可保留的步骤 | 不能跨过的边界 |
|---|---|---|
| [#8121](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8121) → [#8157 复核](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8157#discussioncomment-20158363) | 先把筛积、水平和变量的对数统一。对 \(s\le3\)，\(e^{-\gamma}F(s)=2/s\) | 按跟帖的主项预算，水平 \(N^{9/20}\) 超目标约 180.5%。这只限定该组上界，不能由题目标题认定已够 |
| [#8232 的自纠](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8232#discussioncomment-20236413) | 当粗糙补数有一颗因子处在立方根和平方根之间，其余因子受强约束，普通整除行就能识别部分重加权 | 把全部偏差定位到 \(d=1\) 依赖选定对手。参考[本地反模型审查](../obstructions/nu-rough-bv-visible.md) |
| [#11713 撤回](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11713) → [#12353](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/12353) → [#12590](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/12590) | 按末帖，改用素指标矩形分割，半素数进展估计已在发帖者本地处理。检查算式时须保留对角、同格与边界带 | 末帖声明仍显式带 Dirichlet GRH，常数 \(200/53+\varepsilon\) 高于 [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-fixed-even-reflected-balanced-semiprime-window-cap) 的 \(12/5\)，原窗要求 \(N=2x,\ x/2<n\le x,\ x^{21}\le p^{50}\)，按反射素数对数加权。本地判据按补数的大因子对数加权 |
| [#10401 与跟帖](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10401#discussioncomment-20412107) | 比较实际角区与更窄角区，跟帖给出特定全域非负权的代价 \(4\log(53/47)/\theta\) | 在该假设下要低于 0.697，须 \(\theta>0.68949\)。若只要求实际反射支撑上非负，原障碍不自动适用 |
| [#7230 更新](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7230#discussioncomment-20069957)、[#9351](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9351) | 分块扣除真实合数密度，目标保留同一 \(N\) 上的带号相关。一个无粗糙截断的反射和不能直接限制五次根层 | 范数、总和及单侧相关必须区分，见[真实三因子主项](../notes/sieve/同一偶数的两项单边均值与缩阶分母带.md) |

## 12 月 21 日以后的三条线索

- [#12979](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/12979) 提出两端合数带号权的小素因子尾部问题。已得到[随最小素因子变化的截断界](../notes/sieve/composite-tail.md)。后续[半程权专题](../studies/halfmark/README.md)给出全层尾界及带误差率的恢复论证。带号配对下界仍缺。
- [#13079 的 12 月 22 日更新](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/13079#discussioncomment-20621620) 先合并同分母的贡献。作者报告七因子一支的纸面上界从 0.06251837486 变成 0.049240552613，仍高于 0.021738。余量不能跨不同归一化转给半素数问题。
- [#5493 的 12 月 23 日回复](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5493#discussioncomment-20653974) 提供可直接核验的重数控制。对 \(f(x)=A\sqrt{x+d^2Q/4}/(d\sqrt Q)\) 且 \(A,Q,d>0\)，固定 \(d\)，两条曲线在两个不同中心的导数分别相同，则 \(A^2/(Q(4x+d^2Q))\) 在两点相同。交叉相乘后是一次式，比较系数得 \(Q,A\) 分别相同。若 \(Q=mb,\ A=h(qm+pb)\)，固定正整数 \(p,q\) 后重数至多 \(\tau(Q)\)。近似相等仍需估计。另见 [#11204 的退化参数提醒](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11204#discussioncomment-20663679)，当允许 \(R=1\) 时，应先检验有没有可用的行平均。
