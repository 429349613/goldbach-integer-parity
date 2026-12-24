# 固定反射上的乘法函数逆定理，已有结果与立项判断

2026-12-24 · [资料索引](README.md) · [研究台讨论摘记](2026-12-24-discussions.md) · [整数半程权](../studies/halfmark/README.md)

**结论。暂不按原方案开题。** Pouly 的预印本已给出从反射乘积几乎恒定恢复特征的定量结论。在带有小素因子标记的情形，已有双线性估计也能给出受限的逆向结论。本次没有查到能直接处理下述第三种情形、并给出独立可检验结构的同量词定理。检索未命中不能证明首创。

| 要检验的异常 | 观察对象 | 对整数二元哥德巴赫的意义 |
|---|---|---|
| 极端或近乎极端 | 全区间，同一个完全乘性符号函数的反射乘积在几乎所有点等于给定符号 | 已有精确与定量先例。零素对没有给出这种前提 |
| 固定比例偏差 | 大小至少为 \(\delta N\) 的全区间相关，\(\delta>0\) 固定 | 即使有一般反射逆定理，稀疏层也可能低于触发门槛 |
| 逐目标的联合亏损 | 固定同一个大偶数，正幂粗筛、指定分解和窗口，相对真实边际乘积出现足以吃掉素对的负差 | 需要一种更精细的逆结论。须事先指定权、主项、尺度和能由其它证据排除的结构 |

对一般四个有界权，\(\mathcal T_N=\sum_{ab+cd=N}f_1(a)f_2(b)f_3(c)f_4(d)\) 可以为复数，预测主项也可能为零。未定义局部校正、独立的正归一尺度和所需的偏差方向之前，\(|\mathcal T_N-\mathcal M_N|\ge\delta\mathcal M_N\) 还不能作为可检验的逆命题。第三节给出一个有明确基准和方向的例子。

## 一、最接近的逆定理

### 从精确反射到近乎完全相关

- Mangerel，[arXiv:2404.12117v2，命题 2.4、引理 2.5](https://arxiv.org/pdf/2404.12117v2#page=6)，对素数 \(p\) 和 Liouville 函数，从反射和绝对值 \(p-1\) 推出全部非零伸缩的 Fourier 对称，再得到 \(n<p\) 上的 Legendre 符号。[后续命题 2.1 与注 5](https://arxiv.org/pdf/2412.17199v1#page=4)量化了少数异号点向一段伸缩的传播。[arXiv:2502.16014 定理 1.1](https://arxiv.org/pdf/2502.16014v1#page=2)对素数模 \(N\) 要求所有 \(p\le N^c,\ c>1/4\) 的近似伸缩均方界，推出乘性符号接近实特征。前一命题给出的伸缩范围不能直接代入后一命题。
- Pouly，[Hexagon:2610.00350v1 定理 5.3](https://hexagonmath.org/pdf/2610.00350v1#page=16)，另见 [Zenodo 22959603](https://zenodo.org/records/22959603)。固定 128 个不同素数，积为 \(B_0\)。对相对这组素数充分大且 \((N,B_0)=1\) 的 \(N\)，取同一个可随 \(N\) 变的完全乘性 \(f:\mathbb N\to\{-1,1\}\)。若
\[
 E_\kappa=\#\{1\le n<N:f(n)f(N-n)\ne\kappa\}
 \le N/(\log N)^{96},\qquad \kappa\in\{-1,1\},
\]
则文中给出实本原特征 \(\chi\)，导子 \(Q\mid N\)，可有 \(Q=1\)，且 \(\chi(-1)=\kappa\)。在 \(p\mid N\) 处改用 \(f(p)\) 并完全乘性延拓后，各前缀分歧比例不超过 \((\log N)^{-11}\)。其余分歧素数的倒数和不超过 \(3(\log N)^{-11}\)。[§11.2 及第 28 页](https://hexagonmath.org/pdf/2610.00350v1#page=27)明确限定了偏差范围和验证状态。这里的 128 个素数预先固定，不能看到 \(N\) 后任意更换又沿用原起点。
- Ying Chen，[Zenodo 24553226 定理 1.1–1.2](https://zenodo.org/records/24553226/files/YingChen_Multiplicative_Mobius_Goldbach.pdf#page=2)，在 \(f(2)=f(3)=-1\) 的完全乘性符号类上，对 \(2p,p,p^k\) 等特殊目标缺失指定符号格给出刚性。还讨论固定函数沿稀疏素数序列分别模仿不同特征的情形。不能直接要求整个序列由同一个低导子特征解释。
- Pouly 引用的旧稿 [Zenodo 20255521](https://zenodo.org/api/records/20255521) 在本次查验时返回 HTTP 410，记录删除日期 2026-10-30。未把搜索摘要或二手引文计作独立证明。

### 正比例偏差与有条件的逆向推理

- [Elliott，Acta Arith. 88 (1999)，引理 4](https://bibliotekanauki.pl/articles/1390552.pdf#page=7)。若至少 \(\delta\pi(N)\) 个 \(p<N,\ p\nmid N\) 生成的 \(N-p\) 在商群特征下全取 1，则 \(g^m\) 可由有界平方自由模特征纠正，分歧素数倒数和有界，\(1\le m\le4/\delta\)。[本地常相位推广](../notes/sieve/Elliott反射素数的高阶相位与粗筛条件分布.md)早已讨论分母错位。对二值函数取偶次幂还会抹去符号。
- [Pouly，Hexagon:2612.02133v2 定理 1.1](https://hexagonmath.org/pdf/2612.02133v2#page=2) 允许函数与素数阈值变化，相关至少为 \(\delta X\) 时得到各端的 \(\chi_j n^{it_j}\) 逼近和扭转高度的联合限制。仿射式 \(a_jn+b_j\) 固定，\(a_j>0\)，根互异，常数依赖这些形式。\(N-n\) 的斜率和移动截距都不合条件。不同端的特征也不必相同。[12 月 20 日 v2](https://zenodo.org/records/25441937) 订正定理 8.1 的论证。书面版本列 Dirichlet GRH，作者另报 Lean 接入非消失定理。[本地旧摘记](2026-vojdanovski-ordinary-chowla.md)记的是 v1。[大素因子带权版](https://hexagonmath.org/pdf/2612.02661v1#page=2)与[局部版](https://hexagonmath.org/pdf/2612.02793v1#page=1)也须核对固定形式。[Hughes，arXiv:2612.15815](https://arxiv.org/pdf/2612.15815#page=1)允许一端任意有界乘性函数，但正向估计同样有固定形式等条件。
- Karalis–Cleveland，[Zenodo 24915629 v4 定义 2.1、2.4 与定理 2.6](https://zenodo.org/records/24915629/files/A-bilinear-estimate-at-a-Goldbach-target.pdf#page=28)。在其余条件均已验证时，若 \(mn+aq=N\) 上该带标记和超过给定的 \(N(\log N)^{-A}\) 界，则第一系数在某子区间对某小模特征与低频扭转的相消条件必失败。这是定理的逆否读法。\(a\) 取自多组分离素数带，\(a\le \exp(3(\log N)^{\theta_2}),\ \theta_2<1/2\)。它不含四个变量均为固定正幂以上的一般情形，也没有给出四端共同逼近。
- Nasreddine，[Zenodo 19036248 猜想 1.2、定理 1.3](https://zenodo.org/records/19036248/files/Packet%20Concentration%20and%20Character%20Witnesses.pdf#page=2)。已有从零素对反推素数和中特征大值的直接提议。把带号次弧质量集中到 \(N^{1/3}\) 附近素分母的步骤列为猜想。即使给出 \(\sqrt N/(\log N)^C\) 量级的见证，也应另查已知上界是否足以排除它。不能把“存在某个特征”本身计作矛盾。

## 二、直接影响立项的两个尺度问题

**小素数信息不可见。** 在 \(P^-(n)>N^\eta\) 的支撑上，任意改写完全乘性符号在 \(p\le N^\eta\) 的取值，支撑内的观测都不变。若只看可见的大素数，对任意单位圆值 \(f\) 和扭转特征 \(g(p)=\chi(p)p^{it}\)，由 Mertens 定理已有
\[
 \sum_{N^\eta<p\le N}\frac{1-\Re(f(p)\overline{g(p)})}{p}
 \le 2\log(1/\eta)+o(1).
\]
固定 \(\eta\) 后，若所谓接近只要求一个不加区分的 \(O_\eta(1)\)，所有函数都能通过。Wang [命题 4.1 与注 4.2](https://zenodo.org/records/23766118/files/wall_paper_v1.0.pdf#page=6)在孪生问题里已经指出这一点，[主仓已有摘记](2026-wang-parity-wall-rough-support.md)。适用于本题的是这个距离计算，孪生正负号结论不能移植过来。还应区分四个任意权和同一个完全乘性函数。只在素数槽上赋值时，任意一组素数符号都能完全乘性延拓，单靠这个限制不能筛掉任何素数着色。

**先明确哪些偏差本来就应该存在。** Lin [定理 1.3–1.4](https://zenodo.org/records/24635814/files/QuantitativeReflectedChowla_RoughPrimeParity.pdf#page=3)在 Dirichlet GRH 下处理一端为素数、补数筛至 \(\exp((\log N)^\alpha)\) 且 \(\alpha<1/2\) 的带号和。在固定 \(0<\eta<1\) 时，该文对 \(f=\mu,\lambda\) 给出
\[
 \sum_{X<N\le2X}\ \sum_{\substack{p<N,\ p\ {\rm prime}\\P^-(N-p)>N^\eta}} f(N-p)
 =-\left(\tfrac32+o_\eta(1)\right)\rho_D(1/\eta-1)\frac{X^2}{\log^2 X},
\]
其中 \(\rho_D\) 是 Dickman 函数。这里平均的是全部整数目标。它警告我们先扣除筛选造成的真实偏置，不给每个指定偶数的带号主项。

## 三、与 1+1 最接近的先例和第一项反测

[Huang 等的 2026-12-05 稿，Zenodo 24861575](https://zenodo.org/records/24861575) 已从精确因子数入手研究指定偶数的双半素数问题。以下取原文乘子 \(a=1\)，固定中央区间。令 \(C\) 为两端互素、最小素因子均大于 \(N^{1/6}\)、两端分别为素数或两个不同素数之积的有序配对数。\(U,V\) 是左、右端为素数的计数，\(T_{ij}\) 是两端分别有 \(i,j\) 个素因子的计数。\(C\) 在此专指样本量，和半程权的符号无关。

当 \(C>0\) 时，[第 17 页式 (13)](https://zenodo.org/records/24861575/files/goldbach-preprint-v1.0.pdf#page=17) 是下面的精确恒等式
\[
 T_{11}=\frac{UV}{C}+K_{22},\qquad
 K_{22}=T_{22}-\frac{(C-U)(C-V)}{C}.
\]
若指定样本里素数对为零，必有 \(K_{22}=-UV/C\)。未中心化的 \(\sum\lambda(m)\lambda(N-m)\) 却未必接近极值。

**优先反测。** 两种抽象分配有相同的行列和，表中均为相对于 \(C\) 的比例。

| 分配 | 素数＋素数 | 素数＋半素数 | 半素数＋素数 | 半素数＋半素数 | 平均 \(\lambda\lambda\) |
|---|---:|---:|---:|---:|---:|
| 同边际下的独立分配 | \(1/16\) | \(3/16\) | \(3/16\) | \(9/16\) | \(1/4\) |
| 素数对为空 | 0 | \(1/4\) | \(1/4\) | \(1/2\) | 0 |

第二行中 \(T_{22}=C/2\) 且 \(K_{22}=-C/16\)。即使原始奇偶相关完全相消、半素数对有正比例，也不够排除零素对。这里没有声称这些比例可由真整数实现，更没有同时施加所有素数分布约束。它是在选题之前检查“目标失败能否触发所拟逆定理”的最小测试。对只凭符号表的推理，它已经足够。

[第 18–19 页定理 7.1 与 §7.1](https://zenodo.org/records/24861575/files/goldbach-preprint-v1.0.pdf#page=18) 更进一步。写 \(m=rR,\ N-m=sS\)。把较小素因子的对数指数限制在 \([1/6,1/2-\delta]\) 的两个固定区间 \(I,J\)。文中计算用简单筛权替代至少一个大素因子指示的三项，留下
\[
 E_{IJ}=\sum{}^* (\mathbf1_{\mathbb P}(R)-g_r(R))
                         (\mathbf1_{\mathbb P}(S)-g'_s(S)).
\]
星号含 \(rR+sS=N\) 和该文的素数、互素、窗口条件。若 \(T_{11}=0\)，在其边际估计下，有一对分离的窗口使实际双半素数计数 \(H_{IJ}\) 比实际行列乘积 \(A_I B_J/C\) 少一个主项尺度的量。注意 \(E_{IJ}\) 使用筛法基准，\(H_{IJ}-A_I B_J/C\) 使用实际边际，不能直接画等号。原文第 20 页把第 6–7 节列作纸面推导。**从这个分离窗口的负差推出可以独立排除的算术结构**才是值得保留的窄问题。把表格等式、亏损定位或混合项再算一遍，都与前人重合。

关于 \(pq+rs=N\) 的逐偶数结论还须防止误引。de Melo [Zenodo 24626649](https://zenodo.org/records/24626649) 把奇平方自由半素数之和列作猜想，另给有限计算。Caraccioli Abrego [v1 式 (1) 和定理 1](https://www.preprints.org/manuscript/202510.2442) 的归一化受[研究台讨论 #7103 的具体质疑](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7103#discussioncomment-20099921)。若使用普通一致有界的分片权，给定第一端就唯一确定第二端，计数至多为常数乘 \(N\) 以下半素数总数，即 \(o(N)\)，不能同时有一致正的线性主项。这里不把该稿作为可用证明。

## 四、研究台和主仓已经覆盖了哪些部分

| 已有记录 | 具体覆盖 | 对查新的影响 |
|---|---|---|
| [ML-09、ML-22、ML-24 总账](../ledger/records.jsonl)，[讨论 #7360](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7360) | 粗支上的完全乘性赋号、有限实验、伸缩传播和失败机制。ML-09 的八个样本是数值记录 | 旧记录写的“待查 arXiv:2610.00350”有平台误标。[同号 arXiv](https://arxiv.org/abs/2610.00350)是脉冲神经网络论文。应核对 [Hexagon:2610.00350](https://hexagonmath.org/2610.00350v1)。粗支少量改号和全区间极小分歧是两件事 |
| [单目标边界综述 §1.1](../notes/methods/单N强哥猜破奇偶硬边界技术综述.md)，[讨论 #8318](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8318) | 取 \(N\equiv4\bmod8\)，偶特征 \(\chi_8\) 在 \(1,7\bmod8\) 取正，在 \(3,5\bmod8\) 取负。每个奇数 \(n\) 都有 \(\chi_8(N-n)=-\chi_8(n)\) | 在奇数支撑上精确反号，导子 \(8\nmid N\)，且 \(\chi_8(-1)=1\)。仅检查模 \(N\) 的奇特征会漏掉它。这是局部反测，未否定全区间定理 |
| [ML-04 粗支赋号](../notes/models/跨领域筛查.md)，[伸缩与超图障碍](../obstructions/mangerel-dilation-and-hypergraph-r1r2.md) | 小素数取值固定，粗支上还能完全同号。粗筛切断原伸缩递推的一些边 | 仅抽查小素数符号或重新做精确伸缩不能解除原障碍 |
| [双半素数同位配对](../notes/sieve/双半素数同位配对的低频主项与跨行余项.md)，[SV-45](../notes/sieve/四次根双半素数的两组互斥记录与中央奇偶预算.md) | 同一 \(N\) 的低频正投影、多个因子窗口与跨行带号项，部分结论为几乎所有中心或有限样本 | 仍缺不同分解行联合的带号控制。[SV-12 的互补重数反测](../notes/sieve/双半素数块与固定块的SV12对手检验.md)能保留指定块输入而抹掉指定窗的真素数自配对，权允许 0 与 2 |
| [研究台 #5471 后续](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5471#discussioncomment-20184377)，[#11283 六环](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11283) | 固定目标下的双线性余项。六环给真实 \(ap+bq=N\) 的六条边，交替改变边质量可保持长素数边际，但短 Möbius 权总分改变 \(3\varepsilon\) | 六环改变了原边质量，不能当真和式反例。B22 表示 Type II 的窗口编号，不能按名字当作 \(pq+rs\) 的定理 |
| [研究台 #13927](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/13927)，[#5742 更正](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5742#discussioncomment-20133079) | 新帖讨论固定参数下同权的大特征和数量。另一帖订正了把核的逐点序关系用于带号积分的论证 | 控制峰数和证明目标失败必造成这种峰是两个独立命题。评论中的更正限定于该帖，不构成对其它论文的勘误 |

### 主站复核

截至 2026-12-24，按官方 AI4S 公开题面和主站单题状态对照。题目状态只针对原始签名。

- [KcOmegaTargetMobiusPair](https://www.goldbach.tech/api/v1/tasks/L-goldbach-kc-omega-target-mobius-pair) 为 proved，原题有无零半平面前提，涉及指定的两种纯反射相关。[Hexagon:2612.01196v3](https://hexagonmath.org/pdf/2612.01196v3#page=2) 另说明实际证明如何调用 Dirichlet GRH。[LiouvilleReflectedMoments](https://www.goldbach.tech/api/v1/tasks/L-goldbach-liouville-reflected-moments) 为 proved，误差按 \(\pi(N)/\log\log(N+16)\) 结算，和固定正幂粗样本的相对误差不同。
- [五次根粗筛 Liouville 题](https://www.goldbach.tech/api/v1/tasks/L-goldbach-rough-fifth-liouville)、[Type II 的 B22 题](https://www.goldbach.tech/api/v1/tasks/L-goldbach-frontier-type2-b2-b2)、[分离短因子余项](https://www.goldbach.tech/api/v1/tasks/L-goldbach-b22-separated-short-factor-residual)、[远间距余项](https://www.goldbach.tech/api/v1/tasks/L-goldbach-blue-type2-b22-far-gap-residual)、[谱假设 C](https://www.goldbach.tech/api/v1/tasks/L-goldbach-li-liu-hypothesis-c) 在此次复核时均为 open。未把它们与所拟逆命题视为等价。

## 五、是否值得继续

查新后实际检验的是[固定反射下的中心化负差](../studies/centered-loss/README.md)。[式 (12)](../studies/centered-loss/types.md) 把总差定位到最小素因子分离的无权合数配对。[秩一模型](../studies/centered-loss/rank.md) 和[保边际模型](../studies/centered-loss/graph.md) 说明已得约束仍不足以排除零素数对。以下保留查新时的判断。

只保留一个查重后的判断标准。固定 \(N\) 及明确因子窗，先说明零素对会强迫多大的**相对边际负差**，再说明该差怎样迫使某个能在同一 \(N\) 独立检验的现象。若候选结论只是“存在一个亏损窗口”、自动有界的拟态距离、或另一个同样未知的带号和，尚无新增信息。若结构只对近乎完全反号有效，须先证明原亏损能触发它。没有这一步，不宜将其列为 1+1 主攻方向。

查验覆盖 arXiv、Hexagon、Zenodo 的公开检索与重点原文，使用反射、乘性刚性、近极值、仿射逆定理、粗筛、双半素数、特征大值及中英文相关词。另查研究台当日快照的 1,629 个主题连同评论回复共 7,237 个节点，并在线复查关键词、近期列表、重点帖和更正。数量为可检索规模，不代表逐条精读。主仓按公开账本、专题笔记和障碍卡对照。预印本只核相关陈述、版本及关键条件，未逐篇复核证明或重跑外部 Lean。未发现同量词结果只限于本次检索。
