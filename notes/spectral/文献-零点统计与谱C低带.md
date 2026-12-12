# 零点统计假设与谱 C 低带：文献定位（2026-12-02）

证据等级记号：【文献·审/未审·原文/摘要/二手】【纸面严格】【纸面梗概】【数值】【猜测】。

## 对冻结谱 C 的结论

1. 文献检索覆盖下列零点相关、低位密度、ratios、带权族与例外零点论文。所查通用零点统计定理给出族平均、短区间或例外集估计。检索未找到能直接提供冻结谱 C 的逐偶数正谱上界的定理。李–刘给出了从专门的谱假设到 Goldbach 的条件蕴含，这与那些谱假设本身是否已由通用零点统计证明要分别核验。[李–刘文献卡](<../../references/2026-li-liu-conditional-goldbach.md>)
2. Hughes–Rudnick 对每个奇素模数 \(q\) 的全部 \(q-2\) 个非主特征作等权平均，随后令 \(q\to\infty\)。一层均值的支撑到 \([-2,2]\)，方差到 \([-1,1]\)，\(m\) 阶振荡矩的条件是 \(m\alpha<2\)，其中 \(\operatorname{supp}\widehat f\subset[-\alpha,\alpha]\)。表中 DPR 超过 2 的结果另取导子平均。[作者原文，§§3–5](<https://arxiv.org/pdf/math/0208230#page=5>)
4. Q3 所查资料中，Fei、Bhowmik–Halupczok、Goldston–Suriajaya 的生成函数及 Granville 对模数倍数的平均涉及相关算术权。这里没有找到能直接估计谱 C 所需、依赖 \(\Lambda\) 的固定模带号交叉和的结论。检索范围列于文末。

## 任务回顾

本次调查比较三类量：零点条件能推出的 Goldbach 统计、固定模数的零点统计支撑，以及依赖 \(\Lambda\) 的特征权。局部 GRH 下可将冻结检验向量截到低频，控制完整正部还需计入带外回流。两条边界的绝对高度与低位零点的平均间距尺度也须区分。[冻结输入的低带截断及带外回流](<冻结谱C的单边界低频检验向量.md>)

## Q1 对照表：已知“假设 X ⇒ 结论 Y”

| 假设 X | 结论 Y | 个别 N？ | 出处 / 卡 | 证据等级 |
|---|---|---|---|---|
| RH | Σ_{2N≤x}(G−J) ≪ x^{3/2+o(1)}，与 RH 等价 | 否（平均） | Granville Thm 1A，[原文](<https://dms.umontreal.ca/~andrew/PDF/GoldbachFinal.pdf#page=2>)及[作者勘误](<https://dms.umontreal.ca/~andrew/PDF/CorriGoldbach.pdf#page=2>) | 文献·审·原文及勘误 |
| RH | Σ_{n≤x}G(n) = x²/2 + 零点和 + O(x log⁵x)，Ω(x log log x) | 否 | [Bhowmik–Schlage-Puchta](<../../references/2010-bhowmik-schlage-puchta-mean-goldbach.md>)；Languasco–Zaccagnini 改进到 log³ | 文献·审·摘要；指数为二手 |
| χ mod m 的 GRH（m 为 q 的奇无平方因子因子） | 2N ≡ 2 (mod q) 上平均误差 x^{3/2+o(1)}，等价 | 否 | Granville Thm 1B | 文献·审·原文 |
| χ mod q 的 GRH | 对 \(2n\le x,\ q\mid 2n\) 的 \(G(2n)\) 总和，Granville 勘误给相对全和 \(1/\varphi(q)\) 倍的 \(O(x^{4/3}\log^2 x)\) 误差。原式 (1.2) 的 \(O(x^{1+o(1)})\) 强界可反推 GRH | 否（对倍数求和） | [Granville 勘误第 2 页](<https://dms.umontreal.ca/~andrew/PDF/CorriGoldbach.pdf#page=2>) | 文献·审·勘误原文 |
| GRH + 跨特征 Gauss 和加权对相关假设 GMC(ϑ) | 短区间例外集 E(X,H) 的改进上界 | 否（例外集） | Languasco–Perelli 1996 | 文献·审·摘要（指数未核） |
| RH + Montgomery 对相关 | 短区间存在 Goldbach 数（Linnik 型改进） | 否 | Goldston, Glasgow Math. J. 32 (1990) 285–297 | 文献·审·二手（经 Languasco–Perelli 引言） |
| RH（Linnik 1952） | [X, X+(log X)^{3+ε}] 内有 Goldbach 数 | 否 | 经 Languasco, Acta Arith. 83 片段 | 文献·二手 |
| GRH + Dirichlet L 对相关 | Montgomery 的 AP 素数猜想（Friedlander–Granville 修正形）⇒ Elliott–Halberstam | 否（EH 仍有奇偶障碍） | Kandhil–Languasco–Moree，见已有卡 [Dirichlet 零点计数与异特征相关的三个适用范围](<../../references/Dirichlet零点计数与异特征相关的三个适用范围.md>) | 文献·审·摘要原文 |
| 本原二次特征 χ（导子 q）有实零 β₀ = 1 − 1/(η log q)，η ≥ 10 | 对整数 h ≥ q^{10}，给出逐 h 的 Λ 卷积公式，含 χ(−1)、q 与 h 的局部因子及依赖 V = log h/log q 的误差 | 是，须检查主因子及误差 | [Matomäki–Merikoski 定理 1.4](<https://arxiv.org/pdf/2112.11412#page=3>)，[IMRN 期刊版本](<https://doi.org/10.1093/imrn/rnad069>) | 文献·审·原文 |
| 反方向：弱 HL Goldbach（上界或下界） | Siegel 零点满足 β₁ < 1 − C(δ)/log²q | — | [Goldston–Suriajaya](<../../references/2021-goldston-suriajaya-goldbach-siegel.md>)（推广 Fei 2016、Bhowmik–Halupczok 2020） | 文献·未审·原文；Fei、BH 为二手 |
| ratios 猜想（CFZ） | 低阶项、软化矩等；**未找到** 推出个别 Goldbach 的文献 | — | [Conrey–Snaith / Goes 等](<../../references/2007-conrey-snaith-ratios-applications.md>) | 文献·审·摘要；“未找到”为检索结论 |
| LI（零点线性无关） | 只见于 Fujii 型平均与 Chebyshev 偏差；未见与个别 Goldbach 的蕴含 | — | 检索 | 未找到（检索结论） |
| 一层/二层密度扩展支撑；FM 去平均假设 | 只扩展零点统计支撑（DPR (−2−δ, 2+δ)），不推哥德巴赫 | — | [DPR](<../../references/2023-drappeau-pratt-radziwill-one-level-beyond-2.md>)，[Fiorilli–Miller](<../../references/2015-fiorilli-miller-surpassing-ratios.md>) | 文献·审·原文 |

Matomäki–Merikoski 定理 1.4 的误差含 \(V(\log\eta)^6/\eta\)。固定假想零点后令 \(h\) 无限制增长，误差不再保证主项占优；局部主因子也可为零，例如 \(\chi\) 为奇且 \(h\) 为 \(2q\) 的倍数。该零点与**全局** Dirichlet GRH 冲突。谱 C 的 \(\mathrm{localGRH}(N)\) 只管导子整除 \(N\) 的本原特征。若 \(q\mid N\)，它排除此零点；若 \(q\nmid N\)，该局部命题没有检验这一特征。表中两种假设的关系取决于导子。[定理 1.4](<https://arxiv.org/pdf/2112.11412#page=3>) · 谱 C 冻结声明

Granville 勘误保留定理 1A、1B、1D，并分别给出定理 1C 原式两个方向的强度。后续 Ikeda–Suriajaya 定理 1.3 对包括高次素数幂的 \(\psi_2=\Lambda*\Lambda\) 证明，模 \(q\) 的 GRH 给出倍数总和 \(G_q(x)=G(x)/\varphi(q)+O(x\log^3x)\)。引用时需核对所用的是素数权还是完整 \(\Lambda\) 权。[作者勘误](<https://dms.umontreal.ca/~andrew/PDF/CorriGoldbach.pdf#page=2>) · [Ikeda–Suriajaya 原文](<https://arxiv.org/pdf/2405.04315#page=2>)

## Q2：固定模族支撑的具体数字

| 族 | 统计量 | 支撑 | 条件 | 出处 | 证据 |
|---|---|---|---|---|---|
| q 素数，全部非平凡特征 | 一层（均值） | [−2, 2] | 无条件 | [Hughes–Rudnick](<../../references/2003-hughes-rudnick-linear-statistics.md>) Thm 3.1 | 文献·审·原文 |
| 同上 | 方差（二层型） | [−1, 1] | 无条件 | HR Thm 4.1 | 文献·审·原文 |
| 同上 | m 阶矩 | (−2/m, 2/m) | 无条件 | HR Thm 5.1 | 文献·审·原文 |
| 对 t、对模数 ≤ q 平均 | 方差 | (−2, 2) | GRH | Özlük（经 HR 附注） | 文献·二手 |
| 素导子 unitary 族 | 一层，与 ratios 预测比较 | (−1,1) 平方根一致；(−2,2) 幂次节省 | 无条件 | Goes 等 JNT 2010 | 文献·审·摘要 |
| q ∈ [Q/2, Q] 平均 | 一层，含 ratios 漏掉的低阶项 | (−3/2, 3/2) | GRH | FM Thm 1.2 | 文献·审·原文 |
| q ~ Q 平均 | 一层 | (−2 − 50/1093, 2 + 50/1093) | 无条件 | DPR Thm 1 | 文献·审·原文 |
| q ≤ K 平均 | 一层 | (−1,1) 无条件；(−2,2) GRH | — | ILS（经 DPR 引言） | 文献·二手 |
| 模数平均 | 对相关（总支撑） | < 4 | — | Chandee–Lee 等，见已有卡 [固定素模数扭二阶矩与低零点密度](<../../references/固定素模数扭二阶矩与低零点密度.md>) | 文献（已有卡） |
| 单一 q，支撑 > 2（一层） | 固定模的无条件一层密度 | 文献检索未找到适用于此处整族的结果 | — | [DPR 实际取导子区间平均](<https://arxiv.org/abs/2002.11968>) | 检索范围及文献原文 |

## 冻结谱 C、素导子方差与复合偶模

Hughes–Rudnick 研究 \(W_f(\chi)=\sum_j f(\gamma_{\chi,j}\log q/(2\pi))\)。其方差在每个奇素模数的全部非主特征间取，平方展开中的两个零属于同一 \(\chi\)。原文允许非实的 \(\gamma_{\chi,j}\)，无须 GRH。谱 C 使用一个给定偶数 \(N\) 的完整 Hardy 算子、两枚冻结权及正部阈值。边界的绝对高度与素数侧支撑分别由截断和测试决定，只截高度不能推出 \(n<N\)。[Hughes–Rudnick 原文，§§1–2](<https://arxiv.org/pdf/math/0208230#page=2>) · [冻结低带检验向量](<冻结谱C的单边界低频检验向量.md>)

**端点。** 定义 2.1 要求固定实偶 \(f\) 满足 \(f(t)\ll(1+|t|)^{-1-\delta}\)，且 \(\widehat f\) 紧支。因此 \(\widehat f\) 连续，定理 4.1 的支撑 \([-1,1]\) 强制 \(\widehat f(\pm1)=0\)。对 \(n\asymp q\)，\(\log n/\log q=1+O(1/\log q)\)。若 \(\widehat f\in C_c^\infty\) 且支于该闭区间，中央这些点的权为 \(O_{f,A}((\log q)^{-A})\)，对每个固定 \(A\) 成立。原定义的一般测试只保证趋零，衰减条件可再给任意 \(0<\theta<\min(1,\delta)\) 的 Hölder 界。改用非零端点值或随 \(q\) 移动的检验，会改变定理的输入。[定义 2.1](<https://arxiv.org/pdf/math/0208230#page=4>) · [定理 4.1](<https://arxiv.org/pdf/math/0208230#page=7>)

**素模数的奇族。** 在单位类上按 \(2/(q-1)\) 归一，\(\mathbb E_{\rm odd}\chi(n)\bar\chi(m)=1_{n\equiv m}-1_{n\equiv-m}\)，\(\mathbb E_{\rm odd}\chi(n)\chi(m)=1_{nm\equiv1}-1_{nm\equiv-1}\)，同余均模 \(q\)。原文式 (4.2) 对全非主族，另计剔主修正。单取奇族且 \(n,m<q\) 时，镜像项 \(n+m=q\) 至少有一项是 2 的幂才有非零 \(\Lambda\) 权，因为 \(q\) 为奇素数。若目标是 \(N=2q\)，中央关系改为 \(n+m=2q\)，其中非对角素对至少一端超过 \(q\)。模 \(2q\) 的奇特征均由导子 \(q\) 的奇特征诱导，用模 \(2q\) 的素数和表示本原零点统计时还应补入被删去的 2 的幂。[素模数的实际正交式](<https://arxiv.org/pdf/math/0208230#page=7>)

**一般偶模数。** 奇族实偶方差同时含 \(n\equiv\pm m\) 和 \(nm\equiv\pm1\bmod N\)，并须追踪中心化、本原导子、缺失 Euler 因子及相应的协方差。在中央共同窗，负加法同余读出 \(n+m=N\)，负逆元同余则检测另一组整数对。新主文式 (2) 列出各项和系数，式 (4) 另用随 \(N\) 变化的单侧复 Mellin 测试，只取 Hermitian 协方差，得到 \(\mathbb E[P_\chi(f)\overline{P_\chi(g)}]=D_{fg}-B_{fg}\)。独立计算 \(D_{fg}\) 后可恢复中央首矩。原题的 \(\operatorname{Re}J^*(T_N-tI)_+J\) 还依赖平面外的谱质量与耦合，原报告从一个边界方差次项推断等价缺少依据。[合数模修正及单侧首矩，式 (2)–(4)](<合数模奇族方差的逆元项与中央单侧首矩.md>) · [完整正部所需输入](<谱C的预解式上界与两个真实模数证书.md>)

**原有数值。** 对每个偶数，直接统计
\[
 R(N)=\frac1{\pi\mathfrak S(N)}
 \sum_{\substack{p+p'=N\\p,p'\ {\rm prime}}}
   \frac{\log p\,\log p'}{\sqrt{pp'}} .
\]
这是有序素数对之和。五个留存实例按整数筛复算为

| \(N\) | 有序素数对数 | \(R(N)\) |
|---:|---:|---:|
| 100000 | 1620 | 0.9862122 |
| 1000002 | 16400 | 1.0061195 |
| 2000006 | 14671 | 1.0041525 |
| 3000030 | 61384 | 1.0033141 |
| 3999998 | 28614 | 0.9927718 |

表内采用截到 \(3999998\) 的奇异级数 Euler 积，结果为浮点近似。该和不含 Hughes–Rudnick 的两个 Fourier 权，也没有限定冻结中央窗。比较尺度来自 \(\int_0^N[t(N-t)]^{-1/2}dt=\pi\) 与 Hardy–Littlewood 密度启发。这些数据只检验五个偶数的全窗计数。

## Q3：加权族

- [Inumaru–Sugiyama 2026-10](<../../references/2026-inumaru-sugiyama-weighted-one-level.md>)：固定 χ 的 t 平移族，加权一层密度，权由 L 值的扭二阶矩给出。权不来自 Λ。【文献·未审·摘要】
- Kandhil–Languasco–Moree：跨特征对相关，权为 χ(a)；Languasco–Perelli：权为 τ(χ)χ(a)。【文献】
- Fei、Bhowmik–Halupczok、Goldston–Suriajaya 及 Granville 讨论素数生成函数、模数倍数的 Goldbach 平均或例外零点。其平均对象具有相关的特征分解，所取权、模数及目标量需分别核对。Granville 1C 的两向误差见上表的作者勘误。
- 结论：没有找到把 c_χ = c_χ(Λ) 型加权族当一层/二层密度来研究的文献。【检索结论】

## 检索记录（web_search ≥ 14 组，web_fetch 摘要/原文 ≥ 15 篇）
pair correlation + Goldbach exceptional set；Goldston Linnik 短区间；Fei Goldbach；Hughes–Rudnick mock-Gaussian；Conrey–Snaith ratios；weighted one-level density 2025；arXiv 2026 Goldbach low-lying zeros modulus N；two-level density 固定模数；LI + Goldbach；Λ 加权特征族低洼零点；Montgomery AP 猜想 ⇒ Goldbach；Goldston–Suriajaya / Bhowmik–Schlage-Puchta / Granville 定位等。arXiv 近 12 个月新见：2610.41394（Inumaru–Sugiyama）、2512.14907（Hiary–Zhao，素模族最低零点 < 1075·2π/log q，无条件显式，与本题无直接关系）。

## 本节新卡（10 张，未改 INDEX）
- [2008-granville-goldbach-refinements-grh](<../../references/2008-granville-goldbach-refinements-grh.md>)
- [2010-bhowmik-schlage-puchta-mean-goldbach](<../../references/2010-bhowmik-schlage-puchta-mean-goldbach.md>)
- 1996-languasco-perelli-pair-correlation-goldbach
- [2021-goldston-suriajaya-goldbach-siegel](<../../references/2021-goldston-suriajaya-goldbach-siegel.md>)
- [2022-matomaki-merikoski-siegel-goldbach](<../../references/2022-matomaki-merikoski-siegel-goldbach.md>)
- [2003-hughes-rudnick-linear-statistics](<../../references/2003-hughes-rudnick-linear-statistics.md>)
- [2015-fiorilli-miller-surpassing-ratios](<../../references/2015-fiorilli-miller-surpassing-ratios.md>)
- [2023-drappeau-pratt-radziwill-one-level-beyond-2](<../../references/2023-drappeau-pratt-radziwill-one-level-beyond-2.md>)
- [2007-conrey-snaith-ratios-applications](<../../references/2007-conrey-snaith-ratios-applications.md>)
- [2026-inumaru-sugiyama-weighted-one-level](<../../references/2026-inumaru-sugiyama-weighted-one-level.md>)

## 尚待核对的文献细节

原方向引述的 Languasco–Perelli 与 Goldston 1990 的短区间具体指数仍属二手。合数模奇族的四类同余、导子协方差和单侧中央首矩已有独立逐项推导。对每个充分大偶数的完整正谱上界仍待证明。[合数模的核对](<合数模奇族方差的逆元项与中央单侧首矩.md>)

## 数值复算口径

用 Eratosthenes 筛枚举到 \(3999998\)。对每个 \(N\)，逐一取 \(p<N\) 并查 \(N-p\) 是否为素数，再按表前公式求和。作归一时使用 \(\mathfrak S(N)=2\prod_{2<r\le3999998}(1-(r-1)^{-2})\prod_{r\mid N,\ r>2}(r-1)/(r-2)\)，两处乘积均遍历素数 \(r\)。
