# Type II（双线性）成功案例调研 → 能否迁移到单 N 窗口命题

> 证据等级标记：**[文献]** 论文明确陈述；**[纸面]** 本报告自行推导（未经同行审阅）；**[数值]** 本报告实验；**[猜测]** 启发式/未证。
> 本报告不声称证明任何猜想。

## 0. 目标命题（复述）
单个大偶数 N，窗口 M∈[N^{1/2−δ},N^{1/2}]：
  B(N) = Σ_{m~M} Σ_k a_m b_k Λ(N−mk)（a,b 有界或素数型）要渐近，误差 o(N/log²N)。
等价地把被筛序列写成 A_N = {n = N−p}，问 Σ_{m∈W,k} α_m β_k 1_{A_N}(mk)。
奇偶模型 M3：a^{M3}_n = 1_P(N−n)(1+λ(n))。

### 0.1 统一判据（本报告用来逐案判断的“三把尺子”）
- **(D) 维数/自由度**：成功案例中，目标集是某个 ≥2 维格/数域元素的范数（或数字展开的乘积结构），双线性分解 n=mk 能“抬升”到该结构的乘法，Cauchy–Schwarz 之后剩下的变量仍是**线性**出现、且线性部分两两不成比例（有限复杂度）。单 N 哥德巴赫中 n=N−p 只有 1 维，抬升不存在。
- **(S) 稠密无结构**：A_N={N−p} 在 [1,N] 中密度 1/log N，没有 Fourier 乘积结构、没有代数结构；其“结构”全部来自素数本身（即被证命题本身）。
- **(A) 平均 vs 逐点**：大量突破（MRT、Tao 对数 Chowla、圆法）在对“目标参数”（移位 h 或 N）平均后成立；对单个 N，平均变量消失。

## 案例 1　Friedlander–Iwaniec：x²+y⁴（1998）

(a) **目标集**：{x²+y⁴ ≤ X}，约 X^{3/4} 个值，相对密度 X^{−1/4}。被筛的是“值是否为素数”。[文献]

(b) **Type II 来源**：n = x²+y⁴ = |z|²，z = x+iy² ∈ Z[i]。n=mk 的分解可**抬升**为 Gaussian 整数的乘法 z = w·v（范数乘法性）。稀疏条件“虚部是平方”是乘积 wv 的**坐标条件**，对每个因子是线性的。对 w 做 Cauchy–Schwarz 后，问题变成：对 v,v′，数 w 使两个关于 w 的线性型同时为平方——用 Jacobi 符号检测平方，靠 Z[i] 中的二次互反律得到实特征和（“spin”型）的相消。再配 FI 的 asymptotic sieve for primes。[文献：机制概述；细节见原文第 2–3 部分]

(c) **迁移到单 N 窗口命题需要什么、卡在哪**：
- 需要把 n = N−p = mk 抬升到某个 ≥2 维代数结构的乘法，并使“N−n 为素数”成为乘积的**坐标（多项式）条件**。但 A_N={N−p} 不是任何范数形式的像；“N−n 为素数”本身就是带奇偶性的素性条件，不是坐标上的代数条件。**卡在 (D)+(S)**。
- 前几轮已淘汰的“S³/高斯整数 spin”正是此机制的直接移植尝试。

(d) **结论：不可迁移**。[纸面]

(e) Friedlander–Iwaniec, *The polynomial X²+Y⁴ captures its primes*, Ann. of Math. 148 (1998) 945–1040（链接未逐条核验，按卷页检索）。

## 案例 2　Heath-Brown：x³+2y³（2001）；Heath-Brown–Moroz；Heath-Brown–Li（a²+p⁴）；附 Maynard 不完全范数形式

(a) **目标集**：x³+2y³ ≤ X，约 X^{2/3} 个值，密度 X^{−1/3}。HB–Moroz 推广到一般二元三次型；HB–Li：a²+p⁴（FI 的 y 限制为素数），值约 X^{3/4}/log X 个。Maynard（Forum Math. Pi 2020）：n 元范数形式中把约 n/4 以内的坐标置零后仍代表素数。[文献]

(b) **Type II 来源**：x³+2y³ = N_{Q(∛2)/Q}(x+y∛2)。“∛4 系数为 0”是**不完全范数形式**条件；n=mk ↔ 理想分解 α = βγ，条件变成关于 (β,γ) 的一个**双线性方程** B(β,γ)=0。对 γ 做 Cauchy–Schwarz：数 β 使 B(β,γ)=B(β,γ′)=0，即 3 维格中的一维子格计数，用几何数论处理，近对角部分（γ≈γ′）最难，要用单位群与精细格点估计。HB–Li 在 FI 框架中再叠加 y=p 素数（双重稀疏），Type II 仍来自 Z[i] 乘法，额外处理素数权重的分布。[文献：机制概述]

(c) **迁移**：与案例 1 同构——稀疏条件是“数域元素乘积的某个坐标为 0/为平方”，对每个因子是线性的。单 N 哥德巴赫里，n=N−p 没有坐标，n=mk 的因子 m,k 是 Z 中的元素（秩 1），不存在“乘积的另一个坐标”可以承载 “N−n 为素数”这一条件。**卡在 (D)**。
- 一个看起来可以借用的点：HB 的 Type II 能处理**比 1/2 更稀疏**的集合，说明 Type II 并不需要稠密性；但它需要的是**代数稀疏**（由线性/多项式条件切出），而 A_N 是**算术稀疏**（由素性切出），后者正是待证的东西。

(d) **结论：不可迁移**。[纸面]

(e) Heath-Brown, *Primes represented by x³+2y³*, Acta Math. 186 (2001) 1–84；Heath-Brown–Moroz, *Primes represented by binary cubic forms*, Proc. LMS 84 (2002)；Heath-Brown–Li, *Prime values of a²+p⁴*, Invent. Math. 208 (2017) 441–499（[Oxford 页面](<https://www.maths.ox.ac.uk/node/21887>)）；Maynard, *Primes represented by incomplete norm forms*, Forum Math. Pi 8 (2020)（[Oxford 页面](<https://www.maths.ox.ac.uk/node/34367>)）。

## 案例 3　Maynard 缺数字素数（2019）；Mauduit–Rivat 数字和（2010）

(a) **目标集**：十进制不含某个数字 a₀ 的整数，≤X 中约 X^{log9/log10} = X^{0.954} 个（密度 X^{−0.046}）。Mauduit–Rivat：问 s(p) mod m 的分布，即 Σ_p e(α s(p))，目标“集合”是稠密的，但被检测的函数有数字结构。[文献]

(b) **Type II 来源**：**Fourier 乘积结构**。1̂_A(θ) = Π_{i<k} Σ_{d≠a₀} e(d·10^i θ)。乘积结构给出：(i) Fourier 变换的 L¹ 范数**异常小**（比同样大小的随机集小一个 X 的正幂）；(ii) 大值谱稀疏，并集中在分母近似为 10 的幂的有理点附近；(iii) 混合矩估计。于是 Σ α_m β_k 1_A(mk) = ∫ Â(θ)·B(θ)dθ（B 为双线性指数和），用 L¹·L^∞ 加大筛控制 B 的大值即可。Mauduit–Rivat：用“进位引理”把数字函数截断成以 10^λ 为周期，van der Corput/CS 后，截断数字函数的 Fourier 变换同样是乘积，L^∞ 一致地小。[文献]

(c) **迁移**：Â_N(θ) = e(Nθ)·S_P(−θ)（素数指数和）。它没有乘积结构；除了主弧，谱上没有集中，次弧上的质量是“一般随机集”水平（已知 ∫|S_P| 为 N^{1/2+o(1)} 量级，见 Vaughan、Goldston 关于素数指数和 L¹ 范数的工作；常数未在此核对）。在这种情形下圆法只能用 L²（Parseval）——而 Parseval 对单个 N 恰好差一个因子，只对“几乎所有 N”有效。**卡在 (S)**。见 §9 实验 E2 中 L¹ 集中度的数值对比。

(d) **结论：不可迁移**。[纸面+数值（E2）]

(e) Maynard, *Primes with restricted digits*, Invent. Math. 217 (2019) 127–218，arXiv:1604.01041；Mauduit–Rivat, *Sur un problème de Gelfond: la somme des chiffres des nombres premiers*, Ann. of Math. 171 (2010) 1591–1646。

## 案例 4（深挖）　Green–Sawhney：primes of the form p²+nq²（2024）

(a) **目标集**：x,y 都是素数、且 x²+ny² 为素数（n≡0,4 mod 6）。≤X 的值约 X/(log X)² 个，权重 Λ(x)Λ(y) 是对**坐标**的素数限制。n=4 时即 FI 的“Gaussian primes conjecture”（x+2iy 为高斯素数且 x,y 素数）。已给出渐近公式。[文献，arXiv 摘要]

(b) **Type II 来源**（据原文 §1.2、§4、§7 的目录与摘要）[文献]：
- 在 Q(√−n) 里做 Type I/II（DFI 型数域筛），γ = αβ。式 (1.2) Σ f(x)f′(y)1_{x²+4y²素} 对 (f,f′) 是双线性的；Type II 形如 Σ_{α,β} a_α b_β f(Re αβ) f′(Im αβ)。
- **关键几何事实**：固定 α，β∈Z² ↦ (Re αβ, Im αβ) 是秩 2 的**线性**映射；对 α,β 做 Cauchy–Schwarz 后，f, f′ 在一族**线性型**上取值，不同 α,α′ 给出两两不成比例的线性型 → 有限复杂度系统 → 被 Gowers（box/Gowers–Peluse）范数控制。
- 线性型的系数随 α 变化，单个 box 范数不够，用 **concatenation 定理**（Kuca；Kravitz–Kuca–Leng 的定量版）把“对很多方向平均的 box 范数”升级为真正的 U^s 范数。
- 再用 **Leng–Sah–Sawhney 准多项式逆定理**，把 Λ = Λ_Cramér + (U^s 小) 的分解做到足够强的定量（要压过对数损失）。结构部分 Λ_Cramér 用 Hecke Größencharakter 与 Type I 处理（§8）。
- 一句话：**被 Gowers 范数控制的是“坐标上的权重 f(x)f′(y)”，而不是目标集本身**；Type II 有效，是因为数域乘法把坐标变成了乘积的双线性函数，固定一个因子后是秩 2 线性的。

(c) **迁移到 p+p₁p₂=N**（核心推导，[纸面]）：
1. 对应关系：GS 的 Type II Σ a_α b_β f(Re αβ)f′(Im αβ) ↔ 哥德巴赫 Type II Σ_{m,k} α_m β_k f(mk)，其中 f(n)=Λ(N−n)。
2. 对 k 做 Cauchy–Schwarz：Σ_{m,m′} α_m ᾱ_{m′} Σ_k f(mk) f(m′k)。内层 = Σ_k Λ(N−mk)Λ(N−m′k)：**一个变量 k 上的两个线性型，线性部分 m 与 m′ 成比例** → 无限复杂度（与孪生素数同型）。任何 U^s 都控制不了它。对 m 做 CS 对称地失败。再做 CS 只会产生更多“同一变量上成比例的对”，因为 Z 的秩是 1。
3. 几何说法：曲面 {p+mk=N} ⊂ A³ 是双曲抛物面，其上的线性族只有直线（固定 m₀ 后 p=N−m₀k）。在每条直线上 (k, N−m₀k) 是二元系统。GS 所需的“≥2 维线性族，且三个素性条件都是其上两两独立的线性型”在这个曲面上**不存在**。
4. **对 N 平均就回到可控情形**：把 N 也当变量，(N,k) ↦ N−mk, N−m′k 线性部分 (1,−m),(1,−m′) 不成比例 → 有限复杂度 → Gowers 控制成立 → 只给“几乎所有 N”（这本来就已知）。所以问题“对单个 N 是否会掉回平均”的回答是**会，而且精确地掉在这一步**：GS 需要的那个额外自由变量，恰好就是单 N 约束去掉的那个变量。
5. 另一种想把 Type II 化为 Gowers 范数的方式：直接要求“目标序列 a_n=1_P(N−n) 减去模型后 U^s 小，从而窗口 Type II 正确”。这条路**被 M3 门直接否掉**：窗口 Type II 和是 ⟨a, g⟩，其中 g = 1_{窗口内 P₂}；而 g 本身是伪随机的（不是结构化的），对偶 U^s 范数无界，所以 ⟨a−a′, g⟩ 不能由 ‖a−a′‖_{U^s} 控制。具体地，取 a′=a^{M3}，有 a^{M3}−a^P = a^P·λ，λ 在 g 的支撑上恒为 +1，Type II 差 = B1(P)（量级为 main 的常数倍）；而 ‖a^P λ‖_{U^s} 在数值上与“随机符号” a^P·ε 无法区分（§9 实验 E1）。

(d) **结论：对单 N 不可迁移；对平均 N 可迁移（但无新意）**。深挖得到的正面信息只有一条结构性判据——“Type II 能被 Gowers 范数控制 ⇔ 双线性抬升后固定一个因子，剩下的是秩 ≥2 的线性映射”。[纸面]；“目标序列的 U^s 范数控制不了窗口 Type II”有 M3 反例 [纸面+数值 E1]。

(e) Green–Sawhney, *Primes of the form p²+nq²*, [arXiv:2410.04189](<https://arxiv.org/abs/2410.04189>)（Acta Math. 待刊，据 Sawhney CV）。

**最小可检验命题 L4（M3 门）**：
> L4：存在 s 与 c>0，使对任意两个在水平 1/2 上 Type I 一致的序列 a, a′（支撑在 [1,N]，被 a^P 控制），有 |TII_W(a) − TII_W(a′)| ≤ C‖a−a′‖_{U^s}^c · main + o(main)。
预测：在 (a^P, a^{M3}) 上 L4 失败——左边约等于 B1(P)/main 的常数，右边与随机符号基线相同。检验见 §9 E1。

## 案例 5　Duke–Friedlander–Iwaniec：二次同余根的等分布（1995）；Merikoski：n²+1 的最大素因子（2023）

(a) **目标**：DFI——ν²≡D (mod p) 的根 ν/p 在 p 跑遍素数时于 [0,1) 等分布（D<0；Tóth 2000 处理 D>0），即 Weyl 和 Σ_{p≤x}Σ_{ν}e(hν/p)=o(π(x))。模是素数（在素数中稠密）。Merikoski——P⁺(n²+1) > n^{1.279} 无穷多次（改进 de la Bretèche–Drappeau 的 1.2182）。[文献]

(b) **Type II 来源**：DFI——Gauss 对应：模 m 的根 ↔ 判别式 D 的二元二次型/Heegner 点；模 m·k 的根由模 m 与模 k 的根经**型的复合**得到，于是合数模上的 Weyl 和成为自守对象（Poincaré 级数、Kloosterman 和）上的双线性形式，用谱大筛估计。Merikoski——摘要明确：“新 Type II 估计 + Harman 筛”，Type II 用 Deshouillers–Iwaniec 的 Kloosterman 和线性型界证明。这里的 Type II 是**对模 d=d₁d₂（d | n²+1）的双线性和**，对 n 的求和是长的、光滑的。[文献]

(c) **迁移**：
- 单 N 情形的“根结构”是平凡的：d | N−p ⇔ p ≡ N (mod d)，只有一个剩余类，没有可复合的“根”；CRT 之外没有额外乘法结构。谱/Kloosterman 输入在哥德巴赫中只给 Type I 水平（BFI 型，已淘汰）。
- Merikoski 型 Type II（对模的双线性）在哥德巴赫中的类比是“N−p 的最大素因子”类结果（P⁺(N−p) > N^θ），这是 Type I×光滑长和的问题，**不破奇偶**，到不了 N=p+p′。
- **卡在**：(S)（无代数根结构）+ 所给的“Type II”本质是**模上的**双线性，不是被筛序列上的素×素。

(d) **结论：不可迁移（对目标命题）**。[纸面]

(e) Duke–Friedlander–Iwaniec, *Equidistribution of roots of a quadratic congruence to prime moduli*, Ann. of Math. 141 (1995) 423–441；Tóth, Math. Ann. (2000)；Merikoski, *On the largest prime factor of n²+1*, J. Eur. Math. Soc. 25 (2023)（[Helsinki 页面](<https://researchportal.helsinki.fi/sv/publications/on-the-largest-prime-factor-of-nsup2sup-1/>)，摘要已核对）。

## 案例 6　Matomäki–Radziwiłł–Tao 平均 Chowla；Tao–Teräväinen；Helfgott–Radziwiłł

(a) **目标**：MRT（2015）：Σ_{h≤H}|Σ_{n≤x}λ(n)λ(n+h)| = o(Hx)（H→∞ 任意慢），即**对移位 h 平均**的二点 Chowla。MRT“von Mangoldt 与高阶除数函数的相关 I/II”：Σ_{h≤H}|Σ Λ(n)Λ(n+h) − 预期|，H ≥ x^{8/33+ε}。Tao–Teräväinen：奇数阶对数 Chowla；以及“几乎所有尺度”上 Cesàro 版本成立（对数密度为 0 的例外尺度集）。Matomäki–Radziwiłł–Tao–Teräväinen–Ziegler：短区间高阶一致性（平均版）。[文献，凭记忆列出，细节以原文为准]

(b) **Type II 来源**：λ 的**完全积性**免费提供双线性分解（λ(pm) = −λ(m)，Ramaré 恒等式），配合**对短区间/对移位平均**把问题变成 Dirichlet 多项式的均值与大值估计（Halász–Montgomery、MR 方法）。对 Λ 的相关则用 Heath-Brown 恒等式 + 对 h 的平均 + 圆法/短区间指数和。[文献]

(c) **迁移**：
- 哥德巴赫中 h ↔ N。对 h 的平均 ↔ 对 N 的平均：“几乎所有偶数 N”及其短区间版本正是这一机制的产物，早已知道。
- 单个 N 时平均变量消失；λ 的乘法结构对 Λ(N−n) 不起作用（Λ 没有 Λ(pn)=±Λ(n) 这样的对称性）。
- **卡在 (A)**。

(d) **结论：不可迁移**（只能给平均 N）。[纸面]

(e) Matomäki–Radziwiłł–Tao, *An averaged form of Chowla's conjecture*, Algebra & Number Theory 9 (2015)；Matomäki–Radziwiłł–Tao, *Correlations of the von Mangoldt and higher divisor functions I/II*；Tao–Teräväinen, *Odd order cases of the logarithmically averaged Chowla conjecture*（J. Théor. Nombres Bordeaux 2018）及 *The structure of logarithmically averaged correlations of multiplicative functions*（Duke 2019）（卷号凭记忆，未逐条核验）；Helfgott–Radziwiłł 见案例 7。

## 案例 7（深挖）　Tao 对数二点 Chowla（2016）；Helfgott–Radziwiłł（2021）；Pilatte（2023）

(a) **目标**：Σ_{n≤x} λ(n)λ(n+1)/n。Tao：o(log x)；Helfgott–Radziwiłł：O(log x/(log log x)^{1/2})；Pilatte：≪ (log x)^{1−c}，并说“用现有方法看来是最优的”。**移位 h=1 固定（逐点于 h）**，但对 n 取**对数平均**。[文献，arXiv 摘要已核对]

(b) **机制**：
- Tao：熵减（entropy decrement）+ 膨胀恒等式 λ(pn)λ(pn+ph) = λ(n)λ(n+h)。在对数平均下，把 n 换成 pn 只改变尺度，不改变权重；熵减论证说明对大多数 p，“限制到 p|n 并乘以 p”近似于不限制，从而移位 1 的相关 ≈ 对 p 平均的移位 p 的相关；后者由 MRT 短区间结果（对移位平均）处理。[文献]
- Helfgott–Radziwiłł：把上面写成算子语言——顶点为 (N,2N] 中整数，n 与 n±p（p | n）相连的图在几乎处处意义下是强局部扩张图（特征值 O(√ℒ)，接近“局部 Ramanujan”）；λ 几乎是“反特征函数”，扩张性把二点相关压到 MRT 的短区间均值。Pilatte 把扩张/谱界做到 (log x)^{1−c}。[文献]
- 本质：**λ 在两个位置上都完全积性** + **尺度可以自由移动（对数平均）** + **对短区间平均的已知结果**。

(c) **迁移到单 N 窗口命题**（[纸面]推导）：
1. **哥德巴赫中移位与尺度重合**。Chowla 的类比是 Σ_{n≤x}λ(n)λ(n+h)，h 固定、x→∞；哥德巴赫卷积 G(N)=Σ_{n<N}λ(n)λ(N−n) 相当于“h≍x”的相关——尺度被 N 锁死，对 n 做对数平均会把质量集中到 n 很小的地方（变成 λ 在 N 附近短区间上的问题），失去 Tao 论证需要的“x ≫ h·p”空间。
2. **膨胀把目标 N 移到 pN**：G(N) = Σ_{m<pN, p|m} λ(m)λ(pN−m)。如果熵减能把 p·1_{p|m} 换成 1，得到 G(N) ≈ E_{p~P} G(pN)/p，即单个 N 被归约为**稀疏目标族 {pN : p~P}** 上的平均。但 Σ_p G(pN) = ∫ S_λ(α)² S_P(−Nα) dα，S_P(−Nα) 大的地方是 α ≈ (a+jq)/(qN)，共约 Nφ(q) 个点，分母约 qN ≈ X/P（X=PN）。对这些点用大筛，得到的恰好是**平凡界**（与主项同阶，一点不省）。要省，需要 λ 在模 ≈ X^{1−o(1)} 的等差数列中的分布——远超 EH，已知方法完全达不到。
3. **对真正需要的对象，膨胀直接失效**：哥德巴赫需要 Λ*Λ(N)；区分 M3 需要 Σ_p λ(N−p)（即 Λ*λ）。Λ 没有 Λ(pn)=±Λ(n) 的对称性，熵减/扩张论证需要两个因子都对膨胀协变。据本报告所知，即便在对数平均下，Σ_{n≤x} Λ(n)λ(n+1)/n = o(log² x) 这类“一端为素数”的二点相关也仍未解决（[文献·凭记忆，未逐条核对]）。
4. **逐点版本的可能性**：(i) Chowla 的 Cesàro 逐点（对每个大 x）仍开放；Tao–Teräväinen 只得到对数密度为 1 的尺度集合。(ii) 对于“目标 N 逐点”，以上 1–3 表明连 λ*λ 都会被归约到更难的大模问题；对 Λ*λ、Λ*Λ 则机制不适用。
5. **M3 门**：本案例的命题对象（λ*λ）与 M3 区分所需的对象（Λ*λ）不同，即使 λ*λ(N) 逐点得到控制，也不能区分 P 与 M3（M3 的“伪素数”权重 1+λ(n) 加在 n 上，λ*λ 不涉及 Λ）。[纸面]

(d) **结论：不可迁移**（卡在 (A)：需要对数尺度平均；外加 Λ 无膨胀对称性）。[纸面]

(e) Tao, *The logarithmically averaged Chowla and Elliott conjectures for two-point correlations*, Forum Math. Pi 4 (2016)；Helfgott–Radziwiłł, *Expansion, divisibility and parity*, [arXiv:2103.06853](<https://arxiv.org/abs/2103.06853>)；Pilatte, *Improved bounds for the two-point logarithmic Chowla conjecture*, [arXiv:2310.19357](<https://arxiv.org/abs/2310.19357>)（JAMS 已接收，据作者主页）。

**最小可检验命题 L7**：
> L7：单 N 的 Λ*λ(N)=Σ_{p<N}λ(N−p) 可以由 λ 的膨胀对称性 + λ 的短区间均值推出为 o(π(N))。
判定：在纸面上就不成立（Λ 不协变，第 3 点），不需要数值。作为对照，§9 E1 顺带给出 Σ_p λ(N−p)/π(N) 的数值（猜想上很小，但证明它就等于破奇偶）。

## 案例 8　2020–2026 其他新 Type II / 相关技术

| 工作 | (a) 目标/稀疏性 | (b) Type II（或关键新输入）来源 | (c) 卡点 | (d) 结论 |
|---|---|---|---|---|
| Merikoski, *X²+(Y²+1)² 与 X²+(Y³+Z³)² 也捕获其素数*（[arXiv:2112.03617](<https://arxiv.org/abs/2112.03617>)） | FI 型，y 换成更稀疏的多项式值 | Z[i] 乘法（FI 框架）+ 处理多项式系数序列的谱/Kloosterman 输入 | (D) 同案例 1 | 不可迁移 [纸面] |
| Grimmelt–Merikoski, 除数函数扭相关 / SL₂(R) Poincaré 级数离散平均 | Σ d(n)d(n+h) 型及其扭曲 | SL₂(R) 谱理论；d=1*1 本身是 Type I×Type I | 单 N 的 Σ d(n)d(N−n) 早已可解；难点在把 d 换成素×素，这里没有处理 | 不可迁移 [纸面] |
| Pascadi, 例外 Maass 形式的大筛（[arXiv:2404.04239](<https://arxiv.org/abs/2404.04239>)）；光滑数在大模等差数列中（Compositio 2025） | 分布水平（Type I 方向） | 改进 Kloosterman/谱输入中的例外特征值依赖 | 属于“只给 Type I 水平”类，已淘汰 | 不可迁移 [文献+纸面] |
| Lichtman, *Primes in APs to large moduli, and Goldbach beyond the square-root barrier*（arXiv:2309.08522） | 固定剩余类 a=N，模超过 √x（三重良分解权） | BFI/Maynard 型 Kloosterman 方法，单剩余类 | 改进的是哥德巴赫**上界**筛常数（Type I 水平 > 1/2）；不破奇偶 | 不可迁移，但对“Type I 水平>1/2 时 Ford–Maynard 阈值 δ 是否可降”有参考价值 [文献·标题已核对，内容凭记忆] |
| Guth–Maynard, Dirichlet 多项式大值新估计（2024，arXiv 编号凭记忆为 2405.20552） | 零点密度 → 几乎所有短区间素数 | 大值估计（类 Type II 的 Dirichlet 多项式输入） | 对区间平均，(A) | 不可迁移 [纸面] |
| Green–Sawhney 后续：高斯素数中的 corners（GS 文中预告） | 二维线性型 | Gowers + 数域 | 依赖 ≥2 维，(D) | 不可迁移 [纸面] |
| Ford–Maynard, prime-producing sieves（arXiv:2407.14368） | 背景文献：给出 Type I/II 范围的阈值 | — | 本题命题的出处 | — |

**补充观察（[纸面]）**：所有真正突破奇偶的案例（1、2、3、4，及 Merikoski 2112.03617）的目标集都满足下列之一：
- 是 ≥2 维数域/格中元素的范数，且稀疏条件是乘积的**坐标**条件（代数稀疏）；
- 指示函数有 **Fourier 乘积结构**（数字）。
其余“新 Type II”（5、6、7、Pascadi、Lichtman、Guth–Maynard）要么给的是 Type I 水平，要么是模上的双线性，要么依赖对移位/尺度/区间平均。**没有任何一个案例的 Type II 是对“素数的加性平移集”逐点得到的**。

## 9. 数值实验（模型门）

### E1　L4（目标序列的 Gowers 范数能否控制单 N 窗口 Type II）
序列（n<N）：d = a^{M3}−a^P = a^P·λ；r₀..r₄ = a^P·ε（5 个随机符号种子，给涨落尺度）；c = a^P·χ₄（结构化对照）。
“U² 非平凡能量” = (加性能量 − 平凡四元组)/平凡四元组；U³ 为 40 个偶数 h 上 Δ_h f 的同一量的加权平均。TII = Σ_{n=p₁p₂, p₁∈[N^{1/2−δ},N^{1/2}]} f(n)/main。

| N | main | U²：d | U²：r（5 种子范围） | U²：c | U³：d | U³：r 范围 | U³：c |
|---|---|---|---|---|---|---|---|
| 10⁶ | 10804 | 0.0107 | −0.0005 … 0.0028 | 4.7×10³ | 0.0002 | −0.0003 … 0.0012 | 218 |
| 4·10⁶ | 35260 | 0.0093 | −0.0013 … 0.0007 | 1.5×10⁴ | 0.0008 | −0.0002 … 0.0005 | 544 |

| N | δ | B1(P) | B1(M3) | TII(d)=B1(M3)−B1(P) | TII(r) 范围 | TII(c) |
|---|---|---|---|---|---|---|
| 10⁶ | 0.05 | 0.201 | 0.402 | **0.201** | −0.009 … 0.008 | 0.002 |
| 10⁶ | 1/6 | 0.701 | 1.402 | **0.701** | −0.011 … 0.019 | −0.003 |
| 4·10⁶ | 0.05 | 0.212 | 0.424 | **0.212** | −0.001 … 0.005 | −0.0001 |
| 4·10⁶ | 0.1 | 0.419 | 0.838 | **0.419** | −0.001 … 0.010 | −0.002 |
| 4·10⁶ | 1/6 | 0.702 | 1.404 | **0.702** | −0.003 … 0.014 | −0.002 |

另：Σ_p λ(N−p)/main = −0.0029（10⁶）、−0.0020（4·10⁶）。

**读法**：
- 结构化扰动 c：Gowers 能量巨大（10³–10⁴），窗口 Type II ≈ 0。
- 奇偶扰动 d（=M3−P）：Gowers 能量与随机符号同为 10⁻²–10⁻³ 量级（U² 比随机基线大数倍，并随 N 缓慢下降 0.0107→0.0093；折算到范数本身是 (1.01)^{1/4}≈1.003 倍，可以忽略），而窗口 Type II 差恰为 B1(P)，约 0.2–0.7·main，**不随 N 衰减**。
- 两者方向正好相反：**Gowers 范数和窗口 Type II 看的是正交的信息**。L4 在 (a^P, a^{M3}) 上失败。[数值；与 §4(c)5 的对偶范数论证一致，纸面]
- 诚实保留：U² 中 d 相对随机基线的数倍超出未解释（可能来自小素数对 λ 与 1_P(N−·) 的联合偏差），不影响结论（相差 6 个数量级）；这只是 N≤4·10⁶ 的数据。

### E2　(S)：Fourier 谱集中度 κ(A) = (1/L)Σ_ξ|Â(ξ)| / √|A|（Z_L 上）
| L | 缺数字 7 | 同密度随机集 | A_L={L−p} | 同密度随机集 |
|---|---|---|---|---|
| 10⁵ | 0.118 | 0.570 | 0.653 | 0.843 |
| 10⁶ | 0.079 | 0.607 | 0.652 | 0.851 |
| 10⁷ | 0.052 | 0.640 | 0.651 | 0.856 |

**读法**：缺数字集的 κ 按 ≈L^{−0.18} 衰减（谱集中，正是 Maynard 方法所依赖的），素数平移集的 κ 稳定在 0.65，与随机集同阶（比随机略小，来自主弧/小素数局部结构的常数因子），**不衰减**。Maynard 型“以 Fourier 结构供给 Type II”对 A_N 没有可用的结构。[数值]

## 10. 总表与结论

| # | 案例 | Type II 来源 | 单 N 卡点 | 结论 | 证据 |
|---|---|---|---|---|---|
| 1 | FI x²+y⁴ | Z[i] 范数乘法 + 坐标条件 + Jacobi 符号相消 | (D)(S) | 不可迁移 | 纸面 |
| 2 | HB x³+2y³ / HB–Moroz / HB–Li / Maynard 不完全范数 | 数域乘法 + 双线性坐标方程 + 几何数论 | (D) | 不可迁移 | 纸面 |
| 3 | Maynard 缺数字 / Mauduit–Rivat | Fourier 乘积结构（L¹ 小、谱稀疏） | (S) | 不可迁移 | 纸面+数值 E2 |
| 4 | Green–Sawhney p²+nq² | 数域乘法 → 秩 2 线性型 → concatenation + 准多项式逆定理 | (D)：Z 秩 1，CS 后为成比例线性型；对 N 平均即恢复 | 单 N 不可迁移；平均 N 可迁移（无新意） | 纸面+数值 E1 |
| 5 | DFI / Merikoski n²+1 | 型复合 + 谱大筛 / 模上的双线性 + DI Kloosterman | (S)，且只是模上的 Type II | 不可迁移 | 纸面 |
| 6 | MRT / Tao–Teräväinen | λ 积性 + 对移位/区间平均 | (A) | 不可迁移 | 纸面 |
| 7 | Tao / HR / Pilatte 对数 Chowla | 熵减 / 局部扩张图 + 膨胀对称 + MRT | (A)；目标 N 被膨胀到 pN，归约成大模问题；Λ 无膨胀对称 | 不可迁移 | 纸面 |
| 8 | Merikoski 2112.03617、Grimmelt–Merikoski、Pascadi、Lichtman、Guth–Maynard | 见 §8 表 | (D)/Type I 水平/(A) | 不可迁移 | 纸面（部分文献信息凭记忆） |

**主结论**（[纸面]，有数值佐证）：
1. 已知的每一个“真正拿到 Type II、突破奇偶”的案例，Type II 都来自目标集**自身之外**的结构（≥2 维代数乘法或 Fourier 乘积结构），而且这种结构把 n=mk 抬升成“固定一个因子后、对另一个因子是秩 ≥2 的线性映射”。单 N 哥德巴赫中 A_N={N−p} 没有这种结构；唯一的额外自由度只有对 N 平均，而那只给出已知的“几乎所有 N”。
2. Gowers 路线（案例 4）在单 N 上的失败点可以精确定位：对 k 做 CS 得到 Σ_k Λ(N−mk)Λ(N−m′k)，这是一个变量上的两个成比例线性型（孪生素数型），无限复杂度。几何说法：曲面 p+mk=N 上的线性族只有直线。
3. “用目标序列的 U^s 范数控制窗口 Type II”（L4）被 M3 门否定：M3−P 在 U²/U³ 上与随机符号无法区分，窗口 Type II 差却稳定为 B1(P)≈0.2–0.7·main。
4. 对数平均 Chowla（案例 7）的逐点化：对 λ*λ 会把单 N 归约到 λ 在模 ≈X^{1−o(1)} 的等差数列中的分布（大筛只给平凡界）；对 Λ*λ（M3 门真正需要的对象）机制直接失效。
5. 没有发现“值得深挖”的迁移方向。可留档的正面产出：一条判据——“Type II 能被 Gowers/代数方法供给 ⇔ 存在双线性抬升，固定一个因子后为秩 ≥2 的线性映射”——可以作为今后新想法的快速筛查门（与 M3 门互补：M3 门检验“是否用到奇偶敏感的信息”，秩门检验“是否存在足够的线性自由度”）。[纸面，猜测性质的经验规律，非定理]

**诚实声明**：本报告没有证明任何猜想；案例 6、8 中部分卷号/编号凭记忆，已标注；检索计数约 20 次（按每个查询词单独计数），未超过 25。
