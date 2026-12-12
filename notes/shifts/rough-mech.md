# rough-mech：粗糙数上"看见素数 vs 两大素数之积"的机制类型（2026-12-02）

方向：rough-mech。脚本：rough-mech/（lipschitz_gap.py、hq_check.py，输出 *_out.txt）。

## 结论（10 行以内）

2. **K-A 对 A_N 全死**：A_N 由素性定义，所以任何抬升的事件在纤维上都是常数（G5）；它的 Fourier 变换就是 S_P，Mellin 变换就是 Σ_p(N−p)^{it}，都只是平方根随机（(S)）。11-30 的 [TypeII成功案例迁移](<../sieve/TypeII成功案例迁移.md>) 已逐案判过 FI/HB/Maynard/GS/DFI/Merikoski/MRT/Tao。本节新增 BHP/Harman（Mellin 稀疏），结论同样是死。【纸面】
3. **K-B 是唯一已知能对单个 N、在粗糙数上工作的机制**：Matomäki–Merikoski [arXiv:2112.11412](<https://arxiv.org/abs/2112.11412>) 在 Siegel 零假设下对 h=O(X) 一致给出 ΣΛ(n)Λ(±n+h) 的渐近（只读了摘要）。但 使用已形式化的 Dirichlet GRH，所以没有 Siegel 零，"例外世界"是空的。死。【文献摘要＋纸面】
4. **K-C 是唯一幸存的形式，但它就是 O14（Chen κ₂）**。H_q(θ)：Σ_{√N<q≤N^θ, q 素} log q·(π(N;q,N) − 期望) = o(N/log N)，θ∈(1/2,2/3]。ν_rough 违反它，偏差/期望为 0.18–0.25；真值误差 ≤1%（N≤1.6·10⁷）。按余因子 A 拆开后（§4）：A 为合数的块在 ν_rough 下偏差**恰为 0**，全部偏差落在 "A 素" 块。这一块就是 Chen 计数 #{N−p=qA}。文献（§4.2）：素数模在水平 >1/2 上只有单侧的 Brun–Titchmarsh 平均（Fouvry 1985、Baker–Harman 1998），已知的渐近结果全都要求良分解。【纸面＋数值＋文献摘要/记忆】
5. **K-D 圆法**：Parseval 的溢出量 = 1/密度，粗糙尺度上 ≈ log N；L¹·L^∞ 的溢出 ≥ (∫|S_P| ≫ √N，见 Vaughan 1988)×(sup|T| ≥ ‖γ‖₂)。单侧"Re ≥ −εN"绕不过去：模长界对符号对称。数值：ν_rough 只把次弧 ∫|S|² 改变 13–16%，却把次弧的第 N 个系数推动 −0.76·r(N)；r(N)/‖F‖_{L¹(次弧)} = 0.14–0.19。所以 c ≥ 0.2 的"c·‖F‖₁"型界都排除不了 ν_rough。【数值，N≤4·10⁶】
6. 原题库 (3,3) 格子（§4.3）：τ₃ 里藏着一个光滑变量 s≥N^{0.27}，所以格子在 b₁b₂≤N^{1−δ} 时可以按格点计数，在 b₁b₂≤N^{≈1.026} 时落在 DFI/BC 带，剩下 a_i 靠近 N^{1/3} 的部分是 O24 核心。单侧"Re≥−εn"被"杀 P₂+P₂"型对手以坏符号违反。【纸面梗概】

## 1. 案例清单（机制一行；链接）

| 案例 | 粗糙尺度看见奇偶的机制 | 类 | 证据 |
|---|---|---|---|
| Friedlander–Iwaniec x²+y⁴（[arXiv:math/9811185](<https://arxiv.org/abs/math/9811185>)） | Z[i] 乘法，稀疏条件是乘积坐标条件，加 Jacobi 符号抵消 | K-A | 文献（11-30 报告） |
| Heath-Brown x³+2y³（[ORA](<https://ora.ox.ac.uk/objects/uuid:8694dac1-d964-4bd9-a626-1759af94b354>)）；HB–Li a²+p⁴（[Oxford](<https://www.maths.ox.ac.uk/node/21887>)）；Maynard 不完全范数形式 | 不完全范数形式，加几何数论 | K-A | 同上 |
| Maynard 缺数字（[arXiv:1604.01041](<https://arxiv.org/abs/1604.01041>)）；Mauduit–Rivat；Bourgain（[arXiv:1307.0398](<https://arxiv.org/abs/1307.0398>)） | Fourier 乘积结构，L¹ 异常小 | K-A | 文献（11-30 E2 数值） |
| Green–Sawhney p²+nq²（[arXiv:2410.04189](<https://arxiv.org/abs/2410.04189>)） | 数域乘法给出秩 2 线性型，加 concatenation 与准多项式逆定理 | K-A | 摘要已读 |
| Merikoski X²+(Y²+1)²（[arXiv:2112.03617](<https://arxiv.org/abs/2112.03617>)） | FI 框架加谱输入 | K-A | 摘要 |
| Baker–Harman–Pintz 0.525（[PLMS 83](<https://academic.oup.com/plms/article-abstract/83/3/532/1479119>)） | 区间指示函数是 log 坐标下的卷积核，Mellin 局部化在 \|t\|≤x/h，所以 Type II 化成 Dirichlet 多项式均值。Harman 筛丢掉正号项 | K-A（Mellin）＋Harman | 记忆＋书目 |
| DFI 二次同余根（[Annals 141](<https://annals.math.princeton.edu/1995/141-2>)）；Deshouillers–Iwaniec 1982 | 型复合与谱方法；**模**可分解 | K-A/谱 | 11-30 报告 |
| Heath-Brown 1983 / Matomäki–Merikoski 2112.11412 | Siegel 零使 λ≈χ，奇偶变成 Type I | K-B | 摘要 |
| Sawin–Shusterman（[NSF PAR](<https://par.nsf.gov/biblio/10418248-chowla-twin-primes-conjectures-over-mathbb-_q>)） | Pellet：μ 是系数的代数函数 | K-F（O19） | atlas |
| Goldfeld 1969 / Chen 切换 | log n = Σ_{p^k\|n} log p，至多一个 >√n 的素因子 | K-C | 记忆 |

## 2. 闸门表（硬套 A_N 或 Σα_mβ_nΛ(N−mn)，m,n∈(N^{1/3},N^{2/3})）

| 机制 | ν_rough 门 | 秩/G5/G6.c′/R | 死因 |
|---|---|---|---|
| K-A 范数抬升 | — | G5：素性在纤维上为常数，推前后回到 O24 | 死（已知，11-30） |
| K-A Fourier/Mellin 稀疏 | — | (S)：Â_N = e(Nθ)S̄_P，L¹≈√N | 死；平方根障碍见 §3(a) |
| K-A 谱/Kloosterman | 满足（奇偶盲） | 需要 WF 模；单剩余类、素数模不可分解 | 只给水平（H_B），死 |
| Harman 丢项 | — | P₂ 项在 Buchstab 中带负号，不可再分解 | 归入窗口路线/O14 |
| K-B Siegel | 在 Siegel 世界里 ν 违反模 q 的 Type I | — | Dirichlet GRH ⇒ 世界为空，死 |
| K-C H_q | **违反**（偏差 ≍ N/log N） | 秩 1（素数模） | 幸存，但等价于 O14，水平缺口 θ>1/2（素数模） |
| K-D 模长圆法 | 满足（只改变范数的 O(1/√log N) 相对量，§3(a)） | — | 死 |
| K-E 正性 | M3p 满足（K1） | Fejér 核需要对 N 平均（O12） | 死 |

## 3. 专题

**3(a) 圆法**。Σα_mβ_nΛ(N−mn) = ∫ S_Λ T e(−Nθ)。次弧上任何只用 |S|、|T| 的界，都至少是 ‖F‖_{L¹(m)}，其中 F = S·T。对稀疏集，Parseval 给出 ‖F‖₁/主项 ≈ 1/√(δ_Aδ_B)；Hölder 给出 ≥ √N·‖γ‖₂。单个 N 需要的是 F 的**第 N 个 Fourier 系数**的符号信息，而 N-一致的范数做不到这一点。ν_rough 在数值上正好落在这个缝里（结论第 5 条）。原题库 (3,3) 的"Re ≥ −εN"是单侧写法，但模长界本来就是双侧的；单侧要变得有用，必须有被积函数的正性来源，而 e(−Nθ) 不是正定核（K1/O11）。

**3(b) 额外变量**。试过以下几种，都没有逃出：(i) 四元数/高斯抬升，G5；(ii) 对线性型系数 (A,B) 平均，即 N=Ap₁+Bp₂，这正是 (3,3) 核心的结构，但切换后回到 K-C 和 Chen；(iii) Vaughan 中隐藏的光滑变量 s，只在 b₁b₂ ≤ N^{1+0.0128} 时有用；(iv) 对 N 平均，O12。

**3(c) 单侧/正性**。K1：逐项正性对 M3p 成立。单个 N 上没有正定核。下界要求 P₂ 计数的上界 κ₂<2，即 O14。

## 4. 幸存者精确陈述与收缩

### 4.1 H_q 与 split_by_A

H_q(θ)，θ∈(1/2,2/3]：对每个充分大偶数 N，
  T(N) := Σ_{√N<q≤N^θ, q 素, q∤N} log q·#{p<N : p≡N (mod q)} = Σ_q log q·π(N)/(q−1) + o(N/log N)。

记 A=(N−p)/q∈[1,√N)。把 T 拆成三块：T_{A 素, A>z}、T_{A 素, A≤z}、T_{A 合}，其中 z=N^{1/3}。

- **代数事实【纸面严格】**：ν_rough 只改动粗糙的 N−p。q>√N 时，N−p=qA 是粗糙数 ⇔ A 是素数且 A>z。所以 ν_rough 的偏差 = T_{A 素, A>z}，另外两块不变。
- **数值**（hq_check.py 的 split_by_A，输出 hq_split_out.txt）：

| θ | N | (T−E)/E | A 素块占 T | ν_rough 偏差/E | ν 下 A 合数块 Σλ/T_合 |
|---|---|---|---|---|---|
| 0.55 | 10⁶ | −0.0099 | 0.313 | 0.252 | −0.41 |
| 0.55 | 1.6·10⁷ | −0.0013 | 0.257 | 0.223 | −0.32 |
| 2/3 | 10⁶ | −0.0064 | 0.364 | 0.198 | −0.48 |
| 2/3 | 1.6·10⁷ | −0.0002 | 0.299 | 0.176 | −0.38 |

  （另有 2·10⁶、4·10⁶、8·10⁶ 三档，数值同量级。）

**读法**：
- 对 ν_rough 而言，A 为合数的块完全不可见（偏差恰为 0）。A 为合数时，N−p 带一个 ≤N^{1/4} 的素因子，且 Ω(N−p)≥3。
- 完整的 ν 在合数块上也有偏差（−0.3 到 −0.5），因为那里 λ(N−p)=−λ(A) 由 Ω(A) 决定。但这一块的奇偶与 r(N) 无关：一个对手若只翻转"P₃ 型"的 N−p，不会改变 r(N)。所以 H_q 比破奇偶所需的更强，它多含了一块与哥猜无关的奇偶。
- **收缩后的待证陈述**：
  H_q^*(θ)：Σ_{√N<q≤N^θ} log q·#{p : N−p=qA, A 素, N^{1/3}<A<√N} = 主项 + o(N/log N)。
  它恰好就是 Chen 型 P₂ 计数的渐近（只限 q∈(√N,N^θ] 这一段）。ν_rough 把它乘以 2，即 κ₂=2（O14）。所以**粗糙尺度上承担奇偶的那一块，正好是陈氏计数本身**，没有更弱的形式。实际上只需要上界方向（单侧，κ₂<2）。【纸面严格（代数拆分）＋数值】

- **BV**：水平 1/2，对 a 一致（sup_a）。【标准】
- **BFI 1986**（Acta Math. 156）、Fouvry–Iwaniec 1983（[Acta Arith. 42](<https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/42/22/103740>)）：水平 4/7 等。要求 a 固定（或很小），权为良分解的。【文献，记忆＋书目】
- **Maynard I–III**（[I: arXiv:2006.06572](<https://arxiv.org/abs/2006.06572>)、[II: 2006.07088](<https://arxiv.org/abs/2006.07088>)、[III: 2006.08250](<https://arxiv.org/abs/2006.08250>)）：I 处理固定剩余类、三重良分解权，水平 3/5；III 对剩余类一致，但要求"模有方便大小的因子"。【摘要已读】
- **Lichtman**（[arXiv:2211.09641](<https://arxiv.org/abs/2211.09641>)：四线性型模到 x^{17/32}；[arXiv:2309.08522](<https://arxiv.org/abs/2309.08522>)：Goldbach 用，a=N 随 x 变，水平 0.598 / 5/8（Selberg））：同样要求可分解的权。【摘要】
- **Pascadi**（[arXiv:2304.11696](<https://arxiv.org/abs/2304.11696>)，光滑数到 x^{66/107}；[2404.04239](<https://arxiv.org/abs/2404.04239>)）：对象是光滑数或谱输入，不是素数在素数模上的分布。【摘要】
- **素数模**：Fouvry 1985（Invent. Math. 79，"Théorème de Brun–Titchmarsh; application au théorème de Fermat"）与 Baker–Harman 1998（[Acta Arith. 83](<https://matwbn.icm.edu.pl/ksiazki/aa/aa83/aa8342.pdf>)，§7 对 θ∈[1/2,0.6] 处理素数 q∼x^θ）。它们对素数模给出 **Brun–Titchmarsh 型上界的平均**（常数 <2），a 固定且小，用来证 P⁺(p−1) 的下界。**没有渐近**。【文献：书目＋检索片段＋记忆；原文未读】
- **结论**：在本节检索与记忆范围内，素数模、水平 >1/2 的渐近 H_q（无论 a 固定还是 a=N）**没有已知结果**。它的 A 素块就是 Chen 计数，所以 H_q^* 等价于 O14 的渐近版，属已知的难题。单侧版 κ₂<2 是 O14 的刀刃。【判断，检索有限】

### 4.3 (3,3) 分段边界逐式核对（原题库 L-goldbach-frontier-type2-b3-b3-parity）

题面：τ₃(m)=Σ_{a|m, N^{1/3}<a≤N^{2/3}, m/a>U}(Σ_{d|a, d>U}μ(d))·Λ(m/a)，U=N^{1/16}。

1. a>1 时，Σ_{d|a, d>U}μ(d) = −Σ_{d|a, d≤U}μ(d)。所以
   τ₃(m) = −Σ_{d≤U}μ(d) Σ_{s: N^{1/3}<ds≤N^{2/3}} Λ(m/(ds))·1[m/(ds)>U]。
   s 是权为 1 的光滑变量，s ≥ N^{1/3}/U = N^{0.2708}。【纸面严格】
2. 记 b=dℓ，其中 ℓ=m/(ds) 是素数幂，于是 m=b·s。卷积 Σ_{m₁+m₂=n}τ₃(m₁)τ₃(m₂) = Σ_{b₁,b₂} c_{b₁}c_{b₂}·#{(s₁,s₂) 在盒中 : b₁s₁+b₂s₂=n}。对每对 (b₁,b₂)，误差 O(1)，总误差 ≪ #{(b₁,b₂)}。所以：
   - **格点段**：b₁b₂ ≤ N^{1−δ} 时可直接计数（误差 ≪ N^{1−δ}·N^{o(1)}）。由于 b_i ≈ m_i/a_i·d_i，这要求两个 a_i 都接近 N^{2/3}。【纸面梗概】
   - **DFI/BC 段**：b₁b₂ ≤ N^{≈1.0256}（Q₁=Q₂≤N^{0.5128}）。两个一般系数加两个光滑变量，是 Kloosterman 型，有幂次节省。注意：BC 原文是差型，这里的和型未核（同 O24 第 4 条 (c)）。【纸面梗概，未逐式核】
   - **核心**：其余部分，即 a_i 靠近 N^{1/3}、ℓ_i≈N^{2/3}、s_i 短。这就是 O24 的核心，没有可用的光滑长变量。
3. **奇偶**：在 U-粗糙的 m 上，Σ_{d|a,d≤U}μ(d)=1。所以 τ₃(m) = −Σ_{ℓ|m, m/ℓ∈窗口}Λ(ℓ)，在两个素因子都落在窗口内的 P₂ 上约等于 −log m，在素数上为 0。格子主体因此是"窗口 P₂ + 窗口 P₂ = n"的带 log 权计数。若对手把这类表示的权置零（类比 ν_E），格子的 Type I/主弧数据不变，真值却变为 0，于是次弧 ≈ −主弧（坏符号）。所以题面的单侧形式 **Re ≥ −εn 是奇偶敏感的，并不比双侧弱到能绕过平方根障碍**。【纸面梗概：没有核对该对手满足格子的全部 Type I 输入】

## 5. 与 atlas 对照

K-A 对应 O6/(S)/秩检查（已知）。K-B 对应 O18/R4′（已知；由 Dirichlet GRH 排除此情况）。K-C 对应 O14、§4 第 5 条（已知的量化；"素数目标↔素数模"对偶表述可能新，仅形式）。K-D 对应 O8/O9 加平方根障碍（已知；ν_rough 数值是新的）。K-E 对应 K1/O11/O12。K-F 对应 O19。
