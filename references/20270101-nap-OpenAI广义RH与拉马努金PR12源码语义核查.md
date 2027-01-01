# OpenAI 广义 RH 与拉马努金 PR #12（*The Arithmetic Tensor Curve* Paper VII）源码语义核查

2027-01-01 · 作者：`nap` · 伴随专题：[OpenAI 广义 RH 语义审读与 Wroński 例外集谱零增益及双线性奇偶墙](../studies/20270101-nap-OpenAI广义RH语义审读与Wronski例外集谱零增益及双线性奇偶墙/README.md) · 独立自包含验证脚本：[verify.py](../studies/20270101-nap-OpenAI广义RH语义审读与Wronski例外集谱零增益及双线性奇偶墙/verify.py) · 相关基线：[RH 与狄利克雷 GRH 的 Lean 定理及引用范围](20261212-429349613-RH与狄利克雷GRH的Lean定理及引用范围.md)

**核查对象：** `github:openai/math@a2bbc6fd79ca59f967fa6599169d1e688ca75185`（PR #12，合并于 `2026-12-31T22:34:18Z`，`94,055` 个文件变更、`22,430,629` 行新增；`lean/OAI/NumberTheory/Langlands/` 子树含 `63,741` 个 `.lean` 文件、总计 `275,750,406` 字节即 `275.75 MB`，工具链 `leanprover/lean4:v4.34.1`，Mathlib 固定提交 `d13f23b723b8a846827a245b89c10fc7d3f11612`）。

**首行诚实判定：**
1. **挑战声明语义保真（`[T]`）：** `GrandRiemannHypothesis.lean`、`GeneralizedRamanujan.lean` 与 `HeckeRiemannHypothesis.lean` 均为**真实、非空真、由存在量词见证的经典数论陈述**，并非把 RH/Ramanujan 藏进抽象公理或空前提的玩具形式化；`47` 个抽检 `OAI/` 解法与闭合模块（`3,218` 行，嵌套注释剥离后扫描）检出 `0` 处禁用公理或逃逸记号。
2. **全库证明尚未独立认证（`[C]`）：** 本轮核查未在本地编译 `275.75 MB` / `63,741` 文件工程，亦未亲自重放 `comparator + nanoda`（静态抽检覆盖 `47/63,741 = 0.0737%`），且该 PR 尚未经历独立社区复现与数学界同行评审；在独立第三方全量 `comparator + nanoda` 重放完成前，其证明真值严格标注为 **`[C]`**。
3. **对固定偶数 $1+1$ 的边界（`[T]`/`[X]`）：** 即便全秩 $\mathrm{GL}_n$ 广义黎曼猜想、广义拉马努金猜想（$\theta_n = 0$）、Selberg $1/4$ 与 Langlands 函子性全部无条件成立，固定偶数二元哥德巴赫 $1+1$ 依然未证（详见伴随专题及下文第四节）。

---

## 一、规模、依赖配置与 `Comparator + nanoda` 核查

### 1.1 目录规模与 `lakefile.lean` 真实依赖清单（`[T]` / `[C]`）

GitHub Git Trees API（`truncated = False`，未缓存离线复算故子树统计按 `[C]` 记录）给出 `lean/OAI/NumberTheory/Langlands/` 的主要分布：

| `OAI/NumberTheory/Langlands/` 子目录 | `.lean` 文件数 | 体积（KB） | 对应手稿 |
| :--- | ---: | ---: | :--- |
| `LatticeModifications` | 16,846 | 64,614.0 | Papers VII.A（434 页）与 VII.B（542 页） |
| `BlochKato` | 7,453 | 34,875.1 | Papers XI–XIII（Selmer 群与 Bloch–Kato） |
| `ArithmeticIntersections` | 7,257 | 31,712.6 | 容许张量价格与算术基底 |
| `FundamentalCurve` | 7,039 | 28,300.9 | Papers I–IV（基本曲线、塔、局部 Weil–Deligne、除子） |
| `ArithmeticShtukas` | 5,242 | 18,329.8 | Paper VII Parts III–IV（`SimultaneousSatakeEquations`） |
| `GaloisReciprocity` | 2,679 | 13,362.7 | Paper VI（几何 Galois 互反律） |
| `WeightMonodromy` | 2,284 | 11,676.4 | Paper V（权–单值与 Frobenius 半单性） |
| `HeckeLFunctions` / `GlobalLanglandsGroup` / `Carta` / 其余 | 15,041 | 72,872.0 | Paper II（537 文件）、Paper VII Parts I–II 与 VIII（383 文件）、RS / Flath / Satake |

**`lakefile.lean` 精确依赖与补丁核实（`[T]`）：** 共有 **`35`** 条 `require ... from git`（`mathlib` 加 `34` 个外部仓，含 `11` 个 `lana-agents/*` 仓），其中 **`27`** 个依赖通过 `patches/<pkg>-lean4341.patch` 就地打补丁（`11` 个在解析前经 Lake 构建配置中的 `unsafe env.evalConstCheck` 执行，`16` 个在 `post_update` 阶段执行；构建脚本配置不进入最终导出证明项）。

### 1.2 六份 Comparator 清单与 `47` 模块静态扫描（`[T]`）

全部 **`6/6`** 份 Family 389 Comparator JSON 清单（`GrandRiemannHypothesis`、`GeneralizedRamanujan`、`HeckeRiemannHypothesis`、`GlobalLanglandsGroup`、`LanglandsFunctoriality`、`StrongArtin`）配置完全一致：
- `"permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]`；
- `"definition_names": []`（强制内核展开并核对定理类型及全部传递引用定义的结构一致，防止靠同名重定义偷梁换柱）；
- `"enable_nanoda": true`（导出至独立 Rust Lean 4 内核 `nanoda`）。

静态核对结果：（1）`ComparatorChallenges/*.lean` 与 `OAI/NumberTheory/Langlands/Challenges/*.lean` 间不仅 `6/6` 定理签名逐字一致，且完整定义块（`Completions`..`AlmostL2`、`IncompleteRH`..`SatakeAway`、`HeckeRiemannHypothesis` 全部前置体）完全匹配（注：`OAI/Challenges/GeneralizedRamanujan.lean` 从 `Carta.HilbertSpaceFormulation` 导入 `FinPlace`/`Satake.Cell`/`HilbRep`，由 Comparator `definition_names: []` 做内核展开校验）；（2）在 `47` 个抽检 `OAI/` 模块（`3,218` 行，剥离嵌套 `/- ... -/` 块注释与 `--` 行注释后）中，`axiom`、`sorry`、`admit`、`opaque`、`unsafe`、`implemented_by`、`extern`、`native_decide`、`partial`、`sorryAx`、`lcProof`、`metavariable` 均出现 `0` 次；全部 `13` 条 `attribute [local instance]` 均注册内部已证定理，仅 `1` 处常规 `classical` 策略与 `2` 条无害 `set_option`。

---

## 二、逐定义经典语义审计与五条真实范围缺口

### 2.1 反空真与反“挑病态见证”双锁审计（`[T]`）

1. **存在量词极性排除空真陷阱：** `grandRiemannHypothesis` 与 `generalizedRamanujan` 均写为
   $$\exists\, (C : \mathrm{Completions}\, F)\; (A : \forall n,\; \mathrm{Atlas}\, C\, n),\quad \bigl(\forall n \ne 0,\; (A\,n).\mathrm{Sound} \wedge \exists \pi,\; (A\,n).\mathrm{Cusp}\,\pi\bigr) \wedge \cdots$$
   而非全称前提 `∀ C A, Sound → ...`。若 `Atlas.Sound` 或 `Cusp` 不可满足，两定理将直接为假而非空真。
2. **`Atlas.Sound` 全部 24 个字段锁死唯一经典结构：** 逐项核实全部 `24` 个具名字段（`diagonal`、`degree_pos`、`uniformizer`、`axis`、`range`、`total`、`single`、`integral`、`lattice`、`archK`、`compact`、`borel`、`haar`、`split`、`center`、`closed`、`quotientBorel`、`invariant`、`finite`、`nonzero`、`unip`、`prob`、`period`、`regular`）：
   - `Completions F` 凭 `CompleteSpace`、`DenseRange (emb v)` 与非阿基米德/阿基米德赋值唯一固定每个局部完备域 $F_v$ 至唯一等距 $F$-代数同构；`Adeles C` 直接取 Mathlib `RestrictedProduct`，`MGL n (Adeles C)` 即真实拓扑群 $\mathrm{GL}_n(\mathbb{A}_F)$。
   - `uniformizer`、`axis`、`range`、`total` 唯一锁定 $|\det g|_v$ 与全局赋值 $|\det g|_{\mathbb{A}_F}$；`integral`、`archK`、`lattice` 锁定极大紧子群 $\mathrm{GL}_n(\mathcal{O}_v)$ 与 $O_n(\mathbb{R})/U_n(\mathbb{C})$ 并堵死 `Satake.Cell.rep` 的退化分支；`borel`、`haar`、`split`、`center`、`closed`、`quotientBorel`、`invariant`、`finite`、`nonzero` 借齐次空间不变测度唯一性固定 `A.Space := G ⧸ A.center` 上测度至正标量；`A.project g := g⁻¹` 将左陪集左作用精确翻转为右正则作用 $(R(g)F)(h) = F(hg)$，`|det g|^{it}` 吸收任意 $Z_+$ 酉中心特征；`unip`、`prob`、`period`、`regular` 唯一固定标准极大抛物幂幺根 $N_{l,r}(F)\backslash N_{l,r}(\mathbb{A}_F)$ 上的归一化 Haar 概率测度。
3. **`Satake.Cell` 微小 Hecke 算子与 `AlmostL2` / `ShellEstimate` 缓增性（`[T]`）：**
   - `Satake.Cell n K r` 枚举 $\mathbb{F}_{q_v}^n$ 中全部余维 $r$ 子空间；[verify.py](../studies/20270101-nap-OpenAI广义RH语义审读与Wronski例外集谱零增益及双线性奇偶墙/verify.py) 套件 1 经暴力 $\mathbb{F}_q$-Grassmannian RREF 枚举全核 **`22/22`** 组 $(n, r, q)$（$(n,q)\in\{(2,2),(2,3),(2,5),(3,2),(3,3),(4,2)\}$），证实对角模式 $e \in \{0,1\}^n$（$\sum e_i = r$）逐一满足精确整数指数守恒 $2\cdot\mathrm{free}(e) + \delta(e) = r(n-r)$。
   - `AlmostL2` / `ShellEstimate` 要求在稠密子空间上矩阵系数于行列式壳 $\{g : |z|_v^n < |\det g|_v \le 1\}$ 上满足 `∀ p > 2, IntegrableOn`（Cowling–Haagerup–Howe 缓增刻画）。对任意补序列 $\theta \in (0, 1/2)$，球矩阵系数衰减 $e^{(-1/2+\theta)t}$ 乘 Haar 密度 $e^t dt$ 给出指数 $1 - p/2 + p\theta > 0$，对所有 $p \in (2, \frac{2}{1-2\theta}]$ 发散，从而严格排除所有非缓增补序列（套件 1 精确有理复核）。
4. **`HeckeRiemannHypothesis.lean` 与 Mathlib `RiemannHypothesis`：** `HeckeRiemannHypothesis.lean` 全程直接建于 Mathlib `AdeleRing (𝓞 K) K` 与 `HeightOneSpectrum.adicCompletion K v`，由 `Meromorphic L` 的离散极点与连通性确保 $\mathrm{Re}(s) > 1$ 的欧拉乘积唯一延拓至 $0 < \mathrm{Re}(s) < 1$；内部模块 `HeckeLFunctions/ZerosAndOpenStrip.lean` 亦由同一谱包直接证出 Mathlib 原生 `RiemannHypothesis`。

### 2.2 五条真实范围缺口（`[T]` / `[C]`）

1. **仅限不完全 $L$-函数（`IncompleteRH S α`）：** 挑战陈述仅刻画去掉有限坏位集合 $S$ 的 $L^S(s, \pi)$ 与 $L^S(s, \pi \times \tau)$ 在 $\mathrm{Re}(s) > 0$ 的零点，未含坏位局部因子、$\Gamma$-因子、函数方程与调和重数公式（内部 `GlobalLanglandsGroup/Zeros.lean` 证明了完备版 `ZeLaw`，且联用 `GeneralizedRamanujan` 可推出所省因子在 $\mathrm{Re}(s) > 0$ 无零点）。
2. **$n \ge 2$ 标准 $L$-函数允许 $\mathrm{Re}(s) = 1$ 单极点：** 因复用同一 `IncompleteRH` 谓词覆盖标准与 Rankin–Selberg 情形，对 $n \ge 2$ 标准 $L$-函数亦放行 $\mathrm{Re}(s) = 1$ 上的单极点（略弱于 Godement–Jacquet 整性，不影响 $\mathrm{Re}(s) > 0$ 零点定位）。
3. **无独立 Selberg $1/4$ Comparator 挑战：** Selberg $\lambda_1 \ge 1/4$ 仅以 Paper VII `Corollary 10.3` 形式作为 `GeneralizedRamanujan` 在 $F = \mathbb{Q}, n = 2, v = \infty$ 处的 1 页推论出现，未在 `L^2(\Gamma \backslash \mathbb{H})` 上独立设题验证。
4. **`HeckeRiemannHypothesis.lean` 仅陈述开带 $0 < \mathrm{Re}(s) < 1$：** 未在同一定理中声明 $\mathrm{Re}(s) = 1$ 无零点（已由 `GrandRiemannHypothesis.lean` 在 $n = 1$ 涵盖）。
5. **全库未独立重跑认证（`[C]`）：** `63,741` 文件与 `35` 个外部 git 依赖（`27` 个带补丁）的完整证明树仍待独立社区复跑 `comparator + nanoda`。

---

## 三、Paper VII（`VII/paper.tex`）精确分节校勘与三大审稿高危断层

程序逐行解析 `VII/paper.tex`（`218` 页、`20,154` 行、`47` 节）与 `guide/guide.tex`（`3,097` 行），核定精确结构如下（全部引用均使用原文真实标签，无虚构前缀）：

- **分部与行数边界：** `§1` 引言；**Part I** = `§2–§8`（L771–2761）；**Part II** = `§9–§12`（L2762–3943，含 `§12` 联合 Hilbert 空间）；**Part III** = `§13–§27`（L3944–10867）；**Part IV** = `§28–§46`（L10868–19481），**Parts III–IV 合占 `15,538` 行**；另附 `§47`（L19482–20154）。配套长文 `VII.A` 为 `434` 页、`VII.B` 为 `542` 页。
- **核心命题与精确编号：**
  - `thm:measurements`（`Theorem 2.1`，L884）与多槽轨道方程 `setting:orbit`（**式 `(2.4)`**）；
  - 识别与强重数一：`thm:recognition`、`recognition:frequency`、`recognition:separate`、`recognition:copies`、`thm:first`、`thm:quarter`、`divisor:moment`、`divisor:few`、`divisor:time`、`thm:grouped`、`thm:local-factors`；
  - 有限位缓增与 Selberg $1/4$：`tempered:half`（`Prop. 10.1`，L2971）、`tempered:glob`（`Lemma 10.2`，L3042，Henniart 秩 $d \le n/2$ 超尖点全局化把极点移至 $s_0 = a - (m-1)/2 \notin \frac{1}{2}\mathbb{Z}$）、`tempered:selberg`（`Corollary 10.3`，L3184）；
  - 构造主链：`§13.3` 旗法向次数归一化 $(n!)^{-2}((-1)^b n!)^2 = 1$、`thm:pairing`（`Thm. 13.4`，L4482）、`thm:nonzero`（`Thm. 14.1`，L4720）、`thm:motion`（`§43`，L18371）、`thm:solution`（`Thm. 44.1`，L18652）、**`solution:reading`（`§44` `Prop. 44.2`，L18705）**、**`solution:insertions`（`§45` `Prop. 45.1`，L18892）**、**`solution:smoothing`（`§46` `Prop. 46.1`，L19179）**。

**三大审稿高危断层：**
1. **断层 1（上游零点计数非独立）：** `guide.tex` 的 **`Overview`（L161–162）** 明确披露 *"The count of zeros uses the Riemann hypothesis for Dedekind zeta functions and Artin holomorphy."*，而 **`§1.3`（`returns`，L465–466）** 具体指出 **Paper I** 援引 2026-12-11 的 `DedekindERH` 与 2026-12-25 的 `ArtinInterpolation`（后为 Papers II、IV 继承）。故 Paper VII 并非独立证明 Dedekind ERH；上游张量价格构造若出现漏洞将波及全套 Family 389。
2. **断层 2（`15,538` 行截面塔的多重极限换序一致界）：** `thm:pairing`、`thm:nonzero` 与 `§45` `Prop. 45.1`（引用 `B.23.3`）需在普通极限、偏置细化、接触深度 $T \to \infty$、薄带宽度 $r \to 0$、相位切片与穿越壁面滞后极限（$n_i\log p - m_i\log q \to 0$）间保持质量界一致独立于测量素数与滞后路径。
3. **断层 3（`§46` `Prop. 46.1` 非可测接口输入）：** `§46` 本身的半单交换子 $2/3$-压缩与 Markov–Kakutani 不变均值光滑化逻辑干净，真正风险在 `§44` `Prop. 44.2`（`solution:reading`）所提供的可数时间读数是否满足 $(T \times C)^n$ 相对单位邻域上的正实部下界。

*核查策略提示：* 因 `ArithmeticShtukas`（5,242 文件）+ `LatticeModifications`（16,846 文件）+ `FundamentalCurve`（7,039 文件）+ `ArithmeticIntersections`（7,257 文件）已在 Lean 中形式化上述三大断层，独立复跑 `comparator + nanoda` 的验证杠杆远高于人工逐页复核近两万页 TeX。

---

## 四、对整数固定偶数 $1+1$ 的精确边界结论（含两处关键勘误修补）

1. **五项精确条件指数跃迁（`[T]` 条件 / `[C]`）：** $\mathrm{GL}_2$ 移位卷积 `39/64 -> 1/2`（省 `7/64`）；移位双线性 $d_2$ $\Gamma_0(b_1 b_2)$ Kuznetsov `25/103 -> 1/3`（增 `+28/309`）；一致 $|a| = N$ 三重良因子素数 `153/256 -> 5/8`（至多 `+7/256`，待规则谱迁移，而固定 $a$ 的 `5/8` 增益 `+0`）；例外集 `eq:pkb` 异常谱因子 `x^{7/128} -> 1`（为 Blomer–Pascadi `arXiv:2607.24311` 定理 1.3 异常谱省幅 `x^{7/1856}` 的精确 `14.5×`，但 $P_* = H/F^2 = 1$ 不变）；`SV-124` 原子 II 代数天花板 `2.095445 -> 2.154701`（原子 I 仍锁于 `19/4 < 5`）。
2. **`M5` 原始删除权 $w_{\mathrm{del}}$ 与 `w_evil` 的严格区分：** 在 [IP-54](../obstructions/20261230-429349613-固定偶数局部观测边界与双线性估计.md) `M5` 精确 Vaughan 恒等式下，$w_{\mathrm{del}}$ 使 $I_g(n)$ 保持 **`0/955`** 行不变；而 `w_evil` 因第二坐标 $y = N - mn$ 命中素数，实测改变全 $I_g(n)$ 的 **`208/955`** 行（`74/275`、`24/259`、`110/421`），仅保持双合数子内和 $I_g^{\mathrm{bicomp}}(n)$ 的 `0/955` 行不变。`M1` 的 $N = 2p$ 扭转则保持全部精确整数 Schatten-$2k$ 迹不变。
3. **`SV-124` 原子 I $N = 2q$ 替身 $a(n) = \mu^2(n)\chi_q(n)$ 的准确刻画：** $a(n)$ 是无平方因子截断的模 $q = N/2$ 二次特征，**并非 $\mathrm{GL}_1$ 自守系数**——其精确狄利克雷级数 $L(s, a) = L(s, \chi_q)/L(2s, \chi_0)$ 在 $\mathrm{Re}(s) = 1/4$ 与 $\mathrm{Re}(s) = 0$ 具无穷多极点，且自扭转 $a\cdot\chi_q = \mu^2\chi_0$ 在 $s = 1$ 具单极点（留数 $\frac{6}{\pi^2}\frac{q}{q+1}$）。但它通过所有 $\mathrm{GL}_n$（$n \ge 2$）与 $r \ne q$ 的 $\mathrm{GL}_1$ 扭转相消，仅在自身近满导子 $\chi_q$ 处失效，并在全部 6 组 [IP-55 §4](../obstructions/20261231-429349613-预平方四点行列式与五类高秩谱互反及带号行列式GRH紧致基准.md) 七次根窗口上实现 `100%` 符号锁死，确证全秩垂直零点信息不能自动跨越固定偶数水平跨导子壁垒。
