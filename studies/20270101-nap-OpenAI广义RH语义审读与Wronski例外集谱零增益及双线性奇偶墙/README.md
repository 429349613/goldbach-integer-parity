# OpenAI PR #12 广义 RH / 拉马努金语义审读、条件 $1+1$ 影响图，与 Wroński 例外集 $14/125$ 的谱零增益及双线性奇偶墙

2027-01-01 · 作者：`nap` · 独立离线验证脚本：[verify.py](verify.py) · 配套文献核查卡：[OpenAI 广义 RH 与拉马努金 PR #12 源码语义核查](../../references/20270101-nap-OpenAI广义RH与拉马努金PR12源码语义核查.md) · [Wroński 哥德巴赫例外集 14/125 独立复算核查](../../references/20270101-nap-Wronski哥德巴赫例外集14比125独立复算核查.md)

**首行诚实结论：** 整数逐固定偶数二元哥德巴赫猜想 $1+1$ 仍未证明。本专题对 2026 年末两项高关注进展完成双轮独立核查，并证明三条对本仓主线具有结构性约束的定量结论：

1. **OpenAI PR #12（`github:openai/math@a2bbc6fd79ca59f967fa6599169d1e688ca75185`）的语义与条件 $1+1$ 边界：** 其 Lean 4.34.1 挑战声明（`GrandRiemannHypothesis.lean`、`GeneralizedRamanujan.lean`、`HeckeRiemannHypothesis.lean`）系非空真、由存在量词见证的经典自守陈述，非抽象玩具公理化（`[T]`），`47` 个抽检解法/闭合模块未检出禁用公理或逃逸记号；但整库 `63,741` 个 `.lean` 文件（`275.75 MB`）在独立第三方完成全量 `comparator + nanoda` 复跑与同行评审前仍属**未认证外部声称（`[C]`）**。更重要的是，**即使假定全秩 $\mathrm{GL}_n$ 广义黎曼猜想、广义拉马努金猜想（$\theta_n = 0$）、Selberg $1/4$ 猜想与 Langlands 函子性全部无条件成立，固定偶数 $1+1$ 仍未解决（`[T]`/`[X]`）**：五项精确有理指数跃迁（`39/64 -> 1/2`、`25/103 -> 1/3`、`153/256 -> 5/8`、例外集异常谱因子 `x^{7/128} -> 1`、`SV-124` 原子 II 代数天花板 `2.095445 -> 2.154701`）无一跨越固定 $N$ 奇偶壁垒。
2. **Wroński 例外集 $E(Y) \ll Y^{14/125}$（`hexagon:2612.13167v1`）独立复算与全区间零 Selberg 增益定理：** 原文解析/谱链条（`§§1–11`）未检出致命缺陷（依赖 Alpöge 2026 已形式化 Dirichlet GRH 及两篇未同行评审预印本 `[W]`/`[DL]`，标 `[C]`）；全 `877,576` 行表的真实核积分被独立钉死于 $\kappa_0(K) \in [5.3086199 \times 10^{-5},\; 5.3095843 \times 10^{-5}]$（备选求积具 `2,250×` 安全裕度，`[T]`/`[N]`）。然而，在 $t = 14/125$ 处改用 Selberg $\theta_{\mathrm{spec}} = 0$ 给出精确 **`0.000000`** 的容许区扩张；更强地，一旦将 `Lemma 6.1` 中 Wroński 仅依赖 $v$ 的阶跃门控（阈值 `399/6274`；连续斜坡门控为 `14/221`）改写为合法的 $(u, v)$-感知单行门控，Kim–Sarnak 参数 `7/64` 本身即一路严格通过至 **`a_disp(7/64) = 0+`**（已在有理 5 维顶点枚举中验证至 `t = 0.001`），使零 Selberg 增益在全部 $a \in (0, 14/125]$ 上成立（`[T]`/`[X]`）。
3. **精确双线性奇偶墙定理与 Dickman 补数信号超指数蒸发（`[T]`/`[X]`）：** 对任意含耦合修正项的对称带号筛核 $K$，只要 $K \le 0$ 仅在偶 $\times$ 奇支撑上成立，精确极化恒等式
   $$\kappa_0(K) = K(\nu_{\mathrm{odd}}, \nu_{\mathrm{even}}) + \sum_{r=1}^M \sigma_r \langle D_r, \Delta\mu \rangle \langle f_r, \Delta\mu \rangle$$
   迫使奇偶盲常规列只能给 $\kappa_0(K) \le 0$。Wroński `V20` 模型的全 `877,576` 行分解证实其净正裕度 `+0.0000524375` 仅占破奇偶盈余 `+0.0502247902` 的 `0.104%`（完整零残差需计入第 7 项 $-\langle\mathbf{1},\Delta\mu\rangle\langle R,\Delta\mu\rangle = +2.344758\times 10^{-15}$），且当 $t \to 0^+$ 时，未分解补数的最小 Buchstab 深度 $u_{\mathrm{comp}} \ge \frac{3}{8t} - \frac{1}{16}$ 使破奇偶信号按 $\rho_{\mathrm{Dickman}}(u_{\mathrm{comp}} - 1) = v^{-(1+o(1))v}$ 超指数蒸发（由 $t = 0.112$ 处的 `0.19043` 骤降至 $t = 0.050$、$u_{\mathrm{comp}} = 7.4375$ 处的 `5.1614 × 10^{-6}`，衰减 `36,895×`），即便赋予 Selberg $\theta_{\mathrm{spec}} = 0$ 亦锁死 $\theta_{\mathrm{kernel}}(0) > 0$，远离固定偶数 $|A| = 1$。

**状态标注约定：** `[T]` 严格证明的定理、精确有理/代数恒等式或逐行源码语义事实；`[C]` 依赖外部未认证机检证明或未同行评审预印本的条件结论；`[N]` 独立高精度数值求积或有限 $N$ 精确校验（不替代渐近证明）；`[X]` 证伪声称或严格结构障碍。

**零重叠边界：** 本专题不重复 [SV-124](../20261231-429349613-无原子三与无RH分层非负平方归约及单尖点PGL2定理/README.md) 已完成的单尖点 $\mathrm{PGL}_2(\theta)$ 相图与永久核心计算，专注两项 2026 年末外部成果的逐行语义审计、独立复算与全景观条件影响边界。

---

## 一、OpenAI PR #12 语义审读摘要与 Paper VII 架构边界

完整逐定义与逐节源码审计见[OpenAI 广义 RH 与拉马努金 PR #12 源码语义核查](../../references/20270101-nap-OpenAI广义RH与拉马努金PR12源码语义核查.md)。以下提炼对本仓研究决策具有直接影响的核心事实：

1. **挑战陈述的经典保真性（`[T]`）：** `GrandRiemannHypothesis.lean` 与 `GeneralizedRamanujan.lean` 均采用存在量词极性 `∃ (C : Completions F) (A : ∀ n, Atlas C n), (∀ n, n ≠ 0 → (A n).Sound ∧ ∃ π, (A n).Cusp π) ∧ ...`，从而彻底排除 `Atlas.Sound` 不可满足导致的 `False.elim` 空真陷阱；`Atlas.Sound` 的全部 `24` 个字段锁死了局部完备域、正规化赋值、极大紧子群、Haar/商空间测度（至多差正标量）、右正则作用与幂幺常项概率测度，阻断了“挑病态见证”的反面漏洞。`AlmostL2` / `ShellEstimate` 采用 Cowling–Haagerup–Howe 判据，在精确有理指数下排除全体补序列 $\theta \in (0, 1/2)$（对任意 $p \in (2, \frac{2}{1-2\theta}]$ 矩阵系数 $L^p$ 发散）；`Satake.Cell` 的微小 Hecke 特征值恒等式已在 [verify.py](verify.py) 套件 1 中通过暴力 $\mathbb{F}_q$-Grassmannian RREF 枚举全核 `22/22` 组 $(n, r, q)$（整数恒等式 $2\cdot\mathrm{free}(e) + \delta(e) = r(n-r)$ 零误差成立）。`HeckeRiemannHypothesis.lean` 则直接建于 Mathlib `AdeleRing (𝓞 K) K` 与 `HeightOneSpectrum.adicCompletion K v` 上，零自建结构体。
2. **五条真实范围缺口与 `[C]` 边界：**
   - `IncompleteRH S α` 仅陈述不完全 $L$-函数 $L^S$ 在 $\mathrm{Re}(s) > 0$ 的零点位置，省略坏素位因子、阿基米德 $\Gamma$-因子与函数方程（虽内部模块证有完备版，且联用 `GeneralizedRamanujan` 可确保被省因子在 $\mathrm{Re}(s) > 0$ 无零点）；
   - `IncompleteRH` 对 $n \ge 2$ 标准 $L$-函数也允许在 $\mathrm{Re}(s) = 1$ 有单极点（略弱于 Godement–Jacquet 整性）；
   - 无针对 `L^2(\Gamma \backslash \mathbb{H})` 上 Selberg $1/4$ 猜想的独立 Comparator 挑战（仅作为 Paper VII `Corollary 10.3` 的 1 页数学推论出现）；
   - `HeckeRiemannHypothesis.lean` 仅陈述开带 $0 < \mathrm{Re}(s) < 1$（$\mathrm{Re}(s) = 1$ 非零性由 `GrandRiemannHypothesis.lean` 在 $n = 1$ 覆盖）；
   - `lean/OAI/NumberTheory/Langlands/` 子树含 `63,741` 个 `.lean` 文件（`275.75 MB`），`lakefile.lean` 含 `35` 个 git `require`（`mathlib` 加 `34` 个外部仓，其中 `27` 个由 `patches/*-lean4341.patch` 就地打补丁），`6/6` Comparator JSON 均启用 `nanoda = true` 且 `definition_names = []`，但离线静态核查仅覆盖 `47` 个解法/闭合模块（`3,218` 行，`0.0737%`），**必须等待独立第三方全量 `comparator + nanoda` 重放**方可从 `[C]` 升级。
3. **Paper VII（`VII/paper.tex`，`218` 页，`20,154` 行）两半分离与上游依赖：**
   - **Parts I–II（`§2–§12`，L771–3943）** 仅从单一几何黑箱 `Theorem 2.1`（`thm:measurements`，含多槽行列式方程 `setting:orbit` 即式 `(2.4)`）与 Paper IV 除子定理出发，经 `§3` 识别、`§4–§8` 强重数一与 `§10` Henniart 超尖点移极点（`Prop. 10.1` `tempered:half` + `Lemma 10.2` `tempered:glob` + `Corollary 10.3` `tempered:selberg`）透明推出 Grand RH、全位置缓增与 Selberg $1/4$，无明显循环论证（[verify.py](verify.py) 套件 1 在精确 `Fraction` 上验证了多槽行列式 Hecke 恒等式、Henniart 极点避开 $\frac{1}{2}\mathbb{Z}$ 与 `§13.3` 旗法向次数归一化 `= 1`）。
   - **Parts III–IV（`§13–§46`，`15,538` 行，L3944–19481）** 叠合了多层极限次序与 `VII.A`（`434` 页）/`VII.B`（`542` 页）截面塔，收官三命题依次为 `§44` `Prop. 44.2`（`solution:reading`）、`§45` `Prop. 45.1`（`solution:insertions`）与 `§46` `Prop. 46.1`（`solution:smoothing`）。
   - **上游零点计数非独立：** `guide.tex` 的 `Overview`（L161–162）明确写明 *"The count of zeros uses the Riemann hypothesis for Dedekind zeta functions and Artin holomorphy."*，而 `§1.3`（L465–466）进一步指出 **Paper I** 调用了 2026-12-11 的 Dedekind ERH（`DedekindERH`）与 2026-12-25 的 Artin 全纯性（`ArtinInterpolation`）并由 Papers II/IV 继承。

---

## 二、全秩广义 RH + 拉马努金 + Selberg $1/4$ + 函子性下的条件 $1+1$ 影响图

### 2.1 对固定偶数 $1+1$ 保持纹丝不动的四道硬壁垒（`[T]`/`[X]`）

1. **`w_-`、`w_del` 与 `w_evil` 精确区分及 `M5` / `M1` 不变性（[verify.py](verify.py) 套件 2）：**
   - 令 $w_-(m,n) := 1 - \lambda(m)\lambda(n)$，$w_{\mathrm{del}}(m,n) := 1 - \mathbf{1}_{\mathbb{P}}(m)\mathbf{1}_{\mathbb{P}}(n)$，$w_{\mathrm{evil}}(m,n) := (1 + \mathbf{1}_{\mathbb{P}}(m)\lambda(n))(1 + \lambda(m)\mathbf{1}_{\mathbb{P}}(n))$。三者在全部哥德巴赫素数对 $(p, N-p)$ 上均恒为零；$w_{\mathrm{evil}}$ 在全体双合数对上恒等为 `1`，在素–合混合对上取值于 $\{0, 2\}$。
   - **对 [IP-54](../../obstructions/20261230-429349613-固定偶数局部观测边界与双线性估计.md) `M5` 内和 $I_g(n)$ 的精确区分（防止混淆 `w_del` 与 `w_evil`）：** 在精确 Vaughan 分解 $\Lambda = C + T$（$g = \Lambda + C$）与恒等式 $G_W^{(w)}(\Lambda,\Lambda) = G_W^{(w)}(C,C) - \sum_{n>Y}\Lambda(n)I_g^{(w)}(n)$ 中，由于 $x = mn$（$m > U \ge 2, n > Y \ge 2$）恒为合数，**原始素数对删除权 $w_{\mathrm{del}}$ 使 $I_g(n)$ 逐位零误差不变**（在 $N \in \{2038, 2310, 4096\}$ 全部 **`955`** 行精确 `Fraction` 检验中改变 **`0/955`** 行，同时 $G_W(\Lambda,\Lambda)$ 与 $G_W(C,C)$ 同步扣除精确素数对和）。反之，由于第二坐标 $y = N - mn$ 可以击中素数且 $g(p) \ne 0$，**`w_evil` 实际上改变了全内和 $I_g(n)$ 的 `208/955` 行**（`74/275` 于 `2038`、`24/259` 于 `2310`、`110/421` 于 `4096`），而**仅保持双合数子内和 $I_g^{\mathrm{bicomp}}(n)$ 的全部 `0/955` 行不变**。
   - **`M1` $N = 2p$ 奇异值锁：** 在 $N = 2p$ 上用二次特征 $\chi_p$ 扭转得 $A' = \chi_p(-1) D_\chi A D_\chi$，完整保留全部奇异值与精确整数 Schatten-$2k$ 迹 $\mathrm{tr}((A A^{\mathsf T})^k)$（$k = 1..4$；在 $p = 199 \equiv 3 \pmod 4$ 得 `[116, 2568, 90962, 3662728]`，在 $p = 197 \equiv 1 \pmod 4$ 得 `[124, 2360, 73396, 2710808]`）。

2. **`SV-124` 原子 I 单空边（[IP-55 §4](../../obstructions/20261231-429349613-预平方四点行列式与五类高秩谱互反及带号行列式GRH紧致基准.md) 七次根窗口）上的 $N = 2q$ 二次特征替身 $a(n) = \mu^2(n)\chi_q(n)$（`[T]`/`[N]`，套件 2）：**
   - 在窗 $\mathcal{B}_{2q} = \{(E, A, C) : E \in (P, 2P]\text{ 素数},\; EA + C = 2q,\; 2q/3 < EA < q,\; P^-(A) > E,\; P^-(C) > z,\; \mu^2(A) = \mu^2(C) = 1\}$ 上，每个三元组自动满足 $\gcd(EA, q) = \gcd(C, q) = 1$ 与 $C \equiv -EA \pmod q$，故 $a(E)a(A)a(C) = \chi_q(-1)\chi_q(EA)^2 = \chi_q(-1)$ 触发 **100.000% 符号锁死**（$q \equiv 3 \pmod 4$ 全为 `-1`，$q \equiv 1 \pmod 4$ 全为 `+1`）。全部 6 组精确有限样本如下：

   | $N = 2q$ | $q \bmod 4$ | $\|\mathcal{B}_N\|$ | $\mathcal{P}(N)$ | 真源 $\mathcal{T}_\kappa^{(\mu)}$ | $\|\mathcal{T}^{(\mu)}\|/\|\mathcal{B}\|$ | 替身 $\mathcal{T}_\kappa^{(a)}$ | $\mathcal{T}^{(a)}/\|\mathcal{B}\|$ | 精确偏移检验 |
   | :---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
   | `2038` | `3` | `13` | `3` | `+5` | `0.3846` | `-13` | **`-1.0000`** | `w_evil=-3`, `w_-=-13` |
   | `4054` | `3` | `27` | `8` | `+7` | `0.2593` | `-27` | **`-1.0000`** | `w_evil=-8`, `w_-=-27` |
   | `8014` | `3` | `91` | `25` | `-17` | `0.1868` | `-91` | **`-1.0000`** | `w_evil=-25`, `w_-=-91` |
   | `20014` | `3` | `214` | `49` | `+4` | `0.0187` | `-214` | **`-1.0000`** | `w_evil=-49`, `w_-=-214` |
   | `2026` | `1` | `13` | `3` | `+5` | `0.3846` | `+13` | **`+1.0000`** | `w_evil=-3`, `w_-=-13` |
   | `4034` | `1` | `26` | `8` | `-2` | `0.0769` | `+26` | **`+1.0000`** | `w_evil=-8`, `w_-=-26` |

   - **严格修正对 $a(n) = \mu^2(n)\chi_q(n)$ 自守性质的表述（严禁误称为真正的 $\mathrm{GL}_1$ 自守系数）：**
     1. $a(n)$ **不是** $\mathrm{GL}_1$ 自守系数：它不完全积性（$a(p^2) = 0 \ne 1 = \chi_q(p)^2$），且在 $p = q$ 处与 $\mu$ 欧拉因子不同（$a(q) = 0 \ne -1 = \mu(q)$）；
     2. 其狄利克雷级数精确等于 $L(s, a) = L(s, \chi_q) / L(2s, \chi_0)$（无缺少 $q$ 处局部因子之说，因为 $\chi_0(q) = 0$；[verify.py](verify.py) 套件 2 逐项核验 $\sum_{d^2 \mid n} a(n/d^2)\chi_0(d) = \chi_q(n)$ 至 $n = 5000$），因此在临界带内沿 **$\mathrm{Re}(s) = 1/4$**（$\zeta(2s)$ 非平凡零点）及 **$\mathrm{Re}(s) = 0$**（$q^{2s} = 1$）存在无穷多极点，不满足 `IncompleteRH`；
     3. 自扭转 $a(n)\chi_q(n) = \mu^2(n)\chi_0(n)$ 的 $L$-函数在 **$s = 1$ 处有单极点**，留数精确为 $\frac{6}{\pi^2}\frac{q}{q+1}$（在 $X = 20{,}000, q = 1019$ 实测密度 `0.60735` 对理论留数 `0.607331`，零相消）；
     4. **真正精确的障碍含义：** 借 $\mu^2(n) = \sum_{d^2\mid n}\mu(d)$，$a(n)$ 通过**全部** $\mathrm{GL}_n$（$n \ge 2$）尖点自守扭转以及**全部** $r \ne q$ 的 $\mathrm{GL}_1$ 特征扭转下的广义 RH + 拉马努金平方根相消（包括所有小导子 $r \le N^{1-\eta}$），**仅在自身的近满导子 $\mathrm{GL}_1$ 扭转 $\chi_q$（$q = N/2$）处暴露**。这直接钉死了问题实质：单表示垂直零点界无法替代跨导子 $q_\chi > \sqrt{N}$ 的水平相位相消。

3. **五类高秩对偶长度墙、Pascadi 固定 $a$ 的 `5/8` 规则谱锁与 `SV-124` 代数天花板（`[T]`，套件 1）：**
   - 固定 $N$、零光滑双线性和在 $q \asymp N^{1/2}$ 处，双 $\mathrm{GL}_d$ Voronoï 对偶长度积 $(q^d/N)^2 = N^{d-2}$（$d = 2, 3, 4, 5$ 对应指数 `0, 1, 2, 3`）完全独立于 $\theta_n = 0$；
   - [Pascadi](../../references/20261212-429349613-Pascadi的双线性Kloosterman和.md)（`arXiv:2505.00653`）与 `hexagon:2611.00530v1` 的固定移位 `5/8` 紧约束位于缓增规则谱，赋予 $\theta = 0$ 对固定 $a$ 的 `5/8` 增益精确为 **`+0`**；
   - `SV-124` 定理 124.3 的分层平方代数天花板在 $\theta = 0$ 下仅将原子 II 上限由 $1 + \sqrt{6/5} \approx 2.095445$ 推至 $1 + 2/\sqrt{3} \approx 2.154701$（仍无法消去原子 II），原子 I 上限则恒锁于 $\alpha < 19/4 = 4.75 < 5$。

4. **算术张量曲线的纯乘法几何本性（`[T]`）：** Papers I–XXIX 的闭轨道周期 $\log q_v$、局部 Weil–Deligne 稳定子与 $\mathrm{GL}_n$ 格修正均系纯乘法/动机结构，不含任何耦合 $p + q = N$ 的加法移位算子。

### 2.2 若 PR #12 通过独立机检后真正可兑现的精确有理指数跃迁（`[T]` 条件 / `[C]`）

| 领域 / 目标 | 现行基准（$\theta = 7/64$，缺 $k \ge 5$ 对称幂） | 条件于 PR #12（$\theta_n = 0$、$\mathrm{GL}_n$ Grand RH + 函子性） | 精确有理跃迁（套件 1 认证） | 仍阻断固定 $N$ $1+1$？ |
| :--- | :--- | :--- | :--- | :---: |
| **$\mathrm{GL}_2$ 移位卷积** $\sum \lambda_f(n)\lambda_g(n+h)$ | 误差 $X^{39/64 + \varepsilon}$（`0.609375`） | 误差 **$X^{1/2 + \varepsilon}$**（`0.500000`） | **省 `7/64`** | 是（固定 $h$ / 除数替代） |
| **移位双线性 $d_2$ $\Gamma_0(b_1 b_2)$ Kuznetsov** | $c < \frac{1-2\theta}{3+2\theta} = \mathbf{25/103}$ | **$c < 1/3$** | **增 `+28/309`** | 是（$d_2$ 无 Möbius 奇偶） |
| **一致 $|a| = N$ 三重良因子素数**（[Lichtman](../../references/20261212-429349613-Lichtman论大模数下的移位素数与哥德巴赫问题.md)） | 无条件 `153/256`（异常谱罚项） | 清除异常谱 $\implies$ 到 **`5/8`** 缺口消失（待规则谱迁移） | **至多 `+7/256`** | 是（止于 `5/8 < 2/3`；固定 $a$ 得 `+0`） |
| **哥德巴赫例外集 $E(X)$**（[Droll](../../references/20261212-429349613-Droll的粗糙除数标记权与哥德巴赫例外集.md) `eq:pkb`，$y=1/4$） | 异常谱因子 $(R_*/J)^{2\theta} = x^{7/128}$；BP26 省 $x^{7/1856}$ | **$(R_*/J)^{2\theta} = 1$**（全额消除 `KS 7/32`，为 BP26 异常谱省幅的 **`14.5×`**） | **`x^{7/128} -> 1`** | **是**（$P_* = H/F^2 = 1$ 与偶奇 LP 对偶未动） |
| **全秩 $\mathrm{GL}_n$ / $\mathrm{Sym}^k$ 矩与次凸性** | $\mathrm{Sym}^k$（$k \ge 5$）未通；Weyl/Burgess 墙 | 全秩广义 Lindelöf 与 Soundararajan 锐矩 | 消除次凸与函子性墙 | 是（垂直单 $L$ 界 $\ne$ 水平跨导子相消） |

---

## 三、Wroński（`hexagon:2612.13167v1`，$E(Y) \ll Y^{14/125}$）独立复算与两项结构阻碍定理

完整分节解析审读、86 文件/`877,576` 行表独立复算（含 `k = 2, 3, 8` 逐格重积分与 `230` 格 `34,589`-单形 7 维 Jensen 包络 `[1.1208546e-8, 1.1247127e-8]`）见[Wroński 哥德巴赫例外集 14/125 独立复算核查](../../references/20270101-nap-Wronski哥德巴赫例外集14比125独立复算核查.md)。本节聚焦两项具有普遍意义的结构定理（均在 [verify.py](verify.py) 套件 3–5 自包含复验）。

### 3.1 定理 1（全区间零 Selberg 增益与 `Lemma 6.1` 门控层级，`[T]`/`[X]`）

令 $\vartheta = 2\theta_{\mathrm{spec}} \in [0, 7/32]$。在 Wroński `Lemma 6.1`（`§9`）中，$\theta_{\mathrm{spec}} = 0$ 给出的精确容许区 `(V)` 为
$$2u + v < 1, \qquad 6u + 11v < 5 + a, \qquad 2u + 5v < 2 + a,$$
高端 $v \ge \frac{2+a}{7}$ 归入不含 Maass 形式的 `(Y)`。对三种门控策略精确求解 `(37)` 与 $C_1, C_{2,1}, C_{2,2} < 0$，得到严格三层分化：

1. **在 $t = 14/125$ 处，赋予 Selberg $\theta_{\mathrm{spec}} = 0$ 给出精确 `0.000000` 扩张：** 全部 `18` 个闭多胞体、`372` 个顶点在 $\vartheta = 7/32$（配 $\Gamma = X^\delta$）与 $\vartheta = 0$ 下给出完全一致的 $\max C_1 = -41/1600000000$；向外跨出 `(V)` 任意一条边界 `10^{-6}` 在 $\vartheta = 0$ 下即违背 $J_1 < V$ 或 $\min_{\tau \in (0, a)} C_1(\vartheta=0) < 0$，且 `(Y)`、Type 1、Type 2、`Lemma 8.1` 的 $S^{1/4}$ 与 `§11` 无权大筛均无 $\theta_{\mathrm{spec}}$ 增益。相反，若删去 `Lemma 7.1` 加权换水平（取 $\Gamma = 1$），`(Y) ∪ (V)` 面积立即缩水 `1.82%` 并破坏 `10/199` 条活跃 `L` 列（如精确见证 `L.31.54`：$\Gamma = 1$ 给 `+19568003/1600000000 > 0`，$\Gamma = X^\delta$ 给 `-2399/120000000 < 0`）。
2. **`399/6274` 仅为 $u$-盲阶跃门控的人为阈值（严禁表述为 `Lemma 6.1` 本质障碍）：** 若强行令权指数 $\gamma \in \{0, \delta\}$ 仅依赖 $v$（忽略固定常数 $j_* = 2u + 2v - 1$），则 `(37c)` 下界 $v_{\min} = 1 + 2a - 3a/\vartheta$ 与 $\gamma = 0$ 上界 $v_{\max} = \frac{1}{4} + \frac{1-2\vartheta}{4(2-\vartheta)}a$ 相交于
   $$a_{\mathrm{disp}}^{\mathrm{step}}(\theta_{\mathrm{spec}}) = \frac{\vartheta(2-\vartheta)}{8 - 9\vartheta + 2\vartheta^2} = \frac{399}{6274} \approx 0.063596 \quad (\theta_{\mathrm{spec}} = 7/64).$$
   即便仍限制 $u$-盲、仅放宽为连续斜坡 $\gamma(v) \in [0, \delta]$，最坏点移至 $v = (2+a)/8$，阈值立即降至
   $$a_{\mathrm{disp}}^{\mathrm{ramp}}(\theta_{\mathrm{spec}}) = \frac{2\vartheta}{8 - 5\vartheta} = \frac{14}{221} \approx 0.063348.$$
3. **合法单行 $(u, v)$-感知门控将 Kim–Sarnak `7/64` 阈值压至 `a_disp(7/64) = 0+`：** 在 `Lemma 6.1` 中 $u, v$ 与 $j_* = 2u + 2v - 1$ 皆为固定常量（Wroński 自身切换面 $3q = 3(v + j_* - n) \le \delta$ 本已依赖 $j_*$）。当 $\gamma > 0$ 真正需要时，将 $\vartheta\gamma_{\mathrm{req}} = (L_* - \tau_0) + \vartheta\delta$ 代入 `(37c)` 会**精确消去 $j_*$**，留下 $\frac{(5-\vartheta)v - (2-\vartheta) - (1-2\vartheta)a}{3} \le -\frac{43}{416} < 0$（对一切 $v \le 4/13, a > 0, \vartheta = 7/32$）；`(37d)` 裕度恒为 $\frac{1201}{1824}a > 0$。采用单行门控（仅当 $w = 0,\; v \ge v_{\mathrm{lo}}(a),\; j_* \ge 0.12,\; 3q \le \delta$ 时开启 $\gamma = \delta$，高端切口 $v_{\mathrm{hi}} = (2+a)/7$），[verify.py](verify.py) 套件 3 通过精确 5 维有理顶点枚举验证 Kim–Sarnak `7/64` 在 $t \in \{0.063, 0.050, 0.020, 0.005, 0.001\}$ 全部严格通过：

| 测试 $t$（均 $< 399/6274$） | $\max C_1$ | $\max C_{2,1}$ | $\max C_{2,2}$ | `(37a–d)` 与 $n - v$ 最小正裕度 |
| :---: | :---: | :---: | :---: | :--- |
| `0.06300`（`63/1000`） | `-2.56e-8` | `-0.042179` | `-0.031500` | `[+0.0461, +0.2019, +0.0555, +0.0415, +0.1082]` |
| `0.05000`（`1/20`） | `-2.56e-8` | `-0.048214` | `-0.025000` | `[+0.0494, +0.2118, +0.0559, +0.0329, +0.1106]` |
| `0.02000`（`1/50`） | `-2.56e-8` | `-0.062143` | `-0.010000` | `[+0.0573, +0.2347, +0.0569, +0.0132, +0.1163]` |
| `0.00500`（`1/200`） | `-2.56e-8` | `-0.069107` | `-0.002500` | `[+0.0612, +0.2462, +0.0573, +0.0033, +0.1191]` |
| `0.00100`（`1/1000`） | `-2.56e-8` | `-0.070964` | `-0.000500` | `[+0.0622, +0.2492, +0.0575, +0.00066, +0.1198]` |

这一结果使“零 Selberg 增益”定理从 $a > 399/6274$ 强化至**全部 $a \in (0, 14/125]$**：限制例外集指数继续下探的瓶颈根本不在 Maass 例外特征值，而在下述奇偶与补数壁垒。

---

### 3.2 定理 2（精确双线性奇偶墙与 Dickman 补数信号超指数蒸发，`[T]`/`[X]`）

在固定偶数 $A = \{N\}$（$|A| = 1, t = 0$）上，Wroński 的圆法转移 `(5)`/`(10)` 首先遭遇 $L^2$ 坍塌（$|\widehat{p_A}| \equiv 1$ 使次弧测度升至 $1 - o(1)$、零移位对角 $w_0 = 1$ 无节省、$p'$ 零模迫使 $s_0 < t = 0$）。即便假想外挂神谕绕开圆法转移、向全部自由列 $f_r$ 开放精确渐近式，耦合修正核仍被两道奇偶定理锁死：

> **定理（精确双线性奇偶墙，`[T]`）：** 设 $K = \mathrm{sym}\!\left(\sum_{r=1}^M \sigma_r D_r \otimes f_r\right)$ 为类型空间 $\mathcal{X}_{s_0}$ 上任意有限秩对称带号核，$\mu = \mu_{\mathrm{odd}} + \mu_{\mathrm{even}}$，$\Delta\mu := \mu_{\mathrm{odd}} - \mu_{\mathrm{even}}$，$\nu_{\mathrm{odd}} := 2\mu_{\mathrm{odd}}$，$\nu_{\mathrm{even}} := 2\mu_{\mathrm{even}}$。则：
> 1. **精确极化分解恒等式：**
>    $$\kappa_0(K) \;=\; K(\nu_{\mathrm{odd}}, \nu_{\mathrm{even}}) \;+\; \sum_{r=1}^M \sigma_r \langle D_r, \Delta\mu \rangle \langle f_r, \Delta\mu \rangle, \qquad K(\nu_{\mathrm{odd}}, \nu_{\mathrm{even}}) = 4 K(\mu_{\mathrm{odd}}, \mu_{\mathrm{even}}).$$
> 2. **最弱点态假设与锐性：** 只要 $K(x, y) \le 0$ 仅在偶 $\times$ 奇支撑 $\mathrm{supp}(\nu_{\mathrm{even}}) \times \mathrm{supp}(\nu_{\mathrm{odd}})$ 上成立（严格弱于全局 $K \le P \otimes P$），就有 $K(\nu_{\mathrm{odd}}, \nu_{\mathrm{even}}) \le 0$（单点违背即可使奇偶盲核给出 $+4 > 0$，见 [verify.py](verify.py) 套件 5 反例）。
> 3. **奇偶盲推论：** 若全部常规列 $D_r$ 满足 $\langle D_r, \Delta\mu \rangle = 0$，则无论加入多少耦合修正项 $Z_\nu \otimes t^{(\nu)}$ 或任意自由列 $f_r$，恒有 $\kappa_0(K) = K(\nu_{\mathrm{odd}}, \nu_{\mathrm{even}}) \le 0$。须注意在固定 $s_0 > 0$ 的 $\mathcal{X}_{s_0}$ 上，常数列 $\mathbf{1}$ 并非严格奇偶盲，而是带有精确粗糙度信号 $\langle \mathbf{1}, \Delta\mu \rangle = \rho_{\mathrm{Dickman}}(1/s_0 - 1) > 0$（仅当 $s_0 \to 0^+$ 时趋零）。

将上述精确恒等式施用于 Wroński `V20` 的全部 `877,576` 行（Primary Upper），显式补齐此前易漏掉的第 7 项 $-\langle \mathbf{1}, \Delta\mu \rangle \langle R, \Delta\mu \rangle$，有理残差精确归 **`0`**：

| 精确奇偶分解项（`V20` Primary Upper，全 `877,576` 行） | 精确数值 | 占破奇偶引擎比例 |
| :--- | :---: | :---: |
| $K(\nu_{\mathrm{odd}}, \nu_{\mathrm{even}})$（跨奇偶负损失，严格 $\le 0$） | **`-0.0501723528`** | — |
| $+D_0 \otimes P$（$\Delta D_0 = +0.012399,\; \Delta P = +1$） | `+0.0123989543` | `24.7%` |
| $-D_1 \otimes f^{(1)}$（$\Delta D_1 = +0.037465,\; \Delta f^{(1)} = -1.110032$） | **`+0.0415874568`** | **`82.8%`** |
| $-D_2 \otimes f^{(2)}$（$\Delta D_2 = +0.012399,\; \Delta f^{(2)} = +0.301222$） | `-0.0037347514` | `-7.4%` |
| $-D_3 \otimes f^{(3)}$（$\Delta D_3 = -0.048215,\; \Delta f^{(3)} = -0.000540$） | `-0.0000260513` | `-0.1%` |
| $+Z_1 \otimes t^{(1)} + Z_2 \otimes t^{(2)}$（耦合修正直接奇偶盈余） | **`-0.0000008180`** | `0.0%` |
| $-\mathbf{1} \otimes R$（第 7 项：$-\langle\mathbf{1},\Delta\mu\rangle\langle R,\Delta\mu\rangle$，精确零残差必需项） | **`+2.344758 × 10^{-15}`** | `0.0%` |
| **总破奇偶盈余 $\sum_{r=1}^7 \sigma_r \langle D_r,\Delta\mu\rangle\langle f_r,\Delta\mu\rangle$** | **`+0.0502247902`** | **`100.0%`** |
| **净核积分 $\kappa_0(K)$** | **`+0.0000524375`** | （净裕度仅占 `0.104%`） |

*注：* 耦合修正项 $Z_1, Z_2$ 本身几乎不贡献直接奇偶盈余（`-8.180170 × 10^{-7}`），其真正作用是借 `L` 与 `B/R` 的细微差值把跨奇偶损失 $|K(\nu_{\mathrm{odd}}, \nu_{\mathrm{even}})|$ 削薄 `+0.000196588`（从 `-0.050369` 提至 `-0.050172`），刚好越过 `-0.050225`。

**Dickman–Buchstab 补数信号超指数蒸发（`[T]`，[verify.py](verify.py) 套件 5）：** 由精确 Laplace 变换恒等式
$$\mu_{\mathrm{odd}}(\mathcal{X}_{1/u}) - \mu_{\mathrm{even}}(\mathcal{X}_{1/u}) \;=\; 1 + \sum_{k \ge 2} (-1)^{k-1}\mu(\Delta_k(1/u)) \;\equiv\; \rho_{\mathrm{Dickman}}(u - 1) \;>\; 0 \qquad (\forall u \ge 1),$$
联用 `(V)` 的 LP 对偶 $\frac{5}{16}(2u+v) + \frac{1}{16}(6u+11v) = u+v < \frac{5}{8} + \frac{t}{16}$，每条容许测试留下的未分解补数份额均满足 $1 - w \ge \frac{3}{8} - \frac{t}{16}$；加上 $s_0 < t$，有效 Buchstab 深度满足 $u_{\mathrm{comp}} \ge \frac{3}{8t} - \frac{1}{16} \to \infty$：
- 在 $t = 0.112$（Wroński）：$u_{\mathrm{comp}} = 0.368/0.112 = 3.285714\dots \implies \rho_{\mathrm{Dickman}}(2.285714) = \mathbf{0.19043}$（强 $O(10^{-1})$ 信号下 `V20` 仍仅险过 `0.104%`）；
- 在 $t = 0.050$：精确 $1 - (\frac{5}{8} + \frac{0.050}{16}) = 0.371875 \implies u_{\mathrm{comp}} = \mathbf{7.4375} \implies \rho_{\mathrm{Dickman}}(6.4375) = \mathbf{5.1614 \times 10^{-6}}$，信号骤降 **`36,895×`**；
- 当 $t \to 0^+$：由 de Bruijn 定理，$\rho_{\mathrm{Dickman}}(v) = v^{-(1+o(1))v}$ 且 $\rho_{\mathrm{Dickman}}(v)/v^{-v} \to 0$（$v = 10$ 处已跌至 `0.2770`），破奇偶信号超指数归零而总合数质量按 $e^{-\gamma}/t \to \infty$ 发散，彻底锁死 $\theta_{\mathrm{kernel}}(0) > 0$。

---

## 四、战略定位与离线复算指引

1. **对主攻线的影响：** 无论 OpenAI PR #12 未来是否通过独立 `nanoda` 复验，均**不应**视其为逐偶数 $1+1$ 的捷径。整数 $1+1$ 的真正决胜面仍在固定偶数上的**跨导子水平相位相消**：具体即 [IP-55 §4](../../obstructions/20261231-429349613-预平方四点行列式与五类高秩谱互反及带号行列式GRH紧致基准.md) 与 [SV-124](../20261231-429349613-无原子三与无RH分层非负平方归约及单尖点PGL2定理/README.md) 原子 I 单空边（打破 $N = 2q$ 二次特征替身 $a = \mu^2\chi_q$）以及 [IP-54](../../obstructions/20261230-429349613-固定偶数局部观测边界与双线性估计.md) `M5` 的中心化双线性方差。
2. **独立离线复现：** 在本专题目录执行（纯 Python 3 标准库，100% 自包含、不读取仓外大文件、确定性零时间断言，约 `6–10s` 完成）：
   ```powershell
   py -3 -E -S -B -X utf8 verify.py
   ```
   脚本依次自包含验证：（1）OpenAI PR #12 全套精确有理跃迁、`ShellEstimate` 补序列发散、`22/22` $\mathbb{F}_q$-Grassmannian RREF Satake 恒等式与 Paper VII 精确有理代数恒等式；（2）`w_-` / `w_del` / `w_evil`、`M5` 的 `0/955` vs `208/955` 分离、`M1` 整数 Schatten-$2k$ 锁与 `SV-124` 6 组 $N = 2q$ 替身及其自扭转极点证伪；（3）Wroński `Lemma 6.1` 5 维精确有理顶点枚举（`18/372` 零 Selberg 增益、`399/6274` vs `14/221` vs `t = 0.001` 的 `0+` 门控与精确见证 `L.31.54`）；（4）`Lemma 7.1` 围道留数与 $k = 2$ Petersson 消去（6 组参数 `< 1e-12`）；（5）精确双线性奇偶墙 $\mathbb{Q}$-恒等式、锐性反例与 1D Buchstab + 36 阶 Taylor Dickman 求解器（精确复验 `0.19043`、`5.1614e-6` 与 `36,895×`）。
