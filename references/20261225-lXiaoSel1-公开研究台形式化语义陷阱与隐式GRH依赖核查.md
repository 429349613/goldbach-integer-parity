# 公开研究台形式化语义陷阱与隐式 GRH 依赖核查

2026-12-25 · 作者：`lXiaoSel1` · 关联文献卡：[RH与狄利克雷GRH的Lean定理及引用范围](20261212-429349613-RH与狄利克雷GRH的Lean定理及引用范围.md) · [哥德巴赫研究台与本地记录对照](20261212-429349613-哥德巴赫研究台与本地记录对照.md) · [近期四篇预印本原文复核与研究台奇偶抓虫](20261225-nap-近期四篇预印本原文复核与研究台奇偶抓虫.md)

**核查范围与口径**：仅基于公开 GitHub 仓库 `CGandGameEngineLearner/goldbach-proofs`（锁定提交 `b7915e0f7172b5a939700f953cc5a8b577d6841e` 中 `research/gaps.json` 的 1,438 张 Goldbach 卡；文中 `#n` 指该数组 1 起序号）、公开 `www.goldbach.tech` 固定偶数核心任务及公开外仓 `Visio-Vanitas` 套件做静态源码与题面审计（未在本地启动 Lean 内核重放或 `#print axioms`）。本卡目的在于为后续引用公开 Lean 结论建立**语义与依赖防火墙**，避免把空真证明或隐式 GRH 依赖误作无条件算术输入。

---

## 一、两大系统性空洞形式化陷阱（`proved` 状态严重失真）

### 1.1 Mathlib 总函数 `riemannZeta 1` 矛盾导致的 Ratios 空真证明（`#1258–1260` + `#1254`）

在 Mathlib 中，`riemannZeta : ℂ → ℂ` 是全定义函数，在其极点 $s=1$ 处取某个有限且严格为负的非零实值（`riemannZeta_one_ne_zero` / `zeta_one_negative`），而非解析数论 Ratios 猜想中亚纯正规化的 $1/\zeta(1)=0$。锁定主仓 `R/ratios-conditional` 中的三张高分条件卡全部借此导出冻结 Ratios 前提为 `False`，再经 `.elim` / `exfalso` 瞬证强哥猜或孪生素数：

| 序号与源码文件 | 表面宣称结论 | 实际 Lean 矛盾路径 | 审定口径 |
|---|---|---|---|
| **`#1259`** `RatiosPrimeConductorPointwise.lean:L631–655` | 素导子 $RC_D(\omega)$ + GRH $\implies$ 逐偶数 $\sum\Lambda\Lambda=N\mathfrak S(N)+O(N^{1-\omega+\varepsilon})$ | L466–478 显式调用 `zeta_one_negative` 迫使模型实部 $\le -c_\eta(q-2)$，与非负实部比值和冲突；L654–655 直接 `.elim` 消去结论，**根本未用 GRH** | **空洞形式化 / 前提矛盾** |
| **`#1258`** `RatiosConditionalPointwise.lean:L815–841` | 任意导子 $1<q$ 版 $RC_D(\omega)$ + GRH $\implies$ 逐偶数幂省渐近 | 同源极点留数极限与 $v=0$ 代入值冲突，L841 直接 `.elim` | **空洞形式化 / 前提矛盾** |
| **`#1260`** `RatiosUniformPrimePairs.lean:L441–579` | RH + $RC_Z(\omega)$ $\implies$ 一致素数对（$h=2$ 即孪生素数） | L463–475 直接 `exfalso`，L418–433 两次调用 `riemannZeta_one_ne_zero` 使正规化本应为零的第二项保持非零系数撞碎 $CQ^{1-\omega/2}$ | **空洞形式化 / 前提矛盾** |
| **`#1254`** `L-goldbach-ratios-prescribed-classes`（已 `closed`） | 指定剩余类 Ratios + GRH $\implies$ 强哥猜 | 量词中 $\forall q>1$ 写在 $\exists C$ 前，且 $q=2$ 时无本原特征（`prim 2 = ∅`）使前提空洞为真，整题直接坍缩为 `GRH ⟹ 强哥猜` | **量词空洞退化** |

### 1.2 Mathlib `ContDiff ℝ ⊤` 实解析陷阱（固定偶数 4 题传染）

在当前 Mathlib 版本中，`ContDiff ℝ ⊤` 对应实解析 $C^\omega$ 而非光滑 $C^\infty$（应为 `ContDiff ℝ (↑(⊤ : ENat))`）；对紧支非零测试函数，实解析性强制 $f\equiv 0$！这直接导致固定偶数题表中 1 题空洞反驳与 3 题空洞过关（后续已由光滑窗修复题 `R005`、`R008` 局部补救，其余两项光滑修复仍开放）。引用固定偶数光滑窗结论前，必须逐题核查光滑阶写法。

### 1.3 三项形式化语法缺陷反驳（切忌误判底层数学猜想为假）

在锁定主仓 `lean/Conjectures/Cuts/Refute*.lean` 检出的 6 项另名反驳中，3 项为真数学反例（`#652` 主弧漏三素积、`#706` 4/7 负能量二矩、`#1330` Selberg 单对数冻结常数过紧），而另外 **3 项纯粹源于形式化书写缺陷**：
- **`#976`（`li-liu-deep-fourth-moment`）**：弧定义 `a < q` 漏掉右端点 `1/1` 且 `Nat` 除法将 $5/2$ 截成 $2$；
- **`#1061`（`li-liu-spectral-norm-region`）**：假设 $\int|g|^2\le 1$ 漏写 `MemLp`，触发 Mathlib 不可积 Bochner 积分 `integral_undef = 0 ≤ 1`，缩放瞬间爆上界（不否定真实 $L^2$ 算子）；
- **`#1151`（`smoothed-major-arc-formula`）**：外积分核 `exp(-m * u * I)` 漏写 `2 * Real.pi`，与内相位 `2πpu` 频率失配。

另须注意：`#1053`（`LiLiuHypothesisSRefutation`，隐式用 GRH）仅否定“对**每个**合格增长函数 $h(N)$ 都有宽度 $\ge 1/(4\log N)$ 零点自由带”的全称断言，不排除同路线开放新候选 `#1052`（`L-goldbach-li-liu-hypothesis-c`，而后者本身受 $w_-$ 锁死）。

---

## 二、词法零警示下的 97 处隐式 `grh_show_term` 依赖网络

主仓 `lean/Conjectures/` 下 43,032 个 `.lean` 文件的 `sorry` / `axiom` 词法命中为 `0`，但 `lean/lakefile.toml:L34–42` 将仓内 `Migrated/lsernau/grh-lean/grh_show_term/src`（`Main` / `New.Main`）作为普通库引入，暴露 `riemannHypothesis`、`LFunction_eq_zero_re`、`LFunction_ne_zero_of_half_lt_re`、`New.grh` 等零点对象（详见本仓[RH与狄利克雷GRH的Lean定理及引用范围](20261212-429349613-RH与狄利克雷GRH的Lean定理及引用范围.md)）。

静态依赖扫描显示，在主仓 1,271 个有源 Goldbach 起点中，**97 个起点（92 原模块 + 5 Refute/Assembly，横跨 22 个接口组）传递调用了该库**（非 Migrated 源树检出 125 文件 245 次实调）。引用下列条目时**严禁当作无条件证明**：
- **题名标榜“无条件”但源码直接调用 GRH**：`#707`（`ExceptionFourSeventhsUnconditional:L11`）、`#1083`（`LinnikFiveUnconditional:L9`）、`#1347`（`MoebiusShiftedPrimesSubexpShift:L2121,L10190` 显式调用 `New.zeros_on_line New.grh`）、`#1438`（`WideSignedUnconditional:L7`）；
- **丢弃弱假设形参喂入满 GRH**：`#757`（`LiLiuSquareRootExceptionalSet:L548` 直接 `intro _ _ _ _` 扔掉 $1/2\le\Theta<11/12$ 形参，L549 喂入 `LFunction_eq_zero_re`）；`#753` 同理；
- **其余典型隐式 GRH 入口**：`#1312` / `#1313`（BMOR Assembly，881 文件闭包内部调 `LFunction_ne_zero_of_half_lt_re`）、`#1433`（`RefinedChenCount17693`）、Wang 五带筛 `#842,#843,#845,#846,#848`、`R/liouville-dilation`（`#1121,#1122,#1134,#1147,#1148`）。
- **高危待核源码清单**：2026-12-23 快照中由 `task-only` 跃迁为 `proved` 的 **`#1101`（`L-goldbach-linnik-three-unconditional`）**、**`#758`（`L-goldbach-local-density-half-endpoint`，已触及 Alsetri–Shao 严格 $>1/2$ 端点）**与 **`#1131`（`L-goldbach-chowla-reflected-type-ii-bilinear`）** 在完成独立源码与 `#print axioms` 核查前，均不得按无条件进展引用。

---

## 三、可安全复用的零 GRH 公开模块与 Visio-Vanitas 公开仓划界

剔除上述污染与隐式 GRH 后，公开仓库中真正可供本仓固定偶数研究无条件复用的零件及边界如下：

1. **主仓零 GRH 精品接口（`b7915e0f`）**：
   - **`#852` `SharpMultiplicativeLargeSieve`**：最优常数乘性大筛（无 $\pi$），对真素两轴高导子 $f\ge L^{3+\delta},\ D\le\sqrt N/L^{2+\delta}$（$(f,N)=1$）无条件严格可迁至强哥猜半素反射；
   - **`#879` `FareyHyperbolaRectangles`**：整轴短除数权模双曲线误差（$(N,d)=1$，但三路素筛会达指数 $1.127>1$ 爆预算）；
   - **`#965` `OddCharacterMixedMoment`**（奇特征混合矩等价改写，非下界）、**`#975` `DenominatorCutoffFourthMomentFloor`**（独立无 GRH 证 $\Omega(n^{7/3})$ 封死 `#580` 宽弧四次矩）、**`#1251` `MobiusComplementaryCutoffs`**、**168 模分圆证书（`#202–369`）**与 **`#700`（$4\cdot 10^{18}+32768$ 接缝）**。
   - **B13 单点尖峰警戒**：`#1376`（倍区间均方 $o(1)$）+ `#1378`（根号窗集中）仍缺已关闭的单点防尖峰 `#1377`（反例 $e(n)=\mathbf 1_{n=2^j}$）。
2. **`Visio-Vanitas` 公开套件强哥猜适用性划界**：
   - **仅 2 类可无条件复用**：`goldbach-sieve-parity-toolkit@45d84ca2` 中的 **`ZeroZ0ChenWeightedLiouville`**（纯 `Finset` 代数不等式，无 GRH，但无解析输入且受 $w_\pm$ 双锁）以及有限 Fourier/CRT 基础件；
   - **其余解析仓均不可用于无条件逐偶数 `1+1`**：`EndToEndGRH` 显式传 `DirichletGRH` 且强制 $m>H^{0.02}$（**直接把真素数 $m=1$ 排除出支撑**）；`all-scales-eps-elliott` 为移位相关且对数省仅 $\le 10^{-5}$；`goldbach-chowla` 依赖 GRH 且受 $w_{\mathrm{evil}}$ 击穿；`polylog-bose-chowla` 与 `single-n-shifts` 仅控例外集或多项式窗平均；`buchstab-switching` 依赖 GRH 且止于 `1+2`。

---

## 四、给公开形式化研究台的五项建议 CI 门禁

1. 禁用裸 `ContDiff ℝ ⊤`，强制区分光滑 `↑(⊤ : ENat)` 与实解析 `ω`；
2. 对标榜无条件的命题，自动拦截传递导入 `Main`/`New.Main`/`grh_show_term` 并强制输出完整 `#print axioms` 闭包；
3. 禁止在涉及 $s=1$ 极点的 Ratios 命题中裸用总函数 `riemannZeta 1`，并增加前提可满足性见证检查；
4. 强制检查 $L^2$ 算子假设包含 `MemLp`、周期弧包含端点绕回以及外核相位 $2\pi$ 一致性；
5. 新增强哥猜目标题面入库前，强制通过 $w_-$、$w_+$、左钳 $f_{\mathrm{flip}}^{\mathrm{rand}}$、右钳 $\{0,1\}$ 粗糙反射模型与单点尖峰 $1_{n=2^j}$ 的预检核查。
