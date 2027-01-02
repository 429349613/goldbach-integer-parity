# 整数哥德巴赫问题的 Lean 形式化

本目录包含有限组合恒等式、筛法中的条件归约、反例及数值证书。证明的适用范围由各定理的假设决定。**这里没有证明强哥德巴赫猜想。**

主包 [IntegerParity](IntegerParity.lean) 含 **118 个证明模块、782 条显式公开定理及引理、156 条私有辅助引理**。协作者 `nap` 维护的伴随包 [NapIntegerParity](nap/README.md) 含 **11 个模块、422 条公开定理和 55 条私有辅助引理**。源码计数包括带属性的声明，不含自动生成的声明。

[IntegerParityCore](IntegerParityCore.lean) 直接导入 24 个模块，含传递依赖共 31 个项目模块。除 `S24`、`S271`、`SV-124`、`M5`、定向舍入与奇偶壁垒外，核心入口也覆盖[反射配对](IntegerParity/Obstructions/BinaryRigidityObstruction.lean)、[Liouville 权](IntegerParity/Obstructions/LiouvilleWeights.lean)、[短除数见证](IntegerParity/Rough/ShortDivisorWitness.lean)和[平方自由见证](IntegerParity/Rough/SquarefreeShortDivisorWitness.lean)。

## 编译与公理审计

使用 Lean 4.36.0 与 Mathlib v4.36.0（[lake-manifest.json](lake-manifest.json) 锁定提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）。主目录 [lakefile.toml](lakefile.toml) 已统一声明 `IntegerParityCore`、`IntegerParity` 与 `NapIntegerParity`（`srcDir = "nap"`）三个目标，只需维护主目录单一 `.lake` 缓存即可统一构建与审计；[nap 子目录](nap/) 仍保留独立配置文件以兼容单独构建。

快速核验核心模块。

```sh
lake --wfail build IntegerParityCore
lake --wfail env lean -DwarningAsError=true CheckAxiomsCore.lean
```

构建主包与伴随包，并执行统一公理审计。

```sh
lake --wfail build IntegerParityCore IntegerParity NapIntegerParity
lake --wfail env lean -DwarningAsError=true CheckAxioms.lean
```

[总入口](IntegerParity.lean) 导入八个子目录中的全部 118 个主包模块。[统一审计入口](CheckAxioms.lean) 同时导入 `IntegerParity` 与 `NapIntegerParity`，按定义所在的模块枚举传递导入的全部 129 个模块（含私有辅助证明），按全名去重并逐条打印公开声明的公理依赖，遇到新公理或超出 `propext`、`Classical.choice`、`Quot.sound` 的依赖即报错。[核心审计入口](CheckAxiomsCore.lean) 对 `IntegerParityCore` 执行同等检查。新增模块需接入对应入口。单个模块也可用 `lake --wfail build +IntegerParity.Core.SV124Vandermonde` 单独核验。

在 [nap 子目录](nap/) 单独构建时，仍可运行[伴随包审计入口](nap/CheckAxioms.lean)。

```sh
lake --wfail build NapIntegerParity
lake --wfail env lean -DwarningAsError=true CheckAxioms.lean
```

## 2027-01-02 核心归约模块（`IntegerParity/Core`）

| 模块 | 公开条数 | 已证范围与外部前提边界 |
|---|---:|---|
| [S24WeightCollapse.lean](IntegerParity/Core/S24WeightCollapse.lean) | 12 | 在真素数行 $p+x=N$ 上证明 $w_-=w_+=w_{\mathrm{evil}}$，其中 $w_+=1+\lambda(x)$。三者都消去素数对，反向权 $1-\lambda(x)$ 给出两倍原表示质量。给出删边损失、零表示判据与分母改变时的比较。 |
| [S271Baseline.lean](IntegerParity/Core/S271Baseline.lean) | 9 | 由高斯积分值 $\sqrt{\pi}$ 得基线 $b=1/(2\sqrt{\pi})$，证明 $0.282094<b<0.282095$ 和门槛 $1/\sqrt{\pi}=2b$。给出有限碰撞能量的符号判据、奇偶分解与严格余量的充分条件。 |
| [SV124Vandermonde.lean](IntegerParity/Core/SV124Vandermonde.lean) | 9 | `SV-124` 式 (2.1)–(2.3) 的三点（$c\in\{1,2,3\}$）Vandermonde 精确反演、误差传递上界 $(7, 8, 2, 20/3)\varepsilon$、中心化线性核误差界、$\varepsilon=0$ 推论及两组饱和/反例见证。不证明解析余项 $\varepsilon$ 的大小。 |
| [SV124OptionB.lean](IntegerParity/Core/SV124OptionB.lean) | 7 | `SV-124` Option B 逐点代数恒等式：$r\ge 1$ 且自归一（$\sum x_i=1$）时对任意 $c\in\mathbb R$ 成立 $Z_c(x)+U_c(x)=\mathbf{1}_{r=1}$；最小标度 $\ge 238/1000$ 时推出 $r\le 4$ 且 $\mathbf{1}_{r=1}=Q_0(x)+2D_4(x)$。不证明素因子分布或渐近主项。 |
| [SV124GridCert.lean](IntegerParity/Core/SV124GridCert.lean) | 5 | 任意矩形上双仿射核绝对值的四角极大界及其对 `SV-124` 残差核的特化；Tier B 单尖点对角截点比较（$151/352 < 199/448 < 4/9 < 5/11$）；定理 124.3 的三条代数天花板（$19/4<5$、$1+\sqrt{6/5}<21/10$、$1+2/\sqrt{3}<54/25$）。 |
| [M5Reduction.lean](IntegerParity/Core/M5Reduction.lean) | 6 | 固定偶数 $N$ 下 `IP-54` M5 归约骨架：对称反射相关 $G_W(f,g)=G_W(g,f)$、对称 Vaughan 恒等式 $G_W(\Lambda,\Lambda)=G_W(C,C)+G_W(T,\Lambda+C)$、加权 Cauchy–Schwarz 不等式、中心化分解及正余量判据 $M_N-\sqrt{H_N V_N}-E_{\mathrm{pp}}>0 \Rightarrow G_W(\Lambda_{\mathrm{prime}},\Lambda_{\mathrm{prime}})>0$。不证明 $M_N$ 正性或方差 $V_N$ 的算术上界。 |

**S24 的支撑和分母。** `deletion_invisible_iff` 假设窗权非负，证明删边对所有补数测试均无影响当且仅当原有序表示质量 $R_W(N)=0$。对支撑在粗合数上的测试，单个分子 $V$ 总是不变。若分母也由 $D$ 改成 $D-R_W(N)$，`renormalization_iff` 在两个分母均正时给出比值严格增大的充要条件 $V R_W(N)>0$。三权相等只在真素数行使用，双合数边权的定义见 [IP-54](../obstructions/20261230-429349613-固定偶数局部观测边界与双线性估计.md)。

**S271 的条件。** 设 $A=\sum_k a_k>0$，$E=h\sum_k(a_k/A)^2$。`below_threshold_iff` 将 $E<1/\sqrt{\pi}$ 化为 $\sqrt{\pi}\,h\sum_k a_k^2<A^2$。当 $h>0$ 且各项非负时，固定每对相邻格点的总质量，能量恰为均分情形的两倍当且仅当每对至少一项为零。`strict_margin` 要求低频与全部高频之和等于 $E$，且高频节省严格超过低频误差。模块未证明高斯极限、频段估计或逐偶数正性。

版本对照可由源码复核。基线 `ef34544` 有 87 个主包模块和 484 条公开声明，`d6415a9` 增加 [平方自由短除数见证](IntegerParity/Rough/SquarefreeShortDivisorWitness.lean) 的 9 条公开声明。本批合入 IP-40、SV-89 和 SV-90 的 11 个模块、70 条公开声明，并补充六标记陈氏计算的 1 个模块、6 条公开声明。

## IP-40、SV-89 和 SV-90 的形式化范围

| 原文与模块 | 公开条数 | 已证范围和保留输入 |
|---|---:|---|
| [IP-40](../obstructions/20261226-429349613-相邻反射短除数不连续与线性预测地板及单点谱隙边界.md) · [秩界](IntegerParity/Obstructions/IP40Rank.lean) · [窗口](IntegerParity/Obstructions/IP40Windows.lean) · [路径](IntegerParity/Obstructions/IP40Path.lean) | 23 | 复矩阵的秩按分解的最小内维定义。证明任意置换的配对上界及反射特例、无中心表示时的三步零乘积、相邻差与复系数最优预测误差的有限界。`1/4` 和 `1/8` 均附显式余项。余项趋零及与 `Matrix.rank` 的接口等价未在本包证明。 |
| [SV-89](../studies/20261226-429349613-双边Vaughan联合模倒数能量与权8模形式及ASDA零污染恒等式/README.md) · [六区](IntegerParity/Sieve/SV89Geometry.lean) · [双尾](IntegerParity/Sieve/SV89ASDA.lean) · [支撑](IntegerParity/Sieve/SV89Support.lean) | 22 | 有理指数的区间拼接和 `7/13` 严格对角阈值，真实 Möbius 除数和及 Alladi 对偶。两侧最大素因子均越过截点时，完整纤维精确选出大素数对权。总双尾仍有两种混合项和光滑乘光滑项。未证明解析指数和估计。 |
| [SV-90](../studies/20261226-429349613-大素数移位有向图高阶圈与严格多对数短区间破奇偶及四阶钳夹/README.md) · [最小素因子](IntegerParity/Rough/SV90LPF.lean) · [矩形矩](IntegerParity/Rough/SV90Moment.lean) · [双带](IntegerParity/Rough/SV90Bands.lean) · [计数归约](IntegerParity/Rough/SV90Sieve.lean) · [有向图](IntegerParity/Rough/SV90Cycles.lean) | 25 | 合数格双射、实矩形四阶钳夹、整行二阶钳夹、移位图二圈与高阶圈的有限计数界。三条素数对下界以筛和、体积、损失及相应矩估计为前提，未证明这些算术输入或高阶圈的渐近界。 |

在 `SV90.Sieve` 中，`fourth_pairs` 要求按面积归一的四阶均值小于 `2.498`，`direct_pairs` 要求模 30 可采纳整行的合带二阶量至多为 `1.5892`，`split_pairs` 分别要求混合带和纯半素数带至多为 `1.25` 和 `3.20`。分带估计分别开方后再合并。三条结论的共同对象是有序真素数对的个数乘以 $\log N$。量词、所有前提及余量见[定理原文](IntegerParity/Rough/SV90Sieve.lean)。

## 六标记陈氏计算的定向舍入

主包的 [SV70Rounding.lean](IntegerParity/Sieve/SV70Rounding.lean) 在命名空间 `SV70` 下给出六条定理。其中三条对应下表，均假设 $0\le 2K$。表中 $D=L-2KJ$，给出的 $b$ 使 $L-2K(J+\log(1/b))>0$。这些结论以各行输入成立为前提，移位分布、多标记切换和积分端点仍须另证。

| 专题与定理 | $2K$ 上界 | $L$ 下界 | $J$ 上界 | $D$ 严格下界 | $b$ |
|---|---:|---:|---:|---:|---:|
| [SV-70](../studies/20261225-nap-六标记陈氏上筛与超2H里程碑/README.md) · `chen_2H_outward` | 6.75734042 | 5.20572725 | 0.473468914618 | 2.0063366 | 0.743110 |
| [SV-83](../studies/20261225-nap-六标记陈氏8比13认证与中心1U突破/README.md) · `eight_thirteenths_outward` | 6.5653412 | 5.33903290 | 0.473468915 | 2.2305479 | 0.711952 |
| [SV-82](../studies/20261225-nap-任意移位8比13与19301比31111及SP33零KS431比31668/README.md) · `twin_outward` | 6.4974841 | 5.49149505 | 0.473468915 | 2.415138 | 0.689559 |

- `chen_2H_outward` 还核对固定 WZS 输入，给出 $D>2.000224$ 和 $b=0.743782$。伴随包旧定理 `chen_2H_ip5_certified_bridge` 要求 $2K\le6.7573404$，新上界不能推出这个前提。
- `balanced_box_outward` 核对 $2K\log(53/47)$。按表中三行顺序，上界为 0.811857、0.788789、0.780636。取首行允许的最大 $2K$ 时，旧值 0.811856 严格不足。
- `historical_price_comparison` 把历史中间值 $2K\le6.6999738$ 作为假设。在相应 $L,J$ 界下得到 $D>2.0334979$。历史中央数值只作有理数比较。
- `central_prices_outward` 对 $S_6-\mathrm{sub}-KE$ 作比较。SV-83 的八位输入 $S_6\ge3.18971256$、$\mathrm{sub}\le1.02772243$、$E\le0.34772950$ 给出下界 1.020508。SV-82 的六位输入给出下界 1.048540。旧 40 箱数值之比不能确定连续核的极值。

## 从两个有限反例读起

### 短除数计数能否确定三因子比例？

在 $N=1458$ 时，考虑两组补数

$$
A=\{715,661,701\},\qquad B=\{685,671,689\}.
$$

对每个 $m\in A\cup B$，$N-m$ 都是中央区间内的素数，且 $m$ 的最小素因子大于 $N^{1/5}$。任取正整数 $d\le\sqrt N$，两组中能被 $d$ 整除的数一样多。可是 $A$ 中恰有一个数含三个素因子（按重数），$B$ 中一个也没有。两组的三因子比例分别高于和低于 $3/10$。

[ShortDivisorWitness.lean](IntegerParity/Rough/ShortDivisorWitness.lean) 中的 `genuine_candidates`、`same_short_counts` 和 `opposite_sides` 依次核验这些断言。这个例子说明指定的除数数据不能唯一确定任意候选子集的三因子比例。它不涉及完整素数集的渐近分布。

平方自由的补充见证见 [SquarefreeShortDivisorWitness.lean](IntegerParity/Rough/SquarefreeShortDivisorWitness.lean)：在 N=846 时，两个候选子集的短除数计数仍完全相同，但素数比例为 2/3 与 0。本条只核有限候选，不将其称为原问题的解。

### 消除固定和的所有表示，最多还能留下多少元素？

给定有限自然数集 $W$，令 $C=\{x\in W:x\le N,\ N-x\in W\}$。假设 $C$ 没有反射不动点。若 $A\subseteq W$ 中任意两数的和都不等于 $N$，则

$$
2|A|\le 2|W|-|C|.
$$

保留 $W\setminus C$ 及每对中较小的一端即可取到等号。见 [BinaryRigidityObstruction.lean](IntegerParity/Obstructions/BinaryRigidityObstruction.lean) 的 `max_zero_pair_subset_card` 与 `max_zero_pair_subset_tight`。涉及中心点的另一个计算见 [OrientationVariance.lean](IntegerParity/Obstructions/OrientationVariance.lean) 的 `merge_reflect_center`。

## 按问题查找模块

| 子目录 | 模块数 | 内容与入口 |
| --- | ---: | --- |
| [Core](IntegerParity/Core) | 6 | [S24 真素数行与删边](IntegerParity/Core/S24WeightCollapse.lean)、[S271 碰撞能量](IntegerParity/Core/S271Baseline.lean)、 [SV-124 Vandermonde 误差传递](IntegerParity/Core/SV124Vandermonde.lean)、[SV-124 Option B 逐点恒等式](IntegerParity/Core/SV124OptionB.lean)、[双仿射四角界与代数天花板](IntegerParity/Core/SV124GridCert.lean)、[IP-54 M5 归约判据](IntegerParity/Core/M5Reduction.lean) |
| [Obstructions](IntegerParity/Obstructions) | 20 | [投影后权重的精确合并](IntegerParity/Obstructions/Pushforward.lean)、[反射定向的方差与尾界](IntegerParity/Obstructions/OrientationVariance.lean)、[有限观测与零表示模型](IntegerParity/Obstructions/ParityRelativization.lean) |
| [Sieve](IntegerParity/Sieve) | 18 | [陈氏权的逐点及加权恒等式](IntegerParity/Sieve/ChenIdentity.lean)、[局部筛水平](IntegerParity/Sieve/CentralChenLocalLevels.lean)、[Richert 权](IntegerParity/Sieve/WindowRichertBudget.lean) |
| [Rough](IntegerParity/Rough) | 41 | [五次根粗糙数分层](IntegerParity/Rough/FiniteLayers.lean)、[纤维二阶矩归约](IntegerParity/Rough/FiberEnergy.lean)、[七次多项式的符号](IntegerParity/Rough/SeventhMomentDetector.lean)、[端点不等式](IntegerParity/Rough/TripleOddEndpoint.lean) |
| [Boxes](IntegerParity/Boxes) | 7 | [短分块及覆盖](IntegerParity/Boxes/ShortBlocks.lean)、[盒边界计数](IntegerParity/Boxes/TripleEdgeCount.lean)、[步数为 1500 的有理上界](IntegerParity/Boxes/GridCert1500.lean) |
| [Buchstab](IntegerParity/Buchstab) | 15 | [Buchstab 函数的构造](IntegerParity/Buchstab/WuBuchstabConstruct.lean)、[积分上界](IntegerParity/Buchstab/WuPsiIntegral.lean)、[严格余量的估计](IntegerParity/Buchstab/WuSharperPsi.lean) |
| [Quadrature](IntegerParity/Quadrature) | 9 | [网格端点的整数计算](IntegerParity/Quadrature/Grid30000Data.lean)、[成对凸性上界](IntegerParity/Quadrature/GridConvex.lean)、[40 段之和的核验](IntegerParity/Quadrature/GridNumerical.lean) |
| [Limits](IntegerParity/Limits) | 2 | [连续性给出的筛参数](IntegerParity/Limits/CentralSieveLimit.lean)、[高乘积区间的网格上界](IntegerParity/Limits/ProductGrid.lean) |

## 如何核对结论

- 区分 `def … : Prop` 与 `theorem`。例如 [LiouvilleWeights.lean](IntegerParity/Obstructions/LiouvilleWeights.lean) 定义若干分析假设，同时证明特定权重下的有限恒等式。定义一个命题并不证明它。
- [FiniteLayers.lean](IntegerParity/Rough/FiniteLayers.lean) 的 `card_four_layers` 证明五次根粗糙候选只有四层。`frozen_iff_signed` 给出三因子比例上界的等价形式。若要推出无条件的比例上界，还需验证相应的不等式。
- [GridNumerical.lean](IntegerParity/Quadrature/GridNumerical.lean) 精确核验 40 段的整数和。把这个数字用于任何实值积分或素数计数前，都要另外给出相应的比较定理。
- 可在 Lean 文件中用 `#print axioms` 查看给定定理的传递依赖。以下示例在本目录完成编译后可用 `lake env lean Example.lean` 运行。

```lean
import IntegerParity

#check FifthRoughLayers.ShortDivisorWitness.opposite_sides
#print axioms FifthRoughLayers.ShortDivisorWitness.opposite_sides
#print axioms BinaryRigidityObstruction.max_zero_pair_subset_tight
```

## 2026-12-27 整合模块与 2027-01-02 统一复核

2026-12-27 整合分支加入 12 个 Lean 4.36.0 模块（账本映射 `SV-92`–`SV-103`）。2027-01-02 新增 6 个核心归约模块，统一三个构建目标与依赖锁文件。主包原有的 37 个整库导入已改为按需导入，积分等依赖由使用它们的模块直接声明。

审计结果含编译器生成的声明。三目标构建及两项审计均通过，所有受检定理的公理依赖均在标准三公理范围内。

| 审计入口 | 项目模块 | 去重定理 | 打印的公开声明 |
|---|---:|---:|---:|
| `CheckAxiomsCore.lean` | 31 | 1,690 | 776 |
| `CheckAxioms.lean` | 118 + 11 | 3,470 | 1,544 |
