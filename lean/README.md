# 整数哥德巴赫问题的 Lean 形式化

本目录包含有限组合恒等式、筛法中的条件归约、反例及数值证书。证明的适用范围由各定理的假设决定。**这里没有证明强哥德巴赫猜想。**

主包 [IntegerParity](IntegerParity.lean) 含 **112 个证明模块、734 条公开定理及引理、153 条私有辅助引理**。协作者 `nap` 维护的独立伴随包 [NapIntegerParity](nap/README.md) 含 **11 个模块、422 条公开定理及引理、55 条私有辅助引理**。计数只含显式声明，自动生成的方程和结构投影等不计入这两组公开条数。

## 编译与公理审计

使用 Lean 4.36.0 与 Mathlib v4.36.0（本次核验的提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）。在各自项目中准备匹配的依赖与编译缓存。两个包有独立的 `lakefile.toml`，依次构建。

在本目录运行主包检查。首次构建先按锁定的版本获取缓存。两个包都沿用传统的 `import` 写法，`allowNonModules = true` 只关闭 Lake 针对缺少 `module` 文件头的兼容性提示。其他构建警告仍按错误处理。

```sh
lake exe cache get
lake --wfail build IntegerParity
lake --wfail env lean -DwarningAsError=true CheckAxioms.lean
```

[总入口](IntegerParity.lean) 导入七个子目录中的模块。[主包审计入口](CheckAxioms.lean) 按定义所在的模块枚举传递导入的证明，检查私有辅助证明，按全名去重并逐条打印公开声明的公理依赖，遇到新公理或超出 `propext`、`Classical.choice`、`Quot.sound` 的依赖即报错。新增模块需接入总入口。单个模块也可用 `lake --wfail build +IntegerParity.Rough.ShortDivisorWitness` 检查。文件路径与 `import` 名对应，定理所在命名空间以文件的 `namespace` 为准。

在 [nap 子目录](nap/) 运行伴随包检查。[伴随包审计入口](nap/CheckAxioms.lean) 按定理全名逐项打印公理依赖。

```sh
lake --wfail build NapIntegerParity
lake --wfail env lean -DwarningAsError=true CheckAxioms.lean
```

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

## 2026-12-27 整合模块

整合分支加入 12 个 Lean 4.36.0 模块，文件名保持上游稳定名，账本映射为 `SV-92`--`SV-103`。模块已加入 `lean/IntegerParity.lean`，证明范围限于各文件写明的有限代数、几何、谱和条件归约。这 12 个模块包含 165 条显式公开定理及引理和 28 条私有辅助引理，已计入页首统计。编译和公理检查使用上方的主包命令。
