# 整数哥德巴赫问题的 Lean 形式化

本目录包含有限组合恒等式、筛法中的条件归约、反例及数值证书。证明的适用范围由各定理的假设决定。**这里没有证明强哥德巴赫猜想。**

本目录另含协作者 `nap` 维护的独立伴随 Lean 4.36.0 包 [NapIntegerParity](nap/README.md)（4 模块、117 条公开定理，覆盖半程除数奇偶局域与 `SP-33` 穷尽、研究台奇偶锁、`B22` `U=5` 四环、`GL_2` / 非调和障碍与六标记陈氏上筛阈值桥，单独配置 `lakefile.toml`，与主包 `IntegerParity` 各自独立编译）。

## 编译

使用 Lean 4.36.0 和 Mathlib v4.36.0。在本目录执行以下命令。首次准备依赖需要访问公开的 Mathlib 仓库和编译缓存。

```sh
lake update
lake exe cache get
lake --wfail build IntegerParity
```

[总入口](IntegerParity.lean) 导入七个子目录中的模块。也可单独编译一个模块，例如 `lake --wfail build IntegerParity.Rough.ShortDivisorWitness`。文件路径与 Lean 的 `import` 名对应，定理所在命名空间以各文件的 `namespace` 为准。

基线提交 ef34544 的全量验证使用 Lean 4.36.0 和现有的 Mathlib 编译缓存，按依赖顺序直接编译 87 个证明模块及总入口，并将警告视为错误。全部通过。源码包含 540 个显式 `theorem` 或 `lemma` 声明，其中 56 个为私有辅助引理。对 484 个公开声明逐个执行 `#print axioms`，其公理依赖均在 `propext`、`Classical.choice`、`Quot.sound` 之内，含 7 个无公理依赖的声明。上面的 Lake 命令供独立复跑，未在空缓存环境中重新下载依赖。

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
| [Obstructions](IntegerParity/Obstructions) | 13 | [投影后权重的精确合并](IntegerParity/Obstructions/Pushforward.lean)、[反射定向的方差与尾界](IntegerParity/Obstructions/OrientationVariance.lean)、[有限观测与零表示模型](IntegerParity/Obstructions/ParityRelativization.lean) |
| [Sieve](IntegerParity/Sieve) | 10 | [陈氏权的逐点及加权恒等式](IntegerParity/Sieve/ChenIdentity.lean)、[局部筛水平](IntegerParity/Sieve/CentralChenLocalLevels.lean)、[Richert 权](IntegerParity/Sieve/WindowRichertBudget.lean) |
| [Rough](IntegerParity/Rough) | 32 | [五次根粗糙数分层](IntegerParity/Rough/FiniteLayers.lean)、[纤维二阶矩归约](IntegerParity/Rough/FiberEnergy.lean)、[七次多项式的符号](IntegerParity/Rough/SeventhMomentDetector.lean)、[端点不等式](IntegerParity/Rough/TripleOddEndpoint.lean) |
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
