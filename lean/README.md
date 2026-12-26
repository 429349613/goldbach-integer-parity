# 整数哥德巴赫问题的 Lean 形式化

本目录包含有限组合恒等式、筛法中的条件归约、反例及数值证书。证明的适用范围由各定理的假设决定。**这里没有证明强哥德巴赫猜想。**

主包 [IntegerParity](IntegerParity.lean) 含 **112 个证明模块、734 条公开定理及引理、152 条私有辅助引理**。协作者 `nap` 维护的独立伴随包 [NapIntegerParity](nap/README.md) 含 **11 个模块、422 条公开定理及引理、55 条私有辅助引理**。计数只含显式声明，自动生成的方程和结构投影等不计入这两组公开条数。

## 编译与公理审计

使用 Lean 4.36.0 与 Mathlib v4.36.0（本次核验的提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）。在各自项目中准备匹配的依赖与编译缓存。两个包有独立的 `lakefile.toml`，依次构建。

在本目录运行主包检查。

```sh
lake --wfail build IntegerParity
lake --wfail env lean -DwarningAsError=true CheckAxioms.lean
```

[总入口](IntegerParity.lean) 导入七个子目录中的模块。[主包审计入口](CheckAxioms.lean) 按定义所在的模块枚举传递导入的证明，检查私有辅助证明，按全名去重并逐条打印公开声明的公理依赖，遇到新公理或超出 `propext`、`Classical.choice`、`Quot.sound` 的依赖即报错。新增模块需接入总入口。单个模块也可用 `lake --wfail build +IntegerParity.Rough.ShortDivisorWitness` 检查。文件路径与 `import` 名对应，定理所在命名空间以文件的 `namespace` 为准。

在 [nap 子目录](nap/) 运行伴随包检查。[伴随包审计入口](nap/CheckAxioms.lean) 按定理全名逐项打印公理依赖。

```sh
lake --wfail build NapIntegerParity
lake --wfail env lean -DwarningAsError=true CheckAxioms.lean
```

版本对照可由源码复核。基线 `ef34544` 有 87 个主包模块和 484 条公开声明，`d6415a9` 增加 [平方自由短除数见证](IntegerParity/Rough/SquarefreeShortDivisorWitness.lean) 的 9 条公开声明。前批合入 IP-40、SV-89 和 SV-90 的 11 个模块、70 条公开声明，并补充六标记陈氏计算的 1 个模块、6 条公开声明。随后依次新增 SV-91 至 SV-93（3 模块、39 公开定理、6 私有引理）、SV-94 至 SV-96（3 模块、42 公开定理、1 私有引理）、SV-97 至 SV-99（3 模块、36 公开定理、11 私有引理），以及本批 SV-100、SV-101 和 SV-102 的 3 个模块（`SV100LambdaConeAndDarkMatter`、`SV101ZeroKSAndComb`、`SV102SignedGapAndIsoL`），计 48 条公开定理及 9 条私有辅助引理，全部通过 `CheckAxioms.lean` 标准公理核验（112 模块、2,209 条去重定理）。

## SV-100、SV-101 和 SV-102 的形式化范围

| 原文与模块 | 公开定理 | 已证范围和保留输入 |
|---|---:|---|
| [SV-100](../studies/20261227-mars102574-max-单侧lambda锥连续最优钳夹与高导子暗物质推至导子一/README.md) · [单侧锥与暗物质](IntegerParity/Rough/SV100LambdaConeAndDarkMatter.lean) | 16 | Prop 5.2 折点 `103/256`/`153/256` 与全连续区间 `[1/3,1/2)` 上全部 8 项空隙、平坦包络 `K_H≤3.644265` 与 `α_*^flat<0.068398`、定理 K3-A 有限加权 Cauchy–Schwarz 变分最优性与精确取等条件、定理 K3-B 普遍奇偶天花板 `α_*<2/c_H-1<1` 与无条件 `Real.log 2` 夹逼 `θ_1>81876/10^5`、Tier 0 多带/W₀ 翻正与模块 C 遗漏峰值审计（`359/512<1123/1600`、`711/1024<491/704`）、`M_N(X)≤τ(N)X` 与 `2p` 锐性、有限特征群复 Parseval 恒等式及定理 K2-A 导子墙 `θ_DM=1`。未形式化延迟微分 ODE 与 Perron 显式公式。 |
| [SV-101](../studies/20261227-mars102574-max-零KS尖点对相图与无素数进位净空及互素阶乘梳最小度数/README.md) · [零 KS 与互素梳](IntegerParity/Sieve/SV101ZeroKSAndComb.lean) | 16 | Selberg `θ_∞=1/4` 零损失净指数（`≥1/4`、`h_T(i/4)≥3/143`）与 GJ–JS AR(2) Gram 局部因子、边-2 墙 `6x+20y=15` 普遍证伪、完整 `θ_p` 相图 7 档精确有理面积（纯零 KS `8375/91872`、`+1/31320`、`Sym³` `5/34`、`Sym⁴` `1/9` 破十成 `154625/1539648`）、`(1/10,1/8]` 二次律与穿越点 `θ_p^*`、权 8 去对角全部菱形面积、进位净空精确等价与模 3 二分法、**全偶奇数 Bertrand 强归纳** `primorial x ≥ 32 x^5`（含 `38>(2+1/37)^5`）与 `Q_N/q_1>N`、以及离散 Fourier 陪集正交与互素阶乘梳最小度数 `D≥Q/q_1`。未形式化 Kuznetsov 与 Buchstab 数值求积。 |
| [SV-102](../studies/20261227-mars102574-max-带号短除数谱隙收口与一致GL2协因子及同L族完备分类/README.md) · [谱隙与同 L 分类](IntegerParity/Obstructions/SV102SignedGapAndIsoL.lean) | 16 | 零截断 `1/4` 硬墙与非交互凸组合 `1/6` 硬墙、`M₃` 递推归纳步与 `Q(t)<0` 负系数展开、连续二次宏或五边形归约与三次宏或 `1/2` 精确证人、全 `N≥5` 组合下界 `>11/71>2/13`；精确 `2×2` 整数矩阵 Fricke 旧型切换、`I_H2` `ζ(3/2)` 收敛与全部 well-factorable 子盒单调性、`I_H2`/`I_DI` 拼接与**无条件 `ℝ` 实数证出** `3434406/10^7 < a_GL2^{H2} < 3434407/10^7`（严格优于 `SV-98`）及 Tier 0 障碍代数；`IP-41` §3 正交投影与 Bernstein Lipschitz 界、**对全部 `1≤M₁<M₂` 完备分类同-L 模**（`primCondSet M₁ = primCondSet M₂ ↔ Odd M₁ ∧ M₂ = 2 M₁`，无三元组）及奇合数 `r_P(m)>0 ↔ (m-2).Prime`（含 `255, 455` 实例）。未形式化 DI82 谱大筛与 `SV-93` 渐近误差。 |

## SV-97、SV-98 和 SV-99 的形式化范围

| 原文与模块 | 公开定理 | 已证范围和保留输入 |
|---|---:|---|
| [SV-97](../studies/20261226-mars102574-max-V9超半分布与CoreI全K锐度及ASDA四象限奇偶分解/README.md) · [V9 与 ASDA](IntegerParity/Sieve/SV97V9AndASDA.lean) | 15 | Tier 0 `T0-II` 五式推九式与平衡三角形 `1/1064`（顶点 `10/19`）、Tier I-B Type I 峰值 `137/192`、Polymath8a 光滑行 `7/480 -> 247/480` 与粗糙行五步障碍常数、隔离的预印本/白盒 $\mathcal Q_{\mathrm{DI12}}$ 面积 `127007/10240000` 及 `gap_4` 恒等式、全自然数欧拉函数恒等式 $\varphi(ak_1)\varphi(ak_2)=\varphi(a[k_1,k_2])\varphi(a(k_1,k_2))$、Lemma H2.0 仿射切换与 `(1,0)` 反例，以及 ASDA 四象限奇偶恒等式与 $w_-$ 负性代数条件。未形式化色散大筛与 Buchstab 微分方程。 |
| [SV-98](../studies/20261226-mars102574-max-跨机制B6减半与一致GL2协因子破八分之三及全阶本原圈/README.md) · [自举与全阶圈](IntegerParity/Rough/SV98BootstrapAndCycles.lean) | 11 | 实数跨机制 $L^2$ 误差自举引理（$Q\le M+\sqrt Q E \implies Q\le (\sqrt M+E)^2$）及 B6 降幅（$\bar q_H=512$、$\bar q_N\le 464.6$）、Tier 0 Weil（`a_Weil < 0.367327`）与 Tier I $\mathrm{GL}_2$（`153/128`, `121/64`, `a_GL2 < 0.346198`）协因子阈值证书、全 $r\ge 3$ 四次优控 $P_{r,\sqrt{r-1}}(t)\ge t$ 恒等式与 $g_4(r)<\sqrt r$、$r=5$（`9/14`）与 $r=10$（`103/143`）精确指数，以及 BFI `4/7` 处 Gate 2 翻正证书。未形式化 Kuznetsov、Shiu 与 Banach 延迟迭代。 |
| [SV-99](../studies/20261226-mars102574-max-短窗对关联与带号短除数三分之一天花板及多元查表坍塌/README.md) · [带号天花板](IntegerParity/Obstructions/SV99SignedCeilingAndLookup.lean) | 10 | **端到端完整形式化 Theorem J2.1**：用 8 组素数三元组链衔接 Mathlib Bertrand 公设 `Nat.exists_prime_lt_and_le_two_mul`，直接在 `shortDivisorSum N w` 上证出对**全体 $N\ge 232$** 及任意带号权必有 $g\le 1/3$，并在 $N=231$ 上穷举认证 `w231` 达精确锐界 $3/7$；同时形式化常数隙塔顶带 `7/65` 与总隙 `35/591 > 1/17`、实数指数界 $\sqrt{6+2\sqrt 6} < 3.31$、二维 Selberg 余项 `3/10+7η/5<1` 与 Schur 界 `< 1/2`。未形式化显式公式、对关联与 Teräväinen。 |

## SV-94、SV-95 和 SV-96 的形式化范围

| 原文与模块 | 公开定理 | 已证范围和保留输入 |
|---|---:|---|
| [SV-94](../studies/20261226-mars102574-max-双向尖点对Kuznetsov破CoreI十成与十一分之六七引擎障碍/README.md) · [双向尖点对](IntegerParity/Sieve/SV94AttackB1.lean) | 16 | `Attack B1` 正反向 $K_4$ 反对称性与锐指数界 $-\delta_0/4$（附 $-\delta_0/2$ 反例）、全纯支配、`5x+4y<5` 精确顶点与 Core I 面积 `61375/608256 > 1/10`、Row 4 净增益 `33/71680`，以及严格隔离的条件 $\theta=0$ 面积（`3125/16128`）、耦合 $l$ 权 8 达 `8/7` 指数证书与条件谱桥阈值 $\kappa_6<1/6$、$\kappa_{\mathrm{tw}}<1/6$。未形式化 Kuznetsov、Atkin–Lehner 与 Bessel 解析估计。 |
| [SV-95](../studies/20261226-mars102574-max-大筛色散猛降B6常数与二维Buchstab曲率及八分之三协因子/README.md) · [筛法常数](IntegerParity/Rough/SV95SieveConstants.lean) | 14 | 第二条逐素数 $C_N$ 精确代数对消与 $\Delta$-分离二维 Selberg 对消、B6 降幅不等式（$K_H=16$、$\bar q_H=1024$、$\bar q_N\le 689.9$）、Chebyshev–Hooley 余量 $a>3/8$ 与非无平方因子 $m>1$ 的 `Nat.totient` 精确局部对消、`SV-90` 曲率门提升与双侧 $w_{\mathrm{evil}}$ 质量膨胀严格压低 $\alpha$，以及 G2 三阶圈临界阶 $r=3$ 唯一性与实数不等式 $1-\sqrt 3/4 > 0.566987$。未形式化大筛、Buchstab 延迟微分迭代与 Shiu 定理。 |
| [SV-96](../studies/20261226-mars102574-max-短除数布尔格Chebyshev障碍与对数密度闭合及V9奇偶定位/README.md) · [布尔格障碍](IntegerParity/Obstructions/SV96BooleanChebyshev.lean) | 12 | 非负短除数算子谱隙上限 $g\le 1/m$ 与 $Z_{\mathrm{unif}}$ 取等、Lemma 1.1(2) 精确有理幂级数与多项式证书（$c_2=-4/3,c_3=-26/45$）、$g=1$ 二项式反演 $\ell^1$ 下界 $2^m-1$、Theorem G3.3(2) 逐素数局部对消恒等于 $1$，以及 `SV-91` 在 $Q=N^{12/25}$ 下对 `SV-89` V9 的全部余量下界（$\ge 1/50$）与 $A\ge B$ Type I 上限。未形式化 Markov 导数不等式、Teräväinen 与 Bombieri–Vinogradov。 |

## SV-91、SV-92 和 SV-93 的形式化范围

| 原文与模块 | 公开定理 | 已证范围和保留输入 |
|---|---:|---|
| [SV-91](../studies/20261226-mars102574-max-双边Vaughan破十三分之七至十一分之六与预分解CoreI/README.md) · [几何](IntegerParity/Sieve/SV91Geometry.lean) | 11 | Tier I-B 上界包络与对角阈值 `6/11`、全闭带 Vaughan 拼接、单中点 `3/11` 接缝、越过 `6/11` 的参数化三因子组合障碍、零 $\mathrm{GL}_2$ 预分解 Core I（$v<1/2$）四项负余量及精确有理面积（`59576003/79951872`、`514625/5677056`）。未形式化 Kuznetsov 与解析指数和。 |
| [SV-92](../studies/20261226-mars102574-max-W25五全局最优与多分带钳夹及显式B6上筛常数/README.md) · [多带归约](IntegerParity/Rough/SV92Sieve.lean) | 16 | 逐素数 $C_N$ 精确代数对消、任意有理截点 `N^a ≤ p^b` 的有限预算恒等式、凸对偶单不等式加权钳夹及其严格弱于分带上限、三带单调体积改写，以及 `W₀=210`、`u=211/25`（分带/加权/分带四阶）、`u=89/10`、`u=10` 三带的有限条件素数对下界。算术矩与筛和均为前提。 |
| [SV-93](../studies/20261226-mars102574-max-IP40非线性相变与高导子谱聚集及短窗平方对数阈值/README.md) · [对偶与核](IntegerParity/Obstructions/SV93Duality.lean) | 12 | 三行多项式对偶恒等式及最优二次上界、非对称 Butterworth 有理滤波一致界与严格单调性、`Ω(jm)≥k` 导致的 $-\zeta'/\zeta$ 对角恒零，以及有限维正半定算子压缩的零核精确等式与 Grassmann 维数下界。未形式化大筛、围道积分与解析短窗误差。 |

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
| [Obstructions](IntegerParity/Obstructions) | 20 | [投影后权重的精确合并](IntegerParity/Obstructions/Pushforward.lean)、[SV-93 对偶与零核](IntegerParity/Obstructions/SV93Duality.lean)、[SV-96 布尔格障碍](IntegerParity/Obstructions/SV96BooleanChebyshev.lean)、[SV-99 带号天花板](IntegerParity/Obstructions/SV99SignedCeilingAndLookup.lean)、[SV-102 谱隙与同 L 分类](IntegerParity/Obstructions/SV102SignedGapAndIsoL.lean) |
| [Sieve](IntegerParity/Sieve) | 18 | [陈氏权的逐点及加权恒等式](IntegerParity/Sieve/ChenIdentity.lean)、[SV-91 几何](IntegerParity/Sieve/SV91Geometry.lean)、[SV-94 双向尖点对](IntegerParity/Sieve/SV94AttackB1.lean)、[SV-97 V9 与 ASDA](IntegerParity/Sieve/SV97V9AndASDA.lean)、[SV-101 零 KS 与互素梳](IntegerParity/Sieve/SV101ZeroKSAndComb.lean) |
| [Rough](IntegerParity/Rough) | 41 | [五次根粗糙数分层](IntegerParity/Rough/FiniteLayers.lean)、[SV-92 多带归约](IntegerParity/Rough/SV92Sieve.lean)、[SV-95 筛法常数](IntegerParity/Rough/SV95SieveConstants.lean)、[SV-98 自举与全阶圈](IntegerParity/Rough/SV98BootstrapAndCycles.lean)、[SV-100 单侧锥与暗物质](IntegerParity/Rough/SV100LambdaConeAndDarkMatter.lean) |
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
