# 整数哥德巴赫的有限检验与数值证书

这些脚本检查三个问题。给素数重新分配权重以后，哪些统计量仍然检测不到指定偶数的配对消失？用合数等量替换素数时，哪些同余条件会发生变化？筛法估计中使用的常数，能否用整数或有理数运算复核？

每个脚本只支持其中明确规定的模型、参数和输入。有限实验不能推出所有偶数都有素数表示。

在仓库根运行 `python -B -X utf8 verify.py --reproduce` 可自动发现 `studies/*/verify.py`、`tools/spectral/check_*.py` 和 `tools/models/check_*.py`。这些入口只用标准库、无参数、离线运行。资料快照不参与公开复算，只有本机已保存相应快照时才可使用 [intake.py](intake.py)。

默认检查与 `--fast` 也运行 [IP-54 有限复算](spectral/check_ip54_boundaries.py)。`--studies-only` 与 `--reproduce` 各通过自动发现运行它一次，并按[额外入口清单](../verify.py)补跑讨论区、带号除数、对数余因子、中点、反射除数块、轮类和 T0113 的十个无参数入口。轮类仅运行默认有理数检验，分层与证书选项另需 NumPy。

`--audit` 按总账直接引用的 Python 路径去重，对照 `--reproduce` 的直接入口，列出差集。覆盖数不含间接导入，也不表示本次已执行全量复算。需要 NumPy 或 SciPy 的九项检查单独运行。下方[复现记录](#复现记录)列明 `adv_gate.py`、`adv_gate_t2.py` 和 `swap_bv_probe.py` 的参数，其余六项使用默认参数。无断言的诊断程序只检查是否正常退出。

## 开题查重

先独立写一步，再用[查重入口](precedents.py)查两次。一次问想做的事，一次只写卡住的那条估计，去掉自己起的名字。

~~~sh
python -I -B research.py prior "同一个固定偶数上，两边合数的负贡献有多大，能把正项扔掉吗"
python -I -B research.py prior "双粗 空组 带号 净下界"
python -I -B research.py prior "短除数计数换成对数占比 用互补除数恢复素数指示" --repo-only
~~~

每类默认显示三个来源，`-n` 可调，`--json` 保留命中词、引用和修订信息。只用主仓加 `--repo-only`。精确的多词同时匹配仍用 `research.py search`。默认查当下工作树、登记的题号和增量，以及本机各日期的公开讨论、题录、已索引原文页。相同网址只读最新出现的一份，同帖和同份论文各占一位，定位到相关回复和页码。撤回、修订与前版要分别核对。题录只含标题，快照可能不全，命令不联网，不读取私有压缩包。

排序用中英文近义表达、中文相邻字、公式和同段共现。链接有两种来源，命中段落中的引用和同文其他位置的引文。它们都不表示论文已被独立复核。回到原文按同一支撑、量词、假设和误差比较。只有权的名称变了、最后仍需要同一条未证估计时，直接链接原稿。若多覆盖了一个支撑，给出原来的反例和新估计适用的准确范围。短语没命中时仍要查公开原文，不能声称首创。

## 换权回放

[有限恒等式搜索](identity_search.py)和[重配检验](../tests/test_identity_search.py)演示如何区分“给定观测无解”和“算术估计有了进展”。

~~~sh
python -I -B tools/identity_search.py --root 6 --measure count
python -I -B tools/identity_search.py --root 6 --measure log --holdout 42926 99998 500006
~~~

取 \(1<m<N, P^-(m)^6>N\)，按重数给素因子编号，\(k=\Omega(m)\le5\)。计数 \(V_j\) 遍历大小为 \(j\) 的编号子集，乘积 \(a<\sqrt m\) 计一，等号计半。用 \(1,\lambda,V_1,\lambda V_1,V_2,\lambda V_2\) 六列线性恢复素数指示会失败。在 \(N=42926\) 的中央开窗内，以下四点均满足上述条件且 \(N-m\) 是素数。

| \(m\) | \((V_1,V_2)\) | 甲权 | 乙权 |
|---|---|---:|---:|
| 14323 | (0,0) | 4 | 0 |
| 14329 | (3,0) | 5 | 0 |
| 16807 | (5,10) | 1 | 0 |
| 14707 | (2,1) | 0 | 10 |

四点 \(\lambda=-1\)。两种非负重配的六列总和完全相同，素数质量分别为 4 和 0。这里没有要求单位权。

改用相同子集上的 \(W_j=\sum_{a<\sqrt m}(1-2\log a/\log m)\)。互补子集使斜率项变号，故 \(W_j-W_{k-j}=\binom{k}{j}-2\binom{k-1}{j-1}\)。由 \(k=1,3,5\) 分别得 \(W_1-W_2=0,1,1\)，偶数层由符号消去。因此
\[
2\mathbf1_{\mathbb P}(m)=(1-\lambda(m))(1-W_1+W_2).
\]
脚本按各个带编号的 \(\log p_i\) 的系数验算，含重因子和平方。对无平方因子的 \(m\)，括号 \(1-W_1+W_2\) 就是[已有半程权](../studies/20261224-429349613-半程除数权的单侧相消与双合数恢复/README.md)的 \(2\log N\,U(m)/\log m\)。新六列能区分旧重配，未给出真实素数源上的双侧净下界。对数权由人或模型提出，脚本只解指定的互补方程。

## 逐偶数研究与资料包

- [脑洞元数据与自动索引](ideas_index.py)校验活跃 `notes/ideas/` 的四行元数据与全库 `g-id` 引用，支持 `list --status open --tier A`、`build` 和 `stats`（WIP 预警）。
- [文献卡增量提取](import_card_updates.py)从 `references/*.md` 自动识别 `arXiv / hexagon / zenodo / desk / forum / github` 六站来源键并去重生成带上下文的 `daily.py add` 草稿。
- [增量计划](increment.py)与[每日记录](daily.py)处理查新，见[分站接续](../references/updates/README.md)。

- [check_flip_rigidity_barriers.py](spectral/check_flip_rigidity_barriers.py) 复算固定偶数反射的翻转刚性与多项式屏障。
- [check_signed_groups.py](spectral/check_signed_groups.py) 复算两端集合反演、四格重叠、交集符号及坏模。
- [check_free_weights.py](spectral/check_free_weights.py) 核对自由改权的 CRT 计数、跨层消去、局部 Gram 及反向估计常数。
- [check_halfweight_transfer.py](spectral/check_halfweight_transfer.py) 检查真素数源重配、三因子分层与截点恒等式。
- [check_cofactor_band.py](spectral/check_cofactor_band.py) 检查双端余因子的离散支撑、频率展开和重配分离。
- [check_parity_scout.py](spectral/check_parity_scout.py) 核验正权四点证书、平移反例、二次剩余联合行及重新配重。见 [IP-22](../notes/sieve/20261224-429349613-联合二次剩余检验对零素数对模型的排除范围.md)。
- [check_frey_selmer_key.py](models/check_frey_selmer_key.py)、[check_mult_circle_hadamard.py](models/check_mult_circle_hadamard.py)、[check_signed_expander_key.py](models/check_signed_expander_key.py) 分别核验 Frey 2-Selmer、乘性圆 Hadamard 对角消去与光滑商带号扩展图谱隙的有限模型。
- [log_cofactor_check.py](log_cofactor_check.py) 以有理区间和逐点乘积比核验[条件筛的常数与有限恒等式](../notes/sieve/20261224-429349613-固定偶数大素因子检测所需的半素数加权上界.md)。
- [forum_checks.py](forum_checks.py) 对[四组公开讨论](../references/20261224-429349613-研究台公开讨论中的整数二元哥德巴赫线索.md)做局部复算。
- [intake.py](intake.py) 按关键词只读查询本机资料包。新增 `papers` 逐页查找反射逆定理相关原文，输出版本、页码和来源。命令见[资料地图](../references/20261224-429349613-整数二元哥德巴赫资料地图与增量.md)。

## 从三个例子开始

以下命令在仓库根目录执行，使用 Python 3.10 或更新版本。保留断言，避免 `-O`。这三个例子只依赖标准库。

```sh
python -B -X utf8 tools/spectral/check_reflected_prime_shifts.py
python -B -X utf8 tools/chen/central_sixth_certificate.py
python -B -X utf8 tools/models/test_boolean_diagnostic.py
```

| 脚本 | 复核对象 | 可比对的结果 |
|---|---|---|
| [反射素数平移](spectral/check_reflected_prime_shifts.py) | 限定 $3N/8\le p\le 5N/8$ 且 $(p,N)=1$，逐对枚举和按平移量汇总交叉核对 | $N=30026,30030$ 时中央有序素数对数分别为 98、418 |
| [中央陈氏权](chen/central_sixth_certificate.py) | 有理数网格上下界，筛参数 $a=1/6,\ b=4/17$ | 第一行 $K\in[8020704,8038279]/10^9$。带 `assumed` 的各行另外使用了给定的上界或分布水平 |
| [布尔表达式](models/test_boolean_diagnostic.py) | 用 $x^2=x$ 化简后，以独立真值表验证；同时检查伪证书和非法输入 | 6 项单元测试通过 |

## 按问题选择工具

| 目录 | 用途与代表入口 | 额外依赖 |
|---|---|---|
| [adversaries](adversaries) | 线性规划比较零配对、镜像与真素数权，见 [六项回归](adversaries/regress.py) | NumPy、SciPy |
| [replacement](replacement) | [等量替换](replacement/bv_obstruction.py)、[分数权舍入](replacement/fractional_probe.py)、[轮类上下界](replacement/wheel_bounds.py)分开计算。舍入后的总量需要另查 | 前两项仅标准库，部分脚本用 NumPy |
| [reflection](reflection) | [除数块](reflection/reflected_divisor_block_check.py)、特征、相位方差与二次互反对照 | 除数块仅标准库，其余用 NumPy |
| [g2](g2) | [核对有号和下限恒等式](g2/g2_scan.py)。`g2_lp.py` 固定分母，对照 `adversaries` 的变分母模型 | NumPy、SciPy |
| [bv](bv) | [带符号 Buchstab 数值近似](bv/signed_buchstab.py)及大素数模检验 | NumPy |
| [chen](chen) | [平衡半素数](chen/balanced_semiprime_buchstab.py)、[有限对称矩](chen/finite_symmetric_moment_certificate.py)、[粗糙数重叠](chen/rough_overlap_certificate.py)等常数和边界 | 仅 `half_entropy_scalar_quadratic.py` 用 SymPy、mpmath |
| [spectral](spectral) | 反射平移、[素数质量配对](spectral/check_prime_mass_transport.py)、外层赋值、Euler 因子和微小区间见证 | 仅标准库 |
| [windows](windows) | [粗糙集边际容量](windows/rough_capacity_certificate.py)、[最小素因子](windows/least_factor_sieve_gap.py)、中央区间卷积 | 前两项仅标准库，大区间卷积另用 NumPy、SymPy |
| [coprime](coprime) | [互素纤维](coprime/rough_coprime_fibers.py)、合数补偿、单侧行和及前缀检验 | NumPy、SymPy |
| [models](models) | [布尔诊断](models/boolean_diagnostic.py)、[乘积碰撞](models/sidon_relocation.py)、[“聚法”红队复算](models/verify_jufa_reverse_sieve.py)、反射映射及角投影 | `sv12_five_holdouts.py` 与 `verify_jufa_reverse_sieve.py` 用 NumPy |

保留目录之间的相对位置。`chen` 的两项积分检验复用 `windows/least_factor_sieve_gap.py`，`coprime/composite_compensation.py` 复用 `chen/central_sixth_certificate.py`。

有限中央窗的精确最小值复算见[破奇偶审计基准](../notes/20261224-429349613-破奇偶方法的审计基准与回归样本.md)：[第一实现](windows/central_exact.py)和[第二实现](windows/central_exact_independent.py)均为整数 NTT（需 NumPy），核对指定的百万偶数区间，不是渐近结论。

## 如何解释对手权的输出

对固定偶数 $N$，给 $3\le p\le N-2$ 的每个素数一个权重 $w_p$，比较同一个统计量 $F$ 在三类权重下的值。真值取所有 $w_p=1$。对于 $N-p$ 为素数的位置，零配对模型固定 $w_p=0$，镜像模型固定 $w_p=2$。其余权重可在约束下改变。`BASE` 约束非负和总量，后续各档加入整除计数、同余误差、莫比乌斯和刘维尔统计、两素因子的整除行。

```sh
python -B -X utf8 tools/adversaries/adv_gate.py --N 10004 --stat g2 --jobs 1
python -B -X utf8 tools/adversaries/regress.py 100004 --jobs=1
```

- `RESTATEMENT` 表示在指定的基本约束下，零配对模型已经无法匹配观测值。要得到一般的逻辑等价，还需要独立的数学证明。
- `BLIND` 表示该次数值检验未排除零配对和镜像两类模型。带绝对值的目标只精确建模最小值，利用观测符号近似最大值只能给出最大值的下界。此时判定仅按最小值做单侧筛查。
- `PROVEN_INFO_DISTINGUISHES` 表示在增加给定的有限约束后，数值区间排除了观测值。约束以真实样本为中心，容差会影响结果。`CONSTRAINTS_INFEASIBLE` 表示约束自身已不可行。
- `adv_gate_t2.py` 的一般系数检验用交替符号搜索。没有发现违反项只表示该次搜索未找到。浮点 LP 的返回码、对偶灵敏度及启发式割均须与严格有理证书区分。

内置的六个统计量在 [stats_builtin.py](adversaries/stats_builtin.py) 中定义。命令行使用内置名称；自定义统计量可直接调用 `adv_gate.gate(ctx, stat)`。回归输出在当前工作目录生成 `regress_100004.json`，任一回归不符都以非零状态退出。

## 复现记录

测试环境为 Python 3.14.4、NumPy 2.5.3、SciPy 1.18.1、SymPy 1.14.0、mpmath 1.3.0。可在独立 Python 环境中按需安装。

```sh
python -m pip install numpy==2.5.3 scipy==1.18.1 sympy==1.14.0 mpmath==1.3.0
```

以下为原工具集的复现记录。当时 68 个 Python 文件均完成语法检查。其中 61 个作为入口，在独立的临时工作目录中串行运行了 62 次，全部正常退出。轮类证书分生成、重放两次。`regress.py` 在 $N=100004$ 的六项比较符合预期，72 次 LP 的状态码均为 0。布尔诊断的 6 项测试通过。没有断言的统计或搜索入口只检查了程序能否跑完。

下列是使用显式参数的入口，其余已跑入口采用各自默认参数。调用 `wheel_bounds.py` 的两条命令应在同一工作目录按顺序执行。

```sh
python -B -X utf8 tools/adversaries/adv_gate.py --N 10004 --stat g2 --jobs 1
python -B -X utf8 tools/adversaries/adv_gate_t2.py --N 2004 --max-iter 2
python -B -X utf8 tools/g2/g2_scan.py 1000006
python -B -X utf8 tools/reflection/e1_adversaries.py 100004
python -B -X utf8 tools/replacement/swap_bv_probe.py 100004
python -B -X utf8 tools/replacement/wheel_bounds.py --N 2004 --layered --steps 8 --save-cert
python -B -X utf8 tools/replacement/wheel_bounds.py --N 2004 --verify-cert
python -B -X utf8 tools/models/sidon_relocation.py 10004 100004
python -B -X utf8 tools/models/boolean_diagnostic.py '["mul", ["w"], ["w"]]'
```

其余对手权示例见上文。`g2_scan.py` 和轮类证书会在工作目录写出 JSON 或 NPZ，复跑同名文件会被覆盖。$N=2004$ 的轮类示例重放得到 $[0,1643/8]$，只验证该分数模型的上下界。

`stats_builtin.py` 作为导入模块参与测试。未单独运行 `g2/g2_lp.py` 的完整优化、`bv/bv_large_prime_adv.py`、`models/sv12_five_holdouts.py`，以及 `windows` 下的 `double_semiprime_interval.py`、`quarter_semiprime_residual.py`、`cross_scale_cofactor.py` 三个大区间程序。这些程序的默认规模更大。
