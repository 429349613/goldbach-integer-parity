# 计算证书与适用范围

[整数二元哥德巴赫的有限证书](finite/README.md)收录反射、矩估计、定向求积和有限重配的独立核验。仓库根运行 `python -I -B -X utf8 verify.py --finite-only`。另见[带号除数专题](../studies/20261226-429349613-带号除数与有限观测证书/README.md)。

## 粗糙三因子归约的计算证书

给定偶数 $N$ 和素数 $p$，令 $m=N-p$。即使 $m$ 没有小素因子，它仍可能是几个大素数的乘积。这里用短除数权、分层积分和有限计数，检验哪些估计能把不同因子数的贡献分开。每份证书的结论限于写明的区域、权函数或有限样本。将模型中的估计应用到所有充分大的偶数，仍需独立的解析论证。

## 从单元测试开始

在本目录执行以下命令。全部只用 Python 标准库，需 Python 3.10 或更新版本（已复核于 Python 3.14）。请保留断言，不使用 `-O`。

```sh
python -E -S -B -X utf8 -m unittest discover -v
python -E -S -B -X utf8 even_endpoint_packing.py
python -E -S -B -X utf8 rough_weight_search.py search --height 10
python -E -S -B -X utf8 short_divisor_detector.py verify short_divisor_detector_certificate.json --full
python -E -S -B -X utf8 吴氏标记筛与返还/研究笔记/mangoldt_mixed_certificate.py
```

| 检查 | 复核结果与边界 |
|---|---|
| 8 个测试模块 | 36 项通过，包含错误证书应被拒绝的测试。单测使用的网格和完整端点复算不同。 |
| [端点装填](even_endpoint_packing.py) | 从[有理装填表](even_endpoint_packing.json)核对几何、边际容量与总质量。截断 $1/2$ 和 $13/25$ 的质量分别为 $427/1000$ 和 $421561/10^6$。 |
| [短除数权搜索](rough_weight_search.py) | 高度 10 时穷举 $21^4=194481$ 个整数系数向量，前置筛选余 2 个，均未通过后续区间检验。复算与[搜索表](rough_weight_search_h10.json)逐字段一致。这个范围不覆盖任意实系数权。 |
| [七阶检验](short_divisor_detector.py) | [权和对偶证书](short_divisor_detector_certificate.json)给出误差上界 $39/10000$。完整复算分别核对 6、8、10 层的 160286、24053、14525 个单元，结果与[端点表](short_divisor_endpoint_report.json)逐字段一致。两层和四层的符号论证另见 [SeventhMomentDetector.lean](../lean/IntegerParity/Rough/SeventhMomentDetector.lean)。 |
| [两素项、三素项及联合系数](吴氏标记筛与返还/研究笔记/mangoldt_mixed_certificate.py) | 有理积分与尾界断言通过，含 $I_3<73/25$ 以及相应联合系数大于 $4/25$。 |

## 按研究问题查找

| 要检查的问题 | 文件入口 |
|---|---|
| 中段区间与两侧余量 | [核心预算](core_budget.py)、[换筛边界](switching_edge_budget.py)、[六因子有理样本](six_pollution_exact.py) |
| 标记素因子的扣除和返还 | [标记积分](marked_sieve_bounds.py)、[分母增量](marked_lower_credit.py)、[反射分带](反射分带扣减有理核验.py)、[二次反射](二次反射分带有理核验.py)、[素因子轮换](反射素因子轮换有理核验.py) |
| 固定带内如何利用因子位置 | [互补因子](complementary_factor_probe.py)、[固定带联合估计](fixed_strip_joint.py)、[低段容量](low_band_joint_capacity.py)、[四次根候选](quarter_candidate_lower.py) |
| 抹去标签之后还剩多少对应关系 | [反射列度数](prime_partner_degrees.py)、[碰撞证书](reflected_collision_certificate.py)、[平方步长占用](square_progression_cells.py)、[三维配对](prime_factor_cubes.py) |
| 提高短除数权次数能否改善检验 | [半对数反射](half_log_reflection.py)、[六因子符号](six_half_signs.py)、[正部的有理区间](six_layer_upper.py) |

此外，以上表格前两行的 8 个有理计算脚本均已逐个执行并正常退出。其他入口按主题列出，未将所有参数组合视为已经验证。

## 可选实验与依赖

- [有限样本分组](fiber_experiment.py) 用 NumPy 枚举，并以浮点数计算启发式主项。使用 NumPy 2.5.3 单线程重算 15 个偶数，[60 行分组结果](fiber_experiment.tsv)和[15 行预算结果](min_fiber_budget.tsv)均与存表逐行一致。脚本会重写其所在目录下的两张表，比较时请仅复制脚本到空目录运行。
- [七阶检验](short_divisor_detector.py)的 `discover` 子命令和 [six_pollution_family.py](six_pollution_family.py) 的线性规划搜索使用 NumPy 与 SciPy。验证给定证书不需要重新做数值搜索。
- [双向 Buchstab 估计](paired_buchstab_ratio.py)、[素性观测](independent_prime_views.py)、[真实反射例子](true_carrier_row_witness.py)使用 NumPy。
- [分布水平需求](不破奇偶水平需求.py)和[中段奇偶检验](中段奇偶阻断证书.py)使用 mpmath。后者把有理数部分和高精度近似分开，输入区间的级数界见 [TripleOddEndpoint.lean](../lean/IntegerParity/Rough/TripleOddEndpoint.lean)。
