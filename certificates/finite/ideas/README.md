# 七项有限验算与反例

运行 `python -I -B -X utf8 certificates/finite/ideas/check.py` 即可逐项验证。所有默认核验均只读。取色和矩提升另用仓内的 [short.json](../../../.agents/skills/integer-goldbach-parity/examples/short.json) 与 [signed.json](../../../.agents/skills/integer-goldbach-parity/examples/signed.json) 固定窗口和对照数据。

| 脚本 | 允许重排的对象 | 核验结果 |
|---|---|---|
| [stars.py](stars.py) | 整个无号候选窗的布尔变量与矩 | 291 个二元素缺口在二阶失败。五中心全窗的四阶无补矩和被迫为 $-5/128$ |
| [colors.py](colors.py) | 所有支撑点上的非负权 | 对[244 份 LP 证书](color_lp.json)逐行验证可行性、逐列验证对偶并比较目标。20 点读数与全窗读数的最优值不同 |
| [reflection.py](reflection.py) | 两个支撑各自的点置换与同余容量 | [34 份整数证人](integer_witnesses.json)逐项重建。只查一个 CRT 分支会漏格 |
| [least_factor.py](least_factor.py) | 15 个无序格内可增加或减少质量 | 768 个有理 LP。单轴预算要求未证的双合数下界 |
| [slope.py](slope.py) | 同一真素数支撑上的两份非负权 | 三种观测强度及全部带号斜坡，另验非平方自由点和九素因子例 |
| [nonbacktracking.py](nonbacktracking.py) | 同一质量的四正则布尔图 | 直接重建特征多项式。阈值 $75/64>1$ 时仍只有一个正离群值 |
| [sdp.py](sdp.py) | 盒内所有允许乘积的布尔掩码 | 同质量穷举、[三盒证人](witnesses.json)、射影构造的小例及同余端点 |

默认核验里的数值读数与有理断言分开解释。前五项保留为受限样本或预算，后两项否定[原有限判据](../../../obstructions/20261226-429349613-非回溯谱与白化盒判据的有限反例.md)。本批另外三项采纳工具由[专题入口](../../../studies/20261226-429349613-带号除数与有限观测证书/verify.py)验证。

## 可选重算

在本目录分别运行下列命令。前两条需要 NumPy 和 SciPy，后两条需要 NumPy。解算器只提议候选，已有的有理证书不被覆盖。

~~~sh
python -I -B -X utf8 colors.py --solve
python -I -B -X utf8 reflection.py --diagnostics
python -I -B -X utf8 sdp.py --propose
python -I -B -X utf8 spectral_diagnostics.py
~~~

最后一项还枚举较小的同质量反例并重建三个大盒的真素数谱。它没有恢复原文未提供的随机数种子。对高概率、长区间或全体充分大偶数的推论须有独立论证。
