# 哥德巴赫研究台对照

[主站](https://www.goldbach.tech/) · [参与指南](https://www.goldbach.tech/join-zh.txt) · [可用的 RH 与 Dirichlet GRH 定理](2026-dirichlet-grh.md)

研究台提供原始命题、依赖和核验结果。本库按相同数学对象建立交叉索引。表中记录编号表示值得对照的推理，不能凭编号断言两边命题等价。本页仅保留公开信息。

## 每轮怎样用研究台

1. 从定义写出目标后，查本地研究编号和下表。已配置官方 AI4S MCP 时优先用 `ai4s-local` 的 `read_task` 读取公开题面。只有缺少题号时才查一次 `list_available_tasks`，不轮询。做离线复算时不更新在线状态。
2. 对照主站单题记录的 `statement`、`module`、`depends_on`、`imports` 和 `status`。用原始 Lean 量词和结论比较。注意素因子按重数计还是只计不同因子、允许的截断、端点、归一化和是否有额外假设。
3. 若主站为 `proved`，追查对应声明、证明版本及可用导入。若为 `refuted`，核对反例究竟针对哪个版本。若为 `closed`，先读关闭原因。占用、关闭、验证和数学证明是不同状态，状态冲突时记录差异。引用结果时以实际数学命题和主站公开核验为准。
4. 写回研究记录时保留公开题号、核对日期、依赖、已覆盖部分和本地新增问题。选题和复核过程只读。下表的任何一项都不会自动发题或提交。

## 2026-12-24 更新

本日后续核对[双侧合数条件归约](https://www.goldbach.tech/api/v1/tasks/L-goldbach-rough-two-sided-composite-recovery)，加入第 19 项对照。其四个显式前提和 [SV-57](../studies/halfmark/README.md) 的半程权不是同一个陈述。

[讨论与主站交叉核查](2026-12-24-discussions.md) · [新增论文与归约](2026-12-24-intake.md)。本次核对 14 个单题，6 个旧入口更新日期，另增 8 个。下表保留原有十题的历史记录，最新逐题核对日期和对应编号用仓根的 `py -3.14 -B desk.py` 查看。未复查的旧条目沿用原日期。

## 2026-12-12 的十个入口

已逐题对照 AI4S 公开读取与主站记录。链接直接指向主站的公开单题 JSON。状态会变化，开展研究前重新核对。

| 公开题号与入口 | 对照编号 | 主站状态 | 要核对的差异 |
|---|---|---|---|
| [逐点正性](https://www.goldbach.tech/api/v1/tasks/L-goldbach-binary-pointwise-positivity)<br>`L-goldbach-binary-pointwise-positivity` | SV-12、SP-17 | `closed` | 对每一个偶数给出严格正的对数权素数卷积。直接假定这项为正会形成循环。 |
| [中央陈氏质量](https://www.goldbach.tech/api/v1/tasks/L-goldbach-central-rough-chen-mass)<br>`L-goldbach-central-rough-chen-mass` | SV-39、SV-12 | `open` | 计算中央区间内素数和允许的双素因子补数的合计。半素数完全占满该下界的可能性仍需排除。 |
| [李–刘谱假设 C](https://www.goldbach.tech/api/v1/tasks/L-goldbach-li-liu-hypothesis-c)<br>`L-goldbach-li-liu-hypothesis-c` | SP-17 | `open` | 冻结两权后，须控制完整算子的正部。逐模最优方向不能相互独立选取。 |
| [两种正权消去半素数](https://www.goldbach.tech/api/v1/tasks/L-goldbach-rough-fifth-two-positive-weights-semiprime-null)<br>`L-goldbach-rough-fifth-two-positive-weights-semiprime-null` | SV-18、SV-40 | `open` | 比较两份以因子个数为指数的权。二因子项系数为零，仍须在同一目标下证明所需的带号下界。 |
| [粗糙三因子的极窄首带](https://www.goldbach.tech/api/v1/tasks/L-goldbach-rough-fifth-three-prime-first-band-20002)<br>`L-goldbach-rough-fifth-three-prime-first-band-20002` | SV-19、SV-46 | `proved` | 只控制首带。调用时要把端点和分母与后续估计对齐。 |
| [扣除首带后的三因子盒](https://www.goldbach.tech/api/v1/tasks/L-goldbach-red-a-rough-fifth-three-factor-after-first-band)<br>`L-goldbach-red-a-rough-fifth-three-factor-after-first-band` | SV-19、SV-47 | `open` | 直接依赖上一题。剩余带的总预算需要独立上界。 |
| [合数替换总量](https://www.goldbach.tech/api/v1/tasks/L-sieve-parity-u4-beurling-capacity-obstruction)<br>`L-sieve-parity-u4-beurling-capacity-obstruction` | SP-31 | `open` | 检查到平方根的全部狄利克雷特征。仅核对主特征、固定小模或有限样本均不足以解决该题。 |
| [纯素数重加权](https://www.goldbach.tech/api/v1/tasks/L-sieve-parity-u4-pure-prime-cap-split)<br>`L-sieve-parity-u4-pure-prime-cap-split` | SP-31 | `proved` | 作为删点模型的对照。允许新增合数时，应重新核对支撑条件。 |
| [局部周期权重反例](https://www.goldbach.tech/api/v1/tasks/L-goldbach-wheel-local-parity-countermodel)<br>`L-goldbach-wheel-local-parity-countermodel` | IP-13、OT-25 | `proved` | 对照局部整除和奇偶统计；权重模型与一个固定的二值集合约束不同。 |
| [下界筛权的 Liouville 障碍](https://www.goldbach.tech/api/v1/tasks/L-goldbach-explore-parity-adversary-goldbach-weighted-obstruction)<br>`L-goldbach-explore-parity-adversary-goldbach-weighted-obstruction` | CS-03、SV-12 | `proved` | 核对合数上的符号条件，追问哪一步能独立产生严格负的相关。 |

逐点正性题的主站字段为 `closed`，原因为 `seed_claims_closed`。本次公开读取的 AI4S 数学状态为 `open`，并显示认领关闭。不能按 `closed` 推断已有证明。

例如，谱假设 C 挂在 `li-liu-spectral` 路线，和未解决的三因子盒属于不同分支。后者直接列出首带题为依赖。一个计数上界写有 `proved`，只说明该题的精确范围已获核验。

## 固定反射查新补录

12 月 24 日，以 AI4S 题面和主站单题原文对照 10 项，指纹一致。复查已有三项，加列以下七项。主仓索引从 19 项增至 26 项。状态只对链接中的具体命题有效，数学范围见[固定反射查新](2026-12-24-reflection-inverse.md)。

| 题目 | 状态 | 本地入口 |
|---|---|---|
| [远素数行对余项](https://www.goldbach.tech/api/v1/tasks/L-goldbach-blue-type2-b22-far-gap-residual) | open | SV-12、SV-45 |
| [无链接相对算子界](https://www.goldbach.tech/api/v1/tasks/L-goldbach-chowla-relative-unlinked-operator-norm) | proved | ML-22 |
| [反射分块下界](https://www.goldbach.tech/api/v1/tasks/L-goldbach-dyadic-cell-reflected-cancellation) | open | AC-04、SV-45、SP-34 |
| [双因子过渡带 B22](https://www.goldbach.tech/api/v1/tasks/L-goldbach-frontier-type2-b2-b2) | open | SV-12、SV-45 |
| [指定 Möbius 与 Liouville 的反射卷积](https://www.goldbach.tech/api/v1/tasks/L-goldbach-kc-omega-target-mobius-pair) | proved | ML-09、ML-22 |
| [素数补数阻尼矩](https://www.goldbach.tech/api/v1/tasks/L-goldbach-liouville-reflected-moments) | proved | ML-04、ML-09 |
| [削峰后次弧的单向下界](https://www.goldbach.tech/api/v1/tasks/L-goldbach-packet-capped-signed-floor) | open | AC-04、SP-34 |

[SV-60](../studies/centered-loss/types.md) 与双侧合数归约对照，[SV-61](../studies/centered-loss/graph.md) 与固定偶数半素数窗对照。[SP-34](../studies/centered-loss/rank.md) 针对特定合数列的分段矩阵。这三条都没有解出表中的开放题。

## 联合观测与正参数读数

[12 月 24 日补查三项](2026-12-24-parity-scout.md)。五次根粗筛 Liouville 题、正权题、奇偶障碍题均已比对原始签名。IP-22 和 SV-62 记录本地增量。

## 离线定位与手动查验

在仓库根运行 `python desk.py SP-31` 可看对应的公开题号和链接。`python desk.py --live L-goldbach-li-liu-hypothesis-c` 只查询这一条公开记录，输出当前状态、题面、依赖等选定字段及与快照的差异。离线[索引数据](../ledger/desk.json)只列收录入口之间的已核依赖和每题的直接依赖总数，完整依赖见主站。公开查询不会改动快照。
