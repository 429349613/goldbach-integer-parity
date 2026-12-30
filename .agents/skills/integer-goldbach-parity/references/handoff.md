# 实验交接与有限复算

从仓库根执行。日常研究与归档见[技能入口](../SKILL.md#日常协作)，跳到[有限证书](#有限证书)即可单独复算。日常及并行实质攻关均使用[第二版操作规程](operations.md)，选择六岗时另读[三阶段角色](team.md)。这些命令只读写本地数据，不能代替在线核对。

## 如何接续

~~~sh
python -I -B theory.py status
~~~

只读默认状态给出总账条数、未完实验的计划、草稿是否已填写，以及上次之后总账内容是否变化。若 active 非空，进入它的 folder 核对第一步和证据。无活动计划时，先固定对象、量词、允许输入、归一化和目标，独立推导至少一步。不要根据总账排序猜测研究优先级。

独立判断后再运行以下命令。把示例编号和查询词换为实际对象。总账变化时先从原始材料核对变化，不把旧的下一步直接当作今天的指令。

~~~sh
python -I -B research.py prior "两边合数的负贡献有多大，能把正项扔掉吗"
python -I -B research.py prior "双粗 空组 带号 净下界"
python -I -B theory.py status --detail
python -I -B research.py search 反射 半素数
python -I -B research.py show IP-14
~~~

上述命令使用本地资料，`research.py search` 可能刷新 `.cache` 检索索引。仅在本机已有 `.local/intake/` 快照时，可选用 `tools/intake.py` 对照材料。实际研究按[六站查新](protocol.md#三查新与研究台)回到主站、原文与证明。状态、维护或已有证书复算不启动新轮。

## 本地实验

新轮按[立项与一次传递](operations.md#二立项与一次传递)运行 `python -I -B theory.py begin --protocol 2` 并填写相应参数。程序在 Git 已忽略的 `.local/theory/` 下分配本地编号，同一时间只保留一个活动计划。`plan.json` 自动写入 `decision_schema=3`，请按本轮生成的 `decision.json` 填写。[完整示例](../examples/v2/decision.json)给出合成的六岗判决及精确预算。示例中的材料不能成为真实证据。

| 新版字段 | 填写内容 |
|---|---|
| `scope` | `finite` 有限、`identity` 恒等式、`conditional` 条件、`average` 平均、`subsequence` 无穷子序列、`eventual` 逐充分大偶数、`all_even` 全体偶数、`order` 自然量级 |
| `p5` | 按[比较规则](operations.md#p5-检验与停机)写明核验依据和同单位误差与余量。旧轮不补填 |
| `impact` | 按[判决规则](operations.md#三判决证据和删除检查)说明增量、层次、删除效果、下游和预算。`eventual` 可以对应 `piece` 或 `total`。`endpoint` 须覆盖 `goal` |
| `action` | 在 `assess` 允许的动作中选择 `incubate`、`switch`、`pause` 或 `review`。`archive` 仅供协议 1 |
| `finding`、`keep` | 实际发现及可复用运算，包括新对象怎样恢复旧量 |
| `first_gap`、`next_test` | 首个未证步骤或证据边界，以及下一条可证伪命题或恢复条件 |
| `arxiv`、`hexagon`、`zenodo`、`desk`、`forum`、`github` | 分别写日期、检索范围、版本、原文位置和差异。未能核实时说明原因及缺口，六字段均需填写 |
| `records` | 关联的正式总账编号数组，未入账可为空。来源与本轮实质差异另写入推导 |
| `evidence` | 至少一份非空推导、反例或停机说明，写本轮目录内的相对文件名 |
| `checks`、`independent_review`、`lean` | 实际复算、独立审稿、形式化文件路径数组，未执行的填 `[]`。形式化交付须有机检与独审 |

`--team solo` 可在 `evidence` 中只列一份真实文件。单人所做自检应标注自检，不补造六岗文件或独立意见，不能领取续投票。`--team six` 的[角色稿件](../examples/v2/roles.md)和两份独立审查须对应同一份冻结计划与预检。各岗位仅写分配到的文件。

~~~sh
python -I -B research.py check
python -I -B theory.py assess
python -I -B theory.py check
~~~

先处理预览提示和缺失证据，按实际结果选择动作，完成[链接与验收](operations.md#五链接与验收)。需要封存时由协调者将 `Z编号` 替换成 `active` 的实际编号，仅运行一次 `python -I -B theory.py seal Z编号`。再用 `python -I -B theory.py status --detail` 和 `python -I -B theory.py recall Z编号` 回读。封存检查格式、编号、文件边界并保存 SHA-256，不自动改写总账或确认数学正确性。只有 `seal.json` 与目录外同编号 `.sha256` 均存在且核对一致，才按已封存处理。

跨机器协作以[正式总账](../../../../ledger/README.md)、公开推导与复算文件为准。攻关 PR 写明稳定缺口、首探或传递、可公开的 P5 结论、已用机会与停机条件。跨机对照 PR、署名笔记和最新实际票据，不能凭缺失历史续投。`.local/` 的草稿不加入版本控制，不向外部服务发送私有材料或凭据。

## 有限证书

~~~sh
python -I -B theory.py check
python -I -B theory.py check --full
python -I -B .agents/skills/integer-goldbach-parity/scripts/certificate.py .agents/skills/integer-goldbach-parity/examples/dual.json
~~~

普通检查读取总账并核对本地交接、三份有限证书。完整检查还执行项目原有的 verify.py --reproduce，包括标准库验证与交接回归测试，不构建 Lean。以下整数样本用于校准方法，数据已公开给本次实验，不充当留出集。

程序按输入偶数 \(N\) 和开窗 \(aN<m<bN\) 枚举全部 \(2\le m\le N-2\)，要求 \(N-m\) 为素数，\(m\) 平方自由且 \(P^-(m)>N^{1/5}\)。每个候选点可带非负质量，固定总量为参考子集大小。C 行是整除指标，H 行是该指标乘 \(\mu(m)\)。每行中心由参考子集求和，radius 按计数单位给出非负容差。输入精确数使用整数或分数字符串。模型只处理一个目标的补数子集。

- [短除数反模型](../examples/short.json) 使用 \(N=846\) 的两组三元子集。整除计数到 29 完全相同，另一组的素数补数为零。
- [对偶下界](../examples/dual.json) 在相同开窗增加第 35 行。逐点下界为 \(1-\sum_{p\le19}1_{p\mid m}+1_{35\mid m}\)，其中 \(p\) 取素数。合数 \(m<423\) 至少有一个不超过 19 的素因子，若被 35 整除则同时有 5 和 7 两个因子。程序核对全部 8 个合格点。以参考子集的计数为中心，给新增行半个单位容差后，仍能强制留下至少半个单位的素数补数质量。
- [普通与带号短除数反模型](../examples/signed.json) 使用 \(N=60666\) 的两组各 20 项。两类观测均匹配到 280，共 560 行，仍能从 1 个素数补数变成 0。

前两项使用 IP-16 的样本，第三项使用 IP-19 的整数样本。即使另加一行逼出正质量，仍须在真实素数上独立证明该行与全部旧行的联合精度。反模型只针对列出的观测，不能据此否定真实表示。

## 新轮、旧轮和封印分离

协议 1 和旧协议 2 计划（未带 `decision_schema` 或其值为 2）接续或回放时保留原字段、原判决和原指纹链。不补填新来源字段，不改写封印，不添加虚拟角色。发现旧记录有误时另存纠错说明和影响范围。

从目录导出/跨机交接时保留根脚本、隐藏的 .agents、相关公开证据和受授权交接的本地 Z 计划/证据与匹配指纹，保持相对路径；原证据与元数据完整再运行 `status` 和 `check`，不重签缺失旧指纹。缺少环境时手工查最近活动目录，不把消息摘要当一致性核验。把首个缺口、禁区、上次实际运行的命令、下一次可证伪试验和明确尚未验证项放在可见交接。若只要本地协作，不建立云端额外发布、推送或计划任务。

## 历史回放与压力测试

```bash
python -I -B theory.py audit
python -I -B theory.py backtest
python -I -B theory.py backtest --rows
python -I -B theory.py stress
```

- audit 只报实际计划、封存、证据和缺口，不能据字段统计授予数学结论。backtest 按原记录所用协议只读回放已有判决；区分真实长历史、只有 v1 证据的重读、以及用合成样本验证命令。本次方法起源于函数域第二版；**函数域的 107 轮不属于整数回测**，不能把其票数、差异率、独立角色或冻结内容挪到 Z。
- 若做真实历史重评，第一遍先与独立价值评审隔离并定规则，第二遍才比较分歧、历史封印和重复预算；记录采样偏差、候选本已被设计者看过与否、失效条件和是否源于同一锁定轮次。来源只是证据类型或既有意见，除非确实审阅了证明，不当作数学真值。
- stress 在临时副本测试机械重复、只改空白/标题、复用旧证据、冒充独立意见/预检、同缺口重复消费、有限升格、仍有未付项或零余量。另用真实严格正的合成净账验证会转 review、不是“证明已完成”。以实测项目为准，未执行的照实列出。脚本无法判所有语义重合；独立反方找出同一数学缺口时要阻止再次续投。
- 在新增文档/代码的独立副本先跑 `status`、`check`、链接脚本与现有回归；需要跑昂贵历史或数值时遵守当前预算。历史不补编，不把机械检查通过当成完整数学证明。只对当前实际算过的例子报证据层级。
