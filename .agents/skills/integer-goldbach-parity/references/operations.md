# 第二版整数研究台操作

所有实质攻关都用同一套本地计划，含日常、并行与续攻。仅维护、复算、勘误或侦察不立项。命令在整数项目根执行。新计划使用协议 2，`decision_schema=3`。协议 1 与无格式标记或标记为 2 的旧计划只按原规则接续、验封和回放，不改写历史。

## 一、稳定缺口与真支撑

```bash
python -I -B theory.py status
```

有活动计划时先接续。新题从定义独立推导至少一步后，再用两种表述查重，并按本机实际记录替换示例编号。

```bash
python -I -B research.py prior '固定反射 两边合数 负贡献 舍弃正项'
python -I -B research.py prior '双粗 空组 带号 净下界'
python -I -B theory.py status --detail
python -I -B theory.py gaps '反射' '带号'
python -I -B theory.py recall IP-14
```

读上轮详细判决与相关总账、障碍卡，用 `research.py search` 分别查对象、原算子和失败模式。历史建议不授予续投资格。对于新 Z，`gap` 取可追溯的稳定小写短名；同一余项同一事物沿用原名，形式不同要写还原式。自动文本查重不能鉴别任意等价变换；若盲价值审查另识别缺口，先复议，不改编号取得第二套预算。说明旧基线是可量化估计还是目前未证原式。

## 二、立项与一次传递

以下命令演示语法。实际立项须按真实命题改写参数。

```bash
python -I -B theory.py begin --protocol 2 --track structure --goal eventual \
  --gap g-example-reflection-operator --lever '不同的真实算术输入或可计算运算' \
  --before '同一支撑的旧界与未控项' --win '严格可度量余量或反例阈值' \
  --claim '精确命题及量词' --step '提前独立推导的第一步' \
  --test '独立公式和未看留出样本' --stop '显式反例或最大预算' \
  --forbidden-ops '固定可见行下禁止只改截点或删点预算，参照 IP-52 的有限反测' \
  --p5 direct --team six
python -I -B theory.py roles
```

- 轨道 `structure/estimate/construction`；目标 `eventual/all_even/subsequence/order`（order 指自然量级目标，不是归约已得）。实际判决 scope 以工具字段为准，真实范围不能从计划继承。有来源时加 `--uses`，只列实际使用的总账编号或已封存 Z。接续同一缺口须包含该缺口最新一轮。`--team six` 用于授权的六岗协作，单人用 `--team solo`。命令不调模型。
- `plan.json` 与指纹冻结旧界、新操作、希望赢的量、独立一步、反测、停止条件和资料来源。精确收支写入判决的 `impact.budget`。预检及两份独审引同一份冻结材料。角色写自己的文件，不自启新 Z。不读写已封存旧轮来凑缺口或指纹。
- `--forbidden-ops` 对应 `FORBIDDEN_OPS`，在 `plan.json` 保存为 `forbidden_ops`。按[开题前检查清单](../../../../METHOD.md#forbidden_ops)逐项核对，只填本轮实际涉及的操作、假设和证据。查 [IP-54](../../../../obstructions/20261230-429349613-固定偶数局部观测边界与双线性估计.md) 的定量范围和[依赖索引](../../../../ledger/20261230-429349613-逐偶数正性与候选估计依赖索引.md)的重启条件。`--p5` 在看结果前选定，见下节。
- Max-2 按同一缺口和实质输入合计，含跨人、跨会话与跨分支。首探前核对公开笔记、PR 及本地历史，预先圈定有限样本与检验范围。不得把连续自适应扫描合称为一次。消费票时 `--test` 须逐字沿用上轮封存的 `next_test`（容许空白和末尾标点差异），另用 `--uses` 引用该轮。传递试验已做或未获许可，立即停止。
- 新机制是 probe；有票的消费是同缺口一次性传递（consume）；无票、机会已用或审核分歧，须有实质重新论证。若解冻，保存 `.local/theory/inputs/<短名>.md`，分别用一行 `GAP 原编号`、`PREVIOUS 最新同缺口Z编号`、`INPUT 新证据及来源`、`DELTA 删除新输入会失去的公式`、`TEST 实质不同的检验` 并传 `--unlock 短名.md`。要用不同 lever。只重写句子、换变量、再细分参数、扩大枚举不构成新输入。审查者必须自行识别是否同一缺口。
- 解冻文件的 `TEST` 须与本轮 `--test` 一致。同缺口新格式解冻会单独比对 `INPUT` 指纹，不能只换 `DELTA` 或 `TEST`。签票的 `next_test` 不得是占位符或本轮已做的检验。程序只查字段与文字，输入是否数学独立仍需反审。
- 任何反例都可立即暂停/换轨，记录最早失败式与保留范围，不为凑六人伪造 PASS。阶段一过 [三坑门](workflow.md#三坑预检门) 后才验收候选，[三阶段材料](team.md) 缺项则保留为部分结果。

## 三、判决、证据和删除检查

保留工具生成的 `decision.json` 字段。参见[完整协议 2 判决示例](../examples/v2/decision.json)与[证据说明](handoff.md#本地实验)。示例展示合成记录，不能用于真实审查。新计划的来源字段 `arxiv`、`hexagon`、`zenodo`、`desk`、`forum`、`github` 分别记录核对日期、版本、范围和差异。不可达时如实写明原因及未覆盖部分，按[六站规程](protocol.md#三查新与研究台)区分单次核对和连续窗口。

`scope` 表示实际证明范围，`impact.reach` 表示此结果对目标的作用。`estimate` 和 `construction` 是研究轨道，不能填进新计划的 `scope`。`construction` 也可描述 `impact.kind`。先确定数学对象再分别选值。

| `scope` | 含义 | 允许的 `impact.reach` |
|---|---|---|
| `finite`、`conditional`、`average` | 有限、条件、平均 | `aux`、`model` |
| `identity` | 恒等式 | `aux`、`model`、`piece` |
| `subsequence`、`eventual`、`all_even`、`order` | 无穷子序列、逐充分大偶数、全体偶数、自然量级 | `aux`、`model`、`piece`、`total`，达到计划目标时才可申报 `endpoint` |

例如对每个充分大偶数成立的一项局部估计可写 `scope=eventual`、`reach=piece`。同一范围的整体严格改善可报 `total`，仍须说明未达终点的原因。申报 `endpoint` 时，`goal=subsequence` 允许上表最后一行的四类范围，`goal=eventual` 要求 `eventual`、`all_even` 或 `order`，`goal=all_even` 和 `goal=order` 各须达到同名范围。`piece` 只接受 `bound`、`construction` 或 `operation`。`total` 和 `endpoint` 必须有新的界或构造，封存还须有完整且通过的独立审查。

单人可在 `evidence` 仅列一份实际推导，未做的 `checks`、`independent_review`、`lean` 填 `[]`。完整六岗的 `evidence` 至少含 `team/target.md`、`team/attack.md`、`team/invent.md`，`checks` 包含 `team/replay.md`，`independent_review` 包含 `team/challenge.json`。另保存 `team/preflight.json` 和 `team/value.json`。同一推导或复算不可兼作独审。

`impact` 各字段的填写规则如下。

| 字段 | 实际含义 |
|---|---|
| `kind` | bound / construction / operation / obstruction / sample / repeat |
| `reach` | endpoint 直接解决所声明量词；total 同一真目标上的整体严格改善；piece 原目标可指出的真实分项；aux 工具；model 假设/模型边界 |
| `new` | 是否实际改变了已知界、运算、见证或覆盖（布尔值） |
| `after / remaining` | 同一归一化的实得及所有仍能抵消的项 |
| `without / consumer` | 删除效果及哪一条真下游使用它；纯储备注无使用者 |
| `budget` | 整数/精确分数字符串预算，或 null 并说明只能符号证明、仍有缺口或不可比 |

### P5 检验与停机

使用 `decision.json` 顶层 `p5`。`basis` 写同一目标、支撑、误差单位、适用前提和证据位置。以下为合成的**停止例**，展示误差缩小而正余量降得更快。

```json
{
  "status": "bounded",
  "basis": "同一中心和单位，两次已计入全部可控损失。仅演示分数运算。",
  "old": {"error": "1/5", "margin": "1/10"},
  "new": {"error": "3/100", "margin": "1/100"}
}
```

- 缩窗、提高识别精度或改变观测粒度时预选 `--p5 ratio`。仅在旧新两侧都有已证明的总误差上界 `error ≥ 0` 和同口径正余量 `margin > 0` 时选 `bounded`。只收整数和分数字符串。脚本按有理数比较两侧 `error / margin`。上例由 2 升到 3，判 `park`。相等也停。比值下降还要复核净下界、未付项和重优化对手。
- 不依赖缩窗的直接构造、排除或固定支撑引理可预选 `--p5 direct`。有直接证据才填 `status=direct`，在 `basis` 给出理由与可复核的比较，不得用于绕开比值检验。参见[完整示例](../examples/v2/decision.json)。
- 两种模式都可填 `failed`（无正余量或检验失败）、`model`（只有模型标尺）或 `unknown`（缺证、不可比或所比较的误差未付清）。均不得续投。除 `bounded` 外，`old` 与 `new` 均填 `null`。判 `park` 时选 `pause` 或 `switch`，有明确反例可判 `retire`。P5 只核算已声明的数据，不能核实输入真假或代替独审。

完整示例的 `budget` 中，主项 `1` 扣去 `1/4` 和 `1/8` 得 `5/8`，优于该分项的旧界 `1/2`。因 `unpaid` 还有另一带号项，不能据此申报整体改善。下界统一为越大越好，上界问题先转成净余量。损失须非负，用精确数判断严格性。零余量不能报终点。符号证明须独立复核。盲评者应在看到此表及他人意见之前独立填写 `vote/gap/effect/why/deletion/kill`。

## 四、机械验收不是续投许可

```bash
python -I -B theory.py assess
```

`assess` 只预览，按实际输出的 `allowed` 选动作。若预览为 `pending`，核对列出的缺件及路径。六岗预检通过后仍需 `challenge.json`、`replay.md` 和 `value.json`。未完成的证据如实留缺，不伪造通过。

- `test`、`transfer` 是指定的单次试验。只有实际选择 `incubate` 且封存后 `ticket=true` 才获同缺口下一次名额。`solo` 和部分审查都不能取票。
- `store`、`park`、`retire` 保留证据，暂停或换机制。`reassess` 要先核对分歧、已用机会与缺失证据。盲评高于申报层次时送复议，例如 `piece` 对应 `whole`、`aux` 对应 `part` 或 `whole`、`model` 对应 `tool`、`part` 或 `whole`，不能直接升级或取票。
- `review` 将整体或终点候选送独立核验。脚本不批准数学证明。`archive` 仅供协议 1 使用。发现已封错误另写纠错与影响范围，不改旧封印。

协调者只运行一次 `python -I -B theory.py seal Z编号`。用 `status` 和 `recall` 回读，分别检查封存状态、指纹和实际 `ticket`。用户叫停则原地留证，恢复研究前核对授权与证据。

## 五、链接与验收

在根目录执行以下检查。最后一条仅供有本地 Z 轮证据时使用，将示例编号换成实际编号。

```bash
python -I -B .agents/skills/integer-goldbach-parity/scripts/check_links.py .
python -I -B theory.py check
python -I -B .agents/skills/integer-goldbach-parity/scripts/check_links.py .local/theory/Z0002
```

链接脚本只查本地 Markdown 相对目标和简单标题锚；外链的内容、版本与可达性另核，普通必过链接以实际修复为准。旧轮若发现断链，保留原字节、用纠错记录写明位置，不动旧封印。按 [历史回放](handoff.md#历史回放与压力测试) 查 audit/backtest/stress；用独立临时副本验证失败注入，不能为试软件在正式研究目录开轮。核实只做读操作的命令没有重写总账。数学实质、审稿身份和历史独立性不由这些工具证明。
