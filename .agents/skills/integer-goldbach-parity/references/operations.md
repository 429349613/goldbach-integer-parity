# 第二版整数研究台操作

所有命令从整数项目根执行。云端用 `python3 -I -B`；Windows 改为 `py -3.14 -I -B`。旧 `begin --track … --claim … --step … --test … --stop …` 和封存仍按协议 1。不要给旧轮填新字段或造盲签；若当前副本尚未装 v2，先看 `theory.py --help`，按 [交接](handoff.md) 做只读/手工流程，不能把缺命令说成通过。

## 一、稳定缺口与真支撑

```bash
python3 -I -B theory.py status
python3 -I -B theory.py gaps '反射' '带号'
python3 -I -B theory.py recall Z0001
python3 -I -B theory.py status --detail
python3 -I -B research.py prior '固定反射 两边合数 负贡献 舍弃正项'
```

先写独立一步，再读上轮详细判决与相关总账/障碍卡，用 `research.py search` 分别查对象、原算子和失败模式。先续活动 Z，不接续已封存作者的建议当授权。对于新 Z，`gap` 取可追溯的稳定小写短名；同一余项同一事物沿用原名，形式不同要写还原式。自动文本查重不能鉴别任意等价变换；若盲价值审查另识别缺口，先复议，不改编号取得第二套预算。说明旧基线是可量化估计还是目前未证原式。

## 二、立项与一次传递

以下只是语法，不在实际 Z 工作目录原样登记：

```bash
python3 -I -B theory.py begin --protocol 2 --track structure --goal eventual \
  --gap g-example-reflection-operator --lever '不同的真实算术输入或可计算运算' \
  --before '同一支撑的旧界与未控项' --win '严格可度量余量或反例阈值' \
  --claim '精确命题及量词' --step '提前独立推导的第一步' \
  --test '独立公式和未看留出样本' --stop '显式反例或最大预算' \
  --uses Z0001 --team six
python3 -I -B theory.py roles
```

- 轨道 `structure/estimate/construction`；目标 `eventual/all_even/subsequence/order`（order 指自然量级目标，不是归约已得）。实际判决 scope 以工具字段为准，真实范围不能从计划继承。只列实际使用且先于本轮的来源。无协作能力或用户要求独作时用 `--team solo`；命令不调模型。
- 冻结进 `plan.json` 和指纹：旧界、新操作、希望赢的量、独立一步、反测、失败点、预算和资料来源。预检及两份独审引同一份冻结材料。角色写自己的文件，不自启新 Z。不读写已封存旧轮来凑缺口或指纹。
- 新机制是 probe；有票的消费是同缺口一次性传递（consume）；无票、机会已用或审核分歧，须有实质重新论证。若解冻，保存 `.local/theory/inputs/<短名>.md`，分别用一行 `GAP 原编号`、`PREVIOUS 最新同缺口Z编号`、`INPUT 新证据及来源`、`DELTA 删除新输入会失去的公式`、`TEST 实质不同的检验` 并传 `--unlock 短名.md`。要用不同 lever。只重写句子、换变量、再细分参数、扩大枚举不构成新输入。审查者必须自行识别是否同一缺口。
- 任何反例都可立即暂停/换轨，记录最早失败式与保留范围，不为凑六人伪造 PASS。阶段一过 [三坑门](workflow.md#三坑预检门) 后才验收候选，[三阶段材料](team.md) 缺项则保留为部分结果。

## 三、判决、证据和删除检查

在 `decision.json` 保留工具生成字段。旧字段 `finding/keep` 写实得和复用接口；`first_gap/next_test` 写最先未付与可推翻传递或解阻条件；`records` 仅列真实总账条目；`desk/arxiv/hexagon` 写版本日期与覆盖，Zenodo 保存独立来源证据（若工具生成单列则按该字段）。`scope` 如有限、恒等式、条件、平均、子序列、逐充分大偶数、全体偶数，不能把平均/有限解释为主目标覆盖。

`evidence` 列本轮相对路径的推导、反例、合并或停机报告。独立代码和日志进 `checks`；独立反方进 `independent_review`；`lean` 仅列实际形式化材料，不做填空。完整六岗保存 `team/target.md`、`team/attack.md`、`team/invent.md`、`team/preflight.json`、`team/challenge.json`、`team/replay.md`、`team/value.json`，分别记录作用；证据列表应实际包含作为核验依据的文件。不能让同一个结果或同作者复制文本同时充当原推导和独审。

v2 的 `impact`：

| 字段 | 实际含义 |
|---|---|
| `kind` | bound / construction / operation / obstruction / sample / repeat |
| `reach` | endpoint 直接解决所声明量词；total 同一真目标上的整体严格改善；piece 原目标可指出的真实分项；aux 工具；model 假设/模型边界 |
| `new` | 是否实际改变了已知界、运算、见证或覆盖（布尔值） |
| `after / remaining` | 同一归一化的实得及所有仍能抵消的项 |
| `without / consumer` | 删除效果及哪一条真下游使用它；纯储备注无使用者 |
| `budget` | 整数/精确分数字符串预算，或 null 并说明只能符号证明、仍有缺口或不可比 |

预算示意：`{"old":0,"main":1,"losses":{"square_tail":"1/4","overlap":"1/8"},"unpaid":["带号中段"]}`。下界统一为越大越好；上界问题明确转成净余量，不拿上界与下界错比；损失非负，拒用浮点去判严格正性。未付列非空不算总赢，零余量不算终点；符号整体/终点证据只送 review，不凭脚本或投票宣布证明。价值审查先不看此表自己的填法及任何人结论，独立决定 `vote/gap/effect/why/deletion/kill`。

## 四、机械验收不是续投许可

```bash
python3 -I -B theory.py assess
```

按实时输出的 `allowed` 取动作。test/transfer 是在已得证据上指定的单次实验，只有实选 incubate 且封存后的 ticket 真才获下一次名额；store/park/retire 保留证据，暂停或换机制；reassess 不自动续投，优先独立查分歧、同缺口已用机会与证据缺项；review 只接待真实整体/终点候选的独立验证。终点审查不能跳转为自动证明。旧 archive 仅是协议 1 与正式总账的入口，不用来绕过 v2。历史原样保留，发现已封错误须另写纠错与影响范围。

主协调者最终且只封存一次 `theory.py seal Z编号`，回读 `theory.py status` / `recall`；检查封存状态、指纹和**实际** ticket 是三件事。用户叫停则原地留证，封存与是否恢复依现行授权、实际证据分开。

## 五、链接与验收

在根执行，最后一条把示例 ID 换成当前目录（做纯维护可略去）：

```bash
python3 -I -B .agents/skills/integer-goldbach-parity/scripts/check_links.py
python3 -I -B theory.py check
python3 -I -B .agents/skills/integer-goldbach-parity/scripts/check_links.py .local/theory/Z0002
```

链接脚本只查本地 Markdown 相对目标和简单标题锚；外链的内容、版本与可达性另核，普通必过链接以实际修复为准。旧轮若发现断链，保留原字节、用纠错记录写明位置，不动旧封印。按 [历史回放](handoff.md#历史回放与压力测试) 查 audit/backtest/stress；用独立临时副本验证失败注入，不能为试软件在正式研究目录开轮。核实只做读操作的命令没有重写总账。数学实质、审稿身份和历史独立性不由这些工具证明。
