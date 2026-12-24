# 三人共同攻整数 1+1

[研究总账](../ledger/README.md) · [设计依据与评估](design.md) · [项目技能](../.agents/skills/integer-goldbach-parity/SKILL.md) · [每日增量](../references/updates/README.md) · [可复现反例](../obstructions/README.md)

目标是对每个充分大的偶数给出素数对。把证明缺口当作协作单位。**一个缺口只设一个主攻人，另一人从反例出发，第三人独立复算或试另一条路线。** 角色按问题轮换。审稿或有意复现可以并行，但要在原题下明确标注。机器上的 AI 多少、模型名字和同意票数都不构成数学证据。

## 第一次接手

在自己克隆的仓库根运行。下文 `python` 在 Windows 可换成 `py -3.14`。已授权读取公开 Git 远端时做同步，离线可用 `status`。

~~~sh
git status --short --branch
python -I -B team.py sync
python -I -B team.py show g-monochrome-lower
python -B research.py search 同色
python -I -B tools/daily.py list --gap g-monochrome-lower
~~~

`sync` 只取 origin 的 main 和工作分支，按各自提交读取卡片，显示负责人、当前进展、交接动作和相对本地 HEAD 新增的文献记录。它不会改工作区、切分支或执行远端代码。需要最新正文时，确认工作树干净且在 main 后执行 `git merge --ff-only origin/main`。工作分支上先检查差异，勿强行同步。离线、异常或分支状态不明时不宣称已独占任务。

## 第一次分工建议

| 方向 | 主攻动作 | 交给另外两人 |
|---|---|---|
| [同色下界](gaps/g-monochrome-lower.json) | 找不预知素数对的算术输入，写出能超过合数成本的第一条不等式 | 给出固定支撑、允许行、方向和容差，发给反例方向 |
| [重配反测](gaps/g-joint-adversary.json) | 固定上述输入，在全部候选点重新选权 | 返回可复现的零素数解或严格对偶下界，指出约束的来源 |
| [正参数采样](gaps/g-alternating-samples.json) | 独立检查能否排除零常数项模型，保留两次上极限的次序 | 先说明新输入。如无新输入，转去复算前两项，停止调参 |

三个方向初始均待认领。第一和第二项互供输入，第三项留作独立探索。若同一人参加过推导，不把该人的另一个会话算作独立人工评审。无人可独立复核时如实标待核。

## 从选题到交接

1. **查重。** 用 `team.py sync IP-22` 查并行与已结题卡，再用 `research.py search`、[障碍卡](../obstructions/README.md)和旧证书查同一数学对象、量词、失效式。先按定义自己推一步，再看旧判词。若换名后仍缺同一个不等式，加入已有讨论。脚本只挡编号和规范化后完全相同的目标。
2. **认领。** 选一张 open 卡。在干净、已同步的 main 预览下面第一条。得到公开写入授权后再加 `--publish`。工具切换到新分支 `work/<gap>`，单独提交这张卡，只在远端同名分支不存在时创建。远端确认成功才正式占用。并发输掉的一方保留本地内容，重新 sync 后改做独立核验，勿强推。
3. **进展。** 新增输入、发现首个错误、需要别人接手或结束一天研究时更新一次。每次只写与上次不同的结论，历史可查看 `git log -p -- team/gaps/对应编号.json`。下列第二条在本人工作分支预览。加 `--publish` 只提交并推送这次卡片变化，要求本地 HEAD 与远端工作分支一致。草稿和其他研究文件需另行检查、提交和推送。不要混入无关改动。
4. **独立核验。** 对分支开 PR，请另一人先从精确命题独立找反例，第三人按定义复算。建议把只含命题、允许输入和样本的材料先给审查者，写下预判再看作者报告。可用 `python -I -B team.py brief g-monochrome-lower --independent` 只取题面。能看到历史时不能声称技术上完全盲审。对有争议之处写出分歧式，保留待审状态。
5. **合并。** 轮值整合人在 PR 中对照最新 main 查重，统一维护总账编号、共用索引与总入口。作者在自己的专题文件中给出证据和拟入账文字。只在有独立核验和复现命令后将结果作为可复用结论。真实反例也可合入，须写清排除了哪种假设。卡片和证据随同一 PR 收档。合并后确认分支没有新提交，再清理对应远端工作分支。

~~~sh
python -I -B team.py claim g-monochrome-lower --owner YOURLOGIN --approach "具体的新输入及与 IP-22 的差异" --next "把允许行和误差交给反例方向"
python -I -B team.py update g-monochrome-lower --owner YOURLOGIN --state blocked --progress "哪一步成立，哪一式仍未证" --next "需要的估计或反例"
~~~

请替换姓名和示例文字。两个命令默认只预览。署名用于分工，Git 账号与实际审查由团队核对。工具不提供权限隔离，不自动关闭 PR 或强制他人无法直接修改 main。发现别人已动过同一卡、分支消失或重新分配时，先联系对方核对。没有超时自动抢占。

## 卡片与正式研究的关系

- 共享问题键为 `g-小写短名`。一题一份 `team/gaps/<gap>.json`。新题从一张 open 卡复制结构，填目标、基线、反测、停止条件、已有记录和证据。用不同的 `proposal/<登录名>-<短名>` 分支经 PR 登记，先合入 main，再正式认领。
- 卡片的 `open → active → blocked / review` 表示分工，可恢复 active。提交结案 PR 时手工改为 `parked`（保留首个失败点和重开条件）或 `closed`（本项工作结束），写入实际证据、下一步和日期。closed 不等于证明了 1+1。重开须给新输入，保留旧证据和失败原因，通过 PR 把 generation 加一（首次默认 0），清空认领字段并去掉 claim_id，恢复 open。多人交接也先留痕并经同样确认，避免旧会话覆盖新认领。
- 正式结论以 [ledger/records.jsonl](../ledger/records.jsonl) 为准。日常卡片只记录协调状态。每台电脑的 `.local/theory/` 是本机连续编号的历史，Z 号不可跨机查重或拼接。正式 Z 轮由该轮协调者在一个副本中按[原协议](../.agents/skills/integer-goldbach-parity/references/operations.md)操作并汇总六岗材料。遇到旧轮权限问题保留现场，团队仍可同步、讨论和复现公开证据，不冒充已封存。
- 本机草稿、整份外部文献、私有聊天和账号资料不进入公开分支。研究台认领、提交、修改仓库设置另需授权。

## 每日轮值与验收

按北京时间，三人可用 `python -I -B team.py duty --members Alpha Beta Gamma`，换成三人的实际登录名。排序后按天轮换，另列一名替补，只打印建议。轮值者一人处理[六处来源的增量](../references/updates/README.md)，另两人按自己的缺口查看影响，避免重复全量搜索。若值日者不可用，替补先确认尚无人开始。

合并前运行 `python -B verify.py`。完整复算运行 `python -B verify.py --reproduce`，使用干净的公开内容可排除本机旧实验影响。CI 只负责机械检查。数学反方、独立复算、价值审查分别保留结论，不用通过测试替代正确性论证。
