# 整数二元哥德巴赫猜想 · 1+1 与筛法的奇偶障碍

[三人协作](team/README.md)　·　[当前缺口](team/gaps/)　·　[每日文献增量](references/updates/README.md)　·　[研究总账](ledger/README.md)　·　[反例与局限](obstructions/README.md)　·　[Lean 证明](lean/README.md)

**问题仍然开放。** 对每个充分大的偶数 $N$，能否证明存在两个素数 $p,q$ 使 $p+q=N$？若要覆盖所有 $N\ge4$ 的偶数，还须衔接有限范围。本仓区分逐个目标、平均结果、条件推论与有限实验。

## 我们正在攻哪一步

固定 $N$，先取真素数 $p$，看补数 $m=N-p$。若 $m$ 的最小素因子超过 $N^{1/3}$ 且 $m>1$，它只能是素数或两素数的乘积。两类的 Liouville 符号相反。筛到这一层后，仍需独立证据排除所有补数都落在合数一侧的可能。

[IP-22 的有限检验](notes/sieve/parity-scout.md)说明了为什么要让反例重新选权。在 $N=60666$ 的一份 20 项参考样本上，560 条观测允许素数质量为零。加第一组联合条件后，重配仍能逃脱。换成另一组事后选出的条件，逐点证书把所有匹配的非负重配的素数质量下界提高到 1。**怎样在真实素数源上独立估计这样的联合条件，仍是缺口。**

| 选一条任务 | 交付什么 | 何时应当停 |
|---|---|---|
| [攻同色总量下界](team/gaps/g-monochrome-lower.json) | 给出一条可从真素数源估计的新约束，把方向和容差交给反例方向 | 下界只把未知的素数对数换了写法 |
| [重做零素数对反例](team/gaps/g-joint-adversary.json) | 在全部允许点重新选权，交付可复算的零解或严格对偶下界 | 已有证书，或只靠额外假设排除对手 |
| [检验正参数路线](team/gaps/g-alternating-samples.json) | 找能排除 $2\sinh z$ 端点模型的独立算术输入 | 只改变采样点、权重或容差 |

每题的负责人和最新进展按远程工作分支读取。表格只说明数学分工。任何一条都可以被反例叫停。

## 给三位研究者和各自的 AI

每个缺口一张卡、一个主攻分支。其他人可独立复算、反驳或攻互补问题。正式入账前由另一位成员核对关键步骤。先读[团队操作](team/README.md)和[设计依据](team/design.md)。AI 接手使用[项目指令](AGENTS.md)与[仓内技能](.agents/skills/integer-goldbach-parity/SKILL.md)。

~~~sh
python -I -B team.py sync
python -I -B team.py brief g-monochrome-lower
python -I -B tools/daily.py list --gap g-monochrome-lower
~~~

第一条需要联网，只读取远端分工和新进展，不合并、不切分支。离线用 `team.py status` 看本地快照。第二条列出目标、旧界、交接要求、共用依据和停止条件。独立反方可先加 `--independent` 只取题面。

**每天只增量吸收一次。** 轮值者先运行 `python -I -B tools/increment.py plan`，按来源接续上次成功范围。先对版本号查重，重点读新增定理、条件变化、修订与撤回。遇到来源中断就保留待补查日期。其他成员只看与自己任务有关的变化。[跟踪范围](references/watch.json)覆盖 arXiv、Hexagon、Zenodo、研究台主站与讨论区及相关公开 GitHub 仓库。

## 研究地图

| 想了解什么 | 从哪里读起 |
|---|---|
| 原理与反例 | [方法与证据](METHOD.md) · [反射耦合](studies/reflection-coupling/README.md) · [稀疏例外](studies/sparse-exceptions/README.md) · [完整短除数行](notes/full-signed-cutoffs.md) |
| 近期推导 | [联合二次剩余](notes/sieve/parity-scout.md) · [正参数临界判据](notes/sieve/positive-samples.md) · [真素因子矩阵的局部谱尾](notes/sieve/parity-local-rank.md) |
| 固定反射 | [中心化负差](studies/centered-loss/README.md) · [分离窗口公式](studies/centered-loss/types.md) · [保边际反例](studies/centered-loss/graph.md) · [逆定理对照](references/2026-12-24-reflection-inverse.md) |
| 合数恢复与相消 | [半程权](studies/halfmark/README.md) · [小因子尾部](notes/sieve/composite-tail.md) · [半素数带条件门槛](notes/sieve/log-cofactor.md) · [全窗双侧检验](studies/whole-window/README.md) |
| 方法迁移 | [函数域与整数](references/2026-12-24-halfmark-transfer.md) · [整数逆元四次矩](studies/reciprocal-moment/README.md) · [双标记](studies/double-mark/README.md) |
| 核对输入 | [研究台题面与裁决](references/desk.md) · [RH 与 Dirichlet GRH 的实际范围](references/2026-dirichlet-grh.md) · [讨论区更正](references/2026-12-24-discussions.md) · [资料地图](references/2026-12-24-intake.md) · [查新规程](SURVEY.md) |
| 全部材料 | [分主题笔记](notes/README.md) · [专题实验](studies/README.md) · [文献卡](references/README.md) · [工具](tools/README.md) · [计数证书](certificates/README.md) |

## 从一个可复现结果开始

在仓库根使用 Python 3.10 或更新版本。Windows 可将 python 换为 py -3.14。以下命令不查询外部站点。多副本协作测试在临时目录使用本地 Git，完整 Lean 构建另见 [Lean 说明](lean/README.md)。

~~~sh
python -B research.py show IP-22
python -I -B tools/spectral/check_parity_scout.py
python -B research.py search 半素数 反射 -n 5
python -B desk.py SP-34
python -B verify.py
python -B verify.py --reproduce
~~~

完整复算检查研究记录、团队卡片、文献回执、测试和有限证书。它不认证渐近证明，不替代独立数学复核。对结果提出更正时，请指明记录编号、原式、适用范围和能重现分歧的最小例子。
