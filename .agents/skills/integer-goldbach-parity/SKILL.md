---
name: integer-goldbach-parity
description: "整数二元哥德巴赫逐偶数 1+1、筛法奇偶障碍、真素数源估计、反模型、有限证书复算与研究交接。默认在共用 main 上查重、六站查新和署名归档。明确要求深度攻关时可用本地 Z 轮。仅适用于本整数项目。"
---

# 整数哥德巴赫研究

先读[项目指令](../../../AGENTS.md)。以下命令在含 `research.py`、`theory.py` 的本仓根目录执行。

- **日常协作（默认）**。研究、归档和资料更新从同步 `main`、读日志、查重开始。无需本地 Z 目录或审查团队。
- **本地 Z 轮（可选）**。仅在明确要求开轮或接续深度攻关时，按下文[深度攻关](#深度攻关)办理。
- **只查状态、复算或维护**。按需只读运行 `python -I -B theory.py status` 或用 `python -B -X utf8 verify.py --reproduce` 复算。不开研究轮，不因此改写总账。

## 日常协作

1. 先检查工作区。干净时执行 `git pull --ff-only origin main`，看[研究日志](../../../RESEARCH_LOG.md)末尾，保留他人未提交的改动。用 `python -I -B research.py search 反射 半素数` 精确定位，按任务替换关键词。
2. 新题先从定义独立推导一步，再用 `python -I -B research.py prior "命题和关键操作"` 查最近先例，换一种说法再查最难的余项。按[查重与换权回放](../../../tools/README.md#开题查重)回到原文，比较同一支撑下能否互推，写明沿用的输入、首个缺口和本次增量。命中与否均不能代替数学判断。
3. [六站查新](references/protocol.md#三查新与研究台)覆盖 `arxiv / hexagon / zenodo / desk / forum / github`。零散核对用 `tools/daily.py receipt`。系统查新先用 `python -I -B tools/increment.py plan`，按[增量规程](../../../references/updates/README.md)核对版本、勘误、回复和撤回。只有 `tools/increment.py record` 记录的完整、连续、成功窗口才推进该站覆盖日期。`.local/intake/` 和 `tools/intake.py` 仅供本机已有快照时选用。
4. 默认新建署名文件，按内容放入[脑洞库](../../../notes/ideas/README.md)、[反例库](../../../obstructions/README.md)、[成果库](../../../studies/README.md)或[文献库](../../../references/README.md)。日志末尾补一行并链接证据。日常笔记无需申请总账编号。确需[正式入账](../../../ledger/README.md)时，先在干净的工作区运行 `git pull --rebase origin main`，再根据最新总账取本类下一个空号。若并发撞号，同步后仅重排自己的新条目及引用，重新验收。
5. 修改后执行 `python -B -X utf8 verify.py`，涉及复算时加 `--reproduce`。只暂存本次公开文件，按授权提交并推送 `main`，不强推。个人草稿、凭据和内部材料留在版本控制之外。

## 归档命名

独立手稿用 `YYYYMMDD-署名-中文主题.md`，成果专题用同名目录。日期取首次成文或首次核读日，未知取本仓首次入库日。修订沿用原名，例如 `studies/20261224-429349613-半程权的双侧相消检验/`。

署名与查新记录的 `who` 均用实际作者的 GitHub 登录名，共 1–39 个 ASCII 字符，只含英文字母、数字和中间的单个连字符，如 `429349613`、`alice-wu`。禁止首尾或连续连字符、点号和下划线。主题以 8–26 字为宜，最多 40 字，至少含一个汉字，可含英文字母、数字和希腊字母。主题不含空格或标点，连字符只用于日期与字段分隔或署名内部。轮次、过程标签和状态写入正文。`README.md`、研究日志、项目指令、脚本、Lean 模块、数据与来源键保留原格式。历史文件见[迁移对照](../../../ledger/renames.tsv)，改名时同步相对链接和引用，保留脑洞关联编号。

## 研究与交付

目标是每个充分大的偶数 \(N\) 有有序素数对 \(m+(N-m)=N\)。区分存在性、自然量级、中央窗、子序列和全体偶数。固定 \(N-m\) 为真素数源时不能预选成功对，平均结果或 1+2 不能推作逐偶数 1+1。按[研究方法](../../../METHOD.md)和[八项职责](references/workflow.md)在同一 \(N\)、同一支撑结算主项、局部因子、重数、坏模、素数幂和厚尾。保留任意系数的依赖，按[观测与对偶](references/protocol.md)让对手在新增约束下重优化。[有限纤维](references/idempotents.md)的识别能力、真实算术估计和严格正下界分开报告。

先报 1+1 是否推进及最早未证行，再报复用接口、证据、适用范围和停止条件。区分有限、条件、平均与无条件证明。进入 Lean 前须有授权、机检和独立反审。未经单独授权不对外发布、不认领或提交研究台课题、不调度任务。

## 深度攻关

先运行 `python -I -B theory.py status`。有活动计划先续接。新题独立推导并查重后，再读 `status --detail`、`gaps`、`recall` 和[障碍卡](../../../obstructions/README.md)。按[操作规程](references/operations.md)冻结稳定缺口、前界、严格胜点、反测及停机条件，按[交接规程](references/handoff.md)留存本地证据。每轮只争取一项可检验的变化。未定题时可先做[只读侦察](references/workflow.md#两条侦察轨)。

授权和资源允许时，按[六岗三阶段](references/team.md)同题协作，经过主项、任意系数、临界余量三项预检后分别做独立反方、复算和盲价值审查。单人可选 `--team solo`，只记实做证据，不冒充独审或领取续投票。按[完整判决示例](examples/v2/decision.json)填写实得量词与层次，经 `assess` 预览、验收和 `seal` 封存，回读实际票据。封存只保存证据，同一缺口的续投票只能使用一次。旧计划和封印按原协议保留。
