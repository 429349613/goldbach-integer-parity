# 每日查新与版本变动

[公开资料卡](../README.md)保留核查依据。这里按收录日存放一版一文件的公开索引，按查询日另存各站回执。工具只用标准库，离线读写 JSON，不抓取网站，不执行来源代码，不更改缺口或总账。2026-12-24 的三条 `card-import` 仅整理已有卡片，没有补写查询回执。

以下命令均在仓库根目录运行，环境要求见[主页](../../README.md#本地检索与复算)。

~~~sh
python -I -B tools/daily.py list --date 2026-12-24
python -I -B tools/daily.py list --since 2026-12-24 --gap g-monochrome-lower
python -I -B tools/daily.py list --site zenodo --who card-import
python -I -B tools/daily.py check
~~~

`--since` 含起始日，按收录日或查询日筛选。指定 `--date` 可查整天无回执的情形。`--who` 只看该署名。`--gap` 只看相关资料和命中该缺口的回执，核对覆盖时去掉它。无回执表示没有记录。机械检查只核结构、链接格式与关联，引用前仍要查原文、回复、更正和主站裁决。

## 每天只查新增和有变化的内容

平时谁看到新资料，谁在 main 上补一条。系统查新使用六站清单。核心来源为 arxiv、hexagon、zenodo、desk，社区来源为 forum、github。单次核对用 `daily.py receipt`，完整窗口用 `increment.py record`，无需对同一查询重复开回执。快照工具 `tools/intake.py` 仅供本机已有相应快照时使用。

~~~sh
python -I -B tools/increment.py plan
python -I -B tools/increment.py diff hexagon:2612.02133@v2 zenodo:25441937@record
~~~

1. **按站接续。** [范围清单](../watch.json)按北京时间规定首次起点和平台。首次覆盖从 2026-12-24 开始，之前的文献继续用旧卡查找。每个站单独接续至今天，重查最近两个已覆盖日期，防止跨天、时区和延迟索引漏收。若漏收更早记录，手动向前扩窗。某站范围变动后，该站按新范围从起点重查。其余站不受影响。
2. **先取元数据。** AI 按计划读取站点，查原记录的变更时间、修订、勘误和撤回。按最近更新顺序翻到窗口起点，含旧帖的新回复。平台分页、索引或权限不全时记录缺漏，不能说没有更新。研究台只读，按项目规则核对原题与最新裁决。原文与快照只放 Git 忽略的本机资料目录。
3. **按版本去重。** 把候选键传给 `diff`，也可用 `diff -` 从标准输入每行读取一个键。相同版本或已证实的跨站别名跳过。旧资料卡提及的先核对正文，必要时只补索引。新版先看变动页和依赖。不同站的同一稿未证实时保留独立条目。研究台题面只在声明、依赖、状态或裁决实质变化时新增版本，未变不按天复制。讨论按回复号和实际编辑变化，GitHub 按公开提交号。
4. **吸收。** 对确有增量的内容，按下文 `daily.py add` 追加小文件。写清定理位置、量词、对哪张研究方向有效、替代了哪一行或仍差什么。勘误和撤回保留旧记录及前版键，先提醒引用方暂停使用，再审查受影响的本地结论。外部预印本不会自动升级成总账定理。
5. **完成后再推进日期。** 下列命令为格式示例。日期和站点取自 `plan`，替换姓名、查询和真实结果。完整覆盖有新增用 found，完整覆盖无新增用 none。查到一半失败仍可先保存已核材料，但该站用 unavailable，保留缺口。仅核一条资料用文末普通回执。普通回执、失败或不连续的记录都不能跨过缺失日期。

讨论区还要核对**回复自身的编辑时间**。例如 [#7427 的旧回复](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7427#discussioncomment-20097907)修改后，父帖更新时间未变。若只翻到第一个旧主题就停止，会遗漏这类更正。可逐页核对回复清单，或使用能覆盖全部编辑事件的增量源，覆盖不足时写明缺失范围。

真实窗口示例见 [GitHub 回执](2026-12-24/receipt-github-429349613-7230ae83f9e34002.json)和[论坛回执](2026-12-24/receipt-forum-429349613-04766109ca417706.json)。当日回执在查询描述中写明实际截止时刻，下一次仍重查重叠日期。

~~~text
python -I -B tools/increment.py record hexagon found --who LOGIN --start YYYY-MM-DD --through YYYY-MM-DD --query "实际检索式与翻页覆盖" --hits hexagon:2612.02133@v2
python -I -B tools/increment.py record arxiv none --who LOGIN --start YYYY-MM-DD --through YYYY-MM-DD --query "实际检索式与翻页覆盖"
python -I -B tools/increment.py record desk unavailable --who LOGIN --start YYYY-MM-DD --through YYYY-MM-DD --query "失败原因和未完成范围"
~~~

每站查新结束后核对 `python -I -B tools/increment.py plan` 和 `python -I -B tools/daily.py list --date YYYY-MM-DD`。只提交已核增量和回执，推到 main 后其他人即可接续。工具根据成功回执计算连续已查区间，不共享可互相覆盖的“最后一次运行时间”。不要把查到同一篇文献当成完成整个站点。没有常驻爬虫或定时发布。

## 补入一版

先查重，再核实原文和公开资料卡。按 [v1](2026-12-24/hexagon-2612.02133@v1.json)、[v2 与跨站别名](2026-12-24/hexagon-2612.02133@v2.json) 或[研究台题目](2026-12-24/desk-l-goldbach-rough-fifth-two-positive-weights-semiprime-null@2026-12-24.json) 准备一个 UTF-8 JSON 对象。只收公开材料。草稿放在本目录外，不附访问参数、私有链接、原文或内部摘记。

~~~sh
python -I -B tools/import_card_updates.py references/你的文献卡.md
python -I -B tools/daily.py add 草稿.json
~~~

写完文献卡后，可先用 [import_card_updates.py](../../tools/import_card_updates.py) 自动识别其中的 `arXiv / hexagon / zenodo / forum` 来源并跳过已收录项，补全 `TODO` 字段后再交给 `daily.py add`。路径换成 `-` 可读标准输入。命令自动命名。完全相同的来源或回执重放时跳过，同一键出现不同内容时报冲突，不覆盖。多人同时发现同一版，保留一条来源，各署自己的回执。

- `date` 是收录日，`who` 用本人的 ASCII GitHub 登录名，长度 1 至 39，只用英文字母、数字和中间的单连字符。旧记录的 `card-import` 表示历史导入。`authors` 和 `title` 写原作者与题名，仅有题意时注明。`published` 是能核实的首发日，未知填 `null`。
- `id` 用下表的小写键，`url` 给对应公开固定链接。`aliases` 是同一版在其他平台的键和链接，未核实则填 `{}`。不同站同号不自动合并。
- `event` 首次收录用 `entry`，`previous` 填 `null`。修订用 `revision`，撤回用 `withdrawal`，均须指向已收录旧键。撤回用原编号加 `@withdrawn-YYYY-MM-DD`，链接指撤回公告所在的原记录页。保留旧版并列出受影响的论证。
- `card` 填仓库相对路径 `references/文件名.md`。`depth` 按实际核查选 `card` 旧卡、`metadata` 题录、`abstract` 摘要、`statement` 定理、`proof` 证明、`reproduced` 复算。
- `scope` 写假设、量词和核查边界，`delta` 写与旧版或既有输入的差异。`impact` 可用脑洞正文中保留的稳定关联编号（如 `g-monochrome-lower`）、脑洞文件名（不含 .md）、总账编号或 `general`，写清可复用的步骤和仍缺的估计。

| 站点 | 来源键格式 |
|---|---|
| arxiv | `arxiv:2612.15815@v1` |
| hexagon | `hexagon:2612.02133@v2` |
| zenodo | `zenodo:25441937@record`，取版本记录号 |
| desk | `desk:题号@核查日`，引用主站单题接口 |
| forum | `forum:讨论号@评论号或核查日`，链接到研究台 GitHub 讨论或具体回复 |
| github | `github:组织/仓库@提交号`，链接到公开版本 |

## 记录一次查询

下列是参数格式。只在实际核查后填写，按站点分别记录。普通 `receipt` 仅记录查询，不直接推进增量水位。连续查新先用 `tools/increment.py plan` 确认各站范围，再用 `diff` 查重，按实际完成情况用 `record` 登记。请勿手填保留的 `[window ...]` 前缀。

~~~text
python -I -B tools/daily.py receipt 日期 署名 站点 found "时间范围、关键词和核查范围" 本站来源键 [更多本站来源键]
python -I -B tools/daily.py receipt 日期 署名 站点 none "时间范围、关键词和已核范围"
python -I -B tools/daily.py receipt 日期 署名 站点 unavailable "尝试范围、失败原因和待补查部分"
~~~

`found` 先收录再引用，跨站时填本站别名。`none` 限于所查范围。`unavailable` 不代表没有更新。部分失败时分开记录可核范围与不可用部分，恢复后追加回执。最后运行 `check` 和 `list --date 日期` 复核。
