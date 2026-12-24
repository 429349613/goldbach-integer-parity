# 研究记录

[records.jsonl](records.jsonl) 是研究状态的唯一数据源。每行一条 UTF-8 JSON 记录。编号沿用历史研究的分类，顺序不代表重要程度。文件引用只指向这里实际保留的材料。有些条目仅保留推理摘要，不能当作可直接引用的证明。

## 如何查

历史文件的[新旧路径对照](renames.tsv)列出更名前的完整路径、当前路径和日期依据。本次整理中，历史档案缺少个人署名时，文件名用整理者的 GitHub 账号 `429349613`。首次入库日只说明本库收录时间。文献原作者及发表时间以卡片正文为准。外部引用如需永久定位旧版，使用迁移前的提交 `db5e756` 和原路径。

在仓库根目录运行以下命令。Python 3.10 或更新版本即可。

```sh
python research.py stats
python research.py show SP-31
python research.py search 半素数 反射
python research.py search "Type II" --scope docs -n 5
python research.py search Liouville --scope records --json
python research.py locate notes/sieve/parity-scout.md
python research.py locate g-monochrome-lower
```

多个词同时匹配。先用对象名，再换失败机制和等价表述。`λ` 指 Liouville 函数，`Λ` 指 von Mangoldt 函数。查找入口可从这些编号开始。

| 编号 | 主题 | 对照材料 |
|---|---|---|
| SV-12、SV-39、SV-52 | 筛法、半素数与反射双线性和 | [筛法笔记](../notes/sieve/README.md) |
| IP-12 至 IP-15 | 信息量、熵与零表示集合 | [反射耦合](../studies/20261212-429349613-反射耦合与傅里叶逼近/README.md) |
| SP-17、SP-31 | 谱方法、可替换的算术信息 | [有限替换证书](../studies/20261212-429349613-有限替换与素数模余类约束/README.md) |
| ML-27 | 乘法模型 | [合数覆盖](../studies/20261212-429349613-合数的乘法覆盖与素数对缺失/README.md) |
| ZL-41 | 零点、特征和与窗口 | [三角短窗](../studies/20261212-429349613-莫比乌斯扭转和的阿贝尔三角短窗估计/README.md) |
| CS-03、CS-19 | 凸优化和对偶证书 | [有限检验](../tools/README.md) |
| AC、AL、ED、GE、OT | 加法组合、代数、遍历、几何及其他方法 | [方法边界](../obstructions/README.md) |

使用 [研究台对照表](../references/20261212-429349613-哥德巴赫研究台与本地记录对照.md) 从本库编号反查公开命题，例如 `python desk.py SV-19`。新增相关题目时，同时维护 `desk.json` 的公开编号、依赖和核对日期。

## 记录新结果

日常先交个人署名笔记，在[研究日志](../RESEARCH_LOG.md)加一行即可。正式入账前先提交或保存自己的工作，确认工作区干净，运行 `git pull --rebase origin main`。用 `python -I -B research.py next SV` 查询该类下一个编号，按需替换前缀。编号只在本次查询时有效，不作预约。核对后尽快在授权范围内提交并同步。也可由一人定期汇总。

若推送前主线已有更新，先变基，保留双方记录。若本轮新增编号重复，给自己的新记录重新取号，同步修正笔记、增量索引和引用后再验证。旧记录和旧封存不得因此改号，不强推。

1. 同一数学路线优先更新原条目。新路线使用大写字母前缀和至少两位数字组成的独立编号。保留被修正结论的适用范围和纠正理由。
2. `idea` 写准确问题，`status` 写当前状态，`reason` 说明哪一步成立或为什么失效，`evidence` 列证据类型和实际核验范围。四项均为非空字符串，另有 `id` 和 `refs`。后者为相对于仓库根的文件路径列表，不能使用绝对路径、链接文件、行号或外部网址。
3. 新实验或长推导单独成文。写明条件、对照、留出样本、精度、可重建命令和明确的停止条件。记录新文献时把原站链接、版本号、定理号与检索日期放在文献卡中，从 `refs` 引用该卡。
4. 运行 `python research.py check`。搜索时会自动核对内容变化。需要主动重建可运行 `python research.py index --rebuild`。索引只缓存本库的可检索内容，不代表外部检索已更新。

“限定方法失效”只针对所记输入与目标。“障碍”给出反例或必要条件。“部分推进”或“可用工具或局部结论”仍须查看具体量词。历史条目中的证据描述不保证所有依赖均已移植；现有形式化范围见 [Lean 清单](../lean/README.md)。
