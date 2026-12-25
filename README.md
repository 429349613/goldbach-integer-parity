# 整数二元哥德巴赫猜想

研究每个大于 2 的偶数能否写成两个素数之和，重点关注筛法中的奇偶障碍。**本仓尚未证明整数 1+1。** 书面推导、条件结论、有限实验与 Lean 形式化各自注明适用范围。

[前沿作战图](FRONTIER.md)　·　[研究日志](RESEARCH_LOG.md)　·　[脑洞库](notes/ideas/README.md)　·　[反例库](obstructions/README.md)　·　[研究成果](studies/README.md)　·　[文献库](references/README.md)

## 新人 / AI 接手三步走

1. 同步主线后先读[前沿作战图](FRONTIER.md)和 GitHub Issues，避开已封死红线并防撞车。
2. 优先消费在攻主线或[活跃脑洞](notes/ideas/README.md)中的 `open` 候选；新想法先从定义独立推导一步，再跑 `research.py prior` 查重。
3. 交付专题或笔记后，同步[研究日志](RESEARCH_LOG.md)（1–2 行）、[前沿作战图](FRONTIER.md)并跑通 `verify.py`。大批量提交或规则/工具变更走 PR。

## 资料索引

| 内容 | 入口 |
|---|---|
| 协作与状态 | [前沿作战图](FRONTIER.md) · [研究日志](RESEARCH_LOG.md) · [研究总账](ledger/README.md) |
| 研究笔记与边界 | [分主题笔记](notes/README.md) · [活跃脑洞](notes/ideas/README.md) · [耦合矩阵归档](notes/ideas/archive/README.md) · [方法与证据](METHOD.md) |
| 外部研究 | [文献增量](references/updates/README.md) · [研究台题面](references/20261212-429349613-哥德巴赫研究台与本地记录对照.md) · [查新说明](SURVEY.md) |
| 证明与复算 | [Lean 主包](lean/README.md) · [Lean 伴随包](lean/nap/README.md) · [有限证书](certificates/README.md) · [复算工具](tools/README.md) |

## 本地检索与复算

在仓库根使用 Python 3.10 或更新版本。下文的 `python` 可换为系统对应的 `python3` 或 Windows 的 `py -3`。

~~~sh
python -I -B research.py search 半素数 反射
python -I -B research.py prior "双侧合数的带号估计"
python -I -B research.py show IP-22
python -I -B tools/ideas_index.py list --status open --tier A
python -B -X utf8 verify.py
python -B -X utf8 verify.py --audit
python -B -X utf8 verify.py --reproduce
~~~

检索与查重默认跳过 `notes/ideas/archive/` 历史耦合矩阵归档，需要全库检索时加 `--include-archive`。更多说明见[项目指引](AGENTS.md)和[研究技能](.agents/skills/integer-goldbach-parity/SKILL.md)。
