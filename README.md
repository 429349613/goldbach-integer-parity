# 整数二元哥德巴赫猜想

研究每个大于 2 的偶数能否写成两个素数之和，重点关注筛法中的奇偶障碍。**本仓尚未证明整数 1+1。** 书面推导、条件结论、有限实验与 Lean 形式化各自注明适用范围。

[研究日志](RESEARCH_LOG.md)　·　[脑洞库](notes/ideas/README.md)　·　[反例库](obstructions/README.md)　·　[研究成果](studies/README.md)　·　[文献库](references/README.md)

## 资料索引

| 内容 | 入口 |
|---|---|
| 研究记录 | [研究总账](ledger/README.md) · [分主题笔记](notes/README.md) · [方法与证据](METHOD.md) |
| 外部研究 | [文献增量](references/updates/README.md) · [研究台题面](references/20261212-429349613-哥德巴赫研究台与本地记录对照.md) · [查新说明](SURVEY.md) |
| 证明与复算 | [Lean 模块](lean/README.md) · [有限证书](certificates/README.md) · [复算工具](tools/README.md) |

## 本地检索与复算

在仓库根使用 Python 3.10 或更新版本。下文的 `python` 可换为系统对应的 `python3` 或 Windows 的 `py -3`。

~~~sh
python -B research.py search 半素数 反射
python -I -B research.py prior "双侧合数的带号估计"
python -B research.py show IP-22
python -B verify.py
python -B verify.py --reproduce
~~~

更多说明见[项目指引](AGENTS.md)和[研究技能](.agents/skills/integer-goldbach-parity/SKILL.md)。
