# 整数二元哥德巴赫猜想

研究每个大于 2 的偶数能否写成两个素数之和，重点关注筛法中的奇偶障碍。**本仓尚未证明整数 1+1。** 书面推导、条件结论、有限实验与 Lean 形式化各自注明适用范围。

[前沿作战图](FRONTIER.md)　·　[研究日志](RESEARCH_LOG.md)　·　[脑洞库](notes/ideas/README.md)　·　[反例库](obstructions/README.md)　·　[研究成果](studies/README.md)　·　[文献库](references/README.md)

## 核心问题与四项必经门槛

固定偶数 $N$，记 $P$ 为素数集。目标是排除 $P\cap(N-P)=\varnothing$。有限反例可以划清一组观测的能力，不能从已验证的偶数、平均估计或少数特殊支撑推出每个充分大偶数的结论。

[总账](ledger/README.md)中的 `IP-1` 至 `IP-51` 记录了不同方法在特定输入下遇到的障碍。下面四项用于检查本仓的候选推导。每个反例的范围以原卡中的支撑、误差与允许权为准，不把它们提升成所有可能证明的必要条件。

1. **布尔约束**　$f^2=f$ 排除取值为 2 的翻转权。若同一组观测已有零表示布尔解，仅提高这些变量的矩阶仍保留该解。见 `IP-19` 和 [有限观测证书](studies/20261226-429349613-带号除数与有限观测证书/README.md)。
2. **整数分解结构**　$\mathbf1\ast\Lambda=\log$ 涉及全部素数幂。模一个数的布尔性质、有限特征读数或窗口内的置换均不自动给出这条全局恒等式。见 `IP-29/33`。
3. **带号估计**　对同一 $N$ 保留 $\mu$ 的符号、反射相位和局部因子。若取绝对值或二次平均已允许同样的无素数对重配，须另证能排除它的误差界；`IP-41` 进一步表明 $(q, 2q)$ 同 $L$-函数双生与互素梳过渡壳 $w_-$ 守恒均要求直面 $q_\chi > \sqrt N$ 高导子相位相干。见 `IP-30/32/39/41`。
4. **单点反射**　短窗估计还含其他中心。`IP-40/41` 在指定短除数族上给出最优线性误差 $1/8+o(1)$、固定连续非线性误差下界 $1/18-o(1)$ 及固定 $H, d$ 多项式地板。局域于单一中心不等于算子秩为一。

## 当前两项缺口

- 粗补数仿射联合归约与 V9。公开 rough-surplus 的 37 项登记中已有 34 个 SurplusAffine 模块，joint、untwisted、twisted 三项仍缺。主方程 (1113)--(1115) 要求双长加权余项达到 liminf R >= -0.2311067。本仓的 V9 线已重编为 SV-99，其零 GL2、ASDA 和短窗材料仍是有限或条件桥，不能替代 (1115)。
- 顶导子暗物质与进位结构。SV-101 保留 GL(1) GRH 下 theta_DM=1 的形式化桥，下一步要控制 N^(1-delta) < q_chi <= N 的集体相位相干。IP-41 的 (q,2q) 双生与 SV-105、IP-42 的 t*=1 进位悬崖共同说明必须保留真素数符号和进位层次。固定偶数 w_- 仍未破。

## 新人 / AI 接手三步走

1. 同步主线后先读[前沿作战图](FRONTIER.md)和 GitHub Issues，避开已封死红线并防撞车。
2. 优先检验固定偶数上的破奇偶机制。新想法先从定义独立推导一步，按[零迁移四问](.agents/skills/integer-goldbach-parity/SKILL.md#选题与停止条件)检查，再跑 `research.py prior` 查重。可用 [IP-19 的重配检验](notes/sieve/20261229-mars102574-max-互补短除数的反对称检验与两组零解.md)练习区分有限识别与真素数估计。
3. 交付专题或笔记后，同步[研究日志](RESEARCH_LOG.md)（1–2 行）、[前沿作战图](FRONTIER.md)并跑通 `verify.py`。大批量提交或规则/工具变更走 PR。

## 资料索引

| 内容 | 入口 |
|---|---|
| 协作与状态 | [前沿作战图](FRONTIER.md) · [研究日志](RESEARCH_LOG.md) · [研究总账](ledger/README.md) |
| 研究笔记与边界 | [分主题笔记](notes/README.md) · [活跃脑洞](notes/ideas/README.md) · [耦合矩阵归档](notes/ideas/archive/README.md) · [方法与证据](METHOD.md) |
| 外部研究 | [文献增量](references/updates/README.md) · [研究台题面](references/20261212-429349613-哥德巴赫研究台与本地记录对照.md) · [查新说明](SURVEY.md) |
| 证明与复算 | [Lean 主包](lean/README.md) · [Lean 伴随包](lean/nap/README.md) · [有限证书](certificates/README.md) · [复算工具](tools/README.md) |

## 本地检索与复算

在仓库根运行。检索使用 Python 3.10 或更新版本，完整证书与专题复算使用 Python 3.12 或更新版本。下文的 `python` 可换为对应的 `python3` 或 Windows 的 `py -3.14`。

~~~sh
python -I -B research.py search 半素数 反射
python -I -B research.py prior "双侧合数的带号估计"
python -I -B research.py show IP-22
python -I -B tools/ideas_index.py list --status open --tier A
python -B -X utf8 verify.py --finite-only
python -B -X utf8 verify.py
python -B -X utf8 verify.py --audit
python -B -X utf8 verify.py --reproduce
~~~

[有限证书目录](certificates/finite/README.md)列出各项适用范围。`--finite-only` 只跑这些标准库入口，`--reproduce` 还运行单元测试和专题复算。Lean 主包与伴随包按[编译及公理审查说明](lean/README.md)分别验证。

检索与查重默认跳过 `notes/ideas/archive/` 历史耦合矩阵归档，需要全库检索时加 `--include-archive`。更多说明见[项目指引](AGENTS.md)和[研究技能](.agents/skills/integer-goldbach-parity/SKILL.md)。
