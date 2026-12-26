# 整数二元哥德巴赫猜想

研究每个大于 2 的偶数能否写成两个素数之和，重点关注筛法中的奇偶障碍。**本仓尚未证明整数 1+1。** 书面推导、条件结论、有限实验与 Lean 形式化各自注明适用范围。

[前沿作战图](FRONTIER.md)　·　[研究日志](RESEARCH_LOG.md)　·　[脑洞库](notes/ideas/README.md)　·　[反例库](obstructions/README.md)　·　[研究成果](studies/README.md)　·　[文献库](references/README.md)

## 核心问题与四项必经门槛

剥离具体证明外壳后，固定偶数 $N$ 的 $1+1$ 在底层只问一件事：**加法对合 $x \mapsto N-x$ 能否将整环 $\mathbb Z$ 的乘法不可约元 $\mathbb P\cap(1,N)$ 全部精准映入合数？** 它同时处于二体临界维度（无三素数 $L^3$ 的 $L^2$ 余量）与全称否定反证（ $\forall p<N,\; N-p\notin\mathbb P$ ，而非单个异常解）的交汇处。

全仓迄今 39 份反例卡（`IP-1`–`IP-39`）表明，在现有解析、筛法与谱论框架内，**以下四项条件缺一不可**——抽掉任意一项，仓内均存在精确反例直接证伪：

1. **精确 $\lbrace 0,1\rbrace$-布尔素性**（ $f^2=f$ ）：缺此项即被 $w_{-}$、`f_flip^rand`、`Lock_12_star_sym` 与 `Lock η_2` 击穿（`IP-28/33/39`）。
2. **整环全局唯一分解**（ $\mathbf{1}\ast\Lambda=\log$ ）：仅靠 $O(1)$ 描述、 $\zeta$-RH 与密度 1 哥德巴赫仍不够，缺精确环律即被 `Lock 11`（`S_global`）及 `A_del`/`A_dark^{2-mir}` 击穿（`IP-33/36`）。
3. **非凸、保相位、穿透 $q_\chi>\sqrt{N}$ 暗物质壳层的真算术取消**：凡经 Cauchy–Schwarz 或绝对值抹去 $\mu$-符号与复相位，均被 `Lock η_2`、`C=2`、`5/4` 与 $\mathrm{GL}(1)$-GRH 盲区锁死（`IP-30..33/36/38`）。
4. **单点固定反射 $R_N$ 的有效素数局域化**：须既不被移位平均稀释（避开单点穿孔失明 $\kappa_{\mathrm{refl}}=o(1/\log N)$ 与短窗视界 $H=\omega(N)\log^3 N\not\to 1$），也不被合数背景吞没（注：`IP-36` 的“秩-1”指局域于单一反射 $R_N$，而非算子矩阵自身秩为 1，因恒有 $\kappa_{\mathrm{refl}}(T)\le\mathrm{rank}(T)/(N-1)$）。

由此收束出的两条核心攻关方向（其余推进如 `W25-5` 双带、陈氏与 `SP-33` 仅作阶段标尺或独立解析工具）：

- **解析钥匙**：在固定 $N$ 的 $q>N^{1/2}$ 超临界区，建立第一条绕开 Cauchy–Schwarz 凸平均、仅对真 $\mu/\Lambda$ 成立的保号双/三线性取消机制（当前最接近靶点：`SV-89` 双边 Vaughan `7/13` 的 `V9` 块与 `SV-86` `5/4` 对角墙）。
- **结构钥匙**：打破单 $N$ 孤立视角，建立同时动用 $f^2=f$ 与全局 $\mathbf{1}\ast\Lambda=\log$ 的非比较跨尺度反例传播定理，排除真素数在多对数邻域全正常背景下于单点 $N_0$ 出现宽度为 1 的零表示洞。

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
