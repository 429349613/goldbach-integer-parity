# 整数哥德巴赫问题与筛法的奇偶障碍

对给定偶数 $N$，筛掉 $N-p$ 的小素因子之后，怎样区分剩下的素数和半素数？哪些看似很强的分布条件，仍然允许一个偶数失去全部表示？

这里收集围绕这两个问题的研究笔记、反例模型、有限计算证书和 Lean 证明。**本库没有证明整数二元哥德巴赫猜想。** 反例针对特定推理或模型，不能当作真素数的反例。

## 当前研究入口

[联合二次剩余与非负重配](notes/sieve/parity-scout.md) · [正参数采样的临界误差](notes/sieve/positive-samples.md) · [同余约束与谱尾](notes/sieve/parity-local-rank.md)

[固定反射下的中心化负差研究](studies/centered-loss/README.md) · [分离窗口公式 (12)](studies/centered-loss/types.md) · [保边际反例](studies/centered-loss/graph.md) · [已有逆定理与本地重合对照](references/2026-12-24-reflection-inverse.md)

[全窗双侧检验与仍缺的下界](studies/whole-window/README.md) · [整数逆元分数四次矩](studies/reciprocal-moment/README.md) · [整片双标记估计](studies/double-mark/README.md)

[半程权相消与合数恢复](studies/halfmark/README.md) · [函数域到整数的迁移对照](references/2026-12-24-halfmark-transfer.md)

[查新与资料地图](references/2026-12-24-intake.md) · [研究台讨论与更正](references/2026-12-24-discussions.md) · [真半素数带的条件门槛](notes/sieve/log-cofactor.md) · [双侧合数权的小因子尾部](notes/sieve/composite-tail.md)

## 从一个例子开始

在反射边 $\{m,N-m\}$ 上，每次随机选一端。两端各以一半的概率入选，但从不同时入选。若改成两端独立入选，单点概率不变，配对概率却变为四分之一。

[反射耦合](studies/reflection-coupling/README.md)把这个简单现象放进算术模型。[稀疏例外](studies/sparse-exceptions/README.md)进一步讨论同一个集合的全频逼近、非目标偶数的渐近式和无穷多个零表示目标。阅读时要区分两种误差精度，也要区分能随 $N$ 改变的集合和一个固定集合。

## 用什么材料回答问题

| 要做的事 | 入口 |
|---|---|
| 接手续做、孵化新方法或检查有限证书 | [项目指令](AGENTS.md) · [技能](.agents/skills/integer-goldbach-parity/SKILL.md) · [交接与复算](.agents/skills/integer-goldbach-parity/references/handoff.md) |
| 从第一性原理界定问题、测试候选输入 | [方法与证据](METHOD.md) · [方法的适用边界](obstructions/README.md) |
| 查一条想法在哪里遇到困难 | [研究记录及检索方法](ledger/README.md) · [分主题研究笔记](notes/README.md) |
| 核对原始题目、状态和已证依赖 | [哥德巴赫研究台对照](references/desk.md) · [离线题号索引](ledger/desk.json) |
| 跟进前人证明、预印本、修订与撤稿 | [arXiv 和 Hexagon Math 查新规程](SURVEY.md) · [文献卡](references/README.md) |
| 重做一个反例或局部估计 | [专题及验证脚本](studies/README.md) · [线性规划与其他实验](tools/README.md) |
| 审查积分边界与枚举计算 | [粗糙三因子计算证书](certificates/README.md) |
| 核对形式化的确切命题和假设 | [Lean 模块与验证范围](lean/README.md) |

## 离线复现

以下命令从仓库根运行，使用 Python 3.10 或更新版本的标准库。Windows 可用 `py -3.14` 替换 `python`。

```sh
python research.py search 全频 例外
python research.py show IP-14
python desk.py SP-31
python research.py search 半素数 反射 -n 5
python -B theory.py status
python -B theory.py check
python verify.py
python verify.py --reproduce
```

`verify.py` 校验研究记录、相对文件链接、Markdown 代码围栏和 Python 语法。`--reproduce` 另跑检索测试、计算证书单测及十五个专题的标准库验证。完整 Lean 构建及依赖 NumPy、SciPy 的大规模实验有独立入口。不要用 `python -O` 关闭断言。

检索索引保存在 `.cache/`，按文件内容识别变更。可用 `python research.py index --rebuild` 重建。检索不会联网，外部论文的当前版本须回原站核对。支持项目技能的环境可直接使用 [integer-goldbach-parity](.agents/skills/integer-goldbach-parity/SKILL.md)。

## 如何理解研究状态

历史笔记反映不同阶段的局部结论，可能沿用不同的记号、试验参数和估计。按同一主题比较时，先对齐假设和归一化，以实际定理签名、可重放证书与标明范围的推导为准。[RH 与狄利克雷 GRH 已有 Lean 形式化证明](references/2026-dirichlet-grh.md)。引用时区分已经证明的输入和仍待证明的额外估计。仅有检索摘要的文献不作为证明依据。

本库关注整数上的逐偶数问题。数值检验只能确认被检查的输入，反例只能否定它满足前提的推理。发现问题时，请指出具体编号、命题、参数或最小反例。
