# 二维 Selberg + BT 不连续预测地板精密夹逼与 K=2 至 K=3 有限松弛壁垒

> **诚实范围声明（Brutal Honesty）**：本专题**没有证明**整数二元哥德巴赫猜想（逐偶数 $1+1$），**没有打破** Selberg 奇偶壁垒 $w_- = 1 - \lambda \otimes \lambda$（奇偶消除率仍为 `0%`）。所有无条件结论、条件结论与有限数值核验均在主文内逐条分档标注，未把有限验证或条件模型外推为无条件逐偶数证明。

- **作者**：`lXiaoSel1`
- **成文日期**：`2026-12-27`
- **独立复审记录**：`Codex gpt-6.3-astra max Sign-Off Batch 23 (0 FATAL / 0 MAJOR / 0 MINOR, PASS_PR_READY)`
- **完整主文**：[20261227-lXiaoSel1-二维Selberg与BT最优传输地板精密夹逼.md](20261227-lXiaoSel1-二维Selberg与BT最优传输地板精密夹逼.md)
- **离线复算脚本**：[verify.py](verify.py)（457,429 条纯标准库 `Fraction` 原-对偶断言（约 1.8 s）。）

## 结论与边界摘要

在零 EH/BV/Weil 与零孪生素数假设下，给出 `IP-40 §III` 短除数不连续预测问题的纯 `Fraction` 原-对偶精密夹逼 $0.076734724608 \le J^*(8) \le 0.076735409325008062$（缝隙 $< 6.85 \times 10^{-7}$），并刻画 $K=2 \to K=3$ 上筛有限松弛坍塌壁垒。未证明逐偶数 1+1，未打破 $w_-$。

## 离线复核

在本专题目录执行（仅依赖 Python 3 标准库，无网络访问、无文件写入）：

```bash
python -E -S -B -X utf8 verify.py
```
