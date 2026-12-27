# 纯已发表 ABL(2021) + KS 7/64 单侧锥压低至 3.0837 与 Maynard 引理 7.1

> **诚实范围声明（Brutal Honesty）**：本专题**没有证明**整数二元哥德巴赫猜想（逐偶数 $1+1$），**没有打破** Selberg 奇偶壁垒 $w_- = 1 - \lambda \otimes \lambda$（奇偶消除率仍为 `0%`）。所有无条件结论、条件结论与有限数值核验均在主文内逐条分档标注，未把有限验证或条件模型外推为无条件逐偶数证明。

- **作者**：`lXiaoSel1`
- **成文日期**：`2026-12-27`
- **独立复审记录**：`Codex gpt-6.3-astra max Sign-Off Batch 22 (0 FATAL / 0 MAJOR / 0 MINOR, PASS_PR_READY)`
- **完整主文**：[20261227-lXiaoSel1-纯已发表ABL与KS单侧锥30837及Maynard引理.md](20261227-lXiaoSel1-纯已发表ABL与KS单侧锥30837及Maynard引理.md)
- **离线复算脚本**：[verify.py](verify.py)（173,104 条纯标准库有理/区间断言（约 0.9 s）。）

## 结论与边界摘要

严格限定 100% 已发表文献（Assing–Blomer–Li 2021 *Adv. Math.* Thm 2.3 + Kim–Sarnak 7/64 + Maynard II Lemma 7.1），在 `SV-91 §3.2` 单侧 λ-锥框架下用箱可分解线性筛得区间认证 $K \in [3.083673132191872,\, 3.083673132191873]$。未证明逐偶数 1+1，未打破奇偶壁垒 $w_-$。

## 离线复核

在本专题目录执行（仅依赖 Python 3 标准库，无网络访问、无文件写入）：

```bash
python -E -S -B -X utf8 verify.py
```
