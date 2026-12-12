# On elementary methods in prime number theory and their limitations

Atle Selberg

Den 11te Skandinaviske Matematikerkongress, Trondheim 1949, pp. 13–22（Johan Grundt Tanums Forlag, Oslo 1952）；MR0053147，Zbl 0048.03101。后收入 Collected Papers / Lectures on sieves（1991）

二手（书目经 MathSciNet/zbMATH 检索核实；内容据 Tao 2007 博客与 Ramaré 讲义转述，未读原文）

## 结论（原文精确陈述）
未读原文，无法给原文措辞。二手标准表述（Tao 2007 博客转述"由 Selberg 首先阐明"）：
- 若集合 A 的元素全是奇数个素因子之积（或全是偶数个），则不注入额外成分时，筛法给不出 |A| 的非平凡下界；任何上界至少差真值 2 倍。
- 例子：权 1+λ(n)（或 1−λ(n)）在所有"光滑"统计（剩余类计数、因子和）上与常数权几乎不可区分，却在素数上恒为 0（或 2）。

## 机制
筛法输入是 |A_d| 的渐近（Type I，线性于序列）。λ 与一切因子和/剩余类近似正交（PNT 等价于 Σλ=o(N)），故把序列乘以 1±λ 不改变任何输入，却改变素数计数 → 输入不足以决定答案。

## 对我们的意义
- 我们的母反例 ν(p)=1+λ(N−p)（死路卡 README）就是 Selberg 权在反射 N−p 上的版本；塌缩清单 (c)"Selberg 上界筛因子 2"即本条的上界半边。
- 死路卡 [只用线性统计](<../obstructions/linear-statistics-only.md>)、[水平提到 EH](<../obstructions/type1-level-up-to-eh.md>) 是本原理的直接实例。
- 不提供出路；出路见 Bombieri 1976、Ford–Maynard 2024（Type II）与"已破奇偶案例"各卡。

## 我们的评估与证据等级
文献（经典，已被后续文献公认）；本卡只读到二手。代数部分"线性统计 L(a(1+λ))=L(a)+L(λa)"本文集已有 Lean 证明（见死路卡 README）。

## 被引用
- 中段充分条件的奇偶阻断.md
- 反向绝对性-随机定向对手-20261201.md
- 同余-存在性-素数证书-20261201.md
- 对手沙盒-第1天-20261202.md
- 破局案例学-20261201.md

## 变更
- 2026-12-02 lit-kb3 建卡（二手）。
