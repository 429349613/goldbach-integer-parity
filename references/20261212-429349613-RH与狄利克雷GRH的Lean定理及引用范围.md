# RH 与 Dirichlet GRH 的 Lean 定理和引用范围

在线核对日期为 2026-12-12。**黎曼 ζ 函数的 RH 与狄利克雷 $L$ 函数的 GRH 已有 Lean 形式化证明。** 这里将二者用作已有数学定理。引用早期文献的条件句时，仍保留它列出哪些前提，以便检查应用是否超出定理范围。

## 可用的输入

[MIT 公布的五条定理与核验记录](https://math.mit.edu/~drew/grh/)列出原始 Lean 声明、核验日志和命题比对结果。前三列含义分别是原声明名称、可用对象和适用边界。

| Lean 声明 | 对象 | 适用范围 |
|---|---|---|
| `riemannHypothesis` | Mathlib 的 RH 定义 | 黎曼 ζ 函数 |
| `riemannZeta_eq_zero_re` | 展开的 RH 陈述 | 排除平凡零点及 $s=1$ |
| `LFunction_ne_zero_of_half_lt_re` | 任意正模数、任意狄利克雷特征 | $\Re s>1/2$ 无零点，主特征在 $s=1$ 的情形除外 |
| `LFunction_eq_zero_re` | 包括非本原特征 | $0<\Re s<1$ 中的零点满足 $\Re s=1/2$ |
| `LFunction_eq_zero_re_of_isPrimitive` | 本原特征 | 上一条在本原情形的表述 |

[Lean 社区声明](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)说明了 RH 的陈述匹配和独立检查。[公开核验材料](https://math.mit.edu/~drew/grh/)对这五条声明报告仅有 `propext`、`Classical.choice`、`Quot.sound` 三项标准公理，并报告了独立内核重放。[哥德巴赫研究台公告](https://www.goldbach.tech/#grh-update-title)说明，题目允许导入 `ResearchSupport.GRH` 时可以引用五条定理。项目没有把外部形式化复制进自己的证明树。这里核对了在线声明、定理签名和公开核验结果，没有在本库重新编译完整外部证明。

## 对研究判断的影响

- 在 Dirichlet 范围内，不再把临界线右侧的实例外零点作为可能的算术情形。保留历史上利用这类假设推演的逻辑关系，不能把前提不可能成立的分支用于获得真素数的正结论。
- 需要具体常数、零点高度、模数一致性、零点对的带号相消或谱范数时，须另给推导。知道零点实部不能直接控制固定偶数下两个素数的加性耦合。
- 引用论文的 “under GRH” 时先核对 $L$ 函数族。一般数域的 Dedekind ζ、一般 Hecke 及自守 $L$ 函数不在这五条声明的统一覆盖范围。若可分解为已覆盖对象，须明确写出分解和局部因子的处理。
- 论文的条件、外部定理可提供的输入和本库 Lean 实际导入的模块分开记。一个已形式化的外部输入不能替代下游尚缺的估计。
