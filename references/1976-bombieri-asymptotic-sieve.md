# The asymptotic sieve

Enrico Bombieri

Rend. Accad. Naz. XL (5) 1–2 (1975/76), 243–269；Zbl 0422.10042（另见 Le grand crible dans la théorie analytique des nombres, Astérisque 18, 1974/1987）

二手（zbMATH 对 Ford 2005 的书评转述 + Tao 2007 博客；未读原文）

## 结论（二手精确陈述）
zbMATH（Zbl 1125.11053，Ford, *On Bombieri's asymptotic sieve*, Trans. AMS）原话转述：Bombieri 证明了若序列 (a_n) 在算术级数中有"最好可能"的分布（书评记号：R(ν) 指 Σ_{d≤x^ν}|r_d(x)| ≪ A(x)(log x)^{−B}；"最好可能"按我们理解即 ν 可取任意 <1，EH 型），则可得 Σ_{n≤x} a_n Λ_k(n) 的渐近，**k≥2**（Λ_k 为广义 von Mangoldt 函数）。k=1（素数本身）得不到——这正是奇偶障碍。
Ford 2005 进一步构造序列说明："if the well distribution property is weakened, then it is no longer possible to obtain such asymptotic formulas"（具体对哪些 ν、k 未读原文）。

## 机制
Λ_k 混合了不同素因子个数的数（如 Λ_2 = Λ·log + Λ*Λ），奇偶两类都有，Selberg 权 1±λ 不能把它们一起消掉；Λ_1 只支撑在奇数个素因子（素数幂）上，被 1+λ 杀死。Tao 2007："可以数 6 或 7 个素因子的数（Bombieri 的筛），但不能只数素数或只数半素数"。

## 对我们的意义
- 我们的"把水平提到 EH 仍为 0"（[DEAD-type1-level-up-to-eh](<../obstructions/type1-level-up-to-eh.md>)）是本结果的反面：水平到 1 只给 Λ_k(k≥2)，不给素数。
- 对 N−p：即便 {N−p} 有 EH 水平，渐近筛也只能数 N−p 是"P_k 混合"的情况（陈氏型），塌缩清单 (b)。

## 我们的评估与证据等级
文献（经典，已审）；本卡二手。

## 被引用
- id-factory-20261202.md
- 破局案例学-20261201.md
- 非范数条件变体-20261201.md
- RH证明挖掘-20261130.md
- R4撇-单N伪装特征-20261130.md

## 变更
- 2026-12-02 lit-kb3 建卡（二手）。
