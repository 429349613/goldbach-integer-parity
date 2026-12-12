# Refinements of Goldbach's conjecture, and the generalized Riemann hypothesis

Andrew Granville

Functiones et Approximatio 37.1 (2007/2008) 159–173，Zbl 1230.11123；另有 Corrigendum，Funct. Approx. 38.2 (2008) 235–237（未读）；已审

https://dms.umontreal.ca/~andrew/PDF/GoldbachFinal.pdf（作者主页终稿 PDF）

原文（作者终稿 pdftotext；核对 Thm 1A–1D、Thm 2 陈述）；勘误未读

## 结论（原文陈述）
- Thm 1A：RH ⇔ Σ_{2N≤x}(G(2N) − J(2N)) ≪ x^{3/2+o(1)}，G 为 log p·log q 加权表示数，J 为含素数平方修正的猜想主项。
- Thm 1B：对 q 的所有奇无平方因子因子 m，χ mod m 的 GRH ⇔ 同一和限制在 2N ≡ 2 (mod q) 上的同一估计。
- Thm 1C：χ mod q 的 GRH ⇔ Σ_{2N≤x, q|2N} G(2N) = (1/φ(q)) Σ_{2N≤x} G(2N) + O(x^{1+o(1)})。作者自注：主项约 x²/q，误差节省过大，“令人不满”。
- Thm 1D：k 素数版本，RH ⇔ 平均误差 ≪ x^{k−1/2+o(1)}。
- Thm 2：若 Goldbach 以 ≥ δN/log²N 方式成立，则存在稀疏素数集 P 仍保证每个偶数是两数之和（中心极限/Chernoff）。

## 机制
平均哥德巴赫误差的 Fourier/显式公式展开只看到零点的一次和（加权 Σ_ρ x^ρ/ρ(ρ+1) 型）；级数限制由特征正交性把 GRH(mod q) 搬进来。

## 对我们的意义
- 这是“零点假设 ⇔ 平均 Goldbach”最干净的形式：GRH 是 **平均** 误差的等价条件，不触及单个 N。Thm 1C 的左边正是模 q 特征求和的哥德巴赫计数（与李–刘的模 N 奇特征投影同型），但只在 2N ≤ x 上求和平均。
- 勘误存在；Bhowmik–Schlage-Puchta（2010）进一步指出 RH 下平均误差可达 O(x log⁵x)，Ω(x log log x)。

## 证据等级
文献（已审；读到原文终稿）。勘误内容未核，可能影响 1A 的误差陈述。

## 被引用
- 文献-零点统计与谱C低带-20261202.md
