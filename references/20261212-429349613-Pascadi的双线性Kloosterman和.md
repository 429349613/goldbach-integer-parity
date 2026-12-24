# Pascadi的双线性Kloosterman和

原题　Non-abelian amplification and bilinear forms with Kloosterman sums

Alexandru Pascadi

arXiv:2511.08445v1 [math.NT], 2025-11-11（预印本，未审稿）

https://arxiv.org/abs/2511.08445

原文精读（§1–§2、§3.1–§3.3、§4.2、§5–§7、§9、Appendix A）

## 结论（原文精确核对）

对象为**乘法型双线性 Kloosterman 和**（式 (1.1)、Prop 4.10、Cor 4.11）：
$$\mathop{\sum_{m\in\mathcal{I}}\sum_{n\in\mathcal{J}}}_{(m,n,c)=1}\alpha_m\beta_n S(am,n;c),\qquad S(m,n;c):=\sum_{x\in(\mathbb{Z}/c\mathbb{Z})^\times}e\!\left(\frac{mx+n\overline{x}}{c}\right),$$
其中 $\mathcal{I},\mathcal{J}\subset\mathbb{Z}$ 为长度 $M,N$ 的区间（$1\le N\le M\le c$），$a\in(\mathbb{Z}/c\mathbb{Z})^\times$，$\alpha,\beta$ 为任意复序列，平凡界为 $\|\alpha\|\|\beta\| c^{o(1)}\min(c,\sqrt{MNc})$（式 (1.2)）。

- **Theorem 7.1（合数模主定理）**：设 $c=dd'e$，满足 $d'\mid d$，$(d,e)=1$，$f\le\sqrt{cd}$ 为满足 $f^2\mid cd$ 的最大正整数，则
  $$\mathop{\sum_{m\in\mathcal{I}}\sum_{n\in\mathcal{J}}}_{(m,n,c)=1}\alpha_m\beta_n S(am,n;c)\ll \|\alpha\|\|\beta\| c^{1+o(1)}\left(\frac{dM^3N}{c^3}+\frac{fM^2}{c^2}+\frac{f}{d^2}\right)^{1/6}=\|\alpha\|\|\beta\|c^{o(1)}\sqrt{MNc}\left(\frac{d}{N^2}+\frac{fc}{MN^3}+\frac{fc^3}{d^2M^3N^3}\right)^{1/6}.$$
- **Theorem 1.2 & Example 1.3（$M,N\ll c^{1/2+o(1)}$）**：节省因子为 $(f/\min(c,d^2))^{1/6}$，在 $d\in(c^{1/3+o(1)},c^{1-o(1)})$ 时非平凡。特别地，当 $c\in\{p^2,pq\}$（$p\asymp q$ 同阶素数，$d=p,f=d$）时，在 $M\asymp N\asymp c^{1/2}$ 处越过 Pólya–Vinogradov 范围省出 $c^{-1/12}$，并在 $M\asymp N\in[c^{5/12+o(1)},c^{5/8-o(1)}]$ 严格优于平凡界；一般平衡区间非平凡范围为 $[c^{2/5+o(1)},c^{3/4-o(1)}]$（Example 7.2）。
- **Theorem 1.1 & Theorem 7.4（一般模）**：因非阿贝尔正规子群放大在近素数模 $p\ge c^{1-\delta}$ 处失效（§2.5、§7.2），作者将 Theorem 7.1 与 Kowalski–Michel–Sawin [24]（Cor 7.3）及 Blomer–Milićević [3]（Thm 3.5）拼接，对任意模 $c$ 与 $M,N\ll c^{1/2+o(1)}$ 得一般序列节省 $c^{-1/700}$，若 $|\alpha_m|\le 1$ 得 $c^{-1/276}$。
- **Corollary 1.4 / 7.5（含固定大因子 $q\mid c$ 的三线性平均）**：仅要求 $q=dd'e$ 有分解，即可对 $c\sim C, q\mid c$ 平均并保留相同幂次节省。
- **Theorem 1.5（扭模 $L$-函数二阶矩）**：任意模 $q$ 下给出 $\sum^*_{\chi\bmod q}L(\frac12,f_1\otimes\chi)\overline{L(\frac12,f_2\otimes\chi)}$ 的渐近式，余项 $O(q^{1-1/674+o(1)})$。
- **Theorem 9.4 & Corollary 1.6（合数水平例外 Maass 尖点形式大筛）**：对 $\Gamma_0(q)$（$q=dd'e$）与支撑在 $(n,q)=1$ 的任意序列 $\alpha_n$（$n\sim N$），将 Deshouillers–Iwaniec 的 $X\ll 1+q/N$ 推至式 (9.3)；当 $d\asymp\sqrt{q}$ 且 $q/d$ 无平方因子、$N\ll q^{1/2+o(1)}$ 时，$X=q^{3/5}$，即 $\sum_{\lambda_j<1/4} q^{\frac65\theta_j}|\sum\alpha_n\rho_j(n)|^2\ll (qN)^{o(1)}\|\alpha\|^2$（在 $N=\sqrt{q}$ 处比 DI 省出 $q^{\theta/5}$）；对 $N\ge q^{5/8}$ 不再优于 DI，且作者在 §1.3 指出 $N\asymp q$ 的任何幂节省都等价于 Selberg 特征值猜想。

## 机制（三步核心）

1. **非阿贝尔 Fourier 化（§4.2, Prop 4.10 & Cor 4.11）**：用酉 DFT $U_c$ 将截断 Kloosterman 矩阵 $K^{\mathcal{I},\mathcal{J}}_{c,a}$ 的算子范数上界化为 $\mathrm{SL}_2(\mathbb{Z}/c\mathbb{Z})$ 在 $\mathbb{P}^1(\mathbb{Z}/c\mathbb{Z})$ 上的筛后置换表示 $\rho_c^\circ$（全部分量维度 $\gg c^{1-o(1)}$）处函数 $F_{c,a}^{H_1,H_2}$ 的非阿贝尔 Fourier 系数谱范数，其中 $H_1=c^{1+\varepsilon}/M, H_2=c^{1+\varepsilon}/N$ 强依赖区间 $\mathcal{I},\mathcal{J}$ 的阿贝尔 Fourier 局域化。
3. **初等矩阵方程计数（§6, Prop 6.4 & Cor 6.5）**：不依赖 $L^2$-平坦化/扩张图，直接初等估计 $\mathrm{PSL}_2(\mathbb{Z}/\tilde{d}\mathbb{Z})$ 中 6-步字方程 $T^{\bar{a}h_1}S\cdots T^{h_6}S=I$ 的解数。

## 对我们的意义

- **对 $a=N$ 良分解分布水平**：将 Thm 9.4 代入 Lichtman `2309.08522`（$153/256\approx 0.5977$）的例外谱项至多在 $(153/256, 5/8)$ 内小幅削减 Kim–Sarnak 惩罚，方法天花板仍被 Selberg 极限 $5/8$ 锁死；且按 [高分布水平下陈氏筛的常数障碍](../obstructions/20261212-429349613-高分布水平下陈氏筛的常数障碍.md)，即便 Type I 推到 $\theta=1$（满 EH），母对手 $\nu$ 与 $\nu_{\mathrm{rough}}$ 仍完胜，无法破奇偶。
- **对单 $N$ 粗糙半素数核 `II_roughP2`（$K\asymp L\asymp N^{1/2}$）与素数模**：存在五重硬断点：(P1) 仅界算子范数 $\|\alpha\|_2\|\beta\|_2$，天然 K2 符号对称、对 $\nu_{\mathrm{rough}}$/`rnd` 盲；(P2) 色散单变量 CS 退回 G6.c 移位素数相关 `(d)/(f)`，Voronoï 仅适用光滑/除数系数而非素支撑 `II_roughP2`；(P3) $\delta$-法+Voronoï 下 $c\sim N^{1/2}$ 导致对偶长 $H_{\mathrm{dual}}\asymp 1$ 与 $M\asymp c^2\gg c$ 严重错位，完全落出 Thm 7.1 的 $[c^{2/5},c^{3/4}]$ 窗；(P4) **核错位**——原文仅覆盖 $S(am,n;c)$（区间 $m,n$），而逆元核 $S(m\bar{n},N;c)=S(Nm,\bar{n};c)$ 中 $\bar{n}\bmod c$ 破坏区间 Fourier 局域化使 $H_2\asymp c$（同时注意固定 $c$ 的 Thm 7.1 对 $(a,c)=1$ 一致，不含 $a=N$ 相位爆炸，爆炸仅在 Kuznetsov 谱求和出现）；(P5) 素数模 $q\sim N^{1/2+\eta}$ 无非平凡正规子群 $\Gamma_q(d)$，放大器坍缩为 $\{I\}$（[粗糙素合判别中的目标结构与模长界限制](../obstructions/20261212-429349613-粗糙素合判别中的目标结构与模长界限制.md)）。

## 我们的评估与证据等级

文献（预印本，已精读原文核心章节并逐式核对参数范围与证明链）；破奇偶断点分析为纸面严格＋8 模型数值核验（`n3_pascadi_sumproduct_check.py`）。

## 被引用

- [N3 报告](../notes/methods/20261206-429349613-非阿贝尔Kloosterman放大与移位素数和积.md)

## 变更

- 2026-12-06 N3 方向建卡（精读原文）。
