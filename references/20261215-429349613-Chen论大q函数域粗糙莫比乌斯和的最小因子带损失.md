# Chenshuo Chen（Zenodo:25205144）：大 $q$ 函数域粗糙 Möbius 最小因子带正部损失点态归零

2026-12-15。核读 Chenshuo Chen，[Zenodo:25205144](https://zenodo.org/records/25205144)（2026-12-14 成稿、12-15 上线，11 页 PDF），*Pointwise Vanishing of Rough-Möbius Least-Factor Strip Losses over $\mathbb{F}_q[T]$ in the Large-$q$ Limit*。核读了第 1–4 页（引言、Theorem 1.1–1.3、§1.3 验证范围与 Lemma 2.1–2.3）。作者声称用纯 Mathlib（Lean 4.36.0）形式化了离散 Dickman 带符号恒等式与纤维代数，单值群与有效 Chebotarev 估计为纸面证明；未做本地复现。

## 1. 主定理与验证边界

固定次数 $n\ge 6$、首一目标 $N\in\mathcal M_n$（奇数特征 $q$）以及次数带 $D\subseteq\{1,\dots,\min(\lfloor(n-1)/2\rfloor,n-4)\}$。对每个 $S\in\mathcal P_d$（$d\in D$），定义按最小不可约因子分层的反射纤维与带符号和：
\[
 \mathcal F_S(N) = \{P\in\mathcal P_{n-1} : N-P=SB,\ \mu^2(B)=1,\ \mathrm{minDeg}(B)>d\},
\]
\[
 S_S(N) = \sum_{P\in\mathcal F_S(N)}\mu(B) = -\sum_{P\in\mathcal F_S(N)}\mu(N-P),\qquad
 L_D(N) = \sum_{d\in D}\sum_{S\in\mathcal P_d}\max(0, S_S(N)).
\]

- **Theorem 1.1（粗糙置换带符号圈指标精确闭式，p. 3，声称 Lean 形式化）**：对所有 $d\ge 1$、$m\ge 1$，
  \[
   a_m(d) := \frac{1}{m!}\sum_{\substack{\sigma\in S_m\\\text{所有圈长}>d}}(-1)^{\#\{\text{圈}\}}
   = e_m(d)-e_{m-1}(d) = -\frac{e_{m-d-1}(d)}{m} < 0 \qquad (m\ge d+1),
  \]
  其中 $e_r(d)\ge 1/r!>0$ 为 $S_r$ 中 $d$-光滑置换比例。因此每个纤维次数 $1\le d\le\lfloor(n-1)/2\rfloor$ 都具有**严格负的理论漂移** $c_{n,d}=a_{n-d}(d)=-e_{n-2d-1}(d)/(n-d)<0$。
- **Theorem 1.2（反射固定迹纤维的全几何单值群，p. 3，纸面证明）**：对任意奇素数幂 $q$、$n\ge 6$、$1\le d\le n-4$ 与 $S\nmid N$，固定迹超平面 $B_a(T)$、$P_a(T)=N(T)-S(T)B_a(T)$ 在 $\mathbb A^{n-d-1}$ 上的联合几何 Galois 群为完整的 $S_{n-1}\times S_{n-d}$（仅需 $\mathrm{char}(\mathbb F_q)>2$）。
- **Theorem 1.3（大 $q$ 极限下正部条带损失点态归零，p. 3，纸面证明）**：固定 $n\ge 6$，对所有奇素数幂 $q$ 与所有 $N\in\mathcal M_n$ 一致有
  \[
   S_S(N) = -\frac{e_{n-2d-1}(d)}{(n-1)(n-d)}q^{n-d-1} + O_n(q^{n-d-3/2})\qquad (S\nmid N),
  \]
  因而存在仅依赖 $n$ 的阈值 $q_0(n)$，使得当 $q>q_0(n)$ 时对**每一个首一 $N\in\mathcal M_n$** 都有 $L_D(N)=0$（正部损失恒为零）。

## 2. 对本地整数研究的边界与启示

- **不可直接迁移到 $\mathbb{Z}$（作者在引言亦明确指出）**：该结果依赖**固定次数 $n$、让有限域阶 $q\to\infty$** 的大 $q$ 几何机制（Pellet/Swan 判别式特征 + 全 $S_{n-1}\times S_{n-d}$ 单值群 + Lang–Weil / Chebotarev 给出 $q^{-1/2}$ 平方根抵消）。它在 $\mathbb Z$ 上（对应 $n\to\infty$ 而底域固定）没有对应物：整数上对固定偶数 $N$ 逐纤维控制 $-\sum_{P^-(N-p)=s}\mu(N-p)$ 正面撞上 Selberg 奇偶壁垒，目前即使在 GRH 下也仅能控几乎所有偶数。
- **可借用的精确组合恒等式**：Theorem 1.1 的精确离散 Dickman 带符号恒等式 $a_m(d)=-e_{m-d-1}(d)/m<0$ 简洁地刻画了“理想随机模型下每个最小因子纤维的理论负漂移常数”，可用于与本地整数最小因子条带纤维诊断脚本做理论基准比对，切勿把大 $q$ 点态归零当作整数或固定小 $q$ 结论。
