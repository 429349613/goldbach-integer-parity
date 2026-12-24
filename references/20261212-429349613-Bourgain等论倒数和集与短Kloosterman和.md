# Bourgain等论倒数和集与短Kloosterman和

原题　Sumsets of reciprocals in prime fields and multilinear Kloosterman sums (Bourgain–Garaev 2014) & Short Kloosterman sums (Korolev 2011/2016, Korolev–Shparlinski 2018)

Jean Bourgain, Moubariz Z. Garaev; Maxim A. Korolev; Igor E. Shparlinski

已审稿，Izv. Math. 78 (2014), 656–707（arXiv:1211.4184）；Korolev arXiv:1604.02300；Korolev–Shparlinski arXiv:1804.01337

https://arxiv.org/abs/1211.4184

原文精读（1211.4184 LaTeX §1–§3、1604.02300 LaTeX §1、1804.01337 LaTeX §1 核对）

## 结论（原文精确陈述）

1. **Bourgain–Garaev (2014, `1211.4184`, 素模 $\mathbb{F}_p$)**：
   - **倒数和集能量（Theorem 1–6）**：对 $\mathbb{F}_p$ 中任意区间 $I$，$x_1^{-1}+\dots+x_k^{-1} = x_{k+1}^{-1}+\dots+x_{2k}^{-1}$ 的解数满足 $J_{2k} < (|I|^{2k^2/(k+1)} + |I|^{2k}/p)|I|^{o(1)}$；当 $|I| < p^{c/k^2}$（$c=1/4$）时达近最优 $J_{2k} < |I|^{k+o(1)}$。
   - **双线性与多线性短 Kloosterman 和（Theorems 7–9, 11–13）**：对任意位置区间 $I_1, I_2 \subset \mathbb{F}_p$，若 $|I_1|>p^{1/18}, |I_2|>p^{5/12+\varepsilon}$（乘积 $p^{1/2-1/36+\varepsilon} < p^{1/2}$），$\sum_{x_1\in I_1}\sum_{x_2\in I_2}\alpha_1(x_1)\alpha_2(x_2)e_p(ax_1^*x_2^*) < p^{-\delta}|I_1||I_2|$；对 $n$ 线性短和，$|I_1|\cdots|I_n| > p^{1/2+\varepsilon}$ 或 $n\ge 7, N^n > p^{1/3+\varepsilon}$ 均有幂次节省。
   - **单变量短 Kloosterman 和（Theorem 10, `thm:linear sqrt log p`）**：**严格限于无平移起点 $M=0$**（即区间 $[1, N]$）：
     $$\max_{(a,p)=1}\left|\sum_{n \le N} e_p(a n^*)\right| \ll \frac{(\log\log p)^3 \log p}{(\log N)^{3/2}}\,N,$$
     在 $N > \exp((\log p)^{2/3}(\log\log p)^3)$ 时非平凡（改进 Korolev 对素模的结果）。
   - **关键限制（原文 §2.2 line 322–327）**：对**任意平移区间 $[M+1, M+N]$（$M \neq 0$）的单变量和 $\sum_{x=M+1}^{M+N} e_p(ax^*+bx)$**，**原文未超越 Weil/Pólya–Vinogradov 界 $O(p^{1/2}\log p)$**；因为 Theorem 10 依赖 $[1,N]$ 内部的乘法分解 $n=n_1 n_2 n_3$（将单变量和转化为三线性 Kloosterman 和），而一般平移区间 $[M+1, M+N]$ 不含乘积结构。
2. **Korolev (`1604.02300`, 强力模 $q$)**：对强力模 $q$（核 $d = \prod_{p\mid q} p$ 很小，如 $q=p^n$），用 Postnikov–Karatsuba 方法在 $\max(d^{15}, e^{\gamma_1(\ln q)^{2/3}}) \le N \le \sqrt{q}$ 处给出**含任意平移 $c$** 的短 Kloosterman 和 $\sum'_{c<n\le c+N} e_q(an^*+bn)$ 的非平凡界——但条件 $d^{15} \le N \le \sqrt{q}$ **严格排除无平方因子模**（无平方因子模有 $d = q$）。
3. **Korolev–Shparlinski (`1804.01337`, 素模 $p$)**：对 $\mu(n)$ 或 $d_k(n)$ 扭转的完备 Kloosterman/迹函数和，区间长度需 $N \ge p^{1/2+\varepsilon}$（仍在 $1/2$ 之上）。

## $q = 2$ 函数域具体情形是否有人做过？

- **未做（均为 $\mathbb{Z}$ 上素模或强力模，且不覆盖无平方因子模的任意平移单变量短和 $\eta \le 1/2$）**：
  1. Bourgain–Garaev `1211.4184` 仅处理整数素模 $\mathbb{F}_p$，且其单变量短和 Theorem 10 仅对无平移 $[1, N]$ 成立；
  2. Korolev `1604.02300` 虽允许任意平移 $c$，但要求 $q$ 为强力模（$d \le q^{1/30}$），对 R1 中所需的**无平方因子模 $v \in \mathbb{F}_2[T]$**（$d = q$）完全失效；
  3. 对任意平移 $f_r \neq 0$ 与无平方因子模 $v \in \mathbb{F}_2[T]$ 的单变量短逆加性指数和 $\sum_{\deg s < t} (-1)^{\operatorname{Tr}(B_r/(f_r+s))}$ 在 $t \le \frac12\deg v$ 处的界，上述文献**均未解决**（这正是整数上 Hooley 假设 $R^*$ 的函数域固定 $q=2$ 对应物）。

## 证据等级

文献（已审稿/预印，原文 LaTeX §1–§3 核对）。
