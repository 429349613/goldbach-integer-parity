# The (1 + 1.745928) Bound in Goldbach's Problem via a Quadratic Refinement of Chen's Weight

Jianzhao Wang, Taoyu Zhu, Xidan Song

arXiv:2612.04863v1，2026-12-03，预印本，未经同行评审（未查到期刊发表记录）

https://arxiv.org/abs/2612.04863

原文全读（arXiv HTML v1，§1–§8 全文及 Table 1–2；未运行外部补充脚本与 Lean 仓库）

## 结论（原文精确陈述）

对偶数 $N$，取陈氏奇异因子归一化
$$C(N)=\prod_{\ell>2}\left(1-\frac{1}{(\ell-1)^2}\right)\prod_{\ell\mid N,\ \ell>2}\frac{\ell-1}{\ell-2},\qquad H_N=\frac{C(N)N}{(\log N)^2}$$
（注：全奇异级数 $\mathfrak{S}(N)=2C(N)$，故 $U_{\mathrm{full}}=2H_N$）。记 $D_{1,2}(N)$ 为满足 $N-p\ge 2$ 且 $\Omega(N-p)\le 2$（计重数）的素数 $p<N$ 个数；记 $D_b(N)$ 为满足 $N-p=rq$（$q$ 素，$r=1$ 或素数且 $r\le q^b$）的素数 $p<N$ 个数；记 $B_b(N)$ 为 $p+rq=N$ 且 $q^b<r\le q$ 的素数三元组个数。

- **主定理（Theorem 1.1，式 (1.1)）**：取 $b=93241/125000=0.745928$，则
  $$\liminf_{\substack{N\to\infty\\ 2\mid N}}\frac{D_{1,2}(N)}{H_N}>1.98819,\qquad \liminf_{\substack{N\to\infty\\ 2\mid N}}\frac{D_b(N)}{H_N}>\frac{1}{400000}.$$
  特别地，每个**充分大**偶数 $N$ 都有表示 $N=p+rq$（$p,q$ 素，$r=1$ 或素数，$r\le q^{0.745928}$，即 Li–Liu 记号下的 $(1+1.745928)$）。与 Guo 等卡不同，本文不给显式 $N$ 阈值或全范围结论。[§1 主定理](<https://arxiv.org/html/2612.04863v1#S1>)
- **素数乘积上筛（Proposition 4.1，原题库题号 8251 引用）**：设 $\mathcal{C}$ 为 §3.3 的笛卡尔素数元组盒（每素因子尺度 $P_i\ge N^\kappa$，固定秩 $k\le 11$，总尺度 $N/(\log N)^B\ll x\ll N$），$X$ 为盒内满足 $m(\boldsymbol{p})=p_1\cdots p_k<N$ 的元组个数，则使 $N-m$ 为素数的元组个数至多为
  $$(K+o(1))\frac{C(N)X}{\log N}+\varepsilon_{\mathrm{box}}(N),\qquad K=6.78273257,$$
  其中在任意多对数个盒上 $\sum|\varepsilon_{\mathrm{box}}(N)|=o(H_N)$。同一系数 $K$ 也界定 §6 的非负加权素数乘积族（包括高秩纠偏与坏半素数 $B_b(N)\le(K\log(1/b)+o(1))H_N$）。[§4 命题 4.1](<https://arxiv.org/html/2612.04863v1#S4>)
- **核心数值分解（Proposition 2.1、式 (2.2)、(4.7)、(6.3)、(8.1)）**：有向有理区间给出带号筛主项 $L>5.20025515$、高秩纠偏几何质量 $J\le 396966088350619/838252800000000<0.473563690$、四标记上筛系数 $U_*-G_4<6.78273257=K$（其中 $U_*\le 287597313627080056845369/42220962575000000000000$，$G_4\ge 14492987501/500000000000$），由 $L-KJ$ 与 $L-K(J+\log(1/b))$ 证得式 (1.1)。[§8](<https://arxiv.org/html/2612.04863v1#S8>)

## 机制（所用筛法与分布水平参数）

1. **分布输入与标记筛转移（§3）**：
   - 底层超过 $1/2$ 的分布水平取自 Lichtman [2023-lichtman-large-moduli](<2023-lichtman-large-moduli.md>)（文献 [8] 的 Propositions 5.2、6.1 与 Lemma 6.3），配 Kim–Sarnak 界 $\theta=7/32$，物理总分布水平上限 $T<3/5$；指定低于 $1/2$ 的项直接用 Bombieri–Vinogradov。
   - 一变量与三变量极限分布水平函数为（式 (3.6)–(3.8)）：
     $$v(t)=\min\!\left(\frac{1+t}{2},\frac{32-34t}{39},\frac{57}{64}-\frac{3t}{2}\right),\qquad \mu=\frac{25}{128},$$
     $$w(x,y,z)=\psi\!\left(\min\!\left(\frac{66-34z}{107},\frac{153}{256}-\frac{3z}{8},1-2y\right),\frac{1+x}{2}\right),$$
     $V(x,y,z)=\max\{v(x),v(y),v(x+y),v(x+y+z),w(x,y,z),w(x,z,y),\psi(v(x+z),x+2y+z),\psi(v(y+z),2x+y+z)\}$（$\psi(A,B)=A\mathbf{1}_{A\ge B}$）。
   - 对秩 $k\ge 3$ 的乘积盒，最小素因子尺度可直接充当双线性第一变量 $U\ll x^{1/3}$；对秩 $k=1,2$，用三阶 Heath–Brown 恒等式（式 (3.23)）、粗糙数辅助 Siegel–Walfisz 估计（Lemma 3.9）和 Kloosterman–Weil 完备化（Lemmas 3.10–3.11）消去无中等尺度的矩形。普通立方 Rosser 权经“首个排除前缀”投影恒等式（式 (3.14)–(3.16)）与标签盒三重卷积（式 (3.17)）实现为严格可分解模数权，误差在多对数盒上可和。
2. **四标记 Buchstab 素数乘积上筛（§4，Proposition 4.1）**：
   - 外层筛截点取 $\rho=19/96$，参考水平 $\Theta=299/500=0.598$，三标记上限 $T_3(t_1,t_2,t_3)=V(t_1,t_2,t_3)$（$t_1\le\mu$）或 $v(t_1)$（$t_1>\mu$）。
   - 先做三次 Buchstab 展开（式 (4.2)）并与参考水平 $\Theta$ 作差得上界 $U_*$（式 (4.4)）；再对 $T_3>P_2+3t_3$ 且前三维 $\le\mu$ 的四维网格盒 $\mathcal{C}_4$ 做第四次 Buchstab 展开，利用 §3.2 中包含第 4 槽的子集 $I$ 继承严格更高的第四层上限 $T_4=v(s_I)$（式 (3.9)–(3.10) 检验补集完全平方条件），获得净节省积分 $G_4$（式 (4.5)）。
3. **二次细化陈氏权与 Eulerian 纠偏（§5–§7）**：
   - 固定五分箱端点 $\alpha=9/100,\ \beta=31/200,\ d_0=25/128,\ \sigma=29/125,\ \tau=29/100$，在无平方 $N^\alpha$-粗糙余数上定义权（式 (5.2)）
     $$W=6+1_{r=0}-2t-d-s+r(d+s-r-1)+\binom{d-r}{2},\qquad E=\mathbf{1}_{\Omega(m)\ge 3}\max(W,0),$$
     其中 $\binom{d-r}{2}=\binom{v_2}{2}$ 奖励 $[\beta,d_0)$ 内无序素因子对，满足点态界 $W-E\le 7\mathbf{1}_{\Omega(m)\le 2}$（Lemma 5.1）。
   - 高秩（$3\le k\le 11$）单形积分 $J$（式 (6.2)）通过区间倒数权卷积与 Eulerian 数单位超立方体切片体积公式严格向上包围（§7）。

## 对我们的意义（破奇偶障碍与 #8251 关联）

- **对强哥猜奇偶障碍无突破**：本文完全属于经典陈氏加权筛与线性上界筛的精密优化。Lemma 5.1 的点态不等式 $W-E\le 7\mathbf{1}_{\Omega(m)\le 2}$ 将素数（$\Omega=1$）与半素数（$\Omega=2$）同权合并，允许全部正下界落在半素数层；对偶对手 $\nu(p)=1+\lambda(N-p)$ 在此框架下无法被区分，不含任何破奇偶的新算术机制。
- **重复卡片备注**：本目录已有 5 行简记 [2026-wang-zhu-song-quadratic-chen.md](<2026-wang-zhu-song-quadratic-chen.md>) 指向同一预印本 `arXiv:2612.04863v1`，本卡补齐全文核对与 Proposition 4.1 精确陈述。

## 我们的评估与证据等级

**文献（预印本，未经同行评审；原文全读 §1–§8 与 Table 1–2）。**

- 本卡逐条核对了正文定理陈述、归一化、筛参数与公式编号，**未**运行其 Python/NumPy 数值证书脚本，也**未**审计其 Lean 4 仓库的公理依赖。

## 被引用

- 原题库讨论 #8251（用于 `L-goldbach-rough-fifth-triples` 的素数乘积上筛基准）
- [全域比例推导](<../notes/triples/同一目标上的双标记上下筛与原题比例.md>)（借用其父项上下界与参考筛差思路，未采用其最终系数或代码）

## 变更

- 2026-12-06：按 `arXiv:2612.04863v1` HTML 全文新建标准格式文献卡，重点核对 Theorem 1.1、Proposition 4.1、分布水平参数及对破奇偶的定位。
