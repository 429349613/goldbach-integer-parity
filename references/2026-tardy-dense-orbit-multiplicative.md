# Two-point correlations of multiplicative functions with dense orbits

Néo Tardy

arXiv:2608.26814v1 [math.NT]，2026-08-27，预印本（ENS Paris-Saclay；受 Oleksiy Klurman 指导，未见审稿发表记录）

https://arxiv.org/abs/2608.26814v1

全文精读（Abstract, §1–§7 全部定理、引理、命题及证明，不含外部引用原文）

## 结论

设 $f,g:\mathbb{N}\to\mathbb{T}$ 为像在复单位圆 $\mathbb{T}$ 中稠密的完全积性函数（记作 $f,g\in\overline{\mathcal{M}}$）。记两类例外对族：
- $\mathcal{F}$：存在单个素数 $p$ 与无理数 $\alpha,\beta$ 使 $f(p)=e(\alpha),g(p)=e(\beta)$ 且对一切 $q\neq p$ 有 $f(q)=g(q)=1$（故对一切 $n$ 必有 $f(n)=1$ 或 $g(n+1)=1$）；
- $\mathcal{G}$：存在非零实数 $t$ 使 $f(n)=g(n)=n^{it}$（故 $g(n+1)=f(n)+o(1)$）。

**主定理（Theorem 1.1）**：若对所有 $K\ge 1$ 有 $(f^K,g^K)\notin\mathcal{F}$，且存在 $z,w\in\mathbb{T}$ 与 $\varepsilon>0$ 使集合 $\mathcal{A}(x):=\{n\le x:|f(n)-z|,|g(n+1)-w|\le\varepsilon\}$ 的**下对数密度** $\underline{d}_{\mathrm{log}}(\mathcal{A})=0$，则必存在 $K_1,K_2\in\mathbb{N}$ 与 $T\neq 0$ 使 $f^{K_1}(n)=g^{K_2}(n)=n^{iT}$。换言之，除 $(f^{K_1},g^{K_2})\in\mathcal{F}\cup\mathcal{G}$ 外，对任意非空开集 $U\subset\mathbb{T}^2$，使 $(f(n),g(n+1))\in U$ 的整数集具有**正下对数密度**。

- **推论与推广**：Remark 1.2 推广到 $(f(an+b),g(cn+d))$（$ad-bc\neq 0$ 固定系数）；Corollary 1.3 证出 De Koninck–Kátai–Phong 猜想（$d_{\mathrm{log}}(\mathcal{A})=0$）；Corollary 1.4 涵盖 $d(\mathcal{A})=0$ 与 $\underline{d}_{\mathrm{loglog}}(\mathcal{A})=0$；Corollary 1.6 证出 De Koninck–Kátai–Phong [3, Conj. 4]（完全积性情形）；Corollary 1.7 证出双函数对数版 Wirsing 刚性（$\liminf\frac{1}{\log x}\sum_{n\le x}\frac{|f(n)-g(n+1)|}{n}=0 \implies f=g=n^{it}$）。
- **最优性反例（Proposition 1.5）**：若将 $\underline{d}_{\mathrm{log}}(\mathcal{A})=0$ 换成**下自然密度** $\underline{d}(\mathcal{A})=0$，结论不成立（沿用 Klurman–Mangerel–Teräväinen [9, Prop. 1.3] 跨尺度振荡构造 $f(p)=p^{is_{m+1}}$ 于 $(t_m,t_{m+1}]$）。

## 机制

全文证明路线显著简化了 Klurman–Mangerel（2020 [11]）的拓扑稠密定理（避免使用 Szemerédi 定理），由四大支柱组成：

1. **单位圆弧的 Dirichlet 核截断（Lemma 2.1）**：在远离弧端点处，用截断 Fourier 级数 $\sum_{|n|\le X}\frac{\sin(2\pi n\varepsilon)}{\pi n}(u/z)^n+O((\delta X)^{-1})$ 逼近 $\mathbf{1}_{B_\varepsilon(z)}(u)$。
2. **伪装数论与 Tao (2016) 对数两点相关黑箱（§2）**：
   - 引用 **Tao (2016 [15, Theorem 1.3])**（其原证明依赖熵递减法）作为 **Lemma 2.5**：若 $g$ 是 $(A,x)$-非伪装的，则对固定 $a_2Q_1-a_1Q_2\neq 0$ 有 $|\frac{1}{\log x}\sum_{n\le x}\frac{f(Q_1n+a_1)g(Q_2n+a_2)}{n}|\le\varepsilon$；注意 Tardy 本文内部**并未发展新的熵递减工具**，而是直接调用 Tao Lemma 2.5 与 Klurman–Mangerel [11, Prop. 2.2]（Lemma 4.2）。
   - **Lemma 2.6**：若 $f$ 伪装于 $hn^{it}$（$h^k=\widetilde{\chi}$，$k$ 极小），则一切 $k\nmid m$ 的幂次 $f^m$ 均一致 $(A,x)$-非伪装（借 Vinogradov–Korobov 零点自由区与伪装距离第二三角不等式）。
   - **Lemma 2.7（KMPT [12] 伪装集中不等式）**：乘性版 Turán–Kubilius，在公差含 $q\prod_{p\le y}p$ 的等差数列 $Qn+a$ 上以对数平均把 $f(Qn+a)$ 集中在 $\chi(a)(Qn)^{it}\exp(F(Q,Y))$ 附近。
3. **归约至双伪伪装（§4，Prop. 4.1 与 Thm. 4.3）**：若至少一方非伪伪装，先借旋转数列 $n_\ell=W_2W_1(W_1\ell+1)$（用稠密轨道挑素数幂 $W_2=p^n$ 旋相位）＋Lemma 2.5/2.3 排除“一伪一非伪”（Prop. 4.1）；再由弧指示函数 Fourier 展开＋抽屉原理＋Lemma 4.2 排除“双非伪”（Thm. 4.3）。
4. **双伪伪装情形的素数幂双旋构造（§5，Prop. 5.1/5.3 与主定理证明）**：构造 $n_\ell=W(2W\ell+r)$（$(t_1,t_2)\neq(0,0)$）或 $n_\ell=2p_1^{m_1}(2Wp_2^{m_2}\ell+r)$（$t_1=t_2=0$），利用稠密轨道以素数幂 $p_1^{m_1},p_2^{m_2}$ 独立旋转 $(f(n_\ell),g(n_\ell+1))$ 至目标邻域，再用 Lemma 2.5/2.6 消去 $k_1\nmid a$ 或 $k_2\nmid b$ 项，最后由 Weyl 等分布（Lemma 3.2/3.3）逼出 $\gg\varepsilon^2/W'$ 的正下对数密度矛盾。

## 对我们的意义与证据等级

**对固定偶数 $N$ 反射 $N-p$ 的五重不可迁移障碍**（详见 N4 报告）：
1. **无界对数平均 vs 单一有限 $N$**：核心黑箱 Lemma 2.5（Tao 2016）要求固定移位系数 $(Q_1,a_1,Q_2,a_2)$ 下令 $x\to\infty$ 取 $\frac{1}{\log x}\sum_{n\le x}\frac{1}{n}$；反射 $(n,N-n)$ 中移位就是区间上界 $N$，且伸缩 $n\mapsto pn$ 破坏反射 $N-pn\neq p(N-n)$。
2. **素数幂旋转 $W_2=p_1^{m_1}$ 破坏素性与粗糙性**：Prop. 4.1/5.1/5.3 强依赖 $p_1^{m_1}\mid n_\ell$ 与 $p_2^{m_2}\mid (n_\ell+1)$ 的大素数幂公因子旋转相位，在要求 $p$ 与 $N-p$ 为素数（或 $N^{1/3}$-粗糙）时被直接禁绝。
3. **有限阶目标不满足稠密轨道**：$f_{\pi/2}(n)=e^{i\frac{\pi}{2}\Omega(n)}$ 与 $\lambda$ 的像为有限群 $\mu_4,\mu_2$，不属于 $\overline{\mathcal{M}}$。
4. **密度吞噬**：即使无理相位 $f_\theta$ 在全整数上满足两点相消，$o(1)$ 对数密度误差仍远大于哥德巴赫对的 $(\log N)^{-2}$ 密度。
5. **非伪装不改本质**：对一切 $\theta\in(0,\pi]$，$f_\theta(n)=e^{i\theta\Omega(n)}$ 均非伪装，其移位素数和落入 G5/闸门 R 障碍。

**证据等级：文献（预印本未审稿，全文精读原文 §1–§7）。**

## 被引用

[N4 报告：复值单位圆积性形变与 $p$-进精度分级层上同调探索](<../notes/methods/N4-复值单位圆积性形变与p进精度分级层上同调探索.md>)

## 变更

2026-12-06 由 N4 方向精读缓存 `arXiv:2608.26814v1` 全文建卡。
