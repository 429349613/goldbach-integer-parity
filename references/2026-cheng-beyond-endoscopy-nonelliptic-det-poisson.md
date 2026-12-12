# Beyond endoscopy for GL_2 over Q with ramification Parts 3–4（Cheng 2508.07167v3 / 2605.20719v1）与 GL_2 对称谱互反及分裂环面相对迹公式（Yang 2607.04476v2 / 2512.03305v2）

Yuhao Cheng（程宇豪，清华大学求真书院）；Liyang Yang（杨黎阳，Texas A&M University）

https://arxiv.org/abs/2508.07167 ; https://arxiv.org/abs/2605.20719 ; https://arxiv.org/abs/2607.04476 ; https://arxiv.org/abs/2512.03305

原文 HTML 全读（四篇均已拉取 arXiv HTML 全文至 scratch 目录并逐节核对主定理、变换公式、轨道积分与特征和）

## 结论（原文精确陈述）

### 1. Yuhao Cheng Part 3（`arXiv:2508.07167v3`，椭圆项贡献与行列式二次泊松求和）
- **主定理（Theorem 1.1 & Theorem 1.2，§8 Theorem 8.7）**：对有限分歧位集 $S=\{\infty,q_1,\dots,q_r\}$（$2\in S$）与分歧球面 Hecke 族 $f^n=\bigotimes'_v f_v^n$（$v\notin S$ 取 $p^{-v_p(n)/2}\mathbf{1}_{\mathcal{X}_p^{v_p(n)}}$），对任意 $\varepsilon>0$ 有
  $$\sum_{\substack{n<X\\\gcd(n,S)=1}} I_{\mathrm{ell}}(f^n) = \mathfrak{A}X^{3/2} + \mathfrak{B}(X\log X - X) + (\mathfrak{C}+\mathfrak{D})X - \gamma_S\sum_{\substack{n<X\\\gcd(n,S)=1}} I_{\mathrm{hyp}}^{\deg=1}(f^n) - \sum_{\substack{n<X\\\gcd(n,S)=1}}\widehat{J}_{\mathrm{hyp}}^S(f^n) + O(X^{7/8+\varepsilon}).$$
  且当 $f_{v_1}$ 超尖点、$f_{v_2}$ 支于正则椭圆元时（Deligne–Kazhdan 简单迹公式），主项与双曲项全零，直接给出 $\sum_{n<X}I_{\mathrm{cusp}}(f^n)=O(X^{7/8+\varepsilon})$。
- **核心创新：Hitchin–Steinberg 底上的行列式二次泊松求和（§3.1–3.2, §4–7）**：
  1. 在已完成第一次迹变量泊松求和的 $\Sigma^n(\xi)=I_{\mathrm{ell}}(f^n)+\Sigma^n(\square)$ 之上，引入**光滑紧支行列式权** $G\in C_c^\infty((1/4,5/4))$（§3, Lemma 3.1），构造 $S_G(X)=\sum_{n\in\mathbb{Z}^S}G(|n^{(q)}|/X)\Sigma^n(\xi)$。
  2. 利用 $\mathrm{Kl}_{k,f}^S(\xi,n)$ 关于 $n$ 的 $kf^2$-周期性与 $J_{k,f}(X,\xi,\eta,a,b)$ 的光滑紧支性（Lemma 3.1），对行列式 $n$ 作**第二次泊松求和**，得 $S_G(X)=\sum_{k,f}k^{-3}f^{-5}\sum_{\xi,\alpha\in\mathbb{Z}^S}\widehat{J}_{k,f}(X,\xi,\alpha)\widehat{\mathrm{Kl}}_{k,f}^S(\xi,\alpha)$。
  3. **关键坐标变换（§3.2 式 (3.1)–(3.2)，Remark 3.2）**：在 Hitchin–Steinberg 底 $\mathfrak{g}\sslash\mathsf{G}\cong\mathfrak{a}\sslash W\cong\mathbf{A}^2$ 上作 Jacobian 为 $1$ 的非线性变换 $(x,a)\mapsto(a,\frac{1}{4}a^2-x)$（等价于 $(T,N)\mapsto(T,\Delta)$），将 $\widehat{J}_{k,f}$ 的相位化为 $\mathrm{e}((-a\xi-a^2\alpha/4+x\alpha)/(kf^2))$。
  4. **变换 Kloosterman 和精确求值（§4 Prop 4.1–4.5, Cor 4.4）**：$\alpha=0$ 仅在 $kf^2\mid\xi$ 且 $k=\square$ 时非零，经逆向 $\xi$-泊松与 Mellin 围道移动给出主项（Theorem 5.1）；$\alpha\neq 0$ 产生二次相位 $\mathrm{e}(-\xi^2/(\alpha kf^2))$，将 $\xi$-和变为 theta 型函数，给出误差界（Theorem 6.19）：
     $$S_G^{\alpha\neq 0}(X)\ll X^{\frac{1}{2}-cN}\|G\|_{N+3,1}+X^{\frac{1}{2}-\frac{K}{2}}\|G\|_{K+3,1}+X^{\frac{1}{2}+c+\varepsilon}\|G\|_{1,1},$$
     **强依赖光滑权 $G$ 的高阶 Sobolev 范数 $\|G\|_{k,1}$**。
  5. **去光滑化与平方项剥离（§7 Theorems 7.1, 7.17–7.18; §8 Prop 8.1, Lemma 8.2, Prop 8.4, Cor 8.6）**：利用 `Che25b` 的 $1/4$-界 $\Sigma_{\mathrm{temp}}^n(\xi)\ll n^{1/4+\varepsilon}$ 与边界宽度 $X^{5/8}$ 过渡到截断和 $S(X)$（误差 $O(X^{7/8+\varepsilon})$）；再用 2:1 映射 $(a,b)\mapsto a+b$（$ab=\pm nq^\nu$，Lemma 8.2）把完全平方判别式项 $\Sigma^n(\square)$ 转化为双曲项 $\gamma_S I_{\mathrm{hyp}}^{\deg=1}(f^n)+\widehat{J}_{\mathrm{hyp}}^S(f^n)$（带有算术权 $\sum_{d\mid(a-b)^{(q)}}\frac{\Lambda(d)}{d}$）。

### 2. Yuhao Cheng Part 4（`arXiv:2605.20719v1`，非椭圆项贡献与双曲泊松求和）
- **单位项与幂幺项（§4.1 Propositions 4.1–4.2）**：若 $n$ 非完全平方数，则 $I_{\mathrm{id}}(f^n)=J_{\mathrm{unip}}(f^n)=0$；因此 $\sum_{n<X}I_{\mathrm{id}}(f^n)=O(X^{1/2})$、$\sum_{n<X}J_{\mathrm{unip}}(f^n)=O(X^{1/2+\varepsilon})$。
- **双曲项显式展开（§5.1 Theorems 5.1–5.2, Cor 5.3, Theorem 5.4）**：
  - 局部非分歧加权双曲轨道积分（Theorem 5.2, Cor 5.3）：对 $\gamma=\mathrm{diag}(a,b)\in\mathsf{A}(\mathbb{Q}_p)_{\mathrm{reg}}$，若 $a,b\in\mathbb{Z}_p,\,|ab|_p=p^{-m}$ 且 $k_p=v_p(a-b)$，则
    $$\worb(\mathbf{1}_{\mathcal{X}_p^m};\gamma)=\frac{2}{|a-b|_p}\left(\log|a-b|_p+\sum_{j=1}^{k_p}\frac{\log p}{p^j}\right),\qquad \worb^{\wedge}(\mathbf{1}_{\mathcal{X}_p^m};\gamma)=\frac{2}{|a-b|_p}\sum_{j=1}^{k_p}\frac{\log p}{p^j}.$$
  - 全局非分歧修正双曲项（Theorem 5.4）：
    $$\widehat{J}_{\mathrm{hyp}}^S(f^n)=-\prod_{i=1}^r(1-q_i^{-1})\sum_{\pm}\sum_{\nu\in\mathbb{Z}^r}\sum_{\substack{a\neq b\in\mathbb{Z}^S\\ab=\pm nq^\nu}}\theta_\infty\begin{pmatrix}a&0\\0&b\end{pmatrix}\theta_q\begin{pmatrix}a&0\\0&b\end{pmatrix}\sum_{d\mid(a-b)^{(q)}}\frac{\Lambda(d)}{d}.$$
- **双曲泊松求和与围道移动（Appendix A Theorem A.2, Props A.3–A.9; §5.2–5.5 Theorems 5.14–5.16, 5.20）**：
  - 在分裂环面 $Z_+\backslash\mathsf{A}(\mathbb{A})\cong\mathsf{A}(\mathbb{A})^1\times\mathbb{R}_{>0}$（$(a,b)\mapsto a/b$）上建立**双曲泊松求和公式**（Theorem A.2, 式 (A.1)），把几何双曲和 $I_{\mathrm{hyp}}^{\deg=1}(f^n)$、$\widehat{J}_{\mathrm{hyp}}^S(f^n)$、$\widetilde{J}_{\mathrm{hyp},v}(f^n)$ 转化为连续谱诱导表示的 Mellin 积分（式 (5.7)–(5.9)）。
  - 在非分歧素位，诱导表示迹恰为**除数函数**（Lemma 3.13, line 1070）：$\prod_{\ell\notin S}\Tr(\Ind_{\mathsf{B}}^{\mathsf{G}}(s,\mu_\ell)(f_\ell^n))=n^{-s}\sum_{d\mid n}d^{2s}\mu_1(d)\mu_2(n/d)$。对所有整数 $n<X$ 求和后经 Perron 公式与围道移动得误差 $O(X^{2/3+\varepsilon})$（Theorem 5.14, 5.20），导出**迹公式极限形式**（Theorem 6.1，其逐位核函数匹配由 Part 5 `2608.15553v1` 证毕）；Conjecture 6.2 猜想余项可改进至 $O(X^{1/2+\varepsilon})$。

### 3. Liyang Yang（`arXiv:2607.04476v2` 对称谱互反与分裂环面 RTF；`arXiv:2512.03305v2` 傅里叶谱互反）
- **对称谱互反（`2607.04476v2` Theorem A, 式 (1.1)–(1.3), §2.2–2.3, §3.7）**：利用 Rankin–Selberg 核 $\operatorname{Eis}(\mathcal{G}_1 h_2)$ 解析正则化 Eisenstein 级数四重 Petersson 恒等式 $\langle E_1 E_2, E_3 E_4\rangle=\langle E_1\overline{E_3},\overline{E_2}E_4\rangle$（秩分解 $4=2+2$），在任意数域与一般水平下给出保正性的扭四阶矩对称谱互反（§1.7 明确指出该 $4=2+2$ 分解对应经典的**二元加性除数问题** DFI/KMV/Jutila/Motohashi）。
- **正则化分裂环面相对迹公式 $T\backslash\mathrm{PGL}_2/T$（`2607.04476v2` §10.6 Theorems 10.8–10.9, 式 (10.23)，引用 `[Yan26c]` Compositio Math. 2026 Thm 2.6 与 `[Yan26a]` Algebra Number Theory 2026）**：
  $$J_{\mathrm{Spec}}^{\mathrm{Reg},\heartsuit}(f,\mathbf{0},\overline{\omega}) = \frac{1}{2\pi i}\int_{|s|=\varepsilon}\frac{J_{\mathrm{Geo,Small}}^{\mathrm{Reg}}+J_{\mathrm{Geo,Dual}}^{\mathrm{Reg}}}{s}\,ds + \sum_{t\in F\setminus\{0,1\}}\prod_v\mathcal{E}_v(t),$$
  其中大胞（Big Cell）双陪集由**交比不变量** $t\in F\setminus\{0,1\}$ 参数化，局部轨道积分为
  $$\mathcal{E}_v(t)=\int_{F_v^\times}\int_{F_v^\times}f_v\!\begin{pmatrix}y_v & x_v^{-1}t\\x_v y_v & 1\end{pmatrix}\omega_v(y_v)\,d^\times y_v\,d^\times x_v.$$
  利用平方水平 $K_u$-型/零深度超尖点局部检验函数将 $\mathcal{E}_u(t)$ 归约为有限域混合 Kummer 层特征和（式 (10.30)），结合 Katz 定理与对称谱互反放大，证明任意数域上 $\mathrm{GL}_2$ 一致次凸界 $L(1/2,\pi)\ll_{F,\varepsilon}C(\pi)^{1/4-1/120+\varepsilon}$（Theorem B / Corollary 1.4）。
- **`2512.03305v2`**：通过 $\mathrm{GL}_3$ 自守形式的部分傅里叶展开统一建立 Motohashi 型（Type I）与 Blomer–Khan 型（Type II）谱互反公式，应用于 $\mathrm{GL}_3\times\mathrm{GL}_2$ 一阶矩与 $\mathrm{GL}_2$ 扭四阶/五阶矩。

## 机制（借了什么结构 / 为什么可行）

1. **Cheng Part 3–4 的双层平均引擎**：
   - 行列式二次泊松求和在**已经对迹 $T$ 求完第一次泊松求和**的二维 Hitchin–Steinberg 底 $(T,N)$ 上运作，关键靠光滑权 $G(n/X)\in C_c^\infty$（控制 Sobolev 范数 $\|G\|_{k,1}$）和非线性坐标变换 $(T,N)\mapsto(T,\Delta)$ 把非零对偶频率 $\alpha\neq 0$ 化为二次相位 theta 函数；
   - 非椭圆双曲项并不逐对分析因子分解 $ab=n$，而是经**双曲泊松求和**映射回连续谱除数特征值 $\sigma_{2s}(n;\mu_1,\mu_2)$，再靠**对所有整数 $n<X$ 的 Perron 围道移动**获得幂省。
2. **分裂环面 RTF（$T\backslash\mathrm{PGL}_2/T$）的几何–谱对偶**：
   - 几何大胞天然由 $u+v=1$（等价交比 $t=-v/u\in\mathbb{Q}\setminus\{0,1\}$）参数化，这使它成为真正能直接承载加性方程 $p+q=N$ 的自守迹公式；
   - 但其谱侧展开成环面周期 $\int_{[T]}\varphi\chi\propto L(1/2,\pi\otimes\chi)$，几何侧在任何合法可分解局部检验函数 $f=\bigotimes'_v f_v$ 下只生成**自守/除数移位卷积** $\sum \lambda_f(u)\lambda_g(N-u)$ 或有限域特征和，而不原生生成 $\Lambda(u)\Lambda(N-u)$。

## 对我们的意义（N9 硬攻 N7a 缺口 G1–G4 的精确裁决）

详见 N9 报告，结论分为“几何修复”与“三道不可逾越壁垒”：
1. **局部几何胜利（修复 N7a 椭圆 0% 排除）**：分裂环面 RTF 的大胞参数 $g_{p,N}=\begin{pmatrix}p&-(N-p)\\1&1\end{pmatrix}$ 将全部哥猜对 100% 映入正则开轨道 $t=-q/p\in\mathbb{Q}\setminus\{0,1\}$（$u+v=p/N+q/N=1$），且 $I_{\mathrm{id}}, J_{\mathrm{unip}}$ 在非平方行列式 $p(N-p)$ 上恒零。
2. **壁垒 1（Cheng Part 3 行列式泊松 vs 固定迹 $N$，靶向 G2）**：固定迹 $T=N$ 剥夺了二维 Hitchin–Steinberg 变换的二次相位；更重要的是，哥猜行列式指示权 $\mathbf{1}_{n=p(N-p)}$ 在 $[1,N^2/4]$ 中密度仅 $\Theta(1/(N\log^2 N))$、Sobolev 粗糙度爆炸，连 Cheng Part 4 Conjecture 6.2 的理想误差 $O(X^{1/2+\varepsilon})=O(N^{1+\varepsilon})$ 也仍比哥猜信号 $N/\log^2 N$ 大 $N^\varepsilon(\log N)^2$ 倍。
3. **壁垒 2（Cheng Part 4 双曲项 Weyl 对称＝哥猜反射，靶向 G1）**：在 $\mathrm{GL}_2$ 双曲项中，Weyl 群对换 $(a,b)\leftrightarrow(b,a)$ 在 $(p,N-p)$ 上**精确等同于哥猜反射 $p\leftrightarrow N-p$**。因此一切共轭不变的双曲局部轨道权（含 Theorem 5.4 的 $\sum_{d\mid|N-2p|}\frac{\Lambda(d)}{d}$ 与因子计数 $d(p(N-p))$）在单位权 `rnd` 下方差**严格恒零**（v3.0 定理 B(1)）；且双曲泊松求和依赖除数乘性与全整数 $n<X$ 平均。
4. **壁垒 3（分裂环面 RTF 移位卷积与奇偶失明，靶向 G3–G4）**：
   - Eisenstein 移位卷积 $\sum u(p)d(N-p)$ 在哥猜对集合 $G_N$ 上恒取常数 $d(q)=2$，因此对单位权 `rnd` **精确零方差、零偏差**（$\sigma\equiv 0$）；
   - 尖点移位卷积 $\sum u(p)\tilde{\tau}_{\Delta_{12}}(N-p)$ 与 $\sum u(p)\tilde{a}_{E_{11a}}(N-p)$ 落入 T4 预固定线性族（第 1 档），且所有交比光滑核与无碰撞交比双线性配对 $Q_{\mathrm{RTF}}^{\mathrm{off}}$（及其质量归一商）均被统一零对对手（`rnd`＋四带重优化对手）击穿；
   - 用 Vaughan 分解逼近 $\Lambda$ 送入 RTF，Type I 落入已有死路卡，Type II 撞上 `II_roughP2` 非自守平衡双线性墙——G3/G4 仍属第 3 档硬壁垒。

## 我们的评估与证据等级

- **四篇 2025–2026 原文主定理、式号、轨道积分与特征和**：文献（预印本未审；原文 HTML 全读逐项核对，其中 Yang `[Yan26a]/[Yan26c]` 为已刊论文）。
- **Cheng Part 3 Prop 4.3 变换 Kloosterman 和恒等式、Weyl＝反射零方差定理、Eisenstein $d(N-p)$ 零方差定理、分裂环面大胞 100% 嵌入**：纸面严格＋数值 `assert` 核验（`n9_rtf_nonelliptic_be_check.py`）。

- [N9-BeyondEndoscopy非椭圆双曲项行列式泊松与分裂环面相对迹公式探索-20261206.md](<../notes/methods/N9-BeyondEndoscopy非椭圆双曲项行列式泊松与分裂环面相对迹公式探索.md>)

## 变更

- 2026-12-06：首次建卡（N9 方向拉取 `2508.07167v3`、`2605.20719v1`、`2607.04476v2`、`2512.03305v2` 原文 HTML 精读并验证变换 Kloosterman 和后撰写）。
