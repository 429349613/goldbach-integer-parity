# N9 方向报告：硬攻第 3 档 3 号山头——Beyond Endoscopy 非椭圆双曲项（Cheng Part 4）、行列式二次泊松求和（Cheng Part 3）与分裂环面相对迹公式 $T\backslash\mathrm{PGL}_2/T$（Jacquet–Zagier / Yang 2026）

- **日期**：2026-12-06
- **方向定位**：直击 N7 报告 §1.4 留下的 **第 3 档 3 号山头（缺口 `G1`–`G4`）**——既然单固定偶数 $N$ 哥德巴赫对 $(p,N-p)$ 在 $\mathrm{GL}_2$ 特征多项式编码下 100% 落入**分裂双曲轨道**（$\Delta=(N-2p)^2>0$，0% 椭圆），正面检验三条“绕过椭圆排除”的前沿自守途径能否在单 $N$ 强哥猜破奇偶上打穿缺口：
  1. **Cheng Part 3（`arXiv:2508.07167v3`）**：Hitchin–Steinberg 底上的**行列式二次泊松求和**（靶向 `G2`）；
  2. **Cheng Part 4（`arXiv:2605.20719v1`）**：**非椭圆（双曲 / 幂幺 / 单位）项**与双曲泊松求和（靶向 `G1`）；
  3. **分裂环面相对迹公式 $T\backslash\mathrm{PGL}_2/T$（Jacquet–Zagier / Motohashi / Liyang Yang `arXiv:2607.04476v2` & `2512.03305v2`）**：以交比 $u+v=1$ 将全部哥猜对直接送入大胞主几何轨道，检验其谱侧、交比核与真实 $\mathrm{GL}_2$ 移位卷积能否跨过奇偶墙（靶向 `G1`–`G4`）。
- **核对原文与文献卡**：四篇 2025–2026 原文均已拉取 arXiv HTML 全文至 scratch 目录并逐节核对定理号与算式，详见文献卡 [2026-cheng-beyond-endoscopy-nonelliptic-det-poisson.md](<../../references/2026-cheng-beyond-endoscopy-nonelliptic-det-poisson.md>)。

## 0. 一句话结论、v3.0 三档裁决与 `N7a` 缺口 `G1`–`G4` 终审表

> **核心结论**：**分裂环面相对迹公式 $T\backslash\mathrm{PGL}_2/T$ 确实在几何层面彻底修复了 `N7a` 的“0% 椭圆排除”**——通过大胞交比 $g_{p,N}=\begin{pmatrix}p&-(N-p)\\1&1\end{pmatrix}$ 与 $u+v=\frac{p}{N}+\frac{N-p}{N}=1$，100% 的哥德巴赫对直接落入正则主几何轨道 $t\in\mathbb{Q}\setminus\{0,1\}$。然而，这一几何胜利在进入**算术与谱侧**后连撞三道不可绕过的硬壁垒：
> 1. **壁垒 1（Cheng Part 3 行列式二次泊松 vs 固定迹 $N$）**：行列式泊松求和依赖二维 Hitchin–Steinberg 底 $(T,N)\mapsto(T,\Delta)$ 与光滑权 $G\in C_c^\infty$（Sobolev 范数 $\|G\|_{k,1}$）；固定迹 $T=N$ 剥夺二次相位，且哥猜行列式指示权 $\mathbf{1}_{n=p(N-p)}$ 零频能量溃散至 `0.00%–0.20%`（对比 Cheng 光滑和 `68.4%–70.3%`），连 Part 4 Conjecture 6.2 的理想误差 $O(X^{1/2+\varepsilon})=O(N^{1+\varepsilon})$ 也仍比哥猜信号 $N/\log^2 N$ 大 $N^\varepsilon(\log N)^2$ 倍。
> 2. **壁垒 2（Cheng Part 4 双曲项的 Weyl 对称＝哥猜反射定理）**：在 $\mathrm{GL}_2$ 双曲项中，Weyl 群对换 $(a,b)\leftrightarrow(b,a)$ 在 $(p,N-p)$ 上**精确等同于哥猜反射 $p\leftrightarrow N-p$**；一切共轭不变的双曲轨道权（含 Part 4 Theorem 5.4 的 $\sum_{d\mid|N-2p|}\frac{\Lambda(d)}{d}$ 与分裂因子计数 $d(p(N-p))$）对单位权 `rnd` **严格零方差、零偏差**（$\sigma\equiv 0$，v3.0 定理 B(1)），且双曲泊松求和经连续谱回到除数函数 $\sigma_{2s}(n;\mu_1,\mu_2)$ 与全整数 $n<X$ 平均。
> 3. **壁垒 3（分裂环面 RTF 交比奇偶二分与真实自守移位卷积失明）**：交比核按 Weyl 奇偶分解后，偶部 $K_+(\xi)$ 被 `rnd` 零方差锁死，奇部 $K_-(\xi)$（如 $\log|\xi|$）在 $G_N$ 上恒和为零、被 `del01` 零误差匹配；Eisenstein 移位卷积 $\sum u(p)d(N-p)$ 因在 $G_N$ 上恒取 $d(q)=2$ 同样被 `rnd` **精确零方差锁死**；真实尖点新形式 $\Delta_{12}$（Ramanujan $\tau(n)$）与 $E_{11a}$（权 2 级 11 新形式 $a_{11}(n)$）移位卷积落入 T4 第 1 档，无碰撞交比双线性配对 $Q_{\mathrm{RTF}}^{\mathrm{off}}$ 及其随机质量归一商被 `rnd`（100 种子）与四带重优化零对对手 `reopt_4band_rtf` 全面击穿。

### 0.1 `N7a` 缺口 `G1`–`G4` 逐项攻防终审表

| 缺口编号 | `N7a` 原定义 | N9 攻防结果 | 当前 v3.0 裁决档位 | 精确结论与剩余真实边界 |
|---|---|---|---|---|
| **G1（非椭圆/双曲轨道覆盖）** | `N7a` 中正则椭圆项 $I_{\mathrm{ell}}$ 对哥猜对 0% 可见；需查双曲项 $J_{\mathrm{hyp}}$（Cheng Part 4）或分裂环面 RTF | **几何覆盖已解决，但单 $N$ 算术提取仍死** | **派生物：第 1 档**（线性双曲权/交比核）＋ **第 2 档击穿**（$Q_{\mathrm{RTF}}^{\mathrm{off}}$）；**深层接入：并入 G3/G4（第 3 档）** | Cheng Part 4 的 $I_{\mathrm{id}}, J_{\mathrm{unip}}$ 在非平方 $p(N-p)$ 上恒零；$J_{\mathrm{hyp}}$ 受 Weyl＝反射零方差定理与全整数双曲泊松求和封死；$T\backslash\mathrm{PGL}_2/T$ 虽 100% 命中大胞，但未跨过 G3/G4。 |
| **G2（行列式二次泊松 vs 固定迹）** | 考察 Cheng Part 3 行列式泊松求和能否绕开“固定行列式对迹求和”的方向障碍 | **确证无法在固定迹 $T=N$ 下存活** | **第 1 档（固定迹派生统计量）＋ 第 3 档硬壁垒（指数与光滑度鸿沟）** | Part 3 Theorem 6.19 强依赖 $\|G\|_{k,1}$ 与二维 $(T,N)\mapsto(T,\Delta)$ 变换；固定 $T=N$ 下哥猜指示权零频能量仅 `0.00%–0.20%`、$H^1$ 粗糙度爆炸，且误差门槛 $O(X^{7/8+\varepsilon})\to O(X^{1/2+\varepsilon})$ 全大于哥猜信号 $X^{1/2}/\log^2 X$。 |
| **G3（自守/除数权 $\to$ 素数权 $\Lambda(n)$）** | 在迹公式或 RTF 内原生容纳非自守素数权 $\Lambda(n)$ 而非 $1$ 或 $\lambda_\pi(n)$ | **第 3 档存活硬缺口（实测精确显形）** | **第 3 档（远景硬缺口，非伪证死路）** | 无论 Arthur–Selberg 双曲泊松（产生 $\sigma_{2s}(n)$）还是 Yang 分裂环面 RTF（产生 $\sum \lambda_f(u)\lambda_g(N-u)$ 与有限域 Kummer 特征和），合法可分解检验函数 $f=\bigotimes'_v f_v$ 只输出自守/除数移位卷积；送入实测 $\Delta_{12}, E_{11a}, d$ 均对奇偶完全失明。 |
| **G4（全局加性固定迹＋平衡半素数 `II_roughP2`）** | 跨素位编码 $a+b=N$ 且同步区隔素数与 $N^{1/3}$-粗糙 $P_2$（绕过 Type II 奇偶壁垒） | **第 3 档存活硬缺口（RTF 仅解前半句，未触及后半句）** | **第 3 档（远景硬缺口）** | $T\backslash\mathrm{PGL}_2/T$ 用大胞 $u+v=1$ 优雅解决了前半句（全局加性编码），但对 $\Lambda$ 做 Vaughan 拆解后，Type I 塌缩到已有死路卡，Type II 平衡块直接撞回仓库既有的 `II_roughP2` 准入墙。 |

## 1. 机制解剖一：Cheng Part 3（`arXiv:2508.07167v3`）行列式二次泊松求和与固定迹壁垒

### 1.1 原文引擎与精确算式 `[文献原文全读 + 数值 assert]`
1. **前提**：已经对每个固定行列式 $n$ 完成了**第一次迹变量 $T$ 的泊松求和**（`Che25a` §4），得到 $\Sigma^n(\xi)=I_{\mathrm{ell}}(f^n)+\Sigma^n(\square)=\sum_{\pm,\nu,k,f,\xi}k^{-2}f^{-3}\mathrm{Kl}_{k,f}^S(\xi,\pm nq^\nu)I_{k,f}(\xi,\pm nq^\nu)$。
2. **光滑截断与第二次行列式泊松求和（§3.1, Lemma 3.1）**：引入紧支光滑函数 $G\in C_c^\infty((1/4,5/4))$ 形成 $S_G(X)=\sum_{n\in\mathbb{Z}^S}G(|n^{(q)}|/X)\Sigma^n(\xi)$。因 $\mathrm{Kl}_{k,f}^S(\xi,n)$ 关于 $n$ 以 $kf^2$ 为周期且 $J_{k,f}(X,\xi,\eta,a,b)$ 光滑紧支（Lemma 3.1），对 $n$ 作第二次泊松求和：
   $$S_G(X)=\sum_{k,f\in\mathbb{Z}_{(S)}^{>0}}\frac{1}{k^3 f^5}\sum_{\xi,\alpha\in\mathbb{Z}^S}\widehat{J}_{k,f}(X,\xi,\alpha)\widehat{\mathrm{Kl}}_{k,f}^S(\xi,\alpha).$$
3. **Hitchin–Steinberg 底的关键坐标变换（§3.2 式 (3.1)–(3.2), Remark 3.2）**：在 $\mathfrak{g}\sslash\mathsf{G}\cong\mathfrak{a}\sslash W\cong\mathbf{A}^2$ 上作 Jacobian 为 $1$ 的变量替换
   $$(x,a)\mapsto\left(a,\;\frac{a^2}{4}-x\right),\qquad (y,b)\mapsto\left(b,\;\frac{b^2}{4}-y\right)$$
   （实质将 $(T,N)$ 变换为 $(T,\Delta)$），将 $\widehat{J}_{k,f}$ 积分核的相位化为 $\mathrm{e}\!\left(\frac{-a\xi-a^2\alpha/4+x\alpha}{kf^2}\right)$。
4. **变换 Kloosterman 和（§4 Props 4.1–4.5, Cor 4.4）与独立数值核验**：
   - 当 $\alpha=0$ 时，$\widehat{\mathrm{Kl}}_{k,f}^S(\xi,0)=kf^2\phi(k)$ 当且仅当 $kf^2\mid\xi$ 且 $k=\square$（否则为 $0$），经逆向 $\xi$-泊松与围道移动给出主项（Theorem 5.1）。
   - 当 $\alpha\neq 0$ 时，$\widehat{\mathrm{Kl}}_{k,f}^S(\xi,\alpha)=c_{k,f}(\alpha)\mathrm{e}(-\xi^2/(\alpha kf^2))\mathrm{e}_q(-\xi^2/(\alpha kf^2))$（要求 $\gcd(\alpha,kf^2)\mid\xi$），把 $\xi$-和转化为二次相位 theta 函数，在 §6 给出误差界（**Theorem 6.19**）：
     $$S_G^{\alpha\neq 0}(X)\ll X^{\frac{1}{2}-cN}\|G\|_{N+3,1}+X^{\frac{1}{2}-\frac{K}{2}}\|G\|_{K+3,1}+X^{\frac{1}{2}+c+\varepsilon}\|G\|_{1,1}.$$
   - **独立暴力核验注记 `[数值 assert]`**：我们在脚本 `verify_cheng_part3_transformed_kloosterman()` 中对奇素数 $p\in\{3,5,7\}$、$(u,v)\in\{(1,0),(2,0),(0,1),(1,1)\}$ 共 `287` 组 $(\xi,\alpha)$ 直接暴力累加验证了 Prop 4.3 / Cor 4.4 / Prop 4.5。核验中顺带发现原预印本式 (4.5) 第 3 分支（$v_p(\alpha)=u-1,\,u$ 奇）漏印了 Gauss 和因子 $\kappa(p)p^{u-1/2}$（例如 $p=3,u=1,v=0,\xi=0,\alpha=1$ 时暴力值为 $+3$，补上 $\kappa(3)3^{1/2}=i\sqrt{3}$ 后精确吻合 $+3$）；且 Prop 4.5 上界 $|c_{k,f}(\alpha)|\le k^{3/2}f\sqrt{\gcd(kf^2,\alpha)}$ 在全部 `287` 组算例中严格成立。
5. **去光滑化（§7 Theorems 7.1, 7.17–7.18）与平方项（§8 Lemma 8.2, Prop 8.4, Cor 8.6）**：利用 `Che25b` 的 $1/4$-界 $\Sigma_{\mathrm{temp}}^n(\xi)\ll n^{1/4+\varepsilon}$ 在边界宽 $X^{5/8}$ 上平滑截断 $S(X)$，总误差为 $O(X^{7/8+\varepsilon})$；同时通过 2:1 映射 $(a,b)\mapsto a+b$（$ab=\pm nq^\nu$）将平方项 $\Sigma^n(\square)$ 拆成双曲项 $\gamma_S I_{\mathrm{hyp}}^{\deg=1}(f^n)+\widehat{J}_{\mathrm{hyp}}^S(f^n)$ 加上 $2\vartheta\log|(a-b)^{(q)}|$ 项。

### 1.2 壁垒 1：为什么行列式二次泊松求和在固定迹 $T=N$ 下彻底失效 `[纸面严格 + 数值]`
1. **维数与相位退化**：Part 3 的二次泊松求和必须运行在**已经对迹 $T$ 积分完毕的二维底 $(T,N)$** 上；一旦固定切片 $T=N$，(3.1) 退化为一维平移 $\Delta=N^2-4n$，式 (3.2) 中驱动 $\alpha\neq 0$ theta 泊松相消的二次相位 $\mathrm{e}(-a^2\alpha/(4kf^2))$ 彻底消失。
2. **Sobolev 光滑度爆炸与宽带谱塌缩**：Theorem 6.19 的全部非零频误差正比于高阶 Sobolev 范数 $\|G\|_{N+3,1}$。若将光滑权 $G(n/X)$ 替换为哥猜行列式指示权 $\mathbf{1}_{n=p(N-p)}$，其支集在 $[1,N^2/4]$ 上既不光滑也不模 $kf^2$ 周期。实测（见 §4.3 表 4）：Cheng 光滑行列式和的零频能量占比达 **`68.43%–70.30%`**（前 5 频 `>90.2%`），而固定迹 $T=N$ 顶部 1024 窗的哥猜行列式精确指示权零频能量仅 **`0.00%–0.20%`**，离散 $H^1$ 粗糙度从光滑切片的 `0.00001` 飙升至 `1.50–2.00`（放大逾 $10^5$ 倍）。
3. **量级鸿沟（即便无条件假定 Conjecture 6.2 也差对数平方以上）**：令 $X=N^2/4$，哥猜对总数为 $|G_N|/2\asymp\mathfrak{S}(N)N/(\log N)^2\asymp X^{1/2}/(\log X)^2$。对比 Cheng 系列的误差尺度：
   - Part 3 Theorem 1.1 椭圆误差：$O(X^{7/8+\varepsilon})=O(N^{7/4+\varepsilon})$（比哥猜信号大 $N^{3/4}$）；
   - Part 4 Theorem 5.14 / 5.20 双曲误差：$O(X^{2/3+\varepsilon})=O(N^{4/3+\varepsilon})$（比哥猜信号大 $N^{1/3}$）；
   - 即使达到 Part 4 **Conjecture 6.2** 的极限最优猜想 $O(X^{1/2+\varepsilon})=O(N^{1+\varepsilon})$，仍比哥猜信号 $N/\log^2 N$ 大 $N^\varepsilon(\log N)^2$ 倍。

## 2. 机制解剖二：Cheng Part 4（`arXiv:2605.20719v1`）非椭圆双曲项与 Weyl＝反射零方差定理

### 2.1 原文非椭圆项处理机制 `[文献原文全读]`
Cheng Part 4（`2605.20719v1`，2026-05-20）逐一计算了 Arthur–Selberg 迹公式的全部非椭圆几何项：
1. **单位项与幂幺项（§4.1 Props 4.1–4.2）**：$I_{\mathrm{id}}(f^n)=J_{\mathrm{unip}}(f^n)=0$ 除非 $n=\square$。对任意满足 $N/2\notin\mathbb{P}$ 的哥猜对 $(p,N-p)$，因 $p\neq N-p$ 皆素，行列式 $p(N-p)$ **永不为完全平方**（6 个留出偶数全部 `1425` 对已 `assert` 核验），故 $I_{\mathrm{id}}$ 与 $J_{\mathrm{unip}}$ 对哥猜对**恒为零**。
2. **双曲项的显式因子分解展开（§5.1 Theorems 5.1–5.2, Cor 5.3, Theorem 5.4）**：
   $$I_{\mathrm{hyp}}^{\deg=1}(f^n)=\prod_{i=1}^r(1-q_i^{-1})\sum_{\pm,\nu}\sum_{\substack{a\neq b\in\mathbb{Z}^S\\ab=\pm nq^\nu}}\theta_\infty\begin{pmatrix}a&0\\0&b\end{pmatrix}\theta_q\begin{pmatrix}a&0\\0&b\end{pmatrix},$$
   $$\widehat{J}_{\mathrm{hyp}}^S(f^n)=-\prod_{i=1}^r(1-q_i^{-1})\sum_{\pm,\nu}\sum_{\substack{a\neq b\in\mathbb{Z}^S\\ab=\pm nq^\nu}}\theta_\infty\begin{pmatrix}a&0\\0&b\end{pmatrix}\theta_q\begin{pmatrix}a&0\\0&b\end{pmatrix}\sum_{d\mid(a-b)^{(q)}}\frac{\Lambda(d)}{d}.$$
   其中局部非分歧加权轨道积分由 Theorem 5.2 / Cor 5.3 精确算出，实位轨道测度（Theorem 2.2 式 (2.7)）带有经典因子 $\frac{|ab|^{1/2}}{|a-b|}$。
3. **核心求值手段：双曲泊松求和 $\to$ 连续谱除数函数 $\to$ 全整数 Perron 围道移动（Appendix A Theorem A.2; §5.2–5.5 Theorems 5.14–5.16, 5.20）**：
   - Cheng **并不**直接对因子对 $(a,b)$ 做算术筛分，而是利用测度同构 $Z_+\backslash\mathsf{A}(\mathbb{A})\cong\mathsf{A}(\mathbb{A})^1\times\mathbb{R}_{>0}$（$(a,b)\mapsto a/b$，Lemma A.1）施行**双曲泊松求和**（Theorem A.2, 式 (A.1)），把几何双曲和直接转成连续谱诱导表示的 Mellin 积分（式 (5.7)–(5.9)）。
   - 在非分歧素位，诱导表示迹恰为**扭除数和**（Lemma 3.13, line 1070）：$\prod_{\ell\notin S}\Tr(\Ind_{\mathsf{B}}^{\mathsf{G}}(s,\mu_\ell)(f_\ell^n))=n^{-s}\sum_{d\mid n}d^{2s}\mu_1(d)\mu_2(n/d)$。外层必须对**全部整数 $n<X$** 求和，使之合成为 Dirichlet $L$-函数乘积 $L^S(z+s,\mu_2)L^S(z-s,\mu_1)$ 后再作 Perron 围道移动（误差 $O(X^{2/3+\varepsilon})$）。

### 2.2 壁垒 2：Weyl 对称＝哥猜反射零方差定理 `[纸面严格 + 数值 assert]`

**命题 1（$\mathrm{GL}_2$ 双曲轨道 Weyl 对称＝哥猜反射零方差定理）**：设偶数 $N\ge 6$ 且 $N/2\notin\mathbb{P}$。在 $\mathrm{GL}_2(\mathbb{Q})$ 的正则分裂环面 $\mathsf{A}(\mathbb{Q})_{\mathrm{reg}}$ 上，非平凡 Weyl 元 $w=\begin{pmatrix}0&1\\1&0\end{pmatrix}$ 作用为 $w\mathrm{diag}(a,b)w^{-1}=\mathrm{diag}(b,a)$。当 $(a,b)=(p,N-p)$（$p\in P_N$）时，**Weyl 群对换精确等同于哥猜反射对合 $p\leftrightarrow N-p$**。由于：
- 一切共轭不变局部轨道积分 $\orb(f_v;\mathrm{diag}(a,b))$、$\theta_v(\mathrm{diag}(a,b))$，
- 一切 Arthur 加权/修正双曲轨道积分 $\worb(f_v;\mathrm{diag}(a,b))$（权函数 $\alpha(H_{\mathsf{B}}(wg)+H_{\mathsf{B}}(g))$ 显式 $w$-对称）、$\worb^{\sim},\,\worb^{\wedge}$，
- Cheng Part 4 Theorem 2.2 / 5.1 / 5.4 的具体权函数 $W_{\mathrm{orb}}(p,q)=\frac{\sqrt{pq}}{|p-q|}$、$W_{\mathrm{logratio}}(p,q)=\frac{|\log(p/q)|}{|p-q|}$、$W_{\Lambda}(p,q)=\sum_{d\mid|p-q|}\frac{\Lambda(d)}{d}$，以及
- 分裂因子分解总数 $d(p(N-p))$（因 $\gcd(p,N)=1\implies \gcd(p,N-p)=1$，故 $d(p(N-p))=2d(N-p)$，且在 $G_N$ 上对称恒取 $4$），

皆满足 $c(p)=c(N-p)$（至少在全部 $p\in G_N$ 上成立），由 v3.0 定理 B(1)（`T4Variance.lean`），对任意一次随机定向对手实现 $u_{\mathrm{rnd}}(\varepsilon)$（$\varepsilon\in\{\pm 1\}^{|G_N|/2}$）必有：
$$\sum_{p\in P_N} c(p)\,u_{\mathrm{rnd}}(\varepsilon)(p) \equiv \sum_{p\in P_N} c(p)\,u_0(p) \qquad (\sigma_{\mathrm{unit}}\equiv 0\text{，零偏差且零方差}).$$

## 3. 机制解剖三：分裂环面相对迹公式 $T\backslash\mathrm{PGL}_2/T$（Jacquet–Zagier / Yang 2026）

### 3.1 几何胜利：哥德巴赫对 100% 落入大胞主轨道 `[纸面严格 + 数值 assert]`
$$J_{\mathrm{Spec}}^{\mathrm{Reg},\heartsuit}(f,\mathbf{0},\overline{\omega}) = \frac{1}{2\pi i}\int_{|s|=\varepsilon}\frac{J_{\mathrm{Geo,Small}}^{\mathrm{Reg}}+J_{\mathrm{Geo,Dual}}^{\mathrm{Reg}}}{s}\,ds + \sum_{t\in\mathbb{Q}\setminus\{0,1\}}\prod_v\mathcal{E}_v(t),$$
$$\mathcal{E}_v(t)=\int_{\mathbb{Q}_v^\times}\int_{\mathbb{Q}_v^\times}f_v\!\begin{pmatrix}y_v & x_v^{-1}t\\ x_v y_v & 1\end{pmatrix}\omega_v(y_v)\,d^\times y_v\,d^\times x_v.$$
对任意行列式为 $1$ 的矩阵 $g=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb{Q})$，记 $u=ad,\;v=-bc$，则 $ad-bc=1\iff u+v=1$，其双陪集交比不变量为 $\xi=\frac{bc}{ad}=-\frac{v}{u}$。

**命题 2（哥德巴赫对的 $T\backslash\mathrm{PGL}_2/T$ 大胞嵌入）**：对任意偶数 $N\ge 6$ 与任意哥猜对 $(p,q)$（$p+q=N$），构造矩阵
$$g_{p,N}:=\begin{pmatrix}p & -q \\ 1 & 1\end{pmatrix}\in\mathrm{GL}_2(\mathbb{Q})\quad (\det g_{p,N}=p+q=N\neq 0),$$
其在 $\mathrm{PGL}_2(\mathbb{Q})$ 中左乘 $\mathrm{diag}(p^{-1},1)$ 即化为标准大胞代表元 $\begin{pmatrix}1 & -q/p\\ 1 & 1\end{pmatrix}$，对应
$$u(p)=\frac{p}{N},\qquad v(p)=\frac{N-p}{N}=\frac{q}{N},\qquad u(p)+v(p)=1,$$
交比不变量为 $t(p)=\frac{bc}{ad}=-\frac{q}{p}\in\mathbb{Q}\setminus\{0,1\}$（等价对偶交比 $\xi(p)=-\frac{p}{N-p}=1/t(p)$，且 $1-\xi(p)=\frac{N}{N-p}$）。因此，**全部 100% 的哥德巴赫对精准落入 $T\backslash\mathrm{PGL}_2/T$ 的正则开主轨道**（6 个留出偶数 `1425` 对已逐一 `assert` 验证），彻底消除了 `N7a` 中“椭圆项 0% 覆盖”的几何盲区；同时，双陪集上的 Weyl 转置对合 $g\mapsto wgw$ 映 $t\mapsto 1/t$（$\xi\mapsto 1/\xi$），**再次与哥猜反射 $p\leftrightarrow N-p$ 精确重合**！

### 3.2 壁垒 3：几何胜利为何在谱侧、交比核与移位卷积上全面撞墙 `[纸面严格 + 数值]`

1. **壁垒 3A（交比核的 Weyl 奇偶双重封口，`[纸面严格]`）**：
   任意单变量交比核 $K(\xi)$ 都可唯一分解为 Weyl-偶部 $K_+(\xi)=\frac{1}{2}(K(\xi)+K(1/\xi))$ 与 Weyl-奇部 $K_-(\xi)=\frac{1}{2}(K(\xi)-K(1/\xi))$：
   - **偶部 $K_+(\xi)$**（如 $K_{\mathrm{sym}}(\xi)=\frac{\sqrt{|\xi|}}{1+|\xi|}=\frac{\sqrt{p(N-p)}}{N}$）：满足 $K_+(\xi(p))=K_+(\xi(N-p))$，对单位权 `rnd` **精确零方差、零偏差**（$\sigma\equiv 0$）；
   - **奇部 $K_-(\xi)$**（如 Mellin 核 $K_{\mathrm{Mellin}}(\xi)=\log|\xi|=\log\frac{p}{N-p}$）：满足 $K_-(\xi(p))+K_-(\xi(N-p))=0$，因此**全部哥猜对在 $G_N$ 上的总贡献恒为零**！直接推出删光所有哥猜对的 `del01` 对手与真值**精确零误差重合**（实测 6 个偶数全部零误差，如 `30030` 上 `true = del01 = -667.26`）；
   - **一般非对称核 $K=K_++K_-$**（如类超几何核 $K_F(\xi)=|\xi|^{1/4}(1+|\xi|)^{-1}$）：属预先固定线性统计量，完全落入 Lean `T4Variance.lean` 第 1 档封锁。

2. **壁垒 3B（无碰撞交比双线性配对 $Q_{\mathrm{RTF}}^{\mathrm{off}}$ 落入定理 A(1) 并被四带对手联合击穿，`[Lean底座 + 数值]`）**：
   设 $Q_{\mathrm{RTF}}^{\mathrm{off}}(u)=\sum_{p_1\neq p_2,\,p_1+p_2\neq N}u(p_1)u(p_2)K_{\mathrm{RTF}}(\xi(p_1),\xi(p_2))$（显式排除对角 $p_1=p_2$ 与哥猜碰撞 $p_1+p_2=N$，取局域化交比高斯核 $\exp(-(\log|\xi_1|-\log|\xi_2|)^2/(2\sigma_0^2))\frac{\sqrt{p_1(N-p_1)p_2(N-p_2)}}{N^2}$）。其下标集严格含于无碰撞集 $\mathcal{I}_2(N)$，按 v3.0 定理 A(1)（`Inverse.lean: avg_generic`）严格满足 $\mathbb{E}[Q_{\mathrm{RTF}}^{\mathrm{off}}(u_{\mathrm{rnd}})]=Q_{\mathrm{RTF}}^{\mathrm{off}}(u_0)$（100 种子 `rnd` 实测均值与真值吻合至 5 位小数，$|z|\le 1.31$）。在联合非线性第 2 档检验中，四带重优化零对对手 `reopt_4band_rtf`（严格支于 $P_N\setminus G_N$，$r_u(N)=0$）在 `1024, 2310, 16384` 上**同时精确匹配** $(M_u,L_{\mathrm{Mellin}},L_{E_{11a}},Q_{\mathrm{RTF}}^{\mathrm{off}},Q_{\mathrm{RTF}}^{\mathrm{off}}/M_u^2)$，在 `10002, 30030` 上超越真值（且 `nu_rough_bal`、`del01` 在质量归一商 $Q_{\mathrm{RTF}}^{\mathrm{off}}/M_u^2$ 上亦同步超越真值！）。

3. **壁垒 3C（谱侧与真实自守移位卷积的奇偶失明，`[文献 + 纸面严格 + 数值]`）**：
   - 在 Yang（`2607.04476v2` Theorem A §1.7 与 §10.6 式 (10.23)）中，分裂环面 RTF 的谱侧配对的是环面周期 $\int_{[T]}\varphi\chi\propto L(1/2,\pi\otimes\chi)$（及 $4=2+2$ 扭四阶矩），几何侧任何合法可分解局部检验函数 $f=\bigotimes'_v f_v\in C_c^\infty(\mathrm{PGL}_2(\mathbb{A}))$ 只产生**自守/除数系数的移位卷积** $\sum_{u+v=N}\lambda_f(u)\lambda_g(v)$ 或有限域混合 Kummer 特征和（式 (10.30)），**无法原生生成 $\Lambda(u)\Lambda(v)$**（`G3` 缺口）。
   - **Eisenstein 除数移位卷积 $S_d(u)=\sum_{p\in P_N}u(p)d(N-p)$ 的精确零方差定理 `[纸面严格]`**：对任意 $p\in G_N$，其搭档 $N-p$ 与 $p$ 皆为素数，故 $d(N-p)=2=d(p)$！亦即系数 $d(N-p)$ 限制在 $G_N$ 上**恒等于常数 $2$**，因此对任意随机定向 $u_{\mathrm{rnd}}(\varepsilon)$，无论未归一还是质量归一，均有
     $$S_d(u_{\mathrm{rnd}}(\varepsilon))\equiv S_d(u_0),\qquad \frac{S_d(u_{\mathrm{rnd}}(\varepsilon))}{M_{u_{\mathrm{rnd}}}}\equiv\frac{S_d(u_0)}{M_{u_0}}\qquad (\sigma\equiv 0)!$$
   - **真实尖点新形式移位卷积 $S_{\Delta_{12}}(u)=\sum u(p)\tilde{\tau}(N-p)$ 与 $S_{E_{11a}}(u)=\sum u(p)\tilde{a}_{11}(N-p)$**：由于 $\tilde{\tau}(q),\,\tilde{a}_{11}(q)$ 沿素数按 Sato–Tate 分布振荡且均值趋零，两者既落入 T4 预固定线性第 1 档，又在全部 8 组模型（含 `Af/Ar`）上表现为 $O(\sqrt{|P_N|})$ 随机游走（如 `30030` 上 `Delta_12` 真值 `+9.74`，而 `rnd` 标准差高达 `48.77`、`T4=43.77`、`Af/Ar` 标准差 `59.01/49.79`），对 $r_u(N)$ 完全盲视。
   - **Vaughan 逼近 $\Lambda=\Lambda_{\mathrm{I}}+\Lambda_{\mathrm{II}}$ 送入 RTF 的塌缩**：$\Lambda_{\mathrm{I}}$ 的移位卷积可由 DFI/Jutila/Motohashi/Yang 谱方法处理，但 100% 落入 Type I 水平死路卡（`DEAD-type1-level-up-to-eh.md`）；$\Lambda_{\mathrm{II}}$ 的平衡双线性块要求对任意非自守序列一致控制移位卷积，直接撞回仓库既有 `II_roughP2` 平衡半素数奇偶墙（`G4` 缺口）。

## 4. 扩展留出集实盘数值验证（v3.0 6 偶数 $\times$ 全 8 模型 $\times$ 100 种子） `[数值]`

### 4.1 精确算术与 `assert` 清单（`n9_rtf_nonelliptic_be_check.py`，`14.82s`）
1. **真实 $\mathrm{GL}_2$ 自守系数精确构造与核验（$n\le 30030$）**：用带符号 Kronecker 替换的精确大整数多项式乘法，由 Jacobi 恒等式 $\Delta_{12}=q(\sum(-1)^j(2j+1)q^{j(j+1)/2})^8$ 计算精确整数 Ramanujan $\tau(n)$，由 Euler 五边形数定理计算精确权 2 级 11 新形式 $f_{E_{11a}}=q\prod(1-q^k)^2(1-q^{11k})^2$ 的 $a_{11}(n)$；全部 `assert` 通过已知初值、互素 Hecke 积性、素平方 Hecke 递推（含 $a_{11}(121)=1$ Steinberg 关系）及全部 `3248` 个素数的 Deligne/Hasse 界 $|\tilde{a}(p)|\le 2$。
2. **Cheng Part 3 Prop 4.3 / Prop 4.5 变换 Kloosterman 和暴力核验**：`287` 组算例全部精确通过。
3. **几何嵌入与双曲塌缩核验**：6 个留出偶数 `[1002, 1024, 2310, 10002, 16384, 30030]` 全部 `1425` 对无序（`2850` 对有序）哥猜素数对 100% 满足：① $\Delta=(N-2p)^2>0$ 且 $p(N-p)\neq\square$（$I_{\mathrm{ell}}=I_{\mathrm{id}}=J_{\mathrm{unip}}=0$）；② $T\backslash\mathrm{PGL}_2/T$ 大胞 $t=-q/p\in\mathbb{Q}\setminus\{0,1\}$ 且 $u+v=1$。
4. **零方差定理核验**：`hyp_orb, hyp_logratio, cheng_lam_thm54, hyp_div_pq, xi_sym, conv_d` 全部 6 个统计量在 $6\times 100=600$ 次 `rnd` 抽样中满足 `t4_std_unit < 1e-13` 且偏差 $<10^{-9}$。
5. **无碰撞与零对对手合法性核验**：$Q_{\mathrm{RTF}}^{\mathrm{off}}$ 全部无序对严格满足 $p_1\neq p_2$ 且 $p_1+p_2\neq N$；全部零对对手（`nu, nu_rough, nu_rough_bal, del01, rnd, reopt_4band_rtf`）严格满足 $r_u(N)=0$ 与 $u\ge 0$。

### 4.2 表 1：Cheng Part 4 双曲轨道权与 Eisenstein 除数移位卷积（全 8 模型；`rnd` 100 种子精确零方差）

| $N$ ($\mathfrak{S}_2$) | $\|P_N\| / \|G_N\|$ | $W_{\Lambda,\mathrm{Thm5.4}}$：`true / nu / nrb / del01 / rnd(σ=0) / Af / Ar` | $d(N-p)$（Eisenstein）：`true / nu / nrb / del01 / rnd(σ=0) / Af±sd / Ar±sd` | $W_{\mathrm{orb}}=\frac{\sqrt{pq}}{\|p-q\|}$：`true / nrb / rnd(σ=0)` | 对数权 T4 相对界（$W_\Lambda$ / $d$） |
|---:|---:|---|---|---|---:|
| `1002` (2.66) | 165 / 72 | 132.3 / 117.3 / 130.9 / 72.0 / **132.3±0** / 136.7 / 131.7 | 557 / 598 / 693.6 / 413 / **557±0** / 567±53 / 552±51 | 563.5 / 378.2 / **563.5±0** | 1.32% / 0.71% |
| `1024` (1.32) | 171 / 44 | 135.8 / 116.1 / 135.3 / 91.7 / **135.8±0** / 135.3 / 134.0 | 830 / 704 / 918.0 / 742 / **830±0** / 824±86 / 820±68 | 424.8 / 404.7 / **424.8±0** | 1.32% / 0.50% |
| `2310` (4.69) | 338 / 228 | 220.5 / 143.3 / 222.7 / 72.2 / **220.5±0** / 221.8 / 219.5 | 888 / 856 / 1332.6 / 432 / **888±0** / 893±51 / 886±58 | 1157.2 / 1809.1 / **1157.2±0** | 0.90% / 0.69% |
| `10002` (2.64) | 1226 / 394 | 989.9 / 943.7 / 986.2 / 655.1 / **989.9±0** / 1003.4 / 989.5 | 5197 / 5222 / 5962.2 / 4409 / **5197±0** / 5287±177 / 5188±171 | 6696.8 / 3615.6 / **6696.8±0** | 0.32% / 0.14% |
| `16384` (1.32) | 1899 / 302 | 1493.5 / 1422.9 / 1487.6 / 1179.1 / **1493.5±0** / 1493.4 / 1498.4 | 12830 / 12440 / 13434.0 / 12226 / **12830±0** / 12770±400 / 12889±332 | 10091.7 / 10390.5 / **10091.7±0** | 0.21% / 0.05% |
| `30030` (5.12) | 3242 / 1810 | 2071.9 / 1716.8 / 2070.7 / 912.6 / **2071.9±0** / 2087.2 / 2068.6 | 9583 / 10710 / 13157.5 / 5963 / **9583±0** / 9665±153 / 9576±184 | 17540.4 / 11232.5 / **17540.4±0** | 0.20% / 0.13% |

（注：分裂因子总数 $d(p(N-p))$ 精确等于 $2d(N-p)$，`hyp_logratio` 与 `xi_sym` 同样全部 `rnd σ=0`，对数权 T4 相对界在 `16384/30030` 上仅 `0.09%–0.31%`。）

### 4.3 表 2：非对称交比 Mellin 核与真实 $\mathrm{GL}_2$ 尖点新形式（$\Delta_{12}$ / $E_{11a}$）移位卷积

| $N$ | $L_{\mathrm{Mellin}}=\sum u\log\frac{p}{N-p}$：`true / del01 / nrb / rnd(±sd, T4)` | $S_{\Delta_{12}}=\sum u\tilde{\tau}(N-p)$：`true / nu / nrb / del01 / rnd(±sd, T4) / Af(±sd)` | $S_{E_{11a}}=\sum u\tilde{a}_{11}(N-p)$：`true / nu / nrb / del01 / rnd(±sd, T4) / Ar(±sd)` |
|---:|---|---|---|
| `1002` | `-43.64` / **`-43.64`** / -123.85 / `-41.75±20.88` (T4=22.56) | `+4.94` / +7.10 / -0.50 / -0.96 / **`+3.72±6.63`** (6.88) / `+1.45±10.58` | `+11.13` / -3.58 / +0.07 / -3.30 / **`+10.45±8.47`** (8.59) / `+11.08±8.79` |
| `1024` | `-46.23` / **`-46.23`** / -72.13 / `-44.07±25.36` (T4=23.79) | `+2.83` / +7.39 / +0.95 / +2.50 / **`+3.12±5.84`** (5.71) / `+2.75±8.52` | `+8.98` / +15.34 / +9.13 / +8.11 / **`+8.62±7.68`** (7.36) / `+8.20±8.98` |
| `2310` | `-67.78` / **`-67.78`** / -270.03 / `-67.03±40.32` (T4=40.53) | `+17.15` / -7.32 / -10.55 / -2.88 / **`+16.35±13.51`** (14.57) / `+16.51±19.35` | `+2.87` / -4.46 / -3.71 / -3.09 / **`+6.19±13.20`** (14.73) / `+1.78±16.00` |
| `10002` | `-283.25` / **`-283.25`** / -513.03 / `-281.66±58.07` (T4=56.30) | `+9.04` / +9.99 / -3.55 / +0.11 / **`+10.82±20.34`** (20.47) / `+10.12±28.21` | `+5.93` / +26.02 / +20.57 / +9.86 / **`+6.55±17.52`** (18.67) / `+5.77±27.01` |
| `16384` | `-420.24` / **`-420.24`** / -612.16 / `-412.53±46.89` (T4=52.39) | `-25.87` / -44.42 / -9.38 / -15.92 / **`-24.80±17.55`** (16.90) / `-21.92±27.13` | `+0.77` / +54.50 / +45.47 / +10.94 / **`+1.12±17.38`** (17.39) / `+0.27±29.73` |
| `30030` | `-667.26` / **`-667.26`** / -1847.74 / `-669.11±102.19` (T4=116.09) | `+9.74` / -29.28 / -70.12 / -11.62 / **`+4.59±48.77`** (43.77) / `+13.42±59.01` | `-45.47` / -22.21 / -47.42 / -10.17 / **`-40.87±42.32`** (42.12) / `-60.43±58.72` |

### 4.4 表 3：无碰撞交比双线性配对 $Q_{\mathrm{RTF}}^{\mathrm{off}}$（原值＋随机总质量归一 $Q/M_u^2$）与四带重优化对手

| $N$ | 无序对数（$z_{\mathrm{rnd}}$） | 未归一 $Q_{\mathrm{RTF}}^{\mathrm{off}}$：`true / nrb / del01 / rnd(±sd) / Af / Ar / reopt` | 质量归一 $Q_{\mathrm{RTF}}^{\mathrm{off}}/M_u^2$：`true / nrb / del01 / rnd(±sd) / Af / Ar / reopt` | `reopt_4band_rtf` 五量联合 |
|---:|---:|---|---|:-:|
| `1002` | 277 (-0.17) | 60.32 / 44.49 / 15.82 / **60.26±2.98** / 62.25 / 61.47 / 50.07 | 0.00222 / 0.00163 / 0.00183 / **0.00221±0.00011** / 0.00216 / 0.00225 / 0.00184 | `rnd` 精确覆盖 |
| `1024` | 292 (+0.12) | 63.84 / 67.23 / 37.85 / **63.86±1.59** / 63.24 / 62.10 / **63.84** | 0.00218 / 0.00230 / 0.00235 / **0.00218±0.00005** / 0.00217 / 0.00216 / **0.00218** | **精确命中** |
| `2310` | 1327 (-0.39) | 303.59 / 331.86 / 33.95 / **303.14±11.53** / 304.78 / 298.10 / **303.59** | 0.00266 / 0.00290 / 0.00281 / **0.00265±0.00010** / 0.00262 / 0.00262 / **0.00266** | **精确命中** |
| `10002` | 18368 (-1.31) | 4282.4 / 4556.0 / 2040.6 / **4279.9±18.7** / 4361.4 / 4257.4 / **4385.0** | 0.00285 / 0.00303 / 0.00295 / **0.00285±0.00001** / 0.00283 / 0.00284 / **0.00292** | 超越真值 |
| `16384` | 44665 (-0.14) | 10432.4 / 10843.9 / 7529.1 / **10432.1±17.4** / 10408.5 / 10443.1 / **10432.4** | 0.00289 / 0.00301 / 0.00295 / **0.00289±0.00000** / 0.00289 / 0.00288 / **0.00289** | **精确命中** |
| `30030` | 132942 (-0.61) | 31193.4 / 34071.9 / 6436.9 / **31187.6±95.3** / 31600.0 / 31077.2 / **33530.3** | 0.00297 / 0.00324 / 0.00314 / **0.00297±0.00001** / 0.00296 / 0.00297 / **0.00319** | 超越真值 |

**关键洞察**：在 `30030` 上，`del01` 的未归一 $Q_{\mathrm{RTF}}^{\mathrm{off}}$ 跌至 `6436.9`（仅因删去 55.8% 质量），但做随机总质量归一 $Q/M_u^2$ 后立刻跳升至 `0.00314 > 0.00297`（高于真值！），与 `nu_rough_bal`（`0.00324`）、`reopt_4band_rtf`（`0.00319`）和 `rnd`（`0.00297±0.00001`）四重围死。

### 4.5 表 4：Cheng Part 3 行列式侧 DFT 零频能量与离散 $H^1$ 粗糙度对比

| $N$ | Cheng Part 3 光滑行列式和：$\alpha=0$ 能量（前 5 频 / $H^1$ 粗糙度） | 固定迹椭圆光滑切片：$\alpha=0$ 能量（$H^1$） | 固定迹哥猜分箱（1024 箱）：$\alpha=0$ 能量（$H^1$） | 固定迹哥猜顶部 1024 精确窗：$\alpha=0$ 能量（$H^1$ / 对数） |
|---:|---:|---:|---:|---:|
| `1002` | **68.43%** (90.76% / 0.316) | 73.98% (0.00001) | 3.52% (1.861) | **0.20%** (2.000 / 2) |
| `1024` | **68.48%** (90.76% / 0.317) | 73.98% (0.00001) | 2.15% (1.955) | **0.10%** (2.000 / 1) |
| `2310` | **69.73%** (90.62% / 0.321) | 73.98% (0.00001) | 10.40% (1.656) | **0.20%** (1.500 / 2) |
| `10002` | **70.30%** (90.37% / 0.327) | 73.98% (0.00001) | 14.30% (1.457) | **0.20%** (2.000 / 2) |
| `16384` | **70.30%** (90.30% / 0.329) | 73.98% (0.00001) | 12.04% (1.395) | **0.00%** (0.000 / 0) |
| `30030` | **70.27%** (90.24% / 0.331) | 73.98% (0.00001) | 29.10% (0.580) | **0.10%** (2.000 / 1) |

## 5. v3.0 停线归档与四道风险检查点自审

### 5.1 停线标准归档
1. **统一零对对手封口**：
   - 一切 $\mathrm{GL}_2$ 双曲轨道线性权（含 Cheng Part 4 Theorem 5.4 的 $\sum_{d\mid|N-2p|}\frac{\Lambda(d)}{d}$ 与分裂因子数 $d(p(N-p))$）、一切 Weyl-偶交比核、以及 Eisenstein 移位卷积 $\sum u(p)d(N-p)$ → 由 **Lean 已核验随机定向 `rnd`** 精确零方差（$\sigma\equiv 0$）封死；
   - 一切 Weyl-奇交比核（如 $\log|\xi|$）→ 在 $G_N$ 上恒和为零，被 **`del01`** 精确零误差封死，且与非对称核、真实尖点新形式移位卷积（$\Delta_{12}, E_{11a}$）同落 **T4 第 1 档**；
   - 无碰撞交比双线性配对 $Q_{\mathrm{RTF}}^{\mathrm{off}}$ 及其随机质量归一商 $Q_{\mathrm{RTF}}^{\mathrm{off}}/M_u^2$ 与线性约束联合 → 被 `rnd`（100 种子）、`nu_rough_bal` 及四带重优化零对对手 **`reopt_4band_rtf`** 联合击穿。
2. **第 3 档存活硬缺口与重开门槛**：
   - `G1` 的几何覆盖盲区已由分裂环面 RTF 闭环，`G2` 的固定迹行列式泊松已确证因维数退化、Sobolev 爆炸与 $X^{1/2+\varepsilon}\gg X^{1/2}/\log^2 X$ 量级鸿沟而不可用；
   - 真正存活于第 3 档的硬缺口收束为 **`G3`＋`G4` 合体**：如何在分裂环面 RTF $T\backslash\mathrm{PGL}_2/T$（或更高秩球面簇 RTF）中，不依赖先光滑化/Vaughan 拆解，直接为非自守素数权 $\Lambda(n)$ 或平衡粗糙半素数 `II_roughP2` 构造非因子化跨素位检验核，并给出优于 $O(N/\log^2 N)$ 的非对称（打破 Weyl 反射 $t\leftrightarrow 1/t$）谱估计。

### 5.2 四道风险检查点自审
- **检查点 1（随机定向族）**：精确区分了 Weyl-偶零方差族（第 1 档定理 B(1)）、Weyl-奇 `del01` 零偏族＋T4 线性族（第 1 档）、以及联合非线性二次＋归一化商（按第 2 档做四带重优化联合击穿）。
- **检查点 2（$H=0$ 循环与对角泄漏）**：在 $Q_{\mathrm{RTF}}^{\mathrm{off}}$ 中显式 `assert` 排除 $p_1=p_2$ 与 $p_1+p_2=N$，并同时给出未归一与 $M_u^2$ 归一结果（显式揭穿 `del01` 未归一假象）。
- **检查点 3（局部 $Q$-截断）**：Cheng Part 4 权 $\sum_{d\mid|N-2p|}\frac{\Lambda(d)}{d}$ 与自守系数 $d(N-p),\,\tilde{\tau}(N-p),\,\tilde{a}_{11}(N-p)$ 均按完整整数精确计算，不涉及 $Q$-截断误用。
- **检查点 4（素支撑准入与 $\nu$ 满足性）**：所有第 1 档/第 2 档停线均仅依托无条件成立的 `rnd`、`del01` 与 `reopt_4band_rtf`，不假定 $\nu$ 自动满足移位素数 Chowla。
