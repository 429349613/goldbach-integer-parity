# 算术张量几何秩 Frobenius 盲区、函数域迹整数障碍与孪生超半级迁移断层

2026-12-25 · 作者：`lXiaoSel1` · 独立离线复算脚本：[check_dual_pincer_and_atg_barriers.py](../tools/spectral/check_dual_pincer_and_atg_barriers.py)

本反例卡系统封堵三类经常被寄予厚望的跨领域移植捷径：（1）算术张量几何（ATG）秩–Frobenius 界与二进剪切；（2）函数域扩域迹公式直接整数化；（3）将孪生素数（固定移位 $a=\pm 2$）上的超平方根分布引擎直接搬运至指定大偶数强哥德巴赫（移动大余类 $a=N$）。三项结论均为**排除特定方法类的严格定理**，不否定强哥猜母题。

---

## 一、算术张量几何（ATG）三道定理级封顶墙

对固定偶数 $N$ 反射矩阵（主对角放带号目标项 $A_{ii}=d_i$，例如 $d_i=f(i)g(N-i)$，非对角元允许任意设计），以下三条初等但不可逾越的线性代数定理彻底封死“靠低秩/Frobenius 范数或二进剪切捕捉奇偶符号抵消”的路径：

1. **秩–Frobenius 界对符号抵消 100% 失明（精确恒等式）**：对任意实对角向量 $d=(d_1,\dots,d_m)\in\mathbb R^m$，记 $D=\operatorname{diag}(\operatorname{sgn}(d_1),\dots,\operatorname{sgn}(d_m))$。对任意满足 $A_{ii}=d_i$ 的矩阵 $A\in\mathbb R^{m\times m}$，由核范数–Frobenius 不等式与 $\|D\|_{\mathrm{op}}\le 1$ 恒有：
   $$\sum_{i=1}^m |d_i| = \operatorname{tr}(D A) \le \|A\|_* \le \sqrt{\operatorname{rank}(A)}\,\|A\|_F.$$
   另一方面，取秩 1 矩阵 $A_{ij}=\operatorname{sgn}(d_i)\sqrt{|d_i d_j|}$ 精确满足 $A_{ii}=d_i$、$\operatorname{rank}(A)=1$ 且 $\|A\|_F=\sum_{i=1}^m|d_i|$！因此精确成立：
   $$\inf_{A_{ii}=d_i} \sqrt{\operatorname{rank}(A)}\,\|A\|_F = \sum_{i=1}^m |d_i|.$$
   推论：哪怕允许完全自由地设计非对角项甚至张量升幂 $A^{\otimes b}$（仍为 $(\sum|d_i|)^b$），只要两端可分别读出 $\Omega\bmod 2$，任何形如 $\sqrt{\operatorname{rank}(A)}\|A\|_F$ 的上界**在数学上永远无法优于绝对值之和 $\sum|d_i|$**，对奇偶符号抵消 100% 失明。
2. **二进剪切平均的等距不变性**：在固定加性关系（如 $m+n=N$ 或 $n+2$）下，均匀剪切变换平均满足 $\mathbb E_M\langle A^M, B^M\rangle = \langle A, B\rangle + s\sum_v\sum_{g\ne h}\overline A_{vg}\overline B_{vh}$；去均值后算子范数恒为 $1$（等距映射），Cauchy–Schwarz 仍全额支付原对角线。
3. **Ramanujan 升模矩阵全信号离对角**：对双粗糙支撑构造的升模矩阵 $(w_q w_r\sum A K_q K_r)=C_A w w^\top$，几乎全部主信号落在非对角位置，剔除对角不能缩减核心余项。

---

## 二、函数域扩域迹界 $(X/d)^s$ 在整数环上的无条件否决（零 GRH）

在有限域 $\mathbb F_q[T]$ 中，可通过全部扩域次数 $s\ge 1$ 的根覆盖/单位群上同调迹公式，利用极点半径导出一致幂省。然而在整数环 $\mathbb Z$ 上，如下**无条件障碍引理（不依赖 GRH）**证明同型全扩域迹界严格为假：

**定理（Baire 纲 + Mellin 极点障碍）**：固定奇素模 $d$ 与实区间 $d^{1/0.505} < X < d^{1/0.502}$。存在非负光滑紧支函数 $w\in C_c^\infty(0,\infty)$ 及互异既约类 $a,b\bmod d$，使一致界
$$\left|\sum_{n\ge 1}\Lambda(n)\,w\!\left(\frac{n}{X^s}\right)\bigl(\mathbf 1_{n\equiv a\,(d)}-\mathbf 1_{n\equiv b\,(d)}\bigr)\right| \le C_{X,d,a,b,w}\left(\frac{X}{d}\right)^s \qquad (\forall\, s\ge 1)$$
**严格不成立**。

**证明纲要**：若对开区间 $(d^{1/0.505}, d^{1/0.502})$ 内每一点 $X$ 均成立，按有理常数阈值 $C_k$ 分层并用 Baire 纲定理，必存在非空闭子区间 $[A,B]$ 与一致常数 $C$ 使该界对所有 $X\in[A,B]$ 与全部 $s\ge 1$ 成立。当 $s$ 充分大时 $[A^s, B^s]$ 彼此重叠覆盖全部充分大实数 $Y\ge Y_0$，于是对所有大 $Y$ 均有 $|\sum\Lambda(n)w(n/Y)(\mathbf 1_{a}-\mathbf 1_b)| \ll Y^{1-1/\log_d X}\le Y^{0.498}$。选定非主特征 $\chi\bmod d$ 的任一非平凡零点 $\rho$（因函数方程必有 $\Re\rho \ge 1/2$）并取 $w$ 使 Mellin 变换 $\widetilde w(\rho)\ne 0$，由分部积分与 Mellin 逆变换推出 $-\frac{L'}{L}(z,\chi)\widetilde w(z)$ 在 $\Re z > 0.498$ 上全纯，与 $\Re\rho\ge 1/2$ 处存在极点正面矛盾。$\square$

同理，特征二多项式环 $\mathbb F_2[T]$ 中的 $F=F_0^2+TF_1^2,\ F'=F_1^2$ 导数恒等式在整数环无对应物（特征二中 $+2=0$，二进制映整数把不可约多项式 $T^4+T^3+1$ 映为合数 $25$）。

---

## 三、孪生素数（$a=\pm 2$）向指定大偶数强哥猜（$a=N$）的四维迁移断层

在跨项目复用孪生素数结果时，必须严格区分**仅孪生（`TP-ONLY`）**与**可严迁强哥猜（`STRICT-TRANSFER`）**，核查四项不可免费跨越的结构分歧：

1. **奇异级数随 $N$ 波动**：孪生常数 $\mathfrak S_2$ 固定，强哥猜 $\mathfrak S(N)=\mathfrak S_2\prod_{p\mid N, p>2}\frac{p-1}{p-2}$ 可波动至 $\asymp \log\log N$；
2. **公因子与互素断裂**：孪生奇数自动 $(n,n+2)=1$；强哥猜中任意奇素 $p\mid N$ 满足 $p\mid x \iff p\mid(N-x)$，联合上筛须显式处理 $p\mid(U,N)$（见[未锁平方宽度界专题](../studies/20261225-lXiaoSel1-五次根两正权拆项门槛真素证伪与未锁平方宽度界/README.md)命题 A）；
3. **固定余类 $a=\pm 2$ 变为移动大余类 $a=N$ 与反射几何破坏**：
   - **默认失效的 `TP-ONLY` 引擎**：一切依赖固定（或极慢增长）移位 $a=\pm 2$ 的超平方根分布定理——包括 BFI III、Maynard I（`2006.06572v2`）、Pascadi（`2505.00653v2` Thm 1.3(i) 与 `2611.34917v1` Cor 4.10/Thm 4.7）、小参数 $\vartheta$ 的 Bettin–Chandee Thm 1、Hughes（`2612.15815v1` Thm 12/36）及固定仿射截距的 `openai/math` Family `007`——在 $p\equiv N\pmod q$（$a=N\asymp X$）下 Kloosterman 相位分子出现大参数 $kN/2$、截距随 $N$ 增长，**未经移动 $N$ 版本重证一律不可直接搬运**！
   - **乘性相关在强哥猜上严格更难**：平移相关 $\sum g_1(n)g_2(n+2)$ 在扩张 $n\mapsto pn$ 下保留平移结构，而反射相关 $\sum g_1(n)g_2(N-n)$ 变为 $p(N-n)=pN-pn$，彻底摧毁平移不变性与熵减法前提；且圆法核 $|S(\alpha)|^2\ge 0$ 退化为非正定高频振荡 $S(\alpha)^2 e(-N\alpha)$；
   - **反例分离**：已存在无限粗糙集对 $(A_0, A_1)$ 在一切偶数 $s$ 上一致保持相同的哥德巴赫型反射渐近 $R_i(s)=T_X(s)\mathfrak S(s)+O_C(X/L^C)$，却将移位 2 彻底分离（$0$ vs 完整主项），证明反射渐近与固定移位 2 无廉价等价桥。
4. **量词强度跃迁**：孪生只需沿无界子列 $\limsup B_X > 0$，强哥猜要求全体充分大偶数 $\liminf_{N\to\infty} R(N) > 0$（不容许稀疏例外集）。

### 合法可严迁工具边界（对照留存）
- **可直接迁至强哥猜（补 $\mathfrak S(N)$、$(d,N)=1$ 与 $\liminf$）**：经典 BV 级桥接（如未锁平方宽度界、潘承洞固定偶数修复、纯合数消素模恒等式 $B_N=2-\log 2-W_N+G_N+o(1)$）、真素双轴高导子乘性大筛（$(f,N)=1,\ D\le\sqrt N/L^{2+\delta}$）、整轴模双曲线矩形（$(N,d)=1$）、以及单模 $p\parallel q,\ p\nmid N$ 的高高阶 Gauss 核算子（须另拆 $g=(q,N)$ 退化支）。
- **必须先补移动 $N$ 色散引擎方可使用**：一切利用三槽装箱突破 $1/2$ 水平的无奇偶筛法工具（如针对 `PARITY-FREE` 平衡半素数或三因子上界），组合装箱引理本身可迁，但底层分布输入绝不能套用固定 $+2$ 版 Pascadi 定理。
