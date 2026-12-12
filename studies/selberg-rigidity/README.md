# 整数 Beurling 积在精确函数方程约束下的刚性

**纸面推导。** 对一个固定的、生成元不重复的整数 Beurling 积，若有 Selberg 型精确函数方程和下述 L1 比值条件，且生成元都是普通素数幂，那么这个积只能是 ζ。**次数、导子不限，不用自守性、Rankin–Selberg 或 Selberg 正交性猜想。** 甚至允许有混合合数生成元，只要这些生成元的平方根倒数和收敛。任意混合生成元的扩展类没有排除。结论是识破一类假系统，不是哥猜证明。

## 1. 对象与量词

令 $\mathcal P$ 为通常素数集，$S\subset\{2,3,\ldots\}$ 是固定集合、不是多重集；$Z=\prod_{g\in S}(1-g^{-s})^{-1}$。令 $D=\mathcal P\setminus S$，$A=S\setminus\mathcal P$，$M=\{g\in A:g\text{ 含有至少两种不同素因子}\}$。同一普通素数的所有不同次幂均可同时入 $S$。假定 $Z\in\mathcal S^\sharp$：Dirichlet 级数、Selberg 型有限阶亚纯延拓和关于 $1/2$ 的标准 Gamma 因子函数方程；特别是只有 1 处可有极点。这里的 Dirichlet 系数是分解数，不必二值。

**L1 条件**：$E=Z/\zeta$ 在整个开半平面 $\Re s>1/2$ 全纯且无零（包括在 $s=1$ 消去简单极点之后）。这既不是 RH，也不是裸 FE 的推论。

**定理 F1.** 在这些假设下，若 $\sum_{g\in M}g^{-1/2}<\infty$，则 $Z=\zeta$ 且 $S=\mathcal P$。普通 Selberg Euler 支撑是 $M=\varnothing$ 的特例：若 $g\in M$，则 $\log Z$ 在 $n=g$ 处的系数至少为 1（没有负抵消），违反普通素数幂支撑。无需假定局部倒数是有理函数。

### 步骤 I：删素积的正性延拓

写 $Z_J=\prod_{j\in J}(1-j^{-s})^{-1}$，则 $E=Z_A/Z_D$ 于 $\Re s>1$。$Z_A$ 在 $\Re s>1/2$ 绝收无零：普通素幂 $p^j,\ j\ge2$ 的和以 $\sum_p p^{-2\sigma}/(1-p^{-\sigma})$ 控制，混合部分由假设控制。故 $Z_D=Z_A/E$ 延拓到整个右半平面 $\Re s>1/2$。其 Dirichlet 系数非负；Landau 正系数定理迫使其收敛横坐标不超过 $1/2$。特别地 $\sum_{p\in D}p^{-\sigma}<\infty$ 对每个 $\sigma>1/2$ 成立。此处只用 Landau 的实轴结论：若有限收敛横坐标是 $\beta$，级数不能在实点 $\beta$ 全纯；可在 $\beta$ 右侧贴近处展开 Taylor 级数，导数带来的非负系数允许 Tonelli 逐项求和，若在 $\beta$ 有解析邻域即把收敛推进到其左侧，矛盾。

**可将复半平面的假设降到实轴。** 在 F1 的薄混合假设下，若只知 Z 在 1 确有简单极点，并且在实区间 (1/2,1) 无零点，仍可应用步骤 I：ζ 在此实区间不为零，Z_A 已在整个右半平面绝收，因此 Z_A/E 在每个实点 σ>1/2 有解析邻域。Landau 只需实点邻域，遂得 Z_D 在整个 σ>1/2 绝收。反过来 E=Z_A/Z_D 在整个半平面非零全纯，恢复完整 L1 前提。注意“有简单极点”的假设单独不排除区间内的实零点；不能无条件丢掉这项。

### 步骤 II：把带符号零点阶变成非负测度的极限

记 $B=\{p:p^2\in S\}$，$\overline B=\mathcal P\setminus B$，在 $\sigma>1/2$ 定义非负系数的 Dirichlet 级数
$$
 H(s)=\sum_{p\in D}(\log p)p^{-s}+2\sum_{p\in\overline B}(\log p)p^{-2s}.
$$
**平方项必须取补集。** 取对数导数有
$$
 H(s)=\frac{E'}{E}(s)-2\frac{\zeta'}{\zeta}(2s)+R(s)+L_M(s),\qquad
 L_M(s)=\sum_{g\in M}\sum_{k\ge1}(\log g)g^{-ks}.
$$
符号核对：$E'/E$ 中删素首项为正，新增平方首项为负，其余新增项也为负。$R$ 在 $\Re s>1/3$ 全纯：删素的 $k\ge2$ 由步骤 I 在 $2\sigma>1/2$ 控制；普通新增 $p^j$ 中 $jk\ge3$ 的尾在 $3\sigma>1$ 控制（几何和可吸收因子 $j$ 或除数重数）；$-2\zeta'/\zeta(2s)$ 去首项的尾在 $4\sigma>1$ 绝收。混合项并不宣称跨线全纯，但
$$
 \sup_t \epsilon |L_M(1/2+\epsilon+it)|\longrightarrow 0
$$
由控制收敛：$\epsilon\log g\,g^{-\epsilon}\le1/e$，分母几何因子一致有界，支配函数为可和的常数倍 $g^{-1/2}$。

因此对每个实 $t$，
$$
 c(t)=\lim_{\epsilon\downarrow0}\epsilon H(1/2+\epsilon+it)
     =\operatorname{ord}_{1/2+it} E+\mathbf1_{t=0}.
$$
用到 ζ 在 $1+i\mathbb R$ 无零且在 1 有一个简单极点；这里对 $\zeta'/\zeta(2s)$ 的留数要计链式因子 2。若 $t=0$，$\zeta(1/2)\ne0$，故 $c(0)=1+\operatorname{ord}_{1/2}Z\ge1$。

对任意有限实频率与复系数，矩阵 $c(t_j-t_k)$ 半正定：其二次型是非负系数测度 $\epsilon\sum_n h(n)n^{-1/2-\epsilon}\delta_{\log n}$ 对 $|\sum_j u_j e^{-it_j x}|^2$ 积分的极限，其中 $H=\sum h(n)n^{-s}$。不要求测度有全局弱极限，也不要求 $c$ 连续。

### 步骤 III：Bessel 限制单位高度内的净除子

亚纯性保证存在 $\delta>0$，$0<|t|<\delta$ 时 $c(t)=0$。在任意长度小于 $\delta$ 的区间，任取不同的 $t_1,\dots,t_k$。它们的 Gram 矩阵是 $c(0)I$。在同一 Gram 矩阵中加入频率 0 后取 Schur 补（或 Bessel 不等式），得
$$
 \sum_{j=1}^k |c(t_j)|^2\le c(0)^2.
$$
即便其中一个 $t_j=0$，重复向量不影响半正定性。由于 $t\ne0$ 时 $c(t)$ 是**带符号整数重数**，$|c(t)|\le |c(t)|^2$。覆盖高度 $0<t\le T$ 得到中心线上的商的**绝对**净除子总质量为 $O_Z(T+1)$。这不是分别限制 $Z$ 或 ζ 的零点；两者同点同重的零点完全消去。

### 步骤 IV：次数比较与恢复生成元

在 $\Re s>1/2$，完成商为 $E$ 乘以不消失的指数与 Gamma 因子之比；该半平面 Gamma 参数实部严格正。完成商因此无除子；两条 FE 相除并反射到 $\Re s<1/2$，那里也没有净除子。故计数 $N_Z^+(T)-N_\zeta^+(T)$（完成函数非平凡零点，含重数）只能来自步骤 III 的中心线净差。去除完成函数极点的公共多项式因子至多改有界项。由 [Smajlović, JNT 130 (2010), 条件 (v′) 与 Lemma 5.1](https://oerior.uniud.it/wp-content/uploads/2018/12/Smajlovic2010.pdf)，此差是
$$
 (d_Z-1)T\log T/(2\pi)+O_Z(T).
$$
她使用的是带绝收 Euler **和**的扩展类；本题 $-Z'/Z=\sum_{g,k}(\log g)g^{-ks}$ 在 $\sigma>1$ 绝收，混合生成元也满足，并未暗用普通 Euler 乘积。因此 $d_Z=1$。

最后由 [Booker, Theorem 1.7](https://arxiv.org/pdf/1308.3067) 得 $Z=L(s+i\tau,\chi)$（本原角色）。对应正 L-datum 的条件可作如下检查。$\log Z$ 的系数 $0\le b(n)\le\sum_{k\le\log_2 n}1/k$，故 $f(n)=b(n)\log n/\sqrt n$ 满足 A1；标准 Gamma 因子、有限阶及从对数导数绝收线移线给 A2–A4。完成函数只有有限个极点，故是正 datum。$s=1$ 的简单极点迫使 $\chi$ 平凡且 $\tau=0$。取最小的不同生成元，$\log Z$ 与 $\log\zeta$ 在此整数的系数必相差 1，故 $Z=\zeta$ 强制 $S=\mathcal P$。若仅考虑普通素幂系统，也可直接使用普通 Selberg 类的一次分类：其乘法系数 $a(p^j)$ 被分拆数控制，给 $a(n)\ll_\epsilon n^\epsilon$。

## 2. 不假设整半平面比值时：真富目标仍可排除

**定理 F2.** 只假设 $Z$ 在 1 有简单极点，而且 $A(x)=O(x^\theta)$ 对某个 $\theta<1$；此段不需要 FE、次数或 L1。则存在依赖该固定系统的 $\eta>0$，使 $D(x)=O_Z(x^{1-\eta})$。因为 $Z_A$ 在 1 邻域全纯无零，$Z_D=Z_A\zeta/Z$ 也在 1 邻域全纯无零。Landau 与 $\sigma_c(Z_D)\le1$ 迫使 $\sigma_c(Z_D)<1$。取收敛的实横坐标 $1-\eta>0$ 即得计数界。普通素幂新增自动满足前提（任取 $1/2<\theta<1$）；若 $\sigma_c(Z_D)=\beta>1/2$ 且只有普通新增幂，则 $\beta$ 必是 $Z$ 的实零：否则 $\zeta$ 和 $Z_A$ 在实点 $\beta<1$ 都非零全纯，$Z_D$ 在那里也全纯，与 Landau 矛盾。

因此 $r_S(N)\ge r_{\mathcal P}(N)-2D(N)$ 排除无穷多个固定尺度常数下 $r_{\mathcal P}(N)\gg N/\log^2 N$ 的目标被清零。不假定所有偶数都富，不给一切偶数下界。若一般混合系统能删除无限个真富点，新增集必须没有任何固定的 $x^{1-\eta}$ 计数上界。F2 不把 $Z$ 本身钉成 ζ。

**另一单侧判据 F3.** 若已知 $Z\in\mathcal S^\sharp$，在 1 至多有简单极点，且只知 $\sum_{p\in D}p^{-1/2}<\infty$，则也有 $S=\mathcal P$，不要求 $M$ 稀疏或 L1。此时 $Z_D$ 在实轴至 $1/2$ 保持有界；$Z_A=Z_D\,Z/\zeta$ 在实区间 $(1/2,\infty)$ 的每个点均可解析延拓（ζ 在实区间 $(0,1)$ 不为零，1 处商可去）。Landau 排除 $Z_A$ 在该区间有实际收敛边界；从右侧趋 $1/2$ 时该乘积有界，故 $\sum_{g\in A}g^{-1/2}<\infty$。此时两侧差异均方根可和，可直接用同一 Booker 论文 Theorem 1.6(ii) 于差 datum 得 $Z=\zeta$；条件正是 $\sum |\Delta b(n)|/\sqrt n<\infty$，可逐生成元几何求和。**只假设新增稀疏不能直接把该论证倒过来**：$1/E$ 可能有实极点。

## 3. 适用范围及有限验证

对不稀疏的混合合数，例如自由候选池中允许全部 $2p$，$\sum(2p)^{-1/2}$ 发散，其 Abel 对数导数不能在中心忽略。此乃说明证明**不能移用**，不声称这组 $2p$ 制作了一个满足 FE 的反例。重复生成元可使素数处的首系数超出 0/1，也不覆盖。

复算命令（本目录）：`python -B verify.py`。程序核对了 12 组删素／增素幂／混合生成元模型，逐项归一到 log(n) 的 98,292 个有理系数恒等式；另用两个不同晶格的正定函数测试 17,266 个窗口，最大平方留数质量 4，与 c(0)² 一致。此测试不能验证函数方程、零点分布或归类定理。
