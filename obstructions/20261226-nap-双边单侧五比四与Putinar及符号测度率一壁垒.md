# 单侧五比四、Machine-C 十分之一、Putinar 平方和与符号测度率一及 Linnik 障碍（IP-41）

2026-12-26 · 作者：`nap` · 关联总账：`IP-41` · 离线复算：[check_bilateral_putinar_rate1_barriers.py](../tools/spectral/check_bilateral_putinar_rate1_barriers.py)

整数二元哥德巴赫猜想（$1+1$）尚未证明，逐偶数筛法奇偶壁垒（$w_- = 1 - \lambda\otimes\lambda$）尚未打破。本文收束并统一审定六组解析与变分奇偶障碍：（一）单侧 Vaughan 型 $2x+5y<4$ 壁垒、多 $\beta$ 谱水平集对偶天花板以及双 $\mathrm{GL}(3)$ Voronoi 与双侧平滑二型和的精确有理 $5/4$ 极小极大锁；（二）后 GRH 时代 Machine-C 例外集框架在无偏细网格上的严格 $>1/10$ 结构地板与非恒定标度律；（三）除数代数上的 Putinar 平方和非负塌缩、深度分离的 $\theta\le 1/2$ 边界及自然筛法平方和 $<2$ 壁垒；（四）超 GRH 区间全双线性锥的 $\Omega(c^2)$ 对偶地板、带号更新测度的五步率一唯一性定理，以及证伪天真双核缩放下界 $A(\alpha)\ge 1/(1-\alpha)$ 的零缺口反例；（五）后 GRH Linnik $K=3$（`diag = 0`）的 Farey 重叠证伪、不可消除对角项 $\frac{1}{2}\ln 2$ 与周期权双变分地板；（六）推广 `IP-40` 的短除数非线性 Bayes 信息地板三分法及 `SV-90` 精确鞍点与连续奇偶变分锁。文中凡涉及古典黎曼猜想与 $\mathrm{GL}(1)$ Dirichlet GRH 处，均以 2026 年 11 月 Alpöge 在 Lean 4 中完成并经 Lean FRO 验真的形式化证明（期刊同行评审进行中）为既定学术基线。

---

## 一、单侧 Vaughan $2x+5y<4$ 壁垒、多 $\beta$ 谱天花板与 $5/4$ 极小极大锁

### 1.1 单侧 $2x+5y<4$ 与 Estermann $2/3$ 壁垒的等价性

在 `SV-89` 的双侧互反指数和
$$
B \;=\; \sum_{q\sim V}\sum_{j\sim H_0}\sum_{\substack{d\sim D,\; m\sim M\\(dm,q)=1}} c_q\,\nu_j\,\alpha_d\,\beta_m\,e_q\!\left(Aj\overline{dm}\right)
\qquad(DM=N^u,\; V=N^v,\; H_0=N^{u+v-1})
$$
中，若保持 $v$ 侧系数 $c_q$ 为任意未分解序列（单侧框架），则 $u$ 侧一型条件 $s < 1 - \frac{3}{2}v$ 在代数上精确等价于
$$
v \;<\; \frac{2}{3}(1-s) \quad\Longleftrightarrow\quad V \;<\; \left(\frac{N}{D}\right)^{2/3},
$$
即除数函数 $\tau(n)$ 在单个未分解模 $b\sim V$ 同余类中的经典 Estermann $2/3$ 分布壁垒。在 $x\le y$ 区域，该条件与二型区间交出硬边界 $2x+5y<4$（对角线至多 $4/7$，竖壁 $x=1/2$ 处至多 $y=3/5$）。逐项核查六类已发表 Kloosterman 与逆元能量工具，对单侧任意 $c_q$ 均无法移动 $2x+5y=4$ 一步：

1. **直接 Bettin–Chandee（2018，*Adv. Math.* 328，定理 1）**：给出 $14x+19y<17$ 与 $7x+8y<8$，对角线止于 $17/33<7/13$，$x=1/2$ 竖壁仅达 $10/19<3/5$。
2. **对偶 Bettin–Chandee（2018，定理 1）**：仅对光滑变量 $m\sim U/D$ 做单次 Poisson 求和得 $e(-Nk\overline{da'}/b)$，虽满足 $|\vartheta|A_{\mathrm{bc}}/(M_{\mathrm{bc}}N_{\mathrm{bc}})\equiv 1$ 无尺度溢出，但其子项 2a（$AM$ 项）强制 $s < u - \frac{7}{8}v$。要超越 $h=u+v-1$ 须有 $1-\frac{15}{8}v>0\iff v<8/15\approx 0.5333$，而 $2x+5y=4$（$x\le y$）全段满足 $v\ge 4/7\approx 0.5714>8/15$，处处严格失效。
3. **Bettin–Fouvry–Iwaniec（2019，`arXiv:1903.01371`，引理 1，校正 DI82 定理 12）**：因 $N_{\mathrm{di}}=UV$，原序与换序 $b\leftrightarrow m$ 分别至少溢出 $DVH_0\gg 1$ 与 $DH_0\gg 1$。
4. **DI82 定理 9 与 Watt（1995）**：强依赖模数 $b\sim V$ 上的光滑权，不适用于任意未分解 $c_q$。
5. **对偶 Kuznetsov（$m\leftrightarrow a'$ 交换，即便取满 Ramanujan $\theta=0$）**：给出 $s<4u-v-2$，超越 $h$ 须 $3u-2v>1\implies u>v$，在全部 $x\le y$ 失效。
6. **高阶加性逆元能量（$\ell\in[2,24]$，全部四类 $(F,T)$ 分组）**：在 $(1/2,3/5)$ 与 $(4/7,4/7)$ 上的最小余量分别严格为 $+1/30$ 与 $+1/28$。

### 1.2 单侧 Kuznetsov 的多 $\beta$ 谱水平集对偶锁与双侧抬升的奇偶边界

在 `SV-89` 的互反二型和上，借助 $(A,r_0)=1$ 与定层旧形式单调性，将 $F_1(h)=\lambda_h(A/e)$ 置于 $L^2$（Blomer–Milićević 2015，*Geom. Funct. Anal.* 25，引理 9、12），$F_2$ 置于任意序列三行 Hecke 平方 $L^4$，$F_3$ 置于定层近似函数方程 $L^4$ 或 BHKM（2020，*Compositio Math.* 156，定理 2 与 §5）$L^6$，可在不依赖 Kim–Sarnak 界（仅需 Jacquet–Shalika/Shahidi $\theta<1/2$ 保旧空间 Gram 矩阵非退化）下将单侧对角线推至精确有理数 $6/11$（定层 `(2,4,4)`）与 $16/29$（`(2,3,6)`）。

**定理 1（多 $\beta$ 谱水平集对偶锁）。** 在上述已刊矩输入锥内，无论是连续 Hölder 指数 $(p_1,p_2,p_3)$、任意高阶 Hecke 矩 $L^{2k}$、Weyl $1/6$ 水平次凸界还是任意多 $\beta$ 谱水平集拆分，均不能将 $6/11$ 或 $16/29$ 提高任意 $\varepsilon>0$。

**证明要点。** 在对角点 $(\alpha,\alpha)$（$h=2\alpha-1<7/64$，$r_0=\alpha>1/2$）处，取调和测度 $\mu=N^{-2h}$ 的谱子集，令 $|F_1|=N^h$、$|F_2|=N^{2h}$、$|F_3|=K_q^{1/2}N^{2h/p_3}$（$p_3=4$ 对应 $\alpha=6/11$，$p_3=6$ 对应 $\alpha=16/29$）。逐项检验得 $\mu|F_1|^2=1$、$|F_1|=N^h<N^{7/64}$（Kim–Sarnak 严格松弛）、$\mu|F_2|^2=H_0^2$、$\mu|F_2|^4=H_0^6$、$\mu|F_3|^{p_3}=K_q^{p_3/2}$ 且 $|F_3|/K_q^{1/2}=N^{2h/p_3}<r_0^{1/6}$（Weyl $1/6$ 次凸严格松弛），而积分值精确匹配 `(2,4,4)`（$K_q^{1/2}N^{3h/2}$）与 `(2,3,6)`（$K_q^{1/2}N^{4h/3}$）。$\blacksquare$

若进一步利用 `SV-89` 双侧系数自身的 $K=3$ Heath-Brown / Vaughan 分解，将 `Type-I × Type-I_2` 引入 $\Gamma_0(d_a^* d_b^* n_1^*)$ 尖点 $(\infty,1/(d_b^* n_1^*))$ 上的定层 Kuznetsov，则可真正击穿 $2x+5y<4$（首方 $[6/25,19/25]^2$ 覆盖由 `SV-89` 基线 $74.1089\%$ 升至定层 `(2,4,4)` 的 $74.6851\%$、BHKM 双侧 $C_c^\infty$ 的 $75.2926\%/75.4076\%$ 以及 M3 $C^2$ 安全版的 $75.2905\%/75.4035\%$；单层 Kim–Sarnak 补回遗漏半平面 $6x+5y\le 6$ 后将原错误顶点 $(103/200,467/800)$ 拆为 $(16/31,18/31)$ 与 $(381/736,213/368)$，扣除虚假三角形面积 $1225/123388928$，精确首方覆盖为 $51616652483/69591355392\approx 74.1711\%$；叠加已证 $\mathrm{GL}(1)$ GRH 在 $\{x<1/2,y<1\}$ 上的精确面积增益 $+49/2028$ 须将 $K=2$ 升级为 $K=7$ Heath-Brown 装箱以覆盖角落 $x\in[37/75,1/2],y\in[3(1-x)/2,19/25]$）。但双侧抬升仍受制于两条精确的逐偶数奇偶守恒律：

1. **双侧 `w_evil` 精确不变性**：因为 Vaughan 二型项 $J=(\mu_{>z}*\mathbf{1}*\Lambda_{>z})^*$ 与 ASDA 低除数项 $\widetilde w_r,\sigma_r$ 均严格支撑在合数上（包括 $p^2>z^2$ 这样的素数幂合数），故对每个偶数 $N$ 精确成立
   $$
   [J,J]_{w_{\mathrm{evil}}}\equiv [J,J]_1,\qquad \widetilde{\mathcal{W}}^{(w_{\mathrm{evil}})}\equiv \widetilde{\mathcal{W}}^{(1)},\qquad \widetilde{T}_{PP}^{(w_{\mathrm{evil}})}\equiv 0.
   $$
2. **`Lock_12_star_sym` 的精确限定域**：对素数对符号微扰 $\tilde\Lambda=\Lambda^*+\xi$，恒等式 $[I,\xi]\equiv 0$ 与 $[J,\tilde R]\equiv[J,R]$ 仅在固定 $(I,J)$ 的残差扰动 $R\mapsto R+\xi$ 下成立；因 $[S_Q,\xi]\neq 0$，故 $[\tilde R,\tilde R]-[R,R]=[\xi,\xi]-2[S_Q,\xi]\neq[\xi,\xi]$，且将 $\tilde\Lambda$ 代回定义重算会改变 $J$（如 $N=60$ 在 $49=7^2$ 处 $J_{\tilde\Lambda}(49)=-2\log 7\neq -\log 7=J(49)$）。

### 1.3 双 $\mathrm{GL}(3)$ Voronoi（`IP-33`）与双侧平滑二型和（`SV-77`）的精确有理 $5/4$ 锁

**定理 2（双 `5/4` 线性规划极小极大锁）。** 以下对偶证书严格限定于 `IP-33` 的双支 Voronoi 预算模型与 `SV-77` D1/D2 的 8 行谱多胞体（不外推至预算锥之外的高秩架构）：

1. **双 $\mathrm{GL}(3)$ Voronoi 凸锥**：在 DFI $\delta$-方法（$Q=N^\theta$）与双 $\mathrm{GL}(3)$ Voronoi 下，两支仿射误差指数为 $L_1(\theta)=3-\frac{7}{2}\theta$ 与 $L_2(\theta)=\frac{5}{2}\theta$。唯一正规化正对偶 $(\frac{5}{12},\frac{7}{12})$ 满足
   $$
   \frac{5}{12}L_1(\theta)+\frac{7}{12}L_2(\theta)\;\equiv\;\frac{5}{4}\qquad(\forall\,\theta\in\mathbb{R}).
   $$
   由凸性与 Jensen 不等式，任意多模数划分与任意多 $\beta$ Hölder 凸组合均无法压破 $5/4$；一般 $\tau_k\times\tau_k$ 对偶 $(\frac{2k-1}{4k},\frac{2k+1}{4k})$ 给出 $E_k^*=\frac{2k-1}{4}$（$k=2,3,4$ 依次为 $3/4,5/4,7/4$）；非对称 Voronoi 插值 $B=(\beta_1+\beta_2)/2\in[1/6,1]$ 经对偶 $(\frac{6B-1}{12B},\frac{6B+1}{12B})$ 给出 $E^*=\frac{7}{4}-\frac{B}{2}\ge\frac{5}{4}$；仅在一维 $q$-和节省 $Q^{\delta_q}$（$\delta_q\in[0,1/2]$）给出 $E^*(\delta_q)=\frac{5}{4}-\frac{\delta_q}{2}\ge 1$，即使满平方根相消仍撞在零节省的精确 $1$ 上。
2. **三维相消的精确非负对偶域**：若在 $(q,n_1^*,n_2^*)$ 上引入三维相消 $(Q(N^*)^2)^\sigma$，对偶乘子
   $$
   d_1(\sigma)=\frac{\frac{5}{2}-7\sigma}{6(1-2\sigma)},\qquad d_2(\sigma)=\frac{\frac{7}{2}-5\sigma}{6(1-2\sigma)}
   $$
   与极小点 $\theta^*=1/2$、极小值 $E^*(\sigma)=\frac{5}{4}-\frac{3}{2}\sigma$ 仅在精确非负域 **$\sigma\in[0,5/14]$** 内有效。当 $\sigma\in(5/14,1/2)$ 时 $d_1<0$ 失效且两支均递减（反例 $\sigma=2/5$：$d_1=-1/4<0$，$E(1,2/5)=1/2<13/20=E(1/2,2/5)$）。因为突破 $E^*<1$ 的锐门槛 $\sigma>1/6\iff\delta_{\mathrm{3D}}=\frac{3}{2}\sigma>1/4$ 严格落在 $[0,5/14]$ 内，故该突破门槛完整保留。
3. **`SV-77` D1/D2 三重对偶锁**：记 $h=m_1+m_2-1$，在 D1 谱多胞体中，对角约束 $h-u<0$ 分别与全纯/Eisenstein（$2u-\frac{1}{2}<0$）、Maass 1（$\frac{5u-h-1}{2}<0$）及 Maass 2（$\frac{3u-h}{2}-\frac{1}{4}<0$）以正对偶 $(1,\frac{1}{2})$、$(\frac{5}{4},\frac{1}{2})$、$(\frac{3}{2},1)$（归一权重 $(\frac{2}{3},\frac{1}{3})$、$(\frac{5}{7},\frac{2}{7})$、$(\frac{3}{5},\frac{2}{5})$）各自独立消去 $u$ 并锁死 $m_1+m_2\le 5/4$（对非对称 $m_1\neq m_2$ 及非凸 $u$ 同样有效）。首组对偶仅用 Cauchy–Schwarz 对角线与已处 $\theta=0$、零 $L$-函数矩的全纯/Eisenstein $L^2$ 正交界，故 BHKM 6 次矩、多 $\beta$ Hölder、全 Ramanujan 与全 Lindelöf 对 $5/4$ 均为精确零增益；D2 在 $\beta=\theta=0$ 时满足全矩恒等式 $h_{\max}(s;0)=\frac{1/4+s/2}{1+2s}\equiv\frac{1}{4}$。若引入新谱节省 $\delta_{\mathrm{spec}}$，抵达 `TR`（$4/3$）与 `BL`（$3/2$）精确需 $\delta_{\mathrm{spec}}>1/6$（$\delta_0>1/2$）与 $\delta_{\mathrm{spec}}>1/2$（$\delta_0>1$）。此外，已证 $\mathrm{GL}(1)$ GRH 仅在非对称带 $m_2<1/2$ 打破 $5/4$ 至 $3/2$，而在对称对角线上退化为 $\theta<1/2$；`SV-84` §4.2 对角线经对偶 $(7\theta-4+x)+(8\theta-4-x)=15\theta-8$ 锁死于 $\theta<8/15$。$\blacksquare$

---

## 二、Machine-C 例外集框架的严格 $>1/10$ 结构地板

在已证 $\mathrm{GL}(1)$ GRH 下的二元哥德巴赫例外集上界 $E(X)\ll X^{1-a}$ 中（从 Droll $29/225$、Wang $3087/25000$ 到 Wroński $1169/10000$ 与 $573/5000=0.1146$），Machine-C 将问题耦合为两层：解析层在例外集 $A$（$|A|=m\ge X^a$）的大谱 $\mathcal{S}_\eta(A)$ 上给出允许标记多面体 $\mathcal{R}_{\mathrm{adm}}(a)$，并由秩一 Fejér–Schur 对角墙 $N\le v_0 m/4$ 将粗糙截断锁死在 $s<a$；组合层在 Buchstab–Dickman 粗糙类型单纯形 $(\mathcal{T}_s,\mu)$ 上构造属于 $\mathcal{T}(\mathcal{V}_a):=\mathcal{V}_a\otimes L^\infty + L^\infty\otimes\mathcal{V}_a$ 且满足 $\Phi\le P\otimes P$、$(\mu\otimes\mu)(\Phi)>0$ 的带符号核。

**定理 3（单纯形奇偶对偶与超越根 $u_{\mathrm{crit}}$）。**
1. **任意秩对偶锁**：对任意满足 $\delta\in\mathcal{V}_a^\perp$ 且在 $\mathcal{T}_s\setminus\{\pi\}$ 上几乎处处 $|\delta(x)|\le 1$ 的带号函数，对称障碍核 $M_\delta(x,y):=1-\delta(x)\delta(y)$ 在合数对上恒非负并零化 $\mathcal{T}(\mathcal{V}_a)$ 中任意秩 $r\in[1,\infty]$ 的核 $\Phi$，从而
   $$
   (\mu\otimes\mu)(\Phi)\;\le\;\max\bigl(0,\,1-\delta(\pi)^2\bigr)\;=\;\max(0,\,2v_2-v_2^2),\qquad v_2:=1+\delta(\pi).
   $$
   一旦对偶最优值 $v_2^*(s;\mathcal{V}_a)\le 0$，即证死全部正带符号核的存在性。
2. **Dickman–Liouville 恒等式与精确超越根**：粗糙带号密度 $W_-(u)=\sum_{k\ge 1}(-1)^{k-1}g_k(u)$ 精确满足 $uW_-(u)\equiv\rho(u-1)$（$u\ge 1$）。在 $[3,4]$ 上，Buchstab 函数积分出精确闭式
   $$
   u\,\omega(u)\;=\;1+\ln(u-1)+\int_1^{u-2}\frac{\ln x}{x+1}\,dx,
   $$
   其方程 $u\omega(u)=2$ 的唯一超越根为
   $$
   u_{\mathrm{crit}}\;=\;3.565846621968\dots\;\neq\;2e^\gamma\;=\;3.562144835980\dots
   $$
   两者之差 $+0.0037018$ 源于 $\omega(u)$ 在 $(3,4)$ 上严格低于 $e^{-\gamma}$ 的振荡。$\blacksquare$

**解析参数多面体的审修与非水平升级失效。** 在长程二因子色散多面体 $2u+v<1$、$2u+5v+\frac{\vartheta r_*}{j}-(1-\frac{1}{j})\tau_0<2$（$\tau_0=\min(a,\frac{4v-(1-a)}{3})$）中：
- 取满 Ramanujan（$\vartheta=0$）时，$a\to 0^+$ 精确落于有效边界 $v=1/4=b/4$（$\tau_0=0$），对一切 $j\in\{2,3,4,\infty\}$ 将二因子长程上限锁死于 $w_{\max}(0)=5/8$（顶点 $(3/8,1/4)$）。而在 Kim–Sarnak $\vartheta=7/32$ 下直接将 `(w:four)/(w:six)` 外推至 $a\to 0^+$ 会跌破 $v\ge b/4$（产生负移位 $\tau_0=-7/167,-1/33<0$），有效 $v\le b/4$ 极限应为 $233/384$（或截断 $\tau_0=0$ 时的 $313/512$ 与 $473/768$）。
- 在 $a=573/5000$ 处，一旦置 $\vartheta=0$，全纯与连续谱四次矩 $P_0=L_*-\tau_0/2$ 与尖点六次矩 $P_3$ 之差 $P_3-P_0=\frac{\vartheta r_*}{3}-\frac{\tau_0}{6}$ 由 $+0.062611$ 翻负（旧顶点处 $-0.003466$，新 Ramanujan 顶点处 $-0.008186$）；若不同步升级全纯/连续谱至六次矩，$P_0$ 将直接把 $w_{\max}(573/5000)$ 封顶于 $(25+a)/40=0.627865$。
- 除定理 3 已锁死的任意高秩核外，其余三类非水平升级亦为零指数增益：（i）在双光滑侧把 Young 四次矩换成最优 $2k$ 次分数矩给出 $y_k(a)=\frac{1/k+a(1-1/k)}{2}$，对所有 $k\ge 3$ 严格递减（$L^2/L^4$ 插值在 $k\in(1,2]$ 恒锁 $(1+a)/4$）；（ii）以 Beurling–Selberg 替换 Fejér 仅改常数前因子；（iii）调制 50%-AP 敌手 $A_{\theta^*}=\{n_0+2j<4m:\cos(2\pi\theta^*(n_0+2j))\ge 0\}$ 对所有 $k\ge 1$ 强制 $E_k(A_{\theta^*})\ge m^{2k-1}/(2k)$（令 $m_{\mathrm{eff}}(k)\le 2km$，失效 $L^{2r}$/BSG 二分法），并借非负轮廓 $1-\cos(2\pi\theta^* n)\ge 0$ 绕过母等差数列上的未移位 `(WF4)`。

**定理 4（无偏细网格 $>1/10$ 地板与 $u_{\mathrm{eff}}(\theta)$ 非恒定性）。** 离散格上以 $s_{\mathrm{mid}}=(m_{\min}-0.5)/H$ 建模连续区 $[p_i-0.5,p_i+0.5]/H$ 时，整数截断 $m_{\mathrm{sum}}\le K$ 对应的连续上缘为 $\theta_{\mathrm{edge}}=(K+0.5)/H$。先前粗网格基准因选取整除 $\theta H$ 引入了约 $-0.5/H$ 的系统负偏置，且未缩放 RREF 在若干网格产生 `NaN`。改用整数缩放有序消元与行归一全空间内点法，在精确无偏 $\theta_{\mathrm{edge}}=5/8$ 细网格上，即便同时赋予**满水平 `5/8` + $j=\infty$ + 全 Ramanujan + 神谕双光滑侧 $y=(1+3a)/4$**，对偶地板仍严格高于 $1/10$：

| 配置与精确网格 $(m_{\min},H)$ | $s_{\mathrm{mid}}$ | 实际边缘 $\theta_{\mathrm{edge}}$ | 活跃维数 / 秩 | 认证 $v_2^*$ | 细网格地板结论 |
|---|---:|---:|---:|---:|---|
| 满 `5/8` + $j=\infty$ + Ram + 神谕 $y$，`(4, 36)` | `0.09722` | `22.5/36 = 5/8` 精确 | `370 / 177` | **`-0.01966 < 0`** | 无正核 |
| 满 `5/8` + $j=\infty$ + Ram + 神谕 $y$，`(5, 44)` | `0.10227` | `27.5/44 = 5/8` 精确 | `559 / 257` | **`-0.00220 < 0`** | 地板 $\approx 0.103\text{–}0.104 > 1/10$ |
| 满 `5/8` + $j=\infty$ + Ram + 神谕 $y$，`(5, 45)` | `0.10000` | `28.5/45 = 0.6333 > 5/8` | `642 / 295` | **`-0.01011 < 0`** | 即使上溢仍无正核 |

同步修正后的细网格地板为：Wroński v1 $\approx 0.1150$，Wroński v2 $\approx 0.1125>1/9$，条件 `SV-82` $8/13$ 迁移 $\approx 0.1095$。同时，精确无偏网格上的整体商 $u_{\mathrm{eff}}(\theta):=(1-\theta)/a_{\min}^{\mathrm{MC}}(\theta)$ **并非恒等于 $u_{\mathrm{crit}}=3.5658$**，而是随 $\theta$ 严格递增：$\theta=1/2$ 处稳定于 $3.443\text{–}3.449$，$\theta=2/3$ 处约 $3.562$，$\theta=3/4$ 处已超过 $3.667$（`(2,22)` 精确无偏 $\theta_{\mathrm{edge}}=16.5/22=3/4$ 在 $(1-\theta)/s=3.6667$ 处已有 $v_2=+0.00109>0$）。因此 $(1-\theta)/u_{\mathrm{crit}}$ 仅为 $5\%\text{–}10\%$ 近似启发式；跌破 $1/10$ 必须将分布水平推过 $5/8$ 至 $\theta\ge 2/3$，而单目标 $m=1$ 始终被 Schur 对角墙 $N\le v_0 m/4<1$ 彻底阻断。$\blacksquare$

---

## 三、Putinar 平方和非负塌缩与自然筛法平方和 $<2$ 壁垒

在离散 `Ewens(L)`（截断 $r$）与连续 $\mathrm{PD}(1)$（水平 $\theta\in(0,1)$）的除数代数 $\mathcal{V}_\theta$ 上，定义 $d$ 阶调制平方和（Putinar）锥为
$$
\mathrm{Put}_d(\mathcal{V}_\theta)
\;:=\;
\mathrm{cone}\!\left\{\sum_{\substack{T\subset\pi,\;|T|\le d\\\sigma(T)\le\theta}}\phi_T(T)\,Q_T(T;\,\pi\setminus T)^2 \;:\; \phi_T\ge 0,\; \sigma(T)+2\,\mathrm{supp}(Q_T(T))\le\theta\right\}.
$$
由多重集二项恒等式 $\binom{m}{t}\binom{m-t}{k}\binom{m-t}{l}=\sum_j \binom{k+l-j}{k}\binom{k}{j}\binom{t+k+l-j}{t}\binom{m}{t+k+l-j}$，任意生成元均严格落在 $\mathcal{V}_\theta$ 内，在全合数层 $k\ge 2$ 非负，对 $|T|\ge 1$ 在素数上恒零，且展开后的整数模数满足 $t\,\mathrm{lcm}(e_1,e_2)\le te_1e_2\le N^\theta$（对全部正整数成立，大素数平方密度 $O(N^{-\delta})=o(1)$），从而自动保持逐偶数可迁移性。

**定理 5（Liouville 与纯非负 Putinar 塌缩、深度分离域及自然筛法平方和 $<2$ 壁垒）。**

1. **纯非负塌缩**：在有限 `Ewens(L)`（$r\le L-2$；当 $r=L-1$ 如 `Ewens(6,5)` 在 $S=(5)$ 处正交性失效）与连续 $\mathrm{PD}(1)$ 上，Liouville 权 $f_{\mathrm{Liouv}}(\pi)=1+(-1)^{|\pi|}\in 1+\mathcal{V}_\theta^\perp$ 使任意在合数上非负的 $P_-=U-W\in\mathcal{V}_\theta$ 满足 $\mathbb{E}[P_-]=\mathbb{E}[f_{\mathrm{Liouv}}P_-]\ge 0$，将双非负松弛塌缩回 $M_{\mathrm{nonneg}}^*(\theta)$。对纯非负 Putinar 锥更有全深度精确塌缩：因每个 $|T|\ge 1$ 项在素数上为零而在合数上非负，恒有
   $$
   M_{\mathrm{Put}_d^+}^*(\theta)\;:=\;\sup_{U\in\mathrm{Put}_d(\mathcal{V}_\theta)}\frac{\mathbb{E}[U]}{\mathbb{E}_{\mathrm{comp}}[U]}\;\equiv\;M_{\mathrm{Put}_0^+}^*(\theta)\qquad(\forall\,d\ge 0).
   $$
   突破零阶 Selberg 必须转入极化等价的**带号 Putinar 差层级** $\mathrm{Put}_d^{\pm}(\mathcal{V}_\theta):=\mathrm{Put}_d(\mathcal{V}_\theta)-\mathrm{Put}_d(\mathcal{V}_\theta)=\mathrm{span}(\mathrm{Put}_d(\mathcal{V}_\theta))$，以逐点恒等式 $(A-B)_+=A-\min(A,B)$ 评估。
2. **二进级联深度分离的严格域界与 $\theta>1/2$ 反例**：任何满足 $x_j>\frac{1}{2}(\theta-\sum_{i<j}x_i)$ 的 $(d+1)$ 部二进级联均不可分解为 $T\uplus S_1\uplus S_2$（$|T|\le d$）。当 **$\theta\in(0,1/2]$**（更一般地 $\theta<(2-2^{-(d+1)})^{-1}$）时，测试分拆 $\pi_U=U\uplus(1-\sigma(U))$ 的余因子 $1-\sigma(U)>\theta$ 对 $\mathcal{V}_\theta$ 不可见，无条件保证线性无关与严格递增 $\mathcal{W}_d(\theta)\subsetneq\mathcal{W}_{d+1}(\theta)$（如 `Ewens(14,7)` 精确秩链 $22<38<44<45=\dim\mathcal{V}_7$ 由 $(4,2,1)$ 分离）。但在 **$\theta>1/2$** 上该推论不成立：$\sum x_i=1$ 诱发线性相关，反例 `Ewens(12,9)`（$\theta=3/4$，虽含级联 $(5,3)$ 却有 $\mathrm{rk}(\mathrm{Put}_1)=\mathrm{rk}(\mathrm{Put}_2)=\dim\mathcal{V}_9=70$）与 `Ewens(18,14)`（$\theta=7/9$，级联 $(8,4)$ 却同秩 $348$）。
3. **自然筛法平方和 $<2$ 壁垒**：在 $\theta=1/2$ 上，一阶带号 Putinar 虽借助 Palm–Billingsley 精确标度消去恒等式 $\frac{1}{x(1-x)}G(\frac{z_i}{1-x},p_i;\frac{z_j}{1-x},p_j)=\frac{1}{x}G(z_i,p_i;z_j,p_j)$ 严格突破经典 Selberg $4/3$（修复负顶点向外舍入缺陷后逐比特认证零积分缺口下界 $M_{\mathrm{Put}_1^{\pm}}^*(1/2)\ge 1.333374488509>4/3$；叠加二断点零阶基线 $1.335048$ 与精确闭式 $\mathbb{E}[B_1]=\sum 4\phi\ln\frac{b(1/2-a)}{a(1/2-b)}=0.027607597100$ 后平滑积分审计给约 $1.335189$，并受 $r\ge 5$ 约 $8.8\%\text{–}12.2\%$ 尾覆盖与零集陷阱 $W_0(0.04,0.05,0.05,0.06)=0$ 制约），但因为对一切有限 $d\ge 0$ 皆有 $\mathrm{Put}_d^{\pm}(\mathcal{V}_\theta)\subseteq\mathcal{V}_\theta$，故必然受困于普适奇偶天花板之下：
   $$
   M_{\mathrm{Put}_d^{\pm}}^*(\theta)\;\le\;M_{+,U}^*(\theta)\;\le\;2-\frac{4(e-2)}{(2(e-1))^{2/(1-\theta)}+4(e-2)}\;<\;2\qquad(\forall\,d\ge 0,\ \forall\,\theta\in(0,1)),
   $$
   且在 $\theta=1^-$ 处仍被 Liouville 正交性锁死于 $\le 2$。$\blacksquare$

---

## 四、超 GRH 全双线性 $\Omega(c^2)$ 地板、带号测度率一唯一性与双核分裂反例

记 $c:=1-\theta\in(0,1/2)$，研究超 GRH 区间奇偶缺口 $\Delta(c):=2-M_{+,U}^*(1-c)$。利用补对偶，任意双线性权 $W\in\mathcal{V}_{1-c}$ 在 $L^2([0,1/2])$ 算子等距下分解为 $T_{\mathrm{even}}=T_A+T_B$ 与 $T_{\mathrm{odd}}=T_A-T_B$（$A$ 支于 $R_A=\{u+v\le 1-c\}\cap(0,1/2]^2$，$B$ 支于 $R_B=\{(u,v)\in R_A:|u-v|\ge c\}$）。对归一于 $\mathbb{E}_{\mathrm{even}}[W]=1$ 的双线性权，由 Schur 补恒等式，其正半定（PSD）拆分代价精确为
$$
\tau_{\mathrm{PSD}}(W)\;:=\;\frac{1}{2}\mathrm{Tr}\bigl((T_{\mathrm{even}})_-\bigr)+\frac{1}{2}\mathrm{Tr}\bigl((P_{\mathbf{1}^\perp}T_{\mathrm{odd}}P_{\mathbf{1}^\perp})_+\bigr),
$$
其中 $P_{\mathbf{1}^\perp}=I-2|\mathbf{1}_{[0,1/2]}\rangle\langle\mathbf{1}_{[0,1/2]}|$。非因子化棋盘余弦权与逐点非负交错平方权 $W_{\mathrm{pos},c}\ge 0$ 将因子化上界 $O(c)$ 压低至 $O(c^2)$：$M_{+,U}^*(1-c)\ge\frac{4\cos(\pi c)}{1+\cos(\pi c)}$（即 $\Delta(c)\le 2\tan^2(\pi c/2)=\frac{\pi^2}{2}c^2+O(c^4)$），且 $W_{\mathrm{pos},c}$ 在 $\theta=3/4,4/5$ 分别给出精确代数极值 $\frac{15+\sqrt{33}}{12}$ 与 $\frac{5+\sqrt{5}}{4}$。

### 4.1 全双线性锥的精确 $M$ 点纤维 $\Omega(c^2)$ 对偶地板

**定理 6（全无约束双线性锥的 $\Omega(c^2)$ 对偶地板）。** 对任意 $c=1/M$（$M\ge 2$，含奇偶 $M$），取半步长 $h=c/2=\frac{1}{2M}$ 与 $\beta_h=\frac{1}{8\cos(\pi h)}$，在 $[0,1/2]$ 上每条含 **$M$ 个点**的轨道纤维 $\{x+jh\}_{j=0}^{M-1}$ 上定义自伴算子
$$
\begin{aligned}
(Y_{\mathrm{ev}}^{\mathrm{shift}}(h)f)(s) &= \tfrac{1}{4}f(s)+\beta_h\bigl(-\mathbf{1}_{s<h}f(s)+\mathbf{1}_{s\ge\frac{1}{2}-h}f(s)-\mathbf{1}_{s\ge h}f(s-h)-\mathbf{1}_{s<\frac{1}{2}-h}f(s+h)\bigr),\\
(Y_{\mathrm{od}}^{\mathrm{cont}}(h)f)(s) &= \beta_h\bigl((\mathbf{1}_{s\ge h}+\mathbf{1}_{s<\frac{1}{2}-h})f(s)-\mathbf{1}_{s\ge h}f(s-h)-\mathbf{1}_{s<\frac{1}{2}-h}f(s+h)\bigr).
\end{aligned}
$$
则 $0\preceq Y_{\mathrm{ev}}^{\mathrm{shift}}(h)\preceq\frac{1}{2}I$，$0\preceq Y_{\mathrm{od}}^{\mathrm{cont}}(h)\preceq\frac{1}{2}\cos(\pi h)I$，$Y_{\mathrm{od}}^{\mathrm{cont}}(h)\mathbf{1}=0$，且对全部 $(u,v)\in R_A$ 与 $(u,v)\in R_B$ 无角点例外地满足
$$
\langle Y_{\mathrm{ev}}^{\mathrm{shift}}-Y_{\mathrm{od}}^{\mathrm{cont}},\,T_{u,v}\rangle\equiv -\frac{1-\cos(\pi c/2)}{2\cos(\pi c/2)},\qquad
\langle Y_{\mathrm{ev}}^{\mathrm{shift}}+Y_{\mathrm{od}}^{\mathrm{cont}},\,T_{u,v}\rangle\equiv -\frac{1-\cos(\pi c/2)}{2\cos(\pi c/2)}.
$$
从而对全部连续或离散双线性权 $W\in\mathcal{V}_{1-c}$（无须奇零化假设），恒有
$$
\tau_{\mathrm{PSD}}(W)\;\ge\;\frac{1-\cos(\pi c/2)}{2\cos(\pi c/2)}\;=\;\frac{\pi^2}{16}c^2+O(c^4).
$$
特别地，在奇零化子锥上对 $c=\frac{1}{2M}$ 精确取极小极大等式 $\inf\frac{1}{2}\mathrm{Tr}((T_W)_-)\equiv\frac{1-\cos(\pi c)}{2\cos(\pi c)}\sim\frac{\pi^2}{4}c^2$。因此任何双线性 PSD 拆分均无法超越 $O(c^2)$ 进入 $o(c^2)$。$\blacksquare$

### 4.2 五步无条件带号测度率一唯一性与被证伪的双核分裂下界

在离散侧，对全部 $k\ge 2$、$L\ge k$ 有精确正交补维数 $\dim\mathcal{V}_{L-k}^\perp = p_{\le k-1}(L)$（由 $(k-1)$ 元幂和函数张成）；其连续极限给出非对称 Liouville–更新抬升 $(1-z)(1-\widehat{\tilde\rho})$（$\tilde\rho=\mathrm{Unif}[0,1]$），将超 GRH 鸿沟收紧至
$$
1.53\,e^{-1/c}\;\le\;\frac{1.6720}{e^{1/c}+0.6721}\;\le\;2-M_{+,U}^*(1-c)\;\le\;2\tan^2\!\left(\frac{\pi c}{2}\right)\qquad(\forall\,c\in(0,1/2))
$$
（对 $c\le 1/6$ 进一步锐化为 $3.187\,e^{-1/c}\le\frac{3.204}{e^{1/c}+2.134}$）。

**定理 7（无条件带号测度率一唯一性）。** 设 $\tilde\rho\in L^\infty([0,1])$ 为**任意**满足 $\int_0^1\tilde\rho(u)\,du=1$ 的有界带号密度（允许 $\tilde\rho$ 强负甚至驱动 $1+G(u)<0$），$G$ 为更新方程 $G(u)=u\tilde\rho(u)+(G*\tilde\rho)(u)$ 在 $[0,1]$ 上的解。则
$$
A(\tilde\rho)\;:=\;\sup_{u\in(0,1]}\frac{\ln_+\bigl(1+G(u)\bigr)}{u}\;\ge\;1,
$$
且等号成立当且仅当 $\tilde\rho\equiv\mathbf{1}_{[0,1]}$ 几乎处处成立。

**五步证明。** 设 $G(u)\le e^{Au}-1$ 在 $(0,1]$ 上成立（$A>0$）。令 $h(u)=G(u)/u$、$h_0(u)=(e^{Au}-1)/u$，则余项 $r(u):=h_0(u)-h(u)$ 恒非负（不论 $\tilde\rho$ 或 $1+G$ 符号如何），从而卷积指数尾部 $E_r:=\sum_{n=1}^\infty\frac{1}{n!}r^{*n}\ge 0$。由 $[0,1]$ 上的 Volterra 恒等式 $\exp_*(-h)=\delta_0-\tilde\rho$ 与 $\exp_*(-h_0)=\delta_0-A\mathbf{1}_{(0,\infty)}$，卷积 $\exp_*(-h)=\exp_*(-h_0)*\exp_*(+r)$ 得 $\tilde\rho(u)=A(1+\int_0^u E_r(t)\,dt)-E_r(u)$。在 $[0,1]$ 上积分并换序即得
$$
1\;=\;\int_0^1\tilde\rho(u)\,du\;=\;A+\int_0^1\bigl(A(1-t)-1\bigr)E_r(t)\,dt.
$$
若 $A<1$，则被积项处处 $\le 0$ 导出矛盾 $1\le A<1$；若 $A=1$，则 $\int_0^1 tE_r(t)\,dt=0$ 迫使 $E_r\equiv 0$、$r\equiv 0$、$\tilde\rho\equiv\mathbf{1}_{[0,1]}$ 几乎处处成立。$\blacksquare$

**反例 8（证伪天真双核分裂下界 $A(\alpha)\ge\frac{1}{1-\alpha}$）。** 对一般双核乘积 $(1-\widehat\rho_1)(1-\widehat\rho_2)$（$\mathrm{supp}\,\rho_1\subset[0,\alpha c]$，$\mathrm{supp}\,\rho_2\subset[0,(1-\alpha)c]$，$\alpha\in(0,1/2]$），声称直接缩放定理 7 即得指数率 $A(\alpha)\ge\frac{1}{1-\alpha}$ 的命题**为假**。错误原因在于双核产生的是 $\prod(G_1(x_i)+G_2(x_i))$ 而非 $\prod(1+G_2(x_i))$，而任何有界密度 $\rho_1$ 均满足 $G_1(0^+)=0<1$，无法替换常数 $1$。在 $\alpha=1/2$（天真下界声称 $2.0000$）处，在 $[0,1]$ 上取 $M=1024$ 格的显式有理分段常数概率密度（在 $[0,4/1024)$ 上恒零以避免 Volterra 反演，再缩至 $[0,c/2]$ 取 $\rho_1=\rho_2$），经严格 IEEE-754 向外舍入区间认证与二倍细网（$4096$ 点零漏失）复核，得零缺口上界
$$
A(\rho_1,\rho_2)\;\le\;1.763815\;\ll\;2.0000\;=\;\frac{1}{1-1/2}
$$
（在 $\alpha=0.45$ 亦有平滑违例 $A\approx 1.750<1.818$）。下界 $A\ge\frac{1}{1-\alpha}$ 仅在 Liouville 主导抬升 $(1-z)(1-\widehat\rho_2)$ 下严格成立；一般非对称双核是否恒满足 $A(\rho_1,\rho_2)>1$ 仍开放。

---

## 五、后 GRH Linnik $K=3$（`diag = 0`）的 Farey 重叠证伪与周期权双变分地板

在已证 $\mathrm{GL}(1)$ GRH 叠加满 Elliott–Halberstam（$C_{\mathrm{UB}}=2$）条件下，曾有设想取宽主弧 $Q=N^{1-\varepsilon}$ 令次弧对角项归零（`diag = 0`），并借模 $3$ 素数拆分单项式 $S_1^2 G_0^2 G_1$ 在裸 $\gamma=1/2$ 下对全部大偶数闭合 $p_1+p_2+2^{k_1}+2^{k_2}+2^{k_3}=N$（$K=3$）。该路径在解析底座上被彻底证伪。

**定理 9（Farey 重叠障碍、不可消除 $\frac{1}{2}\ln 2$ 对角项与 $K=3$ 证伪）。**
1. **三项独立失效机理**：
   - *Farey 重叠*：围绕 $a/q$（$q\le Q$）、宽度 $\ge 1/N$ 的主弧要两两不交，必须满足 $\frac{2}{N}\le\frac{1}{Q^2}\implies Q\le\sqrt{N/2}$；超过 $N^{1/2}$ 后总测度和 $\sum_{q\le Q}\phi(q)\frac{2}{N}$ 严重大于 $1$（$N=50000$ 时 $Q=N^{0.60}$ 达 $5.301$，$Q=N^{0.75}$ 达 $136.007$）。
   - *两行测度界*：即便围绕 $q>N^{1/2}$ 任取两两不交的可测弧 $\mathfrak{M}(q,a)$，由主弧系数高度 $N/\phi(q)$ 沉入次弧噪声 $\sqrt{N\log N}$ 之下，直接有
     $$
     \sum_{q>N^{1/2}}\frac{\mu^2(q)}{\phi(q)^2}\int_{\bigcup_{(a,q)=1}\mathfrak{M}(q,a)}|v(\beta)|^2\,d\beta
     \;\le\;\frac{N^2(\log\log N)^2}{N}\cdot 1\;=\;O\bigl(N(\log\log N)^2\bigr)\;=\;o(N\log N).
     $$
   - *全局 Selberg 逼近循环*：若以全局逼近 $\Lambda_R$（$R=N^{1-\varepsilon}$）替代不交主弧，则展开 $S^2=2SM_R-M_R^2+(S-M_R)^2$ 须计算超越 $R=N^{1/2}$ 的二元卷积 $\sum\Lambda_R(n_1)\Lambda_R(m-n_1)$；因 $\Lambda_N\equiv\Lambda$，这等价于二元哥德巴赫/孪生素数问题本身，超出奇偶盲的满 EH。
2. **不可消除对角项与 $K=3$ 全面坍塌**：即使在 Hardy–Littlewood（$C=1$）下，从全圆积分扣除 $Q=N^{1/2}$ 主弧后，$\int_{\mathfrak{m}}|S|^2|G_+|^2$ 与 $\int_{\mathfrak{m}}|S_1|^2|G_0|^2$ 均留下不可消除的次弧对角项 $\frac{1}{2}\ln 2\approx 0.346574$。计入该项后，裸 $\gamma=1/2$ 下的全部四类 $K=3$ 设计均告失败，真实 GRH+EH 在裸 $\gamma=1/2$ 下闭合的是 **$K=4$**（$\lambda_{1/2}(2)^2(\frac{1}{2}\ln 2+C_{\mathrm{pow2}})\approx 1.4903<1.8222$，余量 $+18.2\%$）：

| $K=3$ 设计（满 EH，$C_{\mathrm{UB}}=2$） | $\mu_{\mathrm{rig}}$ | 虚假 `diag = 0` | 真实 `diag = 0.5 ln 2`（$\gamma=1/2$） | 真实 `diag = 0.5 ln 2`（$\gamma=0.40$） |
|---|---:|---:|---:|---:|
| $N\equiv 1,2\pmod 3$：$S^2G_+^3$ | `2.02597` | `1.83221 (+9.56%)` | **`2.08048 (-2.69%)` 失败** | `1.84235 (+9.06%)` |
| $N\equiv 0\pmod 3$ 全体：$S_1^2G_0^2G_1$ | `1.44508` | `1.42484 (+1.40%)` | **`1.69325 (-17.17%)` 失败** | **`1.53616 (-6.30%)` 失败** |
| $N\equiv 0\pmod 3,\,0,2,3\pmod 5$ | `1.50247` | `1.42484 (+5.17%)` | **`1.69325 (-12.70%)` 失败** | **`1.53616 (-2.24%)` 失败** |
| $N\equiv 0\pmod 3,\,1,4\pmod 5$：$2S_1S_2G_0^3$ | `3.09834` | `2.84968 (+8.03%)` | **`3.38650 (-9.30%)` 失败** | `3.07232 (+0.84%)` |

**周期权双变分地板与三角不等式刚性。** 对任意周期 $P\ge 1$ 及任意均值 $\bar w=1$ 的实周期权 $w\in\mathbb{R}^P$（含带号权），由 $\alpha\mapsto 2\alpha\pmod 1$ 的保测性与对循环移位平均 $\frac{1}{P}\sum_{r=0}^{P-1}\sigma^r(w)=\mathbf{1}$ 应用 Hölder 不等式，四行即证均匀权 $w\equiv 1$ 唯一同时极小化谱半径常数 $\lambda_\gamma(G_w)\ge\lambda_{1/2}(G_+)\in[0.7163435235,0.7163435445]$ 与 Parseval 常数 $C_{\mathrm{pow2}}(w)\ge C_{\mathrm{pow2}}(\mathbf{1})$（非恒定权严格更劣，由 Zsigmondy 定理保证）。Fourier–Bessel 算子 $(A_b(t,\theta))_{k,m}=I_{|bk-m|}(t)e^{-i(bk-m)\theta}$ 给出首项 Markov 相关律 $\log\rho_b(t)-\log I_0(t)=\frac{t^{b+1}}{2^b b!}+O(t^{b+2})$，定量刻画 $b=2$ 相对随机相位模型的 $+0.15428$ 相关性惩罚。另由不交簇饱和见证（令 $S$ 支于 $|G_+|\approx\lambda_+ L,G_-\approx 0$，$S_{\chi_3}$ 支于不交处 $|G_-|\approx\lambda_- L,|G_+|\approx 0.5L$，交叉 Parseval 比满足 $(0.5/\lambda_-)^2=0.6356<A_-/A_+=0.8209$），证得任何仅用四项二次 Parseval 界与 $L^\infty$ 界的联合 $(G_+,G_-)$ 转移矩阵均无法超越三角不等式。至于模 $3$ 特征耦合 $W_1=1+\chi_3(p_1)\chi_3(p_2)(-1)^{\sum k_j}$ 在真实对角项 $\frac{1}{2}\ln 2$ 下于 $N\equiv 0\pmod 3$ 闭合前 2023 年 Chen/Wu $K=6$，其符号恒等式 $\chi_3(p_1)\chi_3(p_2)(-1)^{k_1+k_2}\equiv +1$ 与主弧抵消均已核实无误，但要成为完全自包含的数值证书，须用严格 $d=0$ 项与 Romanov 素数尾界取代启发式 $+0.0008$ 缓冲。

---

## 六、短除数非线性 Bayes 信息地板三分法与 `SV-90` 变分锁定

`IP-40` 证明了中心窗 $I=(N/3,2N/3)\cap\mathbb{Z}$ 上统一线性预测 $W_0(n)=Z_*(N-n)$ 的最优均方误差为 $1/8+o(1)$。将其推广至**全部可测非线性预测器** $g\in L^2(\mathcal{G})$，最优均方误差即条件方差期望 $\mathrm{MSE}_{\mathrm{Bayes}}(\mathcal{G})=\mathbb{E}[\mathrm{Var}(W_0\mid\mathcal{G})]$，呈现严格的三区相变：

**定理 10（短除数非线性 Bayes 信息地板三分法）。**
1. **区一（同位截断 $\mathcal{F}_{N^\theta}^{\mathrm{same}}(b)$，$0<\theta<1/2$）**：在 $\mathrm{PD}(1)$ 极限下，条件分布仅依赖粗糙余因子对数尺 $R_\theta=1-s_\theta$，精确非线性 Bayes 地板满足 $0<\mathrm{MSE}_{\mathrm{Bayes}}^{\mathrm{same}}(\theta)<\frac{1}{8}-\frac{\theta^2}{2}$：当 $\theta\to 0^+$ 时与线性地板之差受 $O(\rho(\frac{1}{2\theta}))$ 超指数锁死；当 $\theta=\frac{1}{2}-\varepsilon$ 时按精确二次律塌缩：
   $$
   \mathrm{MSE}_{\mathrm{Bayes}}^{\mathrm{same}}\!\left(\tfrac{1}{2}-\varepsilon\right)\;=\;\frac{5}{2}\varepsilon^2-\frac{19}{3}\varepsilon^3+O(\varepsilon^4).
   $$
   在 $\theta=1/3$ 处，真素数模型给出 `0.04821697`，而奇偶敌手 $w_-$ 因 $\lambda(b)=+1$ 将粗糙余因子迫入确定性素数或窄半素数缝 $R\in(5/6,1]$，使条件方差骤降 **`10.5341x`** 至 `0.00457722`。然而在真实移位素数上探测该分离须评估 $\mathrm{Cov}_p(\lambda(b_{\le N^{1/3}}),Z_*(N-p))$，所需同余模数 $d=b_{\le N^{1/3}}\cdot q$ 高达 **$N^{5/6}>N^{1/2}$**，同时超出 Bombieri–Vinogradov 与已证 $\mathrm{GL}(1)$ GRH。
2. **区二（有界模数 $\mathcal{G}_M=\sigma(n\bmod M)$，$M=N^{o(1)}$）**：该 $\sigma$-代数包含全部移位（含 $h=0$ 本身）在 $D=o(\log N)$ 内的全部整除信息，但对全部可测非线性预测器仍无条件锁死于
   $$
   \mathrm{MSE}_{\mathrm{Bayes}}(\mathcal{G}_M)\;=\;\frac{1}{M}\sum_{a\bmod M}\mathrm{Var}\bigl(W_0(n)\mid n\equiv a\bmod M\bigr)\;=\;\frac{1}{8}+o(1)
   $$
   （在每一余类上取 $P_1=ML^2,P_2=\sqrt{N}/(ML^2)$，非对角方差误差 $O(1/(ML^6))$，交叉协方差误差 $O(1/L^4)$）。此外，粗粒度邻移位非线性预测由 Hardy–Littlewood 在每个奇素数 $\ell\nmid 2h$ 上的精确局部 Euler 恒等式 $(\frac{\ell-1}{\ell})^2\frac{\ell(\ell-2)}{(\ell-1)^2}+\frac{2(\ell-1)}{\ell^2}\frac{\ell}{\ell-1}=1$ 导出渐近独立性，同样锁定在 $1/8+o(1)$。
3. **区三（$2H\theta>1$ 的 CRT 去匿名化悖论）**：当观测精确邻移位光滑部分元组 $\mathcal{F}_{N^\theta}^{\mathrm{adj}}(n)=\{q_D(N+2h-n):0<|h|\le H\}$ 且 $2H\theta>1$ 时，联合 CRT 模数均值达 $(2H\theta+o(1))L>L$，宏观比例直至近 $100\%$ 的 $n\in I$ 被唯一反推出身份（$N=20000,2H=6,\theta=0.50$ 时单点原子占比 $100.0\%$，字面样本内 MSE 归零为 $0.000000$），但左右半窗交叉验证（保留全部余类结构）MSE 仍锁死于 $\mathrm{Var}(W_0)\approx 0.1213$，本质仅为有限查表，零算术迁移能力。$\blacksquare$

**`SV-90` 精确鞍点与连续奇偶变分锁。** 对 `SV-90` 线性筛阈值（$u=153/20=7.65$，$L_u=4\ln(u/2-1)$，$D_u=B(u)-1$），50 位精度求解驻点方程 $\frac{4}{u-2}(B(u)-1)=4\ln(u/2-1)\omega(u-1)$ 给唯一全局鞍点
$$
u_*\;=\;7.6513051116\dots,\qquad K(7.65)=1.5892259007,\qquad K(u_*)=1.5892259823
$$
（总增益仅 $+8.163\times 10^{-8}$，修正了中点数值积分偏置造成的 `7.6510` 读数）；多尺度非增权重与 Buchstab 填水均严格劣于常权 $g\equiv 1$。在连续 $\mathrm{PD}(1)$ 极限下，奇偶敌手 $w_-$ 满足精确恒等式
$$
\overline{q}_N(w_-)\;\equiv\;4K_{\mathrm{all}}(w_-)\;=\;7.453885\qquad(K_H\equiv 4,\; K_M=1.294325,\; K_{\mathrm{all}}=1.863471),
$$
而正表示对照 $w_+=1+\lambda\otimes\lambda$ 虽有 $K_H=0,K_{\mathrm{all}}=0.6496$，却仍违反四阶矩阈值 $\overline{q}_N(w_+)=2.598299>2.498$；同时双带条件彼此独立，存在无素数对敌手 $f_{V_{\mathrm{step}}(1/3)}$（$K_H\equiv 1$）与零 Chowla 敌手 $f_{\mathrm{tri}}$（$K_H=1+\frac{1453}{540\ln 2}=4.881918$，而 $K_M=1.159652<1.25$）。在已证 GRH 变分锥 $\mathcal{F}_{1/2}$ 中凸混合已将极值夹紧至 $K_{\mathrm{all}}^*(1/2)\in[1.589226,1.7161]$、$\overline{q}^*(1/2)\in[2.525639,3.4020]$。另须注明：在有限样本 $N=200004,\rho=1.5$ 中要求分块尺寸 $|U|,|V|\ge 2$ 会将混合带 $100\%$ 剔除，所测有限 `q_off` 实为纯高带 $q_H^{\mathrm{off}}$（$q_H(w_-)=16$），不可混作全局 $\overline{q}_N(w_-)$。

---

## 七、离线复算

在仓库的 `tools/spectral/` 目录下执行纯 Python 3 标准库离线复算脚本（确定性运行，耗时约 `16s`）：

~~~powershell
py -3 -E -S -B -X utf8 check_bilateral_putinar_rate1_barriers.py
~~~

[六组标准库检查](../tools/spectral/check_bilateral_putinar_rate1_barriers.py) 依次核验：（1）双 $\mathrm{GL}(3)$ Voronoi（含 $\sigma\le 5/14$ 精确域与 $\sigma=2/5$ 反例）、`SV-77` D1/D2 三重 $5/4$ 对偶、单侧 $2x+5y<4$、$6/11$ 与 $16/29$ 多 $\beta$ 见证、单层 KS 多边形修正及形式 Vaughan 守恒律；（2）$u_{\mathrm{crit}}=3.56584662$、$uW_-(u)\equiv\rho(u-1)$、KKT 域界与 $P_0$ 反超、调制 50%-AP 敌手、精确零偏 $\theta_{\mathrm{edge}}=5/8$ 的 `(4,36)` 与 `(5,44)` Machine-C 对偶规划及 $u_{\mathrm{eff}}(\theta)$ 严格递增；（3）`Ewens(8,4)` Putinar 归属与 Liouville 正交塌缩、`Ewens(14,7)` 秩链 $22<38<44<45$ 与 $\theta=3/4$ 反例 `Ewens(12,9)`、Palm–Billingsley 消去、精确 $\mathbb{E}[B_1]$ 与自然筛法平方和 $<2$ 界；（4）$M=2\dots 5$ 全双线性精确 $M$ 点纤维 $\Omega(c^2)$ 对偶地板、$W_{\mathrm{pos}}(3/4)$ 有理证书、$\mathcal{V}_{L-k}^\perp$ 维数、六组含 $1+G<0$ 带号密度的率一恒等式及 $\alpha=1/2$ 零缺口反例 $A\le 1.763815\ll 2.0000$；（5）$N=50000$ Farey 重叠爆炸、$N=25000$ 实素数模 $3$ 零例外验证、计入 $\frac{1}{2}\ln 2$ 后全部四类 $K=3$ 失败与 $K=4$ 闭合及周期权双变分地板；（6）同位 $(5/2)\varepsilon^2$ 塌缩与 $10.5341\times$ 分离、HL 局部 Euler 恒等式、$N=20000$ CRT 去匿名化悖论、50 位精度 `SV-90` 鞍点 $u_*=7.65130511$ 与连续 $w_-/f_{\mathrm{tri}}$ 矩恒等式。
