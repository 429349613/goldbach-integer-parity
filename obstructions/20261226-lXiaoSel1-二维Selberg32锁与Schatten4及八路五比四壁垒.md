# 二维 Selberg $C_3 \ge 32$ 锁、Schatten-4 无号壁垒、八路 `5/4` 蒸发锁与外部手稿跨迁移壁垒（IP-39）

2026-12-26 · 作者：`lXiaoSel1` · 关联总账：`IP-39` · 复算脚本：[check_wave2_c3_schatten4_and_anon_walls.py](../tools/spectral/check_wave2_c3_schatten4_and_anon_walls.py) · 伴随文献卡：[外部手稿 anon 核读与工具回收](../references/20261225-lXiaoSel1-外部手稿anon核读与Lean空真漏洞及工具回收.md) · [李刘 2026-12-25 山大核读卡](../references/20261225-lXiaoSel1-李刘2026年12月山大奇偶投射报道核读与反例验证.md)

> **边界与诚实声明**：本壁垒卡**未证明整数二元哥德巴赫猜想（$1+1$）**，也**未打破固定偶数的筛法奇偶壁垒（$w_- = 1 - \lambda \otimes \lambda$）**，且未在固定 $N$ 上突破 $\tau_3\times\tau_3$ 的 $N^1$ 界或后 CS 双线性 `B22Separated` 的 `5/4` 墙。本卡系统封存四组经独立敌对反审零缺陷认证的新锐结构壁垒与定向工具升级，严格区分 **100% 无条件纯 ZFC / 已发表期刊文献结论** 与条件参考基准（Full Ramanujan / GRH）。

---

## 一、二维不同余类拉马努金解耦（`Theorem A1`）与 Pre-Kuznetsov $\beta^*=\frac13$ 及二维 Selberg `C_3 >= 32` 锁（`Theorem A2`）

承接 [SV-78](../studies/20261225-429349613-CaseC2推至13比8与零GL2超临界5比9自旋及混合MR/README.md)（混合 MR 与 $C_3 = 32$）及 [SV-86](../studies/20261225-lXiaoSel1-光滑Lambda2纯已发表与机制X及合数记录/README.md)（`Prop 5.2-L6` 与 `Mechanism X`），完整结算“能否通过越过 $u_2+u_3\le\frac12$ 的不同余类素数分布压破二维 Selberg 常数 `C_3 = 32`”这一公开核心问题：

### 1.1 正向突破：单余数 $w=(q r_2 s_2 d)\bmod e_3$ 精确拉马努金和解耦（`Theorem A1`，100% 已发表零预印本零 GRH）
考虑不同移位素数偏差 $p_1 = N - q_1 m$、$e_2 = q r_1 s_1 \sim x^{u_2}$ 三重良因子化、$e_3 \sim x^{u_3}$ 任意除数有界且 $(a_3-a_2, e_3) = (e_2, e_3) = 1$。在一阶段色散后（$n_2 = n_1 + q e_3 f$, $c_0 := n_1 r_2 s_2$, $d := n_2 r_1$），利用 $n_1\equiv n_2\pmod{e_3}$ 得精确模 1 分裂
$$\frac{h m_0}{M_1}-\frac{h a_2}{n_1 M_1} \;\equiv\; -\frac{h a_2 f\,\overline{d s_1}_{c_0}}{c_0} + \frac{h(a_3-a_2)\,\overline{q r_2 s_2 d}_{e_3}\cdot\overline{s_1}_{e_3}}{e_3} \pmod 1.$$
把单余数 $w := (q r_2 s_2 d)\bmod e_3 \in (\mathbb Z/e_3\mathbb Z)^*$ 置于二次 Cauchy–Schwarz 之外，并无损丢弃 $\mathbf 1_{(d,e_3)=1}\mathbf 1_{(c_0,e_3)=1}$（因内部 $d$ 仅模 $c_0$ 求逆、$w$ 仅模 $e_3$ 求逆，非负性保持严格上界 $0<\mathcal Q_{\mathrm{orig}}\le\mathcal Q_{\mathrm{drop}}\equiv\mathcal Q_{\mathrm{ram}}$），令 $g=\gcd(s_1,s_1'), s_1=g\tilde s_1, s_1'=g\tilde s_1', r_{\mathrm{di}}=g\tilde s_1\tilde s_1'$，精确塌缩为**与 $(c_0, d, f)$ 完全无关的拉马努金和**：
$$\sum_{w\in(\mathbb Z/e_3\mathbb Z)^*} e\!\left(\frac{(h\tilde s_1'-h'\tilde s_1)(a_3-a_2)\,\overline{r_{\mathrm{di}}\,w}}{e_3}\right) \;=\; \mathbf{c_{e_3}\!\bigl(h\tilde s_1' - h'\tilde s_1\bigr)}$$
（`Suite 1` 经 1,000 组含非无平方 $e_3$ 与 $g>1$ 精确验证 `< 1e-10`，共享因子 $g>1$ 衰减 $-\frac{41}{24}\gamma, -\frac{65}{24}\gamma < 0$）。通过等距映射 $(\tilde A,\tilde B,\tilde C)=(A+u_3, B, C+u_3)$ 映射回标准 `Prop 5.2-L6`，在全部 Heath–Brown 尺度（$K=13/14$，`10,800/10,800` 盒零缺口）打开严格越过 $u_2+u_3\le\frac12$ 的正面积二维容许域 $\mathcal A_{\mathrm{dist}}$，全线汇于普适三重点 $(\frac{5}{12}, \frac{1}{12})$：

| 谱体制（100% 已发表零 GRH，末行为条件参考） | 精确不同余类前沿 $\mathcal A_{\mathrm{dist}}$ | $u_3=0$ 峰值 | 拐点 $u_{3,k}$ | 单翼超额面积 |
|---|---|---:|---:|---:|
| **零 $\mathrm{GL}_2$ 纯 Weil** | $u_2+\frac{17}{11}u_3<\frac{6}{11},\; u_2+3u_3<\frac23$ | `6/11` | `1/12` | **`1/528`** (`0.001894`) |
| **$k=2$ (`Prop 5.2-HOLDER`)** | $u_2+2u_3<\frac{233}{384},\; u_2+3u_3<\frac23$ | `233/384` | `23/384` | **`1519/294912`** (`0.005151`) |
| **$k=3$ 一般 (`Prop 5.2-L6`)** | $u_2+2u_3<\frac{313}{512},\; u_2+3u_3<\frac23$ | `313/512` | `85/1536` | **`25543/4718592`** (`0.005413`) |
| **$k=3$ 光滑 ($p^e\ge N^{1/M^2}$)** | $u_2+2u_3<\frac{403}{656},\; u_2+3u_3<\frac23$ | `403/656` | `103/1968` | **`43183/7746048`** (`0.005575`) |
| **$k=3$ 几乎全偶 (`Prop 5.2-L6`)** | $u_2+2u_3<\frac{473}{768},\; u_2+3u_3<\frac23$ | `473/768` | `13/256` | **`6671/1179648`** (`0.005655`) |
| *满 Ramanujan（$\theta_{\mathrm{fin}}=0$，条件参考）* | $u_2+2u_3<\frac58,\; u_2+3u_3<\frac23$ | `5/8` | `1/24` | **`7/1152`** (`0.006076`) |

### 1.2 锐守恒障碍：Pre-Kuznetsov $\beta^*=\frac13$ 锁与二维 Selberg Minkowski-对合 `C_3 >= 32` 锁（`Theorem A2`，100% 无条件纯 ZFC）
1. **Pre-Kuznetsov $\beta^*=(\frac13,\frac13,\frac13)$ 对角锁（$\rho_{\max}=\frac{1}{12}$）**：在 3-素数平衡盒 $\beta^*=\frac13$ 上，一旦 $u_2+u_3>\frac12$，Weil Type-I$_2$ 与 Type-I 同告失效，迫使 $u\ge\frac13$；分离 $q\bmod e_3$ 至少付出 $\min(x^A, x^{u_3})$ 代价，迫使 $A+u_3<u$ 与 $2u+u_3+\min(A,u_3)+B+2C<1$ —— 若 $A\ge u_3$ 则 $u+(u_2+u_3)+2u_3+C<1\implies \mathbf{u_3<\frac{1}{12}}$，若 $A<u_3$ 则 $\frac23+\frac12=\frac76>1$ 矛盾。Placement 2（含 $(s_2,s_3,h)$ 联合置入二次 CS）超额 $\ge+\frac16$，`Mechanism X` 超额 $+\frac12$，3D Selberg 纯 Weil 在对称顶角超额 $+\frac{1}{12}$。故**纵使假设满 Ramanujan 且零 Kuznetsov 损耗**，一切经典色散框架均受翼高 **$\rho_{\max}=\frac{1}{12}$** 封死。
2. **5 行二维 Selberg Minkowski-对合守恒律（`C_3 >= 32` 与普适门槛 $\rho_{\max}>\frac{7}{48}$）**：设任意对称区域 $\mathcal A_{\mathrm{sym}}\subset\{u_2+u_3\le\frac12\}\cup\{u_3\le\rho_{\max}, u_2+2u_3\le\theta_{\max}\}\cup\{u_2\le\rho_{\max}, u_3+2u_2\le\theta_{\max}\}$ 满足 **$\rho_{\max}\le\frac{1}{12}$ 且 $\theta_{\max}\le\frac58$**（精确注明 $\theta_{\max}\le\frac58$ 对 Case 1 不可或缺：$\int_0^{1/12}(\frac{5}{16}-2y)\,dy=\frac{11}{576}<\frac{1}{32}$，而无保护的 $\theta_{\max}=1$ 在 Case 1 达 $\frac{5}{144}>\frac{1}{32}$）。对**一切**可测二维 Selberg 支撑 $\mathcal S\subset\mathbb R_{\ge 0}^2$（含非凸不连通多岛，即便忽略良因子化条件）满足 $\mathcal S+\mathcal S\subset\mathcal A_{\mathrm{sym}}$，记 $M(y)=\operatorname{ess\,sup}\{x:(x,y)\in\mathcal S\}$ 与 $H_+=\sup_{y\le\rho_{\max}/2}(M(y)+y-\frac14)\in(0,\frac{1}{16}]$，对合配对强制 $y>\rho_{\max}-y^*$ 处 $h(y)\le -H_+$，直接积分即得：
   $$\operatorname{Area}(\mathcal S) \;\le\; \frac{1}{32} + \left(\frac32\rho_{\max}-\frac14\right)H_+ + \frac12 H_+^2 \;\le\; \frac{1}{32} - \frac12 H_+\!\left(\frac14-H_+\right) \;<\; \frac{1}{32} \quad\Longrightarrow\quad \mathbf{C_3(\mathcal S) \ge 32}.$$
   经 1,000 组随机剖面（`max = 0.031246`）与 300 组真非凸不连通二维方格团攻击（`max = 0.030000 <= 0.031250`）验证无违例。同时由 $\frac32\rho_{\max}-\frac14+\frac12(\frac{1}{16})>0$ 给出精确普适破 `32` 翼高门槛 **$\rho_{\max} > \frac{7}{48} = 0.145833$**（严格高出 $\frac{1}{12}$ 达 $+\frac{1}{16}$，对无斜切 $\theta_{\max}=\frac58$ 翼精确取等）。

---

## 二、Schatten-4 精确 4-Kloosterman 闭环、纯 ZFC 真 $P=4$ CRT 界与 COE/无号壁垒

针对 $\mathrm{GL}_3$ $\tau_3\times\tau_3$ 联合有号算子 $M_{\mathrm{tot}}(N)=\sum_{q\in\mathcal Q}\widetilde U_q(N)$（承接 [IP-38](../obstructions/20261225-lXiaoSel1-李刘奇偶投射证伪与高阶Selmer及公开脑洞闭环壁垒.md) §七与 [B22 广义奇偶障碍](../studies/20261225-nap-B22分离短因子与广义奇偶障碍/README.md)）：

1. **精确 $B$-因子分解、4-Kloosterman 闭环与修复后 7 类容斥（`Theorem A1-Schatten4-Exact`，纯 ZFC）**：
   - 复对称性 $\widetilde U_q(N)^T=\widetilde U_q(N)$ 与实重叠矩阵 $B_{q,q'}=T_q^{(W)}(T_{q'}^{(W)})^T$ 给出精确 $\operatorname{Tr}(\widetilde U_{q_1}^*\widetilde U_{q_2}\widetilde U_{q_3}^*\widetilde U_{q_4})=\operatorname{Tr}(D_{q_1}^*B_{q_1,q_2}D_{q_2}B_{q_2,q_3}D_{q_3}^*B_{q_3,q_4}D_{q_4}B_{q_4,q_1})$，直接复合 `kl_general` 2-素数 CRT 重组（误差 `< 1e-12`），以及对一切邻异 4-元组（含 4-互异、`Dist3_opp` 与 `Cross2`）完全解耦的 **4-Kloosterman 闭环公式**：
     $$\operatorname{Tr}\!\left(\widetilde U_{q_1}^*\widetilde U_{q_2}\widetilde U_{q_3}^*\widetilde U_{q_4}\right) = \frac{(M^*)^4}{(q_1q_2q_3q_4)^2}\sum_{\substack{h_1,\dots,h_4\neq 0\\ (h_j,q_{j-1}q_j)=1}}\!\left[\prod_{j=1}^4\widehat W_0\!\left(\frac{h_j M^*}{q_{j-1}q_j}\right)\right]\prod_{j=1}^4 S\!\left((-1)^{j-1}N, -(\bar h_j q_{j-1}+\bar h_{j+1}q_{j+1}); q_j\right)$$
     （在 `(5,7,11,13)` 及非对称复 $\widehat W_0$ `(3,5,7,11)` 上误差 `< 1e-12`，同步验证 $U_q(0)=(I-J/q)-\frac{q-1}{q}P_{v_0}$ 全谱 $\{0, \frac1q, 1\}$ 与伴随 $\tau_3$-Gram 4-环）。
   - 修复 7 类容斥对边配对：一般有 $s_{ik}\neq s_{jl}$（`[17,31], N=564` 差值 `10.085`），但精确成立共轭配对 **$s_{jl}=\overline{s_{ik}}$**、**$s_{ik}+s_{jl}=2\operatorname{Re}(s_{ik})$** 及 $t_2=t_4=\overline{t_1}$。
2. **100% 无条件纯 ZFC CRT-平均 $4\sqrt{P\lceil\log M\rceil}$ 算子范数界（`Theorem A2-CRT-Schatten2k`，零 $\kappa_4$/FKM/Deligne/Weil）**：
   - 定义精确零均值中心化算子 $\widetilde U_q^{\mathrm{cent}}(N):=\widetilde U_q(N)+\frac{1}{q-1}\widetilde U_q(0)$ 与精确指数生成函数 $\mathcal N_{\ge 2}(2k, P)=(2k)![z^{2k}](e^z-z)^P$（$\mathcal N_{\ge 2}(4,P)=3P^2-2P$）。在**真非空 $P=4$**（$\mathcal Q=\{3,5,7,11\}, M_{\mathcal Q}=1155, 480$ 单位元，`rms(Dist4)=2.22`）上验证满 CRT（`<1e-12`）与中心化互素 CRT（`<1e-12`）下全部单素 $2k$-元组恒零（及精确 24-置换未中心化漂移）。由 $e^z-z\le e^{z^2}$ 与单调 Robbins–Stirling 常数 $c(k)\le c(1)=3.8449<4$ 无条件证得（$P\ge\lceil\log M\rceil$）：
     $$\mathbb E_{N\in(\mathbb Z/M_{\mathcal Q}\mathbb Z)^*}\!\bigl[\|M_{\mathrm{tot}}(N)\|_{\mathrm{op}}\bigr] \;\le\; \sigma_{\max}\!\left(\sum_{q\in\mathcal Q}\frac{1}{q-1} + \frac{q_{\min}}{q_{\min}-1}\cdot 4\sqrt{P\lceil\log M\rceil}\right),$$
     并精确标定：移位项 $\sum_{q\in\mathcal Q}\frac{1}{q-1}$ 不可简写为 $1$（前 7 奇素数达 `1.218>1`），$\sigma_{\max}\le\lceil M/q_{\min}\rceil$ 需 $0\le W\le 1$ 及二进窗口才保证 $\le 2$（非二进 `[3,5,7,101]` 实测 $\|U_3\|_{\mathrm{op}}=7.56>2$）。*诚实边界*：该定理对素数阶乘环 $(\mathbb Z/M_{\mathcal Q}\mathbb Z)^*$（规模 $\sim e^Q$）平均，而 DFI 窗口 $N\asymp Q^2$ 密度仅 $Q^2 e^{-Q}$，不自动推出固定 $N$ 算子范数界。
3. **COE 随机矩阵类、纯 ZFC CRT 二阶矩、无偏实测与无号 Schatten-$2k$ 壁垒（`Theorem A3`）**：
   - 因 $\widetilde U_q^T=\widetilde U_q$ 复对称，真实对称类为 **COE** 而非 Haar $U(M)$：精确有理 Weingarten 给出 $\mathbb E_{\mathrm{COE}}[|\operatorname{Tr}(U_1^*U_2)|^2]=\frac{2M}{M+1}\to 2$（$\mathrm{rms2}\to\sqrt 2=1.414$，实测 `[71,109]` 奇 $N$ 达 **`1.424`**）与 $\mathbb E_{\mathrm{COE}}[|\operatorname{Tr}(U_1^*U_2U_3^*U_4)|^2]=1+\frac{M-1}{(M+1)^3}\to 1$；同时 CRT 正交性在纯 ZFC 下证出 $\mathbb E_{N\bmod q_1q_2q_3q_4}[|T|^2]=\operatorname{Tr}(B_{12}^{(2)}B_{23}^{(2)}B_{34}^{(2)}B_{41}^{(2)})$（误差 `< 1e-13`）。
   - 修正早期按字典序截断的采样偏差后，无偏均匀采样使 `[71,109]` `rms4` 从 `1.135` 回归 **`0.995`**（`|D4/NC|<=0.014`），证明**即使对单个 4-元组证出最优 $|T|\ll_\varepsilon Q^\varepsilon$，在 4-素数和外加绝对值的无号 Schatten-$2k$ 界亦恒锁死于 $\eta\equiv 0$**（无任何节省超越三角不等式 $P$；破 $\tau_3\times\tau_3$ 严格需要 4-素数和的**有号抵消**！）。
   - 法医级分离真小-$N$（`1..20` 正偏）、非光滑 `200s`（`201..220\{210}` 偏差消失）与**素数阶乘/光滑相干**（`210*k` 正尖峰 vs `210*k+1` 零偏及 DFI `6930`），且 100% 局域化于 `Dist3_adj`（`|D4/NC|<=0.019`）。

---

## 三、后 CS 扭转蒸发双线性目标 $\mathcal B_{\mathrm{evap}}(N)$ 的八路精确 `5/4` 锁与 Wigner/Girko 实测

承接 [SV-77](../studies/20261225-429349613-B22无条件推进至5比4与零GL2光滑Lambda2及RH压缩/README.md)、[IP-32](../obstructions/20261225-429349613-第8轮精确5比4与常数2及超图属域和粗糙度奇偶守恒壁垒.md)、[IP-33](../obstructions/20261225-429349613-第9至10轮高秩5比4与Blaschke双生及全局零点壁垒.md) 与 [IP-38](../obstructions/20261225-lXiaoSel1-李刘奇偶投射证伪与高阶Selmer及公开脑洞闭环壁垒.md) §七，对经 `SV-77` Stage-1 CS + 显式 Mellin 分离扭转蒸发后的双线性目标 $\mathcal B_{\mathrm{evap}}(N; t,\chi)$，即便退至严格更强的理想极限 $\delta_u\to 0^+, t=0, \chi=\chi_0$、假设满 Ramanujan（$\theta=0$）并允许光滑边自由分解，在双 Type-II 核心 $[1/2,1)^2\cap\{m_1+m_2\ge 5/4\}$ 全部 **`116/116`** 网格点上，**全部 8 条经典双线性平均路线全军覆没（`0/116` 逃逸）**：

| 路线 | $\mathcal B_{\mathrm{evap}}(N)$ 双线性平均架构 | 精确对偶 LP / 代数封锁证书 | 核心天花板（`0/116`） |
|---|---|---|---|
| **Route I** | 光滑 $q_B$ 单阶段色散 + Kuznetsov（零二阶段 CS） | $H>1$：$\frac34(u_1-y)+\frac14(u_1+3y-1)=u_1-\frac14>0$；$H\le 1$：$u_1+B\in\{m_2,m_1,\frac{m_1+m_2}{2}\}\ge\frac12$ | **精确 `5/4`** |
| **Route II** | 全部 4 种 `Mechanism X` 取向（精确连续 `Fraction` 多面体） | 取向 1–2：$4(m_j-\frac38)\ge\frac12>0$；取向 3–4：$2-\frac12 m_i-\frac32 m_j>0$（**`SV-77` 一阶段 CS 不可逆摧毁 [SV-86](../studies/20261225-lXiaoSel1-光滑Lambda2纯已发表与机制X及合数记录/README.md) `Mechanism X` 的 $5/4\to 3/2$ 窗口！**） | **空集（`0/116`）** |
| **Route III** | 层平均 DI82 谱 CS（$\theta=0$） | $Q=N^{2u_1}<N^{1/2}\iff u_1<\frac14$ | **精确 `5/4`** |
| **Route IV** | DFI $\delta$-法 + 双 $\mathrm{GL}_2$ Voronoi（含 $\mathcal N^*=\frac{N}{u_1'}N^{\delta_u}$） | $\theta\ge\frac12\implies \theta+2u_1<1\iff u_1<\frac14$ | **精确 `5/4`** |
| **Route V** | 精确素/合数互素 2D $(c,r)$-Poisson（$\gcd(Nu,q)=1$）+ 固定-$q$ 双线性 Kloosterman | 修正固定-$q$ 对手指数 **$N^{\frac{1+9u_1}{4}}$** 无条件锁 **`4/3`**（`4/3` 饱和 $O(1)$、`5/4` 收缩）；`5/4` 处受 Haar 算子范数墙 $u_1<\frac15$ 或单 AP $\tau_2$ 开放墙 $\theta=\frac56>\frac23$ 封堵 | **无条件 `4/3` / Haar `1/5` / 开放 `5/6`-AP** |
| **Route VI** | 纯物理空间二阶矩 $\mathcal V(N;U_1)$ | 非循环暴力 Cramer 四元组双射（`48,49,50,60` 零整数误差）精确映射至 $k$-平均同余受限 $\tau_4\times\tau_4$ 行列式卷积 | **映射至 $\tau_4\times\tau_4$** |
| **Route VII** | **新增：$Y_1,Y_2$-Poisson mod $q_Aq_B$ + Parseval/Weil/FKM** | Parseval $2(u_1+B)-1\ge 0$，Weil $3(m_2-\frac12)\ge 0$，FKM 为精确几何平均 $N^{\frac52(m_2-\frac12)}\ge 1$ | **精确边界 $m_2=\frac12$** |
| **Route VIII** | **新增：$y_0$-完备化 mod $q_Aq_Bq_B'$ + Weil/Deligne** | 精确对偶 LP：$\frac23(u_1-y)+\frac13(\frac12 u_1+3B+y-1)\equiv m_2-\frac12\ge 0$（仅触顶角 `(5/6,1/2)`） | **顶角 `(5/6, 1/2)`** |

**实整数 Wigner/Girko 矩阵诊断（`Diagnostic B2`）**：在 `4/3` 墙处直接实测真整数移位除数误差矩阵 $\mathbf E_{u_1,u_1'}(N)$（覆盖 `8000, 8002, 8001`、素数幂 $2^{14}=16384$、素数阶乘倍数 `27720` 与素数阶乘 `30030` 及精确暴力 $\max_{\alpha\in\{\pm 1\}^P}|\alpha^T\mathbf E\alpha|/\mathrm{MT}$），Girko 比值 $\|\mathbf E\|_{\mathrm{op}}/(2\sqrt P\,\mathrm{rms})$ 稳定落在 **`[0.635, 0.918]`**（零异常尖峰），说明真整数本身服从强双线性抵消，上述八路 `5/4` 锁系后 CS 经典解析路线的固有壁垒。

---

## 四、外部手稿 `anon` 跨迁移锐壁垒与两项升级（`#17/#18/#11` 与 `00/01/02/03/06`）

完整文献审计与可回收清单见伴随文献卡[外部手稿 anon 核读与工具回收](../references/20261225-lXiaoSel1-外部手稿anon核读与Lean空真漏洞及工具回收.md)；本卡封存经精确有理/整数复算的四组核心定理与壁垒（`Suites 3–4`）：

1. **`#17` 定理 III 的无条件 3 行函数方程升级（`Theorem M1`）与整数 4+3 重封锁（`Theorems T1/O1, T3/O2`）**：
   - 在 $\mathbb F_3[t]$ 上，3 行有限域函数方程 $|\widehat{\mathbf 1}_{S_h}(\chi)|=3^{(h-s+1)/2}|\widehat{\mathbf 1}_{S_{s-1}}(\chi)|\le 3^{(h+s-1)/2}$ 在 **`2 <= s <= h`**（19,900 组整数对精确验真，并刻画 $s>h$ 处 `(1,3)` 取等与 `(1,4), (2,8)` 反转）零 Weil RH 严格击败 `#17` `MANUSCRIPT.md` Eq. `(14.4)`，把 `#17` 定理 III **无条件升级**至 **$K<\frac23 h+1$** 与峰值 **$Q^{-1/5}$**（$K=\lfloor\frac35 h\rfloor$，较 $Q^{-11/60}$ 净增 $+\frac{1}{60}$），并修补 Eq. `(14.8)` $\min\to\max$ 笔误。
   - 向 $\mathbb Z$ 迁移时：$\mathbb Z/p^{h+c}\mathbb Z$ 横截面正交与 HS 迹界（未平方 $\log^1$、平方 $\log^2$）虽可移植，但被**无 Pellet–Hankel、进位毁 $s=1$ MUB、特征 0 $\ker(\log_p)=\{1\}$ 毁 $1+U_r$、全对抗盲性**四重封死；`#17 §15` 3-块粗糙幺半群 `(15.7)/(15.8)` 与 Piece 1（3 重 FL 筛误差指数 **`7/2` $\tau$**，阈值 $y_A<(3u-1)/4$）虽逐点可迁，但整数 `1+1` 被 **`SV-71` 开内部 `0%`**（[半程除数奇偶局域](../studies/20261225-nap-半程除数奇偶局域与SP33全穷尽/README.md)）、Piece 2-low 依赖特征 3 `(11.1)`、以及 Piece 2-high 的无条件 **Kim–Sarnak `7/64` 爆炸**（精确最大 `399411/200000` [余量 `589/200000`] 爆至 **`210643/100000 = 2.106430 > 2`**，超出余量 **`37.14×`**）彻底封堵。
2. **`#18 §19` 双筛对偶的精确锐 $L^1$ 相变定理（`Theorem T2`）与 `#11` `RCI` 封口**：
   - 对一切总质量 $M>2$，**100% 无条件**证出精确充要 $L^1$ 阈值（将 `#18 §19` 孤立 $M=5$ 四点例升级为完整相变律）：
     $$\inf\bigl\{r(V) : \mathcal B(V)=0,\;\mu(\Omega)=M\bigr\} \;=\; \frac{1}{M-1} \;\Longleftrightarrow\; \sup\bigl\{v_2(V) : \mathcal B(V)=0,\;\mu(\Omega)=M\bigr\} \;=\; 1-\frac{1}{M-1}.$$
   - 双向严格证明：（i）普适 2 项原始见证 $\Phi(x,y)=P(x)v(y)-U(x)v_+(y)\in T$ 给出 $\mathcal B(V)\ge 1-(M-1)\int_C v_+\,d\mu-\int_C v_-\,d\mu$（严格分离 $L^1$ 与 `#18` 的 $L^2$ 判据）；（ii）显式 **4 点（秩-3）**对称非负对偶族 $Z(M, r_+, r_-, x)$ 满足 $Z\ge 0, ZU=M\boldsymbol\mu, Zf=\alpha\boldsymbol\mu, Z_{\pi\pi}=0$，因非零核向量 $\alpha U-Mf\in\ker(Z)$ 强制 $\det(Z)\equiv 0$ 且主 $3\times 3$ 子式 $-\alpha^3(1-r)/x^4<0$ 强制 **$\operatorname{rank}(Z)\equiv 3$**（在 `#18` $M=5$ 矩阵及 10 组极端体制直至 $M=10^6, M=2+10^{-6}$ 上精确 `Fraction` 高斯消元验真）。在整数尺度 $M=\log N$ 处，严格强制正向合数泄漏 $\sum_{\text{comp}}v_+(n)<H_N$，统一 `#18 §19` 与 [SV-79](../studies/20261225-429349613-无条件亚哥德巴赫L2压缩与倍数桥头堡及布尔GRH坍塌/README.md) 亚哥德巴赫压缩阈值，远超在 $r<1$ 即失效的秩-1 `w_-`。
   - `#11` `RCI` 在 `w_-` 与 `w_evil` 上 $A_N$ 命中数完全一致，仅靠循环假设排除强敌，被本仓 `IP-28..33` 与上述 `Theorem T2` 完全覆盖。
3. **`anon #00` Lean 4.36.0 静态审计与 `01/02/03/06` 宏观移位墙**：
   - `00`（Apache-2.0，Lean 4.36.0，`379` 构建闭包文件）纯静态 11 禁用标记扫描 `0` 命中、`0` `HasSum/False` 空真、`21/21` `Audit.lean` 匹配（未做本地 `lake build`）；其 `MRTShortExponentialInput` 对 `SV-79 2B-MR` 短窗平均（$H\to\infty$）给出精确零离散误差 drop-in，但在固定 $H=1$ 与 `w_evil` 上完全失效。
   - `03 §6` 的平移主弧计数 $O(|\nu|^2 L^{2A_0})=O(L^{2B+2A_0})$ 在 $|h|\le L^B$（$X=10^{12}, B=A_0=2$）为精确 **$L^8=3.398\times 10^{11}$**，而在哥德巴赫反射宏观移位 $|\nu|=N$ 上爆至 **$N^2 L^4=5.829\times 10^{29}>X^2$** 吞没全环面；`01` 反射 $\mathrm{GL}_2$（Ramanujan $\tau(n)$ 实测验证）对 `w_-/w_+/w_evil`/奇数 $N$ 全盲，与 `02/06` 均无固定-$N$ 转移通道。

---

## 五、离线复算与越墙重启门槛

```sh
python -E -S -B -X utf8 tools/spectral/check_wave2_c3_schatten4_and_anon_walls.py
```

脚本仅用 Python 3.12 标准库（单线程、无参数、完全离线、零外部仓依赖、实测 `< 8 s`、峰值内存 `< 250 MB`、退出码 `0`），按 5 套测试完整复现：
1. `Suite 1`：1,000 组 CRT+$w$-和拉马努金解耦（含非无平方 $e_3$ 与 $g>1$）、有限和无损丢弃、全部 6 个正面积 $\mathcal A_{\mathrm{dist}}$ 多边形与 10,800 HB 盒、Pre-Kuznetsov $\beta^*=\frac13$ 锁与二维 Selberg `C_3 >= 32`（含 $\theta_{\max}\le\frac58$ vs $\theta_{\max}=1$、$\rho_{\max}>\frac{7}{48}$、1,000 剖面 + 300 非凸二维团）；
2. `Suite 2`：4-Kloosterman 闭环、复合 `kl_general`、非对称 $W_0$ 与 `Cross2`、$U_q(0)$ 全谱、$s_{jl}=\overline{s_{ik}}$；纯 ZFC 真 $P=4$ ($M_{\mathcal Q}=1155$) CRT 界、`sum 1/(q-1)` 与二进 $\sigma_{\max}$；COE Weingarten、纯 ZFC CRT 二阶矩、无偏 `rms4=0.995` 与素数阶乘 `210*k` 局域化；8 路 `5/4` 锁（`0/116` 核心，含连续 `Mechanism X`、$N^{(1+9u_1)/4}$ 与暴力 Cramer）及 `Diagnostic B2` Girko 实测；
3. `Suite 3`：`#17` 2,336 本原特征 FE + 19,900 整数对（`Q^{-1/5}, K<\frac23 h+1`）、$\mathbb Z/p^{h+c}\mathbb Z$ T1/O1、`(15.7)/(15.8)` 与 Kim–Sarnak `7/64` 爆炸（`37.14×`）、`#18 §19` 精确 `Fraction` 秩-3 对偶 `r_*=1/(M-1)`（`M=5` + 10 组极端体制）及 `#11` `RCI`；
4. `Suite 4`：Lean 11-禁用词去注释扫描器自检、`L^8=3.398e11` vs `|\nu|=N -> 5.829e29`、双 $\sqrt N$-粗 `N=4620`、Ramanujan $\tau(n)$ `01` $\mathrm{GL}_2$ 盲性与 `00` `2B-MR` 零离散误差偶-$N'$ 恒等式；
5. `Suite 5`：10 类整数（`105..30030`，含 `2 mod 4`、`0 mod 4`、$p^2\mid N$、$2^k$、素数阶乘与奇数）全对抗电池（`w_-/w_+/w_evil/w_hybrid/2*sinh/f_flip^rand/f_bool^{mod N}`）+ 500/500 `C_3=32` 重优化 + Part A Gram 奇偶盲性 + Route V `4/3` 固定-$q$ 对手饱和。

**越墙重启最低门槛**：
1. 压破二维 Selberg `C_3 = 32` 必须打破 $\beta^*=\frac13$ Pre-Kuznetsov 对角墙以达到翼高 **$\rho_{\max}>\frac{7}{48}$**；
2. 沿 Schatten-4 攻破固定-$N$ 二元 $\tau_3\times\tau_3$ 必须建立 4-素数和的**有号抵消**（将 `Dist4` 与 `Dist3` 压至 $P^{4-4\eta}$）；
3. 在 `B22Separated` 对称对角线 $m_1=m_2=\frac58+\eta$ 跨越 `5/4 -> 4/3`，必须**停留在 CS 之前（Pre-CS）**直接施用 $\mathrm{GL}_2\times\mathrm{GL}_2$/$\mathrm{GL}_3$ 谱互反，或直接对移位除数误差矩阵 $\mathbf E(N)$ 建立固定-$N$ 算子范数界 $\|\mathbf E(N)\|_{\mathrm{op}}\ll N U_1^{-1-\eta}$；
4. 任何单槽 $L^1$ 双筛通道企图突破 `1+1`，必须先突破精确阈值 $r_*=\frac{1}{\log N-1}$（即正合数泄漏 $<H_N$）并同时击穿全对抗电池（`w_-`、`w_+`、`w_evil`、`f_flip^rand`、`f_bool^{mod N}` 与奇数 $N$）。
