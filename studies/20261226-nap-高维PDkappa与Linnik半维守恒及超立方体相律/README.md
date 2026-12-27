# 高维 $\mathrm{PD}(\kappa)$、Linnik 半维守恒与超立方体及 Maynard–Tao 相律（SV-114）

2026-12-26 · 作者 `nap` · [专题复算脚本](verify.py)

**整数二元哥德巴赫猜想（$1+1$）尚未证明，逐偶数筛法奇偶壁垒（$w_- = 1 - \lambda\otimes\lambda$）尚未打破。**

本专题整合四条经独立敌对反审修订后的高维筛法与奇偶相变研究线，系统刻画从有限布尔超立方体 $Q_d = \{-1,+1\}^d$、分层分辨多维泊松–狄利克雷空间 $\mathrm{PD}(1)^d$、广义维数族 $\mathrm{PD}(\kappa)$（含 Linnik 半维守恒桥 $\mathrm{PD}(1/2)$ 与三类 $\kappa=2$ 模型分离），到 Maynard–Tao $(d, m, \theta)$ 筛法相图与 1D/2D 仿射余维数奇偶分离的完整信息论边界。全文全部结论均已吸收独立反审修补，零被证伪断言、零 Lean 形式化、零外部依赖。

> **2026 学术基线说明：** 经典黎曼猜想（RH）与 $\mathrm{GL}(1)$ 狄利克雷广义黎曼猜想（GRH）已于 2026-11-20 由 Levent Alpöge 以 Lean 4 形式化证明并于 2026-11-21 获 Lean FRO 标准公理验真（传统期刊同行评审进行中）；整数 $\mathbb{Z}$ 上 $N$-平均普通 Chowla 猜想已在两点情形（`openai/math` Family 007）与 GRH 下固定位移任意阶情形（`Vlado-V/ordinary-chowla`）建立。下文因此将算术级数水平 $\theta = 1/2^-$ 视作既成基线，同时明示高维与一维奇偶壁垒即使在满 Elliott–Halberstam（$\theta = 1^-$）下仍完整成立，而固定偶数 $1+1$ 依然公开。

| 板块 | 核心已认证结论 | 独立反审关键修补与口径边界 |
| :--- | :--- | :--- |
| **一、Krawtchouk 超立方体奇偶定理** | 精确降维恒等式 $M_{d, 2t+1}^{\mathrm{cube}} = M_{d-1, 2t}^{\mathrm{cube}}$；$k=1,2,3,d-2,d-1$ 闭式公式与 $d=2..10$ 全部 `45/45` 精确强对偶有理表；Lloyd–Hamming Christoffel 下界与**完备二元 Golay 码 $(23,6)\to(24,7) = 4096/4095$** 精确取等；Gauss–Krawtchouk 崩塌律与全部 3 处离散整数根尖锐化 `(9,5,8), (10,6,9), (14,9,13)` | 强对偶 `Fraction` 单纯形同步认证原解与对偶多项式 $Q(w)\in\mathcal{P}_k$；明确区分 $d=1$ 边界（$M_{1,0}^{\mathrm{cube}}=2,\; M_{1,1}^{\mathrm{cube}}=+\infty$）；3 处离散尖锐化均以显式整数根多项式认证 $\mathbb{E}[Q] = 5/2, 25/2, 1323/2$ |
| **二、分层分辨 $\mathrm{PD}(1)^d$、超乘可压律与 Type-III** | 最优 3 参数 Rank-4 紧缩 $M_{\mathrm{2D,marg}}^*(1^-) \le \mathbf{1.314882}$（`f_Uncond5_rep`）与零 $\varepsilon$ 极限达成的 **`<= 1.326622`**（`f_3B_a0`，$\alpha=0$）；2D 三函数 SOS 对偶 **`>= 1.1428630 > 8/7`**；**超乘可压律 $R_{a+b}\ge R_a R_b$**（$R_2 \ge 4.00043407 > 4 \implies O((2.000108)^{-d}) < \frac{1}{2^d-1}$）与 $d=2..5$ 连续夹逼；Type-III 零抽样缺口 Bernstein 认证 **`f_3B_a0 <= 1.7810`** 及 5 层 $\alpha=0$ 存活至 **`a = 0.1300 < 1/6`** | **修补 #1：** Rank-4 非 $(P_1, P_1)$ 偶合数角点 $(-1,+1;-1,+1)$ 精确取 `0`（严禁宣称全部非素对角点严格正），显式补入 $E_\varepsilon \subset \{|h|\le 1/2\}$ 或 $\delta_f > 0$；Rank-3 $\varepsilon=0$ 极限违背精确边缘 $\pm 2/3$，上界由 $\varepsilon>0$ 序列成立；2D SOS 余项 $D$ 明示为多网格数值 Gauss–Legendre 积分而非外向区间算术；$B_\eta^*$ 溢出修正精确 `6.0x` 排列因子 |
| **三、广义 $\mathrm{PD}(\kappa)$ 谱跃变与 Linnik $\mathrm{PD}(1/2)$ 守恒桥** | 证伪 $\kappa \ge 2$ 上的 $1+1/\kappa$ 猜想，确立精确谱值 $M_{\mathrm{spec}}(2)=4/3, M_{\mathrm{spec}}(3)=11/10, M_{\mathrm{spec}}(4)=132/127$ 及全 $m\ge 4$ 严格性；**零积分精确 `PD(2)` Selberg 下界 `>= 1.245924790337499 > 8/7`**；三角形数排斥 $\kappa_c^{(r)} = \binom{r+1}{2}$；Linnik 零缺口收缩算子 $\mathcal{K}_{1/2}$ 认证 $\theta_{\mathrm{force}}^{\mathrm{PD}(1/2)} \in [0.5000, 0.5380]$（`MARGIN_LO = +0.003239 > 0`），$(r_2/4)^m \to \mathrm{PD}(2^{m-1})$ 阶梯、双色守恒 $\frac{1}{2}+\frac{1}{2}=1$ 与非 UFD $d=5$ 精确属不对称 `3:5` 对 `5:3` | **撤回**中点积分偏高的 `1.245926`（超真极值 `+1.21e-6`），以 `deg=8` 有理 Ritz + 精确 `LDL^T` 修补；**撤回**真 $\mathrm{PD}(2)$ $P_1=P_2=0$ 在 $\Theta=0.500$ 崩塌（`L=12,14,16` 严格可行）；明确整数 $\kappa$ 跃变仅对 $M_{\mathrm{spec}}(\kappa)$ 证得；三角形排斥满核锐度仅限 $r=1,2$，于 $r=3,\kappa=5$ 由 5 模整数证人打破；修复 $\mathcal{K}_{1/2}$ 前置系数 bug（`5/4,7/6` $\to$ `4/3,6/5,8/7`）；非 UFD $d=5$ 属公式强化至**全体 $n\ge 1$（含偶数）** |
| **四、Maynard–Tao 相图与 1D/2D 仿射余维数分离** | 双变量 EGF 精确 `Fraction` 认证 $d=2..105$ 全部 12 档 $M_d(\Delta_d)$：**$d=5$（`2.006966 > 2`）击穿 $\theta=1^-$**、**$d=105$（`4.117179 > 4`）击穿 BV/GRH $\theta=1/2$**；$d=3,\theta=1/2$ 连续容斥张量幸存者（`1.4873 < 3/2`）与 `Ewens(4)^d` 有限人工壁垒对照；1D 相干限制 vs. 2D 三元哥德巴赫平面 $\Pi_N$ 不可分解性及 $N \le 50{,}000$ 实数坩埚 | **修补 #2（证伪 $d=4$ 旧宣称）：** 严禁将双侧值 `1.1821` 误作单侧 $M_{+,U}^*(1/4)=1.445269>4/3$（全 $M$ 角点 `-1.0138 < 0`），LR 认证 $d=4$ 连续幸存者严格缩至 **$\theta_{1\mathrm{p}} \le 0.1870$**（$\Theta \le 0.3740$）；**修补 #3（强化不可分解定理）：** 以 $N=8$ 显式分解反例证伪 4 类奇偶判据，改用 16 符号穷举证明 $w_{\mathrm{evil}}^{(3)}$ 对 **$N=6$ 及一切整数 $N \ge 9$** 不可分解（精确可分解集 $\{3,4,5,7,8\}$） |

---

## 0. 记号与约定

遵循 Polymath8（`arXiv:1402.0811`）单义符号规范，全文符号约定如下：

| 符号 | 含义与口径约定 | 出现位置 |
| :--- | :--- | :---: |
| $Q_d,\; w(\varepsilon),\; K_j^{(d)}(w),\; V(d, t)$ | 布尔超立方体 $\{-1,+1\}^d$、奇分量数 $w(\varepsilon)=\#\{i:\varepsilon_i=-1\}$、二元 Krawtchouk 多项式 $\sum_{r=0}^j (-1)^r\binom{w}{r}\binom{d-w}{j-r}$ 与 Hamming 球体积 $\sum_{j=0}^t \binom{d}{j}$ | §1 |
| $M_{d, k}^{\mathrm{cube}},\; M_{d, k, m}^{\mathrm{cube}},\; r^*(d, k)$ | $Q_d$ 上保持 $\le k$ 阶边缘且消去 $w=d$（或 $w\ge m$）的非负 $L^\infty$ 极小极大值；Gauss–Krawtchouk 连续最大根 | §1 |
| $(\Delta^d, \mathbb{E}^{(d\mathrm{D})}),\; P_1,\; \lambda$ | $d$ 重乘积 $\mathrm{PD}(1)^d$ 及其素数归一 Billingsley 测度（$\mathbb{E}^{(d\mathrm{D})}(\{P_1^d\})=1$）、素原子 $P_1=(1)$ 与 Liouville 符号 $\lambda(\mathbf{x})=(-1)^{|\mathbf{x}|}$ | §2–§4 |
| $\mathcal{V}_\theta,\; \mathcal{V}_{\Theta, \mathrm{pure}}^{(d\mathrm{D})},\; \mathcal{V}_{\Theta, \mathrm{full}}^{(d\mathrm{D})}$ | 一维除子空间（$\sigma(S)\le \theta$）、$d$ 维真子集空间（$\max_i \sigma(S_i)<1,\;\sum\sigma(S_i)<\Theta$）与允许 $\sigma(S_i)=1$ 的完整联合空间 | §2–§4 |
| $M_{+,U}^*(\theta),\; M_{+,\mathrm{two}}^*(\theta),\; M_{d\mathrm{D}, (d-1)\text{-}\mathrm{marg}}^*(\Theta)$ | 一维单侧无素数极小极大值、双侧变换 $\frac{2M_{+,U}^*}{M_{+,U}^*+1}$ 与满足全体 $(d-1)$ 坐标边缘 $\mathbb{E}_{\mathbf{x}^{(r)}}[F-1]\equiv 0$ 的 $d$ 维对称极小极大值 | §2–§4 |
| $\epsilon_d^*,\; R_d,\; \Lambda_F^{(d)},\; G_{ij}^{(d)}$ | 非 $P_1^d$ 双侧偏差 $\inf\sup_{\mathbf{x}\neq P_1^d}|F-1|$、压缩因子 $R_d = 1 + 1/\epsilon_d^*$、径向 $d$ 维 Selberg 权及其逆 Laplace Gram 内积 | §2 |
| $T_3,\; Q_4,\; \Omega_5^{\mathrm{in}},\; \mathcal{R}_a,\; \alpha(h)$ | 3/4/5 部内层 $\{x_i<1/2\}$、避开 $[a,1/2)^3$ 的薄角区 $\{x_1+x_2>1-a\}$ 与全局 Liouville 平衡泛函 $\mathbb{E}[\lambda h]$ | §2 |
| $\mathrm{PD}(\kappa),\; \mathrm{Ewens}(\kappa, L),\; \phi_d^{(\kappa)},\; M_{\mathrm{spec}}(\kappa)$ | 维数参数 $\kappa > 0$ 的泊松–狄利克雷律与有限划分测度 $w_\kappa(\pi)=\kappa^{\ell(\pi)}/z_\pi$；特征函数 $(-d/\kappa)^{\ell(\pi)}$ 及其 $\ell$-专依谱极小极大值 | §3 |
| $\mathcal{E}_2[F],\; \kappa_c^{(r)},\; \mathrm{Merge}(\mathrm{PD}(1),\mathrm{PD}(1))$ | 连续 $\mathrm{PD}(2)$ Selberg 能量泛函、$r$ 层排斥临界维数 $\binom{r+1}{2}$ 与无标号合并乘积 $\frac{1}{2}\mathbf{x}\sqcup\frac{1}{2}\mathbf{y}$ | §3 |
| $\Omega_{1/2}(u),\; \mathcal{K}_{1/2},\; r_d(n),\; Q_1, Q_2$ | $\mathrm{PD}(1/2)$ 粗糙计数函数、1D 正 Buchstab 收缩算子、二次型 $x^2+dy^2$ 表示数与判别式 $-20$（$h(-20)=2$）的两个约化型 | §3 |
| $\mathcal{F}_{d, m}^{\mathrm{MT}}(\theta),\; M_d(\Delta_d),\; w_{\mathrm{evil}}^{(d)},\; \Pi_N$ | Maynard–Tao 筛法密度空间与变分泛函 $\sup(d J_d)/I_d$；$d$ 重奇偶杀手 $1+(-1)^{d-1}\prod\lambda_i$；三元哥德巴赫平面 $\{n_1+n_2+n_3=N\}$ | §4 |

---

## 一、精确 Krawtchouk 超立方体奇偶定理与 Golay 码取等

在最简奇偶抽象模型 $Q_d = \{-1,+1\}^d$ 上，按 $S_d$ 对称化将任意保持 $\le k$ 阶奇偶边缘（$\mathbb{E}[f\chi_I]=0,\; 1\le |I|\le k,\; \mathbb{E}[f]=1$）且在 $w \ge m$ 处为零的非负密度 $f : Q_d \to [0, M]$ 精确归约为 $(k+1)$ 约束的二项–Krawtchouk 线性规划（记 $p_w = 2^{-d}\binom{d}{w}$），其强对偶表示为
$$
1 - \frac{1}{M_{d, k}^{\mathrm{cube}}} \;=\; \max_{\substack{Q \in \mathcal{P}_k \\ \mathbb{E}[Q] = 1}} \left(p_d Q(d) - \sum_{w=0}^{d-1} p_w\, Q(w)_-\right).
$$

### 1.1 定理 1.1：超立方体精确降维恒等式与全闭式族

**定理 1.1（降维恒等式与 $k = 1, 2, 3, d-2, d-1$ 精确闭式）：**
1. **奇数边缘降维恒等式：** 对任意 $d \ge 2t + 2$ 与 $t \ge 0$，限制超平面 $\varepsilon_d = -1$ 给出下界 $M_{d, k}^{\mathrm{cube}} \ge M_{d-1, k-1}^{\mathrm{cube}}$，而对跖提升 $F(\varepsilon_1,\dots,\varepsilon_d) = f(-\varepsilon_d\varepsilon_1,\dots,-\varepsilon_d\varepsilon_{d-1})$ 自动消去全部奇数阶特征并匹配所有 $\le 2t$ 阶偶数特征，故精确成立
   $$
   M_{d, 2t+1}^{\mathrm{cube}} \;=\; M_{d-1, 2t}^{\mathrm{cube}} \qquad (\forall\, d \ge 2t+2,\;\; t \ge 0).
   $$
2. **五族闭式解（兼注 $d=1$ 边界 $M_{1,0}^{\mathrm{cube}} = 2,\; M_{1,1}^{\mathrm{cube}} = +\infty$）：**
   - 极大边缘 $k = d - 1$：$M_{d, d-1}^{\mathrm{cube}} \equiv \mathbf{2}$（$\forall\, d \ge 1$），唯一极值即 $w_{\mathrm{evil}}^{(d)}(\varepsilon) = 1 + (-1)^{d-1}\prod_{i=1}^d \varepsilon_i$；
   - 一维边缘 $k = 1$：$M_{d, 1}^{\mathrm{cube}} = \dfrac{2^{d-1}}{2^{d-1}-1}$（$\forall\, d \ge 2$）；
   - 二阶与三阶边缘 $k = 2, 3$：
     $$
     M_{d, 2}^{\mathrm{cube}} \;=\; \frac{2^d}{2^d - (2\lfloor d/2 \rfloor + 2)} \;\; (d \ge 3), \qquad
     M_{d, 3}^{\mathrm{cube}} \;=\; M_{d-1, 2}^{\mathrm{cube}} \;=\; \frac{2^d}{2^d - 4\lceil d/2 \rceil} \;\; (d \ge 4);
     $$
   - 余维 2 边缘 $k = d - 2$：$M_{2m, 2m-2}^{\mathrm{cube}} = M_{2m+1, 2m-1}^{\mathrm{cube}} = \dfrac{4m}{2m+1}$（$\forall\, m \ge 1$）。

下表经由独立生成函数 $(1-z)^w(1+z)^{d-w}$ 与精确 `Fraction` 两阶段强对偶单纯形（原值严格等于对偶值）全部认证（`45/45`）：

| $d$ | $k = 1$ | $k = 2$ | $k = 3$ | $k = 4$ | $k = 5$ | $k = 6$ | $k = 7$ | $k = 8$ | $k = 9$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `2` | **`2`** | — | — | — | — | — | — | — | — |
| `3` | `4/3` | **`2`** | — | — | — | — | — | — | — |
| `4` | `8/7` | `8/5` | **`2`** | — | — | — | — | — | — |
| `5` | `16/15` | `16/13` | `8/5` | **`2`** | — | — | — | — | — |
| `6` | `32/31` | `8/7` | `16/13` | `12/7` | **`2`** | — | — | — | — |
| `7` | `64/63` | `16/15` | `8/7` | `32/23` | `12/7` | **`2`** | — | — | — |
| `8` | `128/127` | `128/123` | `16/15` | `32/27` | `32/23` | `16/9` | **`2`** | — | — |
| `9` | `256/255` | `256/251` | `128/123` | `64/57` | `32/27` | `16/11` | `16/9` | **`2`** | — |
| `10` | `512/511` | `256/253` | `256/251` | `128/121`* | `64/57` | `400/319` | `16/11` | `20/11` | **`2`** |

*\*$(10, 4)$ 处 $K_2^{(9)}$ 具整数根 $\{3, 6\}$，$1024/(1024 - 56) = 128/121$ 精确命中 Lloyd 下界。*

### 1.2 定理 1.2：Lloyd–Hamming Christoffel 下界、完备 Golay 码取等与三处离散根尖锐化

**定理 1.2（Lloyd–Hamming 下界与完备二元 Golay 码精确取等）：** 对一切 $d \ge 2$ 与 $2t \le d - 1$，取 Christoffel 再生核 $Q(w) = \bigl(\sum_{j=0}^t (-1)^j K_j^{(d)}(w)\bigr)^2 / V(d, t) = \bigl(K_t^{(d-1)}(w)\bigr)^2 / V(d, t) \ge 0$（其零点恰为 **Lloyd 多项式** $K_t^{(d-1)}$ 的根），立得
$$
M_{d, 2t}^{\mathrm{cube}} \;\ge\; \frac{2^d}{2^d - V(d, t)}, \qquad
M_{d, 2t+1}^{\mathrm{cube}} \;=\; M_{d-1, 2t}^{\mathrm{cube}} \;\ge\; \frac{2^{d-1}}{2^{d-1} - V(d-1, t)}.
$$
在**完备二元 Golay 码维数 $(d, k) = (23, 6)$**（$t = 3$）处，$K_3^{(22)}$ 的全部 3 个根恰为整数 $\{7, 11, 15\}$，容许权重 $z = \bigl(\frac{1}{969}, \frac{4}{4199}, \frac{1}{969}\bigr) \in (0, 1)^3$ 满足 $a = (253, 1288, 506)$ 且 $1 + 253 + 1288 + 506 = 2048 = V(23, 3) = 2^{11}$。对全部 24/25 个权重与 $j = 0..7$ 阶矩逐项盲检，严格认证精确等式
$$
M_{23, 6}^{\mathrm{cube}} \;=\; M_{24, 7}^{\mathrm{cube}} \;=\; \frac{2^{23}}{2^{23} - 2^{11}} \;=\; \mathbf{\frac{4096}{4095}}.
$$

**定理 1.3（Gauss–Krawtchouk 崩塌阈值与 3 处离散整数根尖锐化）：** 记连续最大根 $r^*(d, k) := x_{\max}(K_{(k+1)/2}^{(d)})$（奇 $k$）或 $1 + x_{\max}(K_{k/2}^{(d-1)})$（偶 $k$）。只要 $m - 1 < r^*(d, k)$ 即有 $M_{d, k, m}^{\mathrm{cube}} = +\infty$；对 $k = 1, 2, 3, 4$ 精确闭式崩塌条件分别为 $m \le \lceil d/2\rceil$、$m \le \lfloor d/2\rfloor + 1$、$m \le \lceil(d+\sqrt{d})/2\rceil$ 与 $m \le \lceil(d+1+\sqrt{d-1})/2\rceil$（跨 $d = 2..22$ 零例外）。在 $2 \le d \le 14$ 全部 `91` 个对 $(d, k)$ 中，恰有 **3 处**利用整数相邻双根 $(w-a)(w-a-1) \ge 0$ 将可行门限再推高 1 格（$m_{\mathrm{feas}} = \lceil r^*\rceil + 2$），均由显式整数根 Farkas 多项式认证（在 $w \in \{0,\dots,m-1\}$ 上非正且 $\mathbb{E}[Q] > 0$）：
- **$(d=9, k=5, m=8)$：** $Q(w) = (w-7)(w-2)^2(w-4)(w-5)$，$\mathbb{E}[Q] = +\frac{5}{2}$；
- **$(d=10, k=6, m=9)$：** $Q(w) = w(w-8)(w-3)^2(w-5)(w-6)$，$\mathbb{E}[Q] = +\frac{25}{2}$；
- **$(d=14, k=9, m=13)$：** $Q(w) = (w-12)(w-1)(w-2)(w-4)(w-5)(w-6)(w-7)(w-9)(w-10)$，$\mathbb{E}[Q] = +\frac{1323}{2}$。

---

## 二、分层分辨 $\mathrm{PD}(1)^d$、Rank-4 紧缩、超乘可压律与 Type-III 三线性相界

### 2.1 二维 $\mathrm{PD}(1)\times\mathrm{PD}(1)$ 变分律、Rank-4 紧缩（含修补 #1）与三函数 SOS 对偶

在对称二维乘积空间 $\mathrm{PD}(1)\times\mathrm{PD}(1)$（仅禁止素对 $(P_1, P_1)$，边缘条件写为 $\sigma$-有限精确形式 $\mathbb{E}_{\mathbf{y}}[F(\mathbf{x},\mathbf{y}) - 1] \equiv 0$，端点严格取真子集 $\theta = 1^-,\; \Theta = 2^-$）上：
1. **双线性张量提升与素切片坍缩：** 对任意 $f \in 1 + \mathcal{V}_\theta^\perp$（$f(P_1)=0,\; 0 \le f \le M \le 2$），$F(\mathbf{x},\mathbf{y}) = 1 - (1-f(\mathbf{x}))(1-f(\mathbf{y}))$ 保持精确范围 $[0, M]$、精确边缘 $\equiv 1$ 与完整联合正交性 $\mathcal{V}_{2\theta, \mathrm{full}}^{(2\mathrm{D})}$。加入一维素切片已证 GRH 后精确坍缩回一维：$M_{\mathrm{2D+PS}}^*(2\theta; \theta) = M_{+, U}^*(\theta)$（在 $\Theta = 1, \theta_{\mathrm{ps}} = 1/2$ 处位于 `[1.335500, 1.487300]`，零 Chowla `<= 1.659500`）。
2. **边缘刚性、非乘积分离与越过 $\Theta = 3/2$ 的非对称 $\lambda$-提升：** 任何 $F \in 1 + (\mathcal{V}_{1^-,\mathrm{pure}}^{(2\mathrm{D})})^\perp$ 必满足 $\mathbb{E}_{\mathbf{y}}[F(\mathbf{x},\mathbf{y})] \equiv 1 + c\,\lambda(\mathbf{x})$（`Ewens(4,6,8,10)` 上 $\dim(\mathcal{V}_{L-2}^\perp) = 1$）。Rank-3 序列 $F_{\Theta, p}^{(\varepsilon)}$（$\varepsilon > 0$；注：点态 $\varepsilon = 0$ 极限 $F_{2/3, 1/3}$ 因 $\mathbb{E}[-\mathbf{1}_{P_1}] = -1 \neq 0$ 在每一点违背精确边缘 $\pm 2/3$，上确界 $\le 4/3$ 由 $\varepsilon > 0$ 序列确立）已证纯二维 CRT 严格弱于一维已证 GRH：$M_{\mathrm{2D, marg}}^*(1^-) \le \frac{4}{3} < 1.3355 \le M_{+, U}^*(1/2)$。在 $\Theta \in (1, 2^-]$ 上，非对称 $\lambda$-提升 $F_\delta^{\mathrm{asym}} = 1 + (2p-1)\lambda\otimes\lambda - p(h_\delta\otimes\lambda + \lambda\otimes h_\delta)$（$p = \frac{2}{6-M_\delta}$）证明 $M_{\mathrm{2D, full}}^*(\Theta) \le \frac{8}{6 - M_{+,U}^*(\Theta-1)}$（在 $\Theta = 3/2$ 处落于 `[32/23 = 1.39130, 1.77277]`，在 $\Theta = 1.65$ 处仍严格低于 `2` 达 `<= 1.98894`），并由二维 $\kappa=2$ Selberg 下界 $\frac{8}{8-\Theta^2}$ 锁死精确终点 $M_{\mathrm{2D, full}}^*(2^-) = 2$。
3. **定理 2.1（最优 3 参数 Rank-4 奇偶耦合核与反审修补 #1）：** 设 $f = 1 + h \in 1 + \mathcal{V}_{1/2}^\perp$（$h \in L^1(\mathbb{E}),\; h(P_1)=-1,\; h \in [-1, \eta],\; \eta \in [0, 1)$），$\alpha = \mathbb{E}[\lambda h]$，$v_\varepsilon = \lambda h - \alpha\varepsilon\mathbf{1}_{E_\varepsilon} \in \mathcal{V}_0^\perp$（$\alpha = 0$ 时直接取 $\varepsilon = 0$）。解绑系数得精确对偶最优 Rank-4 核：
   $$
   F_2^*(\mathbf{x}, \mathbf{y}) \;=\; 1 + \frac{\eta - \eta^2}{1 + \eta + \eta^2}\lambda(\mathbf{x})\lambda(\mathbf{y}) + \frac{\eta}{1 + \eta + \eta^2}\bigl(v_\varepsilon(\mathbf{x})\lambda(\mathbf{y}) + \lambda(\mathbf{x})v_\varepsilon(\mathbf{y})\bigr) - \frac{1}{1 + \eta + \eta^2} h(\mathbf{x})h(\mathbf{y}),
   $$
   给出精确闭式上界（严格优于旧绑系数界 $\frac{2(3+2\eta-\eta^2)}{5+2\eta-\eta^2}$，即 `1.320197` 与 `1.327943`）：
   $$
   M_{\mathrm{2D, marg}}^*(1^-) \;\le\; \frac{(1 + \eta)^2}{1 + \eta + \eta^2} \;=\; \frac{4}{3} - \frac{(1 - \eta)^2}{3(1 + \eta + \eta^2)} \;<\; \frac{4}{3}.
   $$
   - **反审修补 #1（严格非负条件）：** 在全部 16 个极值角点 $(h_x,\lambda_x; h_y,\lambda_y) \in \{-1,\eta\}\times\{\pm 1\}\times\{-1,\eta\}\times\{\pm 1\}$ 中，除 $(P_1, P_1)$ 外，**偶合数角点 $(-1, +1; -1, +1)$ 亦精确取 `0`**；故若 $\alpha \neq 0$ 且 $\delta_f := \inf_{\mathrm{comp}} f = 0$，任意覆盖 $\{h=-1,\lambda=\mathrm{sgn}(\alpha)\}$ 的 $E_\varepsilon$ 均会造成 $F_2^* = -c_2|\alpha|\varepsilon < 0$。**修补假设：** 显式要求 **$E_\varepsilon \subset \{|h| \le 1/2\}$**（因 $h \in L^1(\mathbb{E})$ 恒具无穷测度，使 $E_\varepsilon$ 上一致严格正）**或 $\delta_f > 0$**。两者对下列两例均严格满足：
     - 代入零抽样缺口 Bernstein 认证的 `f_Uncond5_rep`（$\eta = 0.659500,\; \delta_f \ge 0.00454$）：**$M_{\mathrm{2D, marg}}^*(1^-) \le \mathbf{1.314882} < 4/3$**（精确 `1.31488127`）；
     - 代入下文零抽样缺口 Bernstein 认证的 **`f_3B_a0`**（$\eta = 0.780627,\; \delta_f \ge 0.045094,\; \alpha = 0$）：**无需 $\varepsilon \to 0$ 极限直接达成 $M_{\mathrm{2D, marg}}^*(1^-) \le \mathbf{1.326622} < 4/3$**（精确 `1.32662142`）。
4. **定理 2.2（精确有理三函数 2D SOS 对偶击穿 $8/7$）：** 取 $F_0(s)=(1-2s)_+^2$、$F_1(s)=(1-4s)_+^2$ 与 $C^2$ 光滑权 $F_2(s)=(1-\frac{4}{3}s)_+^3(1+\frac{8}{3}s)$，其精确二维逆 Laplace Gram 内积满足 $G_{00}=8,\; G_{11}=32,\; G_{12}=-\frac{32}{27} < 0,\; G_{22}=\frac{16}{3}$。取 $c = \frac{1}{2500},\; d = \frac{3}{25000}$，点态恒等式 $W = \Lambda_{F_0}^2 + d\Lambda_{F_1}^2 + 2c\Lambda_{F_1}\Lambda_{F_2} = A - B$（$A = \Lambda_{F_0}^2 + (\sqrt{d}\Lambda_{F_1}+\frac{c}{\sqrt{d}}\Lambda_{F_2})^2 \ge 0,\; B = \frac{c^2}{d}\Lambda_{F_2}^2 \ge 0$，无需矩阵 Cholesky）给出精确有理期望 $\mathbb{E}[W]=\frac{675244}{84375}$、$\mathbb{E}[A]=\frac{675844}{84375}$、$A(P_1,P_1)=\frac{75169}{75000}$。截断至 $k_1, k_2 \le 5$ 计算 $D = \mathbb{E}_{\mathrm{dom}}[\min(A, B)]$，在三档加密 Gauss–Legendre 网格（极差 `3.5e-7`）与独立 `GL5+mid3` 网格（`1.14286673`）上一致给出
   $$
   M_{\mathrm{2D, marg}}^*(1^-) \;\ge\; M_{\mathrm{2D, pure}}^*(1^-) \;\ge\; \mathbf{1.1428630} \;>\; \frac{8}{7} = 1.14285714\dots
   $$
   *证据口径注明：* Gram 矩阵与 $A - B$ 分解均为精确 `Fraction` 恒等式，但非负余项积分 $D$ 采用多网格高阶数值 Gauss–Legendre 积分（而非外向舍入区间算术）。二次 SOS 难逼近有限 `Ewens(8) >= 1.3090` 的机理在于“二维二次双壁垒”：$\Lambda_{F_0}$ 的三阶差分零点集（$O(c)$）与余维 1 变号零面（$O(c^{3/2})$）。

### 2.2 定理 2.3：全 $(d-1)$-边缘崩塌、超乘可压律 $R_{a+b}\ge R_a R_b$ 与 $d = 2..5$ 连续夹逼

在布尔超立方体 $Q_d$ 上，施加 $(d-1)$ 阶边缘会将 $M_{d, d-1}^{\mathrm{cube}}$ 永久锁死在 `2`；然而在分层分辨的 $\mathrm{PD}(1)^d$ 上，区分 $P_1$ 与 $P_{\ge 3}$ 使该锁定对**一切 $d \ge 2$** 指数崩塌至 `1`！

**定理 2.3（超乘可压律与全维 $\kappa = d$ Selberg 下界）：**
1. **闭式 $F_{\mathrm{GL}}^{(d)}$ 崩塌：** 令 $F_{\mathrm{GL}}^{(d)}(\mathbf{x}) := 1 + \frac{1}{2^d - 1}\bigl[\prod_{i=1}^d(\lambda(\mathbf{x}^{(i)}) - 2g_\varepsilon(\mathbf{x}^{(i)})) - (-2)^d\prod_{i=1}^d g_\varepsilon(\mathbf{x}^{(i)})\bigr]$，满足全部 $\bigotimes_{i=1}^d \mathcal{V}_{1^-}$ 约束与全部精确 $(d-1)$-坐标边缘 $\mathbb{E}_{\mathbf{x}^{(r)}}[F-1]\equiv 0$，证得 $M_{d\mathrm{D}, (d-1)\text{-}\mathrm{marg}}^*(1^-) \le \frac{2^d}{2^d - 1}$。
2. **超乘可压律（$S_{a+b}$-对称化）：** 记 $\epsilon_d^* := \inf\sup_{\mathbf{x}\neq P_1^d}|F-1|$ 与 $R_d := 1 + 1/\epsilon_d^*$。以 $G_A = (-1)^{a-1}g_\varepsilon^{\otimes a},\; G_B = (-1)^{b-1}g_\varepsilon^{\otimes b}$ 构造 Rank-3 乘积压缩器 $F_{A+B} = 1 - p_1 G_A H_B - p_2 H_A G_B + (p_1+p_2-1)H_A H_B$ 并作 $S_{a+b}$-对称化，精确保持全部 $(a+b-1)$-坐标边缘与 $\mathcal{V}_{1^-,\mathrm{pure}}^{((a+b)\mathrm{D})}$ 正交性，且等衡三个偏差项导出精确超乘不等式
   $$
   R_{a+b} \;\ge\; R_a \cdot R_b \qquad (\forall\, a, b \ge 1).
   $$
   借助 `f_3B_a0` 的 15 角点精确 `Fraction` 证书得 $\epsilon_2^* \le 0.33328511 < 1/3$ 与 **$R_2 \ge 4.00043407 > 4$**（$\sqrt{R_2} > 2.000108$），从而对**一切 $d \ge 2$** 严格击败 $2^{-d}$ 速率：
   $$
   M_{d\mathrm{D}, (d-1)\text{-}\mathrm{marg}}^*(1^-) - 1 \;\le\; \frac{1}{R_2^{\lfloor d/2\rfloor}\, 2^{d \bmod 2} - 1} \;=\; O\!\bigl((2.000108)^{-d}\bigr) \;<\; \frac{1}{2^d - 1}.
   $$
   （注意：仅当额外强加 $(d-1)$-素**除子切片** $F(P_1^{d-1}, \cdot) - 1 \in \mathcal{V}_{1^-}^\perp$ 时，天花板才会立刻恢复至 `2`。）
3. **全维 $\kappa = d$ Selberg 下界与负径向交叉项：** 由 $d$ 维逆 Laplace 对角化，径向权 $F_0^{(d)}(s)=(1-s/z)_+^d$ 给出普遍下界 $M_{d\mathrm{D, pure}}^*(\Theta) \ge \frac{2^d d!}{2^d d! - \Theta^d}$，且径向三函数交叉 Gram 项对所有 $d = 2..5$ 严格为负（`-32/27, -896/27, -96256/243, -40960/9`）。

| 维数 $d$ | 超立方体 $M_{d,1}^{\mathrm{cube}}$ / $M_{d,d-1}^{\mathrm{cube}}$ | 已认证解析下界（$\kappa=d$ Selberg / SOS） | 闭式 $F_{\mathrm{GL}}^{(d)}$ 上界 | 精确 `Fraction` 分层分辨上界 |
| :---: | :---: | :---: | :---: | :---: |
| **`2`** | `2` / `2` | **`1.1428630`**（$> 8/7$，数值 SOS） | `4/3`（`1.333333`） | **`1.314882`**（最优 Rank-4；$\varepsilon=0$ `1.326622`） |
| **`3`** | `4/3` / `2` | **`48/47`**（`1.021277`） | `8/7`（`1.142857`） | **`1.129730`**（13 项精确 `Fraction` 证人） |
| **`4`** | `8/7` / `2` | **`384/383`**（`1.002611`） | `16/15`（`1.066667`） | **`1.066652`**（精确代数 $R_4 \ge R_2^2 > 16$） |
| **`5`** | `16/15` / `2` | **`3840/3839`**（`1.000260`） | `32/31`（`1.032258`） | **`1.025826`**（45 项精确 `Fraction` 证人） |
| $d \to \infty$ | $1 + \frac{1}{2^{d-1}-1}$ / **`2`** | $1 + \frac{1}{2^d d! - 1}$ | $1 + \frac{1}{2^d - 1}$ | $1 + O((2.000108)^{-d})$（严格 $< 2^{-d}$） |

### 2.3 定理 2.4：一维 Type-III 三线性相界、`f_3B_a0 <= 1.7810` 与 5 层存活至 $a = 0.1300$

在一维 $\mathrm{PD}(1)$ 已证 GRH 水平（$\theta = 1/2$）上，三类自然 Type-III 三线性机制彻底分离：
1. **Model 3B-强（全部 3 路拆分 $< 1/2$）：** 几乎所有 $k \ge 3$ 内层划分均被钉住（唯一零测例外为 $(1/4)^4$），剩余集 $\{x_1 > 1/2\}$ 上 $W_{\mathrm{step}}^{(1/2)} \equiv \mathbf{1}_{P_1}$，**零 Hooley 直接代数崩塌 (`X`)**。
2. **Model 3B-弱（仅钉住三素数积 $T_3$）：** $k \le 4$ 虽受阻，但解锁 $k = 5$（$\Omega_5^{\mathrm{in}}$）后即使在精确 $\alpha = 0$（$\mathbb{E}[\lambda h] = 0$，零 Chowla）下仍完全存活！19 系数纯多项式 **`f_3B_a0`**（在 $T_3$ 与全部 $k \ge 6$ 上恒为 $1$）通过精确 `Fraction` Billingsley 级联认证（`S3..S0 == 0/1`, `d(Elam)/dw4[0] == 16/3`, `Elam == 0/1`）及**8 个有理单纯形上的 100% 零抽样缺口外向舍入 Bernstein 剖分**，严格认证
   $$
   f_{\mathrm{3B, a0}}(\mathbf{x}) \;\in\; [\mathbf{+0.045094},\; \mathbf{1.780627}] \;\subset\; (0,\; \mathbf{1.7810}].
   $$
3. **Model 3A-下界（$[a, 1/2)^3$）与对称盒（$[1/3-\delta, 1/3+\delta]^3$）：** 3-箱装箱精确阈值为 $a = 1/6$（$a \le 1/6 \iff$ 避盒区为 $\mathcal{R}_a = \{x_1 < 1/2,\; x_1+x_2 > 1-a\}$）。在 $k \le 4$ 上精确临界根为 $a_3^* = \mathbf{0.19888543}$ 与 $\delta_3^* = \mathbf{0.14786945}$（注：零溢出平衡盒 $B_\eta^*$ 的 $P_2$ 溢出须计入全部 $3! = 6$ 个排列，真实常数为 `0.15356 << 1`，仍按 $O(1/\ln(\varepsilon/\eta)) \to 0$）。然而一旦解锁 $k = 5$，在 $W_{\mathrm{step}}^{(1/2)} \equiv +4$ 核 $K_4(a)$ 与 4 部缓冲盒 $Q_{4,\mathrm{help}}(a, q_0)$ 上配合 $B_\eta^*$ 调零 $\alpha$，构造出显式有界 5 层 $\alpha = 0$ 无素数密度（$f \equiv 1$ 于 $k \ge 6$），**一路存活至 `a = 0.1300 < 1/6 < a_3^*`**（`f_min >= +0.0200 > 0`），一举抹除整个对称盒 $k \le 4$ 强迫窗口 $\delta \in (\delta_3^*, 1/6]$；对偶侧则证明任意 $C^1$ 单调斜坡权 $W_\phi \in \mathcal{V}_{1/2}$ 均满足 $\lim_{a\to 0^+}\mathbb{E}_{P^{\mathrm{out}}}[(W_\phi)_+] \ge 1 = W_\phi(P_1)$（Campbell 精确极限 $= 1$），单线性斜坡无法闭合全 $k$ 下界。

---

## 三、广义 $\mathrm{PD}(\kappa)$ 谱跃变、三角形排斥与 Linnik $\mathrm{PD}(1/2)$ 半维守恒桥

### 3.1 定理 3.1：Radon–Nikodym 同构、$\kappa \to 1$ 精确斜率、证伪 $1+1/\kappa$ 与全 $m \ge 4$ 严格性

1. **Radon–Nikodym 同构与 $\kappa \to 1$ 精确斜率：** 对一切 $\kappa > 0$，素数归一 Billingsley 测度满足 $d\mu_\kappa^{\mathrm{Bill}} = \kappa^{\ell-1}d\mu_1^{\mathrm{Bill}}$（有限划分精确恒等式 $w_\kappa(\pi) = \kappa\cdot\kappa^{\ell(\pi)-1} w_1(\pi)$）。对 Iwaniec 组合 $\beta$-筛极限 $\beta_\kappa^{\mathrm{comb}}$，在坍缩 Hankel 围道前将 $f_\kappa(z)+f_\kappa'(z)$ 拆为 $(1-\kappa) + [f_\kappa+f_\kappa'-(1-\kappa)]$，配合精确原函数 $U(t) = \frac{1-e^{-t}}{t}e^{\mathrm{Ein}(t)}$（$I_1 = e^\gamma - 1$）证得双侧精确导数
   $$
   \left.\frac{d\beta_\kappa^{\mathrm{comb}}}{d\kappa}\right|_{\kappa=1} \;=\; 2e^\gamma - 1 \;\approx\; 2.56214484.
   $$
2. **超临界谱核 $\phi_d^{(\kappa)}$ 与证伪 $1 + 1/\kappa$（$\forall\, \kappa \ge 2$）：** 对任意 $\kappa > 0$ 与 $d \in \mathbb{Z}_{\ge 1}$，特征函数 $\phi_d^{(\kappa)}(\pi) = (-d/\kappa)^{\ell(\pi)}$ 恒正交于 $\mathcal{V}_{L-(d+1)}$（Stirling 平移算子给出 $\ell$-专依零空间精确维数 $m_0 - 1$，非整数模式产生 $-\frac{\sin(\pi\alpha)}{\pi\kappa}\neq 0$ 泄漏），且在 $\Delta$ 上一致有界**当且仅当 $1 \le d \le \lfloor\kappa\rfloor$**。有限检验 $r = L - 2$ 强行扼杀了 $d \ge 2$ 模式，而在真正连续极限 $\theta = 1^-$ 上，启用全部 $\lfloor\kappa\rfloor$ 个有界模式直接**证伪 $\kappa \ge 2$ 上的 $M_{+, U}^*(\kappa, 1^-) = 1 + 1/\kappa$**：
   - $\kappa \in [1, 2)$：$M_{\mathrm{spec}}(\kappa) = 1 + \frac{1}{\kappa}$（$2 \to \frac{3}{2}$）；
   - **$\kappa = 2$：** $f^{(2)}(\ell) = 1 + \frac{8}{3}(-\frac{1}{2})^\ell - \frac{1}{3}(-1)^\ell \in [\frac{2}{3}, \frac{4}{3}]$，认证 **$M_{+,U}^*(2, 1^-) \le M_{\mathrm{spec}}(2) = \mathbf{4/3} < 3/2$**；
   - $\kappa = 2.5$ 达精确 `207/175`，$\kappa \to 3^-$ 达 `10/9`；
   - **$\kappa = 3$：** $f^{(3)}(\ell) = 1 + \frac{27}{5}(-\frac{1}{3})^\ell - \frac{27}{20}(-\frac{2}{3})^\ell + \frac{1}{10}(-1)^\ell \in [\frac{9}{10}, \frac{11}{10}]$，认证 **$M_{\mathrm{spec}}(3) = \mathbf{11/10} < 4/3$**；
   - **$\kappa = 4$：** 精确有理原解 $c = [\frac{1184}{127}, -\frac{472}{127}, \frac{96}{127}, -\frac{5}{127}]$（所有 $\ell \ge 12$ 满足 $f_4(\ell) > \frac{112}{127} > 0$）匹配正对偶 $(1, \frac{478}{75}, \frac{48}{5}, \frac{512}{75}, \frac{13}{5})$，认证精确 **$M_{\mathrm{spec}}(4) = \mathbf{132/127}$**。
   - *口径精确限定：* 整数 $\kappa = 2, 3, \dots$ 处的向下跃变严格证得的是 $\ell$-专依谱极值 $M_{\mathrm{spec}}(\kappa)$（已足以无条件证伪 $1+1/\kappa$）；无约束连续常数 $M_{+, U}^*(\kappa, 1^-)$ 本身在 $\kappa = 2$ 处是否跃变仍属公开问题（$\kappa = 2^-$ 的最佳连续下界为下文 Selberg 值 `1.2459 < 4/3`）。
3. **Vandermonde–二项式下界与全 $m \ge 4$ 严格性完证：** 多项式 $P_m(x) = x\prod_{d=1}^{m-1}(1+\frac{m}{d}x)$ 证得 $M_{\mathrm{spec}}(m) \ge M_m := 1 + \frac{1}{\binom{2m-1}{m}}$（对 $m = 1, 2, 3$ 精确取等：`2, 4/3, 11/10`）。对唯一极值候选 $f^*$ 施加消去算子 $\prod_{d=1}^{m-1}(1+\frac{d}{m}E^{-1})$ 得精确闭式
   $$
   f^*(m+2) - M_m \;=\; \frac{(m-1)!}{2 m^{m-1}}\!\left[(m - 3) - \frac{m + 1}{\binom{2m-1}{m}}\right],
   $$
   它在**一切整数 $m \ge 4$** 上严格为正（$m - 3 \ge 1 > \frac{5}{35} \ge \frac{m+1}{\binom{2m-1}{m}}$），彻底补齐 $m \ge 4$ 严格不等式证明。

### 3.2 定理 3.2：零积分精确 $\mathrm{PD}(2)$ Selberg 下界、三角形排斥锐度与三类 $\kappa=2$ 模型分离

1. **零积分认证 $\mathrm{PD}(2)$ Selberg 下界（撤回中点偏高值 `1.245926`）：** 由 $\kappa$ 维主生成函数 $\bigl(\frac{(1-xu)(1-xv)}{(1-x)(1-xuv)}\bigr)^\kappa$ 导出连续 $\mathrm{PD}(2)$ Selberg 能量泛函 $\mathcal{E}_2[F] = \frac{1}{2}\int_0^z [w(1-w)(F'')^2 + 2(F')^2]\,dw$（$F(0)=1, F(z)=F'(z)=0$）。其精确锥形 Legendre Euler–Lagrange 级数解 $H(w)=\sum_{n\ge 0} h_n w^n$（$h_0=1,\; h_{n+1}=\frac{n^2+n+2}{(n+1)^2} h_n \le h_n$）给出 30 位精确有理夹逼：
   - $\theta = 1.00$（$z = 1/2$）：$\mathcal{E}_2^* = 5.066283836727254833\dots$，$M_{\mathrm{Sel}}^*(2, 1^-) = \mathbf{1.245924790337520848\dots}$（**严格证伪**中点数值积分得到的 `1.245926`，后者超真极值 `+1.21e-6`；$\theta = 0.75$ 真值 `1.1309423107` 亦证伪旧值 `1.130943`）。
   - 用 8 次多项式精确有理 Ritz 配合精确 `LDL^T` 正定分解（$\min D_i > 0$，**零数值积分误差**），严格认证
     $$
     M_{+, U}^*(2, 1^-) \;\ge\; \mathbf{1.245924790337499} \;>\; \frac{8}{7} = 1.14285714\dots
     $$
2. **三角形数 $r$-层排斥定理与 $r = 3, \kappa = 5$ 破界证人：** 唯一消去 $P_1,\dots,P_r$ 的极小 $r$-模密度 $f_r^{(\kappa)}(\ell)$ 满足 $f_r^{(\kappa)}(r+2) = (\prod_{d=1}^r (1+d/\kappa))(1 - \binom{r+1}{2}/\kappa)$，配 Newton 对数凹性证明其非负**当且仅当 $\kappa \ge \kappa_c^{(r)} = \binom{r+1}{2} = 1, 3, 6, 10, \dots$**。但跨全部 $\lfloor\kappa\rfloor$ 个有界模式时，**锐度严格限于 $r = 1$（$\kappa_c^{(1)} = 1$）与 $r = 2$（$\kappa_c^{(2)} = 3$，加 $d=3$ 模压至精确 `2`）**：在 $r = 3$ 时，$\kappa = 4.9$（4 模）已可行，而在 $\kappa = 5 < 6$ 处显式 5 模整数系数证人 $c = [185, -190, 85, -15, 1]$ 给出 $f(1)=f(2)=f(3)=0$ 且对**全部 $\ell \ge 4$** 满足 $0 < f(\ell) \le \frac{288}{125} = 2.304$。
3. **三类 $\kappa = 2$ 模型分离与证伪真 $\mathrm{PD}(2)$ 在 $\Theta = 0.500$ 崩塌：** 严格区分三类 $\kappa = 2$ 空间：(A) **真 $\mathrm{PD}(2)$**（由 $\tau(m)$ 加权 $\{m \le N\}$ 实现，$P_1 > 0$，$\mathbb{E}[H_2]=1/3$，$\mathbb{E}[x_1]=0.475639$）；(B) **带标号 $\mathrm{PD}(1)\times\mathrm{PD}(1)$**；(C) **无标号合并乘积 $\mathrm{Merge}(\mathrm{PD}(1),\mathrm{PD}(1))$**（即 $\{n(N-n)\}$ 与 $\{n(n+2)\}$ 的真实律，$P_1 \equiv \emptyset$，$\mathbb{E}[H_2]=1/4$，$\mathbb{E}[x_1]=0.367392$，忘标投影证得 $M_{P_2\text{-free}}^{\mathrm{Merge}}(\frac{1}{2}^-) \le \frac{4}{3}$ 且由 $1-\lambda$ 奇偶锁死至 $\alpha = 1^-$）。**关键反审修补：** 真 $\mathrm{PD}(2)$ 的 $P_1 = P_2 = 0$ 并**不在 $\Theta = 0.500$ 崩塌**——在 `Ewens(2, L)` 上它虽于 $L \le 10$ 不可行，却在 **$L = 12, 14, 16$ 全部严格可行**（$M^*(L=12) \approx 2.388$，不可行门槛跃升至 $r_{\mathrm{infeas}}/L = 7/12, 8/14, 10/16 > 0.50$）；真 $\mathrm{PD}(2)$ 与 `Merge` 的根本分野发生在 $\Theta \to 1^-$（$\kappa = 2 < 3$ 崩塌 vs. $1-\lambda$ 锁死），而非 $\Theta = 0.500$。

### 3.3 定理 3.3：Linnik $N = p + x^2 + dy^2$ 半维守恒桥与全 $n \ge 1$ 非 UFD 属不对称

为什么 Linnik 定理 $N = p + x^2 + dy^2$ 无奇偶壁垒，却无法借“半维拆素数”或“表示数加权”推向二元哥德巴赫 $1+1$？

1. **修复后的零缺口 1D 收缩算子 $\mathcal{K}_{1/2}$ 认证 $\theta_{\mathrm{force}}^{\mathrm{PD}(1/2)} \in [0.5000, 0.5380]$：**
   - 下界：任意 $\theta < 1/2$ 由 $P_2$-粗糙带原解证得 $M_{+,U}^*(\frac{1}{2}, \theta) \le 1 + \frac{2}{\ln((1-\theta)/\theta)} < \infty$，故 $\theta_{\mathrm{force}}^{\mathrm{PD}(1/2)} \ge 1/2$（平展标准半维筛满足 $f_{1/2}(2\theta) = 2\sqrt{e^\gamma/(2\pi\theta)}\log(\sqrt{2\theta}+\sqrt{2\theta-1}) > 0$ 于全部 $\theta > 1/2$；有限 `Ewens(1/2, L)` 在 $L = 4..10$ 精确有理认证 $r_{\mathrm{infeas}} = \lfloor L/2\rfloor$，与 `Ewens(1, L)` 精确锁死于 `2/1` 形成锐对照）。
   - 上界（**关键反审修复**）：在 $2j$ 重 Buchstab 余项域 $\mathcal{D}_{2j}(\theta)$ 中，条件 $s_{2j-3} + 2 x_{2j-2} \le \theta$（而非笔误的 $s_{2j-2}+2x_{2j-2}\le\theta$）给出尖锐界 $x_{2j} < \frac{\theta}{2j-1}$、$1 - s_{2j} > 1 - \frac{2j}{2j-1}\theta$ 与 $u > \frac{3(1-\theta)}{\theta} - 1$（显式反例 $(0.1793, 0.1792, 0.1791, 0.1790) \in \mathcal{D}_4(0.538)$ 与 $\mathcal{D}_6(0.538)$ 证伪旧前置系数 `5/4, 7/6`）。采用正确前置系数 **`4/3, 6/5, 8/7`** 与正收缩算子 $\mathcal{K}_{1/2}$（$\rho_{2,\mathrm{hi}} = 0.4137 < 1$，真值 `0.3231`）在 `(U=20, 500/640/360/480)` 上做 2-ULP 外向舍入区间认证（原粗网格在 `0.5380` 处得 `-0.007222` 失败），严格挽救并认证
     $$
     \theta_{\mathrm{force}}^{\mathrm{PD}(1/2)} \;\in\; [\mathbf{0.5000},\; \mathbf{0.5380}] \qquad (\mathrm{MARGIN}_{\mathrm{lo}} = \mathbf{+0.003239 > 0},\;\; \text{零抽样缺口、零 } L_{\ge 4} \text{ 缺口}).
     $$
     *(注：受 $(1-\sigma)^{-1/2}$ Landau 放大影响，$(0.5000, 0.5380]$ 内精确连续临界值仍公开。)*
2. **加权诱发维数倍增阶梯 $(r_2/4)^m \to \mathrm{PD}(2^{m-1})$：** 在 $S_{\mathrm{sq+sq}}$ 上施加 $(r_2/4)^m = (2^m)^{\ell(\pi)}$ 权重精确变换测度 $w_{1/2} \mapsto w_{2^{m-1}}$：$m=0$（$\mathrm{PD}(1/2)$ 崩塌）$\to m=1$（Linnik $r_2$，$\mathrm{PD}(1)$ 锁死于 `2`）$\to m=2$（$\mathrm{PD}(2)$ 谱跃 `4/3`）$\to m=3$（$\mathrm{PD}(4)$ 精确 `132/127`）。
3. **双色筛维数守恒定理（$\kappa_{\mathrm{split}} + \kappa_{\mathrm{inert}} = \frac{1}{2} + \frac{1}{2} = 1$）：** 在环境整数的双色模型 $\mathrm{PD}_{\mathrm{split}}(1/2) \times \mathrm{PD}_{\mathrm{inert}}(1/2)$ 上，虽然纯分裂素数子集满足 $\kappa = 1/2$ 破壁，但从环境 $\mathbb{Z}$ 中筛出无奇次惰性素因子的 $S_{\mathrm{sq+sq}}$ 须全额偿还另一半维数 $\kappa_{\mathrm{inert}} = 1/2$。全 Liouville 敌手 $w_- = 1 + \lambda$（正交至 $L-2$）与分裂 Liouville 敌手 $w_-^{\mathrm{split}} = 1 + \lambda_{\mathrm{split}}$（由精确生成函数对消 $(1-x)^{+1/2}(1-x)^{-1/2} \equiv 1$ 正交至 **$L-1$**）同时消灭 `100%` 的 Fermat–Goldbach 分裂素数对，却以精确 `0/1` 误差保持 `100%` 的 Linnik $r_2$-加权 0-惰性纤维计数。
4. **非 UFD $d = 5$ 精确属不对称（强化至全体 $n \ge 1$）与移位卷积奇偶二分：** 对 $D = -20$（$h(-20) = 2$，$Q_1 = x^2+5y^2,\; Q_2 = 2x^2+2xy+3y^2$），反审将该属公式强化为对**一切正整数 $n \ge 1$（包括全部偶数，无需 2-进修正，因非主理想 $\mathfrak{p}_2$ 恰与 $\chi_5(2)=-1$、主理想 $\mathfrak{p}_5$ 恰与 $\chi_{-4}(5)=+1$ 匹配）**恒成立：
   $$
   r_{Q_1}(n) \;=\; (\mathbf{1} * \chi_{-20})(n) + (\chi_{-4} * \chi_5)(n), \qquad
   r_{Q_2}(n) \;=\; (\mathbf{1} * \chi_{-20})(n) - (\chi_{-4} * \chi_5)(n) \qquad (\forall\, n \ge 1),
   $$
   脚本在 $n \le 20{,}000$（含全部 `10,000` 个偶数）上 `0` 误差核验；其 Range-III 奇异级数导出 $d = 3$ 因子 $1 - \frac{1}{2}\chi_{-3}(N)$ 与 $d = 5$ 精确 **`3:5` 对 `5:3` 属不对称因子** $1 \mp \frac{1}{4}\chi_5(N)$。配精确分歧奇偶恒等式 $\lambda(n) = (-1)^{v_{\mathrm{ram}}(n)}\lambda_{\mathrm{split}, D}(n)$ 与 5 条精确 Dirichlet 级数扭转恒等式（如 $r_2\lambda/4 \leftrightarrow (1-2^{-2s})\frac{\zeta(2s)^2}{\zeta(s)L(s,\chi_{-4})}$ 在已证 RH+GRH 下于 $\mathrm{Re}(s) > 1/2$ 全纯，而 $w_-\Lambda \leftrightarrow 2L(2s, \Lambda)$ 彻底消去 $s=1$ 极点并坍缩至素幂平方），彻底解释为何除子卷积 $r_d, \tau, \Lambda_2$ 对奇偶不敏感而二元哥猜 $\Lambda_1 / \mathbf{1}_{\mathbb{P}}$ 被锁死。

---

## 四、Maynard–Tao $(d, m, \theta)$ 相图与 1D vs. 2D 仿射余维数奇偶分离

### 4.1 定理 4.1：Maynard–Tao 三分律、精确 `Fraction` $M_d(\Delta_d)$ 与修补 #2（$d = 4$ 幸存者）

考察 $\mathrm{PD}(1)^d$ 上同时匹配联合除子和（$\le \theta$）与单素数 BV 边缘（$\le \theta$）且消去 $N_{\mathbb{P}}(\mathbf{x}) \ge m$ 的密度空间 $\mathcal{F}_{d, m}^{\mathrm{MT}}(\theta)$：
1. **$m = 1$（零素数障碍）：** $W_{\mathrm{zero}}^{(d)} = (1+\lambda)^{\otimes d}$ 对一切 $d \ge 1,\; \theta < d$ 匹配全部真除子和。
2. **$m = d$（同步 $d$-素数障碍）：** $w_{\mathrm{evil}}^{(d)} = 1 + (-1)^{d-1}\prod_{i=1}^d \lambda_i$ 匹配全部联合除子与**全部 $(d-1)$-素数边缘**，对一切 $d \ge 2,\; \theta < 1$ 锁死孪生素数（$d=2$）、素三元组（$d=3$）与任意 Hardy–Littlewood $d$-元组。
3. **$m = 2$（有界素数间隙崩塌）：** 利用独立双变量指数生成函数 $(E_1(u,v))^d$ 零积分误差计算精确 `Fraction` Rayleigh 商 $M_d(\Delta_d)$（对 $d=2..4$ 与暴力多项式 Dirichlet 积分交叉验真误差 `0`）：

| 维数 $d$ | 基（阶，维数） | 精确 `Fraction` $M_d(\Delta_d)$ 下界 | 精确 $\theta_{\mathrm{MT}}(d) = 2/M_d$ 上界 | $\theta = 1^-$ 与 $\theta = 1/2$ 相态 |
| :---: | :---: | :---: | :---: | :--- |
| **`2`** | `deg<=7, 20` | **`1.385933`**（Fredholm 上界 `< 1.385936`） | `1.443071` | 存活 $\theta = 1^-$（$w_{\mathrm{evil}}^{(2)}$） |
| `3` | `deg<=7, 31` | `1.646440` | `1.214743` | 存活 $\theta = 1^-$（连续 $F_{\mathrm{MT}}^{(3)}$ 存活 $\theta = 1/2$） |
| `4` | `deg<=7, 31` | `1.845355` | `1.083803` | 存活 $\theta = 1^-$（LR 认证 $F_{\mathrm{MT}}^{(4)}$ 至 $\theta_{1\mathrm{p}} \le 0.1870$） |
| **`5`** | `deg<=7, 31` | **`2.006966 > 2`** | **`0.996529 < 1`** | **击穿 $\theta = 1^-$（EH[1]）！** |
| `6 / 7 / 8` | `deg<=7, 31` | `2.143326 / 2.261349 / 2.365383` | `0.9331 / 0.8844 / 0.8455` | 击穿 $\theta = 1^-$ |
| `10 / 20` | `deg<=7, 31` | `2.542258 / 3.093424` | `0.7867 / 0.6465` | 击穿 $\theta = 1^-$ |
| `50 / 54` | `deg<=11, 67` | `3.773650 / 3.819496`* | `0.5300 / 0.5236`* | 击穿 $\theta = 1^-$（*见下方基截断注*） |
| **`105`** | `deg<=11, 67` | **`4.117179 > 4`** | **`0.485770 < 1/2`** | **击穿 BV / 已证 GRH $\theta = 1/2$！** |

*\*基截断说明：11 阶 $(1-P_1, P_2, P_3)$ 基（`67` 维）以纯有理数直接认证 Maynard 原始阈值 $M_{105} > 4$；在 $d = 50, 54$ 处仅达 `3.7737` / `3.8195`（Polymath8b 将 $d = 50$ 推过 `4` 需更高阶 Krylov 基与扩大支集 $\mathcal{R}_{50}^{\mathrm{EH}}(1/2)$）。*

4. **容斥张量幸存者与反审修补 #2（证伪 $d = 4, \theta_{1\mathrm{p}} = 1/4$ 旧宣称）：** 由 $F_{\mathrm{MT}}^{(d)}(\mathbf{x}) = \prod f_i + \sum_i (1-f_i)\prod_{j\neq i} f_j$ 在全 $2^d$ 层非负**当且仅当 $M \le \frac{d}{d-1}$**：
   - **$d = 3, \theta = 1/2$：** 因 $M_{+,U}^*(1/2) \le 1.4873 < 3/2$，$F_{\mathrm{MT}}^{(3)}$ 为 $\mathcal{F}_{3,2}^{\mathrm{MT}}(1/2)$ 精确连续幸存者（全 $M$ 角点 `+0.0561 > 0`），与有限 `Ewens(4)^d` 中 $r_{\mathrm{th}} = L-2$ 锁死与 $d = 4$ 离散 Markov 鸽巢壁垒（$\mathbb{E}[N_{\mathbb{P}}]=d/L=1$）形成鲜明对比。
   - **反审修补 #2（关键勘误）：** **严禁**宣称 $M_{+, U}^*(1/4) \le 1.1821$ 并借此断言 $d = 4$ 存活至 $(\Theta=1/2, \theta_{1\mathrm{p}}=1/4)$！数值 `1.1821` 实为**双侧**哥德巴赫变换 $M_{+,\mathrm{two}}^*(1/4) = \frac{2\times 1.445269}{1.445269+1}$（不消去 $P_1$），而真实的已证单侧 Liouville–Rough 上界为 $M_{+, U}^*(1/4) = 1 + \frac{1/4}{\omega(4)} = \mathbf{1.445269 > 4/3}$，代入 $F_{\mathrm{MT}}^{(4)}$ 全 $M$ 角点即得 **`-1.0138 < 0`**！积分 Buchstab 方程修补后的 LR 认证 $d = 4$ 连续幸存者严格成立至 **$\theta_{1\mathrm{p}} \le 0.1870$**（$\mathrm{LR} = \mathbf{1.333061 < 4/3}$，联合水平 **$\Theta \le 0.3740$**）。

### 4.2 定理 4.2：1D vs. 2D 仿射余维数分离（修补 #3）与实数坩埚

**定理 4.2（仿射余维数奇偶原理与修补 #3）：**
1. **1D 仿射轨迹（奇偶锁定）：** 孪生素数、二元哥德巴赫与任意素 $d$-元组均由单一整数变量 $n$ 参数化，故 $w_{\mathrm{evil}}^{(d)}$ 可相干限制为单变量权 $n \mapsto w_{\mathrm{evil}}^{(d)}(\mathcal{L}(n)) \in \{0, 2\}$，消灭 `100%` 的同步 $d$-素解而保持全部 $(d-1)$-素边缘。在 $N = 50{,}000$ 实数检验中：$w_{\mathrm{evil}}^{(2)}$ 将孪生素数 `705 -> 0`（一维素边缘 `100.21%`）、二元哥猜 `900 -> 0`（一维素边缘 `100.14%`）；$w_{\mathrm{evil}}^{(3)}$ 将素三元组 $(p, p+2, p+6)$ `160 -> 0`，同时将全部三条孪生边缘保持于 `99.57%`、`101.20%` 与 `103.18%`。
2. **2D 三元哥德巴赫平面 $\Pi_N = \{n_1+n_2+n_3=N\}$ 的精确不可分解性（反审修补 #3）：**
   - *旧判据证伪：* 仅检查 $\Pi_N$ 上出现全部 4 种奇偶型 `(+++),(+--),(++-),(---)` 并不足以证不可分解——在 **$N = 8$** 处全部 4 种奇偶型均出现，但单变量函数 $g = \{1:1,\; 2:1,\; 3:0,\; 4:2,\; 5:2,\; 6:2\}$ 精确满足 $g(n_1)g(n_2)g(n_3) \equiv 1 + \lambda(n_1)\lambda(n_2)\lambda(n_3)$ 于 $\Pi_8$ 上一切三元组！
   - *强化与完证：* 对 $N \ge 9$，限制于四组锚定和 $s \in \{4, 6, 7, 8\}$（$z_s = N - s \ge 1$）及其小整数对 $\{(1,3),(2,2)\}, \{(1,5),(2,4),(3,3)\}, \{(1,6),(2,5),(3,4)\}, \{(1,7),(2,6),(3,5),(4,4)\}$。对 $(\lambda(z_4), \lambda(z_6), \lambda(z_7), \lambda(z_8)) \in \{\pm 1\}^4$ 全部 **`16/16` 种符号配置**逐一闭合：正三元组强迫非零的坐标集合恒含至少一个零三元组，导出无条件矛盾！连同 $N = 6$（$(1,2,3)$ 强迫 $g(2)\neq 0$ 矛盾于 $(2,2,2)$），完备刻画：$w_{\mathrm{evil}}^{(3)}$ 在 $\Pi_N$ 上代数不可分解**当且仅当 $N = 6$ 或 $N \ge 9$**（精确可分解集为 $\{3, 4, 5, 7, 8\}$）。
3. **2D 劣弧坍缩与 $N = 2001 / 10001$ 实数坩埚：** 额外自由维数将圆法次数由 $2$ 抬至 $3 > 2$，使 $\sup_{\mathfrak{m}}|S_g|\cdot\|S_g\|_{L^2}^2 = o(N^2)$。在 $N = 10{,}001$（对照二元 $M = N - 3 = 9998$）实测中：$w_- = 1+\lambda$ 仅因消灭 `100%` 素数（`0/1229`）才使 $r_3 = 0$；而精准调校至消灭二元 $r_2(9998) = 0$ 的三个保素数单变量敌手 `A_dark^bal`、`S_global^{(30)}` 与 `f_flip` 均完好保留三元哥猜计数 **`100.52%`（`256,680 / 255,348`）**、**`99.77%`（`254,751`）**与 **`98.82%`（多随机种子 `97.46%–101.79%`）**（在 $N = 2001$ 上同样保留 `82.65% / 85.51% / 79.81%`）。

---

## 五、离线复算与证据边界

在本目录运行纯 Python 3.12+ 标准库离线脚本（零外部依赖、零网络、零 Lean 形式化、默认开启全部断言）：

```powershell
py -3 -E -S -B -X utf8 verify.py
```

四组套件依次独立验证：(1) Krawtchouk 超立方体全部 45 项精确强对偶、降维与闭式族、完备 Golay `(23,6)->(24,7) = 4096/4095`、91 组崩塌对与 3 处离散多项式；(2) Rank-4 修补 #1（`1.314882` / `1.326622` 与偶合数角点 `0`）、有限乘积空间全 $(d-1)$-边缘与超乘 $R_2 \ge 4.00043407 > 4$、$d=2..5$ 夹逼与 2D SOS 数值对偶 `> 1.1428630 > 8/7`、零抽样缺口 Bernstein 认证 `f_3B_a0 <= 1.7810` 及 Type-III 5 层存活至 `a = 0.1300`；(3) $\mathrm{PD}(\kappa)$ 谱值（`4/3, 11/10, 132/127`）与全 $m \ge 4$ 严格性、零积分 `deg=8` 有理 Ritz + `LDL^T` 认证 `PD(2)` Selberg `>= 1.245924790337499 > 8/7`（证伪 `1.245926`）、$r=3,\kappa=5$ 整数证人、真 `PD(2)` $P_1=P_2=0$ 于 `L=12,14,16` 可行性、Linnik 修复零缺口 $\mathcal{K}_{1/2}$ 认证 `MARGIN_LO = +0.003239 > 0` 于 `0.5380`、$(r_2/4)^m$ 阶梯、双色守恒 $\frac{1}{2}+\frac{1}{2}=1$ 与非 UFD $d=5$ 全体 $n \le 20{,}000$ 属公式；(4) 12 档双变量 EGF 精确 `Fraction` Maynard–Tao $M_d(\Delta_d)$（`M_5 > 2, M_105 > 4`）、修补 #2（证伪 `1.1821` 换列并认证 $d=4$ LR 至 $\theta_{1\mathrm{p}} \le 0.1870$）、修补 #3（$N=8$ 反例与 16 符号穷举证明 $N=6$ 及一切 $N\ge 9$ 不可分解）与 $N \le 50{,}000$ 1D/2D 实数坩埚。

**证据边界重申：** 本专题的布尔超立方体、$\mathrm{PD}(\kappa)$ / $\mathrm{PD}(1)^d$、双色 `Ewens` 与 Maynard–Tao 变分认证刻画的是理想化除子/边缘观测模型中的信息论精确相界；2D SOS 对偶下界中的截断余项积分 $D$ 属多网格数值 Gauss–Legendre 积分（非外向舍入区间）；有限整数坩埚覆盖至 $N \le 50{,}000$（$d=5$ 属公式验算至 $n \le 20{,}000$）。上述成果均不构成整数二元哥德巴赫猜想（$1+1$）的证明。
