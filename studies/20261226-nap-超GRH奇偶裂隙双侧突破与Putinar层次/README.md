# 超 GRH 奇偶裂隙双侧突破、全域严格小于 2 定理、可转移 Darboux 下界与带号 Putinar 层次（SV-110）

2026-12-26 · 作者 `nap` · [独立复算脚本](verify.py)

**整数二元哥德巴赫猜想（$1+1$）尚未证明，逐偶数筛法奇偶壁垒（$w_- = 1 - \lambda\otimes\lambda$）尚未打破。**

本专题在 $\sigma$-有限分割强度 $d\mu_1$（变分筛法模型）与有限整数划分模型 `Ewens(L)` 中，给出四组相互衔接的无条件解析定理与零误差/零求积缺口机器证书，并严格区分：无条件变分定理、已证 GRH 水平（$\theta = 1/2$，经典 RH 与 Dirichlet GRH 已由 Alpöge 于 2026-11-20 以 Lean 形式化证明并经 Lean FRO 机械验真，期刊同行评审仍在进行中）下的固定偶数 $N$ 可转移下界、有限 `Ewens(L)` 精确有理证书，以及尚未打通的真素数转移缺口。本专题不含新增 Lean 形式化。

| 模块 | 本次可核验的结论 | 证据层级 | 仍缺的步骤 / 适用边界 |
|---|---|---|---|
| §1 全域 `< 2` 与 $\theta=1/2$ Darboux 下界 | 对一切 $\theta\in(0,1)$ 严格有 $M_{+,U}^*(\theta) < 2$（即 $\theta_{\mathrm{crit}}^{(2)}\equiv 1$）；在 $\theta=1/2$ 处以 100% 固定 $N$ 可转移双断点三次基认证零求积下界 $M_{+,U}^*(1/2) \ge \mathbf{1.335047747832079}$（脚本实证 $\ge 1.335050521975792$，超出 $4/3$ 的余量为 `SV-85` 的 `1.73x`，相对单断点增量的步幅为 `11.0x`） | `[T]+[C]` 零求积缺口 | $\theta=1/2$ 移位素数转移依赖已证 GL(1) GRH；区间 $[1.33505, 1.3886]$ 仍距 $2$ 甚远，不能推出 $1+1$ |
| §2 带号 Putinar / Lasserre 层次 $\mathrm{Put}_d^{\pm}$ | 证明纯非负 Putinar 锥完全塌缩（$M_{\mathrm{Put}_d^+}^*\equiv M_{\mathrm{Put}_0^+}^*$）而带号差锥 $\mathrm{Put}_d^{\pm}$ 严格爬升；修复二进制级联分离至 $\theta\le 1/2$ 并给出 $\theta=3/4, 7/9$ 的塌缩反例；认证零求积纯 Level-1 $M_{\mathrm{Put}_1^{\pm}}^*(1/2)\ge \mathbf{1.333374488509291} > 4/3$、精确有理 `Ewens(8,4)/(10,5)` PD 证书，以及精确 $\mathbb{E}[B_1]=0.027607597100$ 的光滑求积 Level-1 抬升 `~1.335189 > 1.335048`；证明全有限阶 $\mathrm{Put}_d^{\pm}$ 恒 `< 2` | `[T]+[C]`；Level-1 叠层抬升为 `[C]` 审计光滑求积 | Level-1 叠层抬升的 $D_1$ 积分为收敛光滑求积而非外包 Darboux 区间；零求积突破 `1.3355` 仍受限于 $r\ge 5$ 高层尾覆盖 |
| §3 超 GRH 奇偶裂隙双侧突破 | 对一切 $c=1-\theta\in(0,1/2)$ 无条件证明 $1.53\,e^{-1/c}\le \frac{1.6720}{e^{1/c}+0.6721}\le 2 - M_{+,U}^*(1-c)\le 2\tan^2(\pi c/2)$（$c\le 1/6$ 锐化至 $3.187\,e^{-1/c}\le\frac{3.204}{e^{1/c}+2.134}$）；给出 5 行 Selberg 折半、逐点非负精确有理 $W_{\mathrm{pos},c}\ge 0$（刷新 7/9 纪录）、精确 $M$-点纤维全双线性 $\Omega(c^2)$ 地板、9 个 12 位零缺口 $M_{\mathrm{UB}}$（对比 `< 1.7500` 基准放大至 `134,368x` 与 `2,698,263x`）、有号测度速率 1 唯一性及 $\alpha=1/2$ 双核反例 $A\le 1.763815 < 2$ | `[T]+[C]` 零求积 / 零抽样缺口 | $\theta > 1/2$ 的变分界不能直接转移到固定 $N$ 的真实素数；裂隙 $\Delta(c)$ 在 $[3.187\,e^{-1/c},\; 2\tan^2(\pi c/2)]$ 内的真实渐近阶仍开放 |
| §4 有限 `Ewens(L)` 代数与固定缺口律 | 证明对一切 $L\ge 4$ 精确有 $M^*(\mathrm{Ewens}(L), L-3)\equiv 2 - \frac{2}{2^{L-1}-\mathbf{1}_{2\mid L}}$；证明 $\mathcal{V}_{L-k}^\perp$ 由 $(k-1)$ 元幂和张成且 $\dim = p_{\le k-1}(L)$；以精确 $\mathbb{Q}$ 强对偶单纯形求得 $k=4$（$L=5..12$）与 $k=5$（$L=6..11$）全部精确有理极值，离散不对称原问题给出 $\Omega_k(((k-2)/(k-1))^L)\to e^{-1/c}$ | `[T]+[C]` 精确 $\mathbb{Q}$ | `Ewens(L)` 固定缺口指数衰减为有限 $L$ 精确律，高阶非乘性连续原问题仍开放 |

**证据层级约定：** `[T]` 完整无条件解析证明；`[C]` 离线确定性机器证书（精确 `Fraction`、精确 $\mathbb{Q}$-$LDL^T$ / Sylvester 主子式、基于 `math.nextafter` 的严格 IEEE-754 外向区间、或标明的收敛光滑求积，全程零蒙特卡洛）；`[X]` 已证结构性障碍、反例或证伪路径；`[N]` 开放前沿缺口。

---

## 0. 记号、变分模型与学术口径边界

1. **有限部数分割强度 $d\mu_1$ 与有限划分 `Ewens(L)`：** 对有限正实分割 $\mathbf{x}=(x_1,\dots,x_k)$（$\sum_{i=1}^k x_i = 1$），记 $P_k$ 为 $k$ 部层，$|\mathbf{x}| := k$ 为部数，$\sigma(S) := \sum_{i\in S} x_i$ 为子重集部分和，$\lambda(\mathbf{x}) := (-1)^k$。对称可测函数按 $\sigma$-有限 Billingsley 强度积分（$\delta$ 消去末坐标）：
   $$d\mu_1 \;=\; \sum_{k\ge 1}\frac{1}{k!}\,\delta\!\left(1 - \sum_{i=1}^k x_i\right)\prod_{i=1}^k \frac{dx_i}{x_i}.$$
   单部层 $P_1 = \{(1)\}$ 质量为 $1$，合数层总质量发散（普通 $\mathrm{PD}(1)$ 概率几乎处处有无穷多部，不能直接照搬 $P_1$ 质量或 $(-1)^k$）。下文用 $\mathbb{E}[\cdot]$ 表示对 $d\mu_1$ 的积分，用 $\mathbb{E}_{\mathrm{comp}}[\cdot]$、$\mathbb{E}_{\mathrm{even}}[\cdot]$、$\mathbb{E}_{\mathrm{odd}\ge 3}[\cdot]$ 表示限制于合数、偶部合数、奇部合数 $k\ge 3$ 的积分。对有限正整数 $L$，`Ewens(L)` 表示 $\pi\vdash L$ 上权为 $p(\pi) = \prod_a (a^{m_a} m_a!)^{-1}$ 的概率测度，其中 $p((L)) = 1/L$。本文仅在显式极限论证处沟通两模型，不假定其无条件互换。
2. **除子空间与变分极值：** 对水平 $\theta \in (0, 1)$，令 $\mathcal{V}_\theta$ 表示支撑于部分和 $\sigma(S)\le \theta$ 的可积除子权空间（基本构块为 Selberg 权 $\Lambda^{(z, p)}(\mathbf{x}) := \sum_{S\subset \mathbf{x},\,\sigma(S)<z}(-1)^{|S|}(1 - \sigma(S)/z)^p$）；对有限 `Ewens(L)` 与截断 $r\in\{1,\dots,L-1\}$，令 $\mathcal{V}_r := \mathrm{span}_{\mathbb{Q}}\{\binom{\pi}{S} : \sigma(S)\le r\}$，其中 $\binom{\pi}{S} := \prod_a \binom{m_a(\pi)}{m_a(S)}$。单侧非负保矩极值定义为
   $$M_{+,U}^*(\theta) \;:=\; \inf\bigl\{\|f\|_\infty : f\ge 0,\; f((1))=0,\; f - 1 \in \mathcal{V}_\theta^\perp\bigr\} \;=\; \sup_{W\in\mathcal{V}_\theta}\frac{\mathbb{E}[W]}{\mathbb{E}_{\mathrm{comp}}[W_+]},$$
   有限情形 $M^*(\mathrm{Ewens}(L), r)$ 定义相同（合数为 $\pi\ne (L)$）。记 $\Delta(c) := 2 - M_{+,U}^*(1 - c)$（$c = 1 - \theta \in (0, 1)$）。
3. **Buchstab 函数与固定 $N$ 可转移条件：** 记 $\omega(u)$ 为 Buchstab 函数（$[1,2]$ 上为 $1/u$，$u>2$ 满足 $(u\omega(u))' = \omega(u-1)$），记 $U(u) := u\omega(u)$。对 PSD 分裂对偶权 $W = A - B = v^\top M_+ v - v^\top M_- v \in \mathcal{V}_{1/2}$（$M_+, M_- \succ 0$），在已证 GL(1) Dirichlet GRH（$\theta = 1/2^-$）下无条件转移到固定偶数 $N$ 的移位素数集 $\{N-p\}$ 要求 **$M_+$ 与 $M_-$ 每一非零项均满足 $z_i + z_j \le 1/2$**（即所有活跃基元 $z_{\max} \le 1/4$）；对 Level-$d$ Putinar 调制平方 $\mathbf{1}_T Q^2$ 则要求 $\sigma(T) + 2\mathrm{supp}(Q) \le 1/2$。

---

## 一、全域严格小于 2 书本证明与 $\theta = 1/2$ 零求积 Darboux PSD 新纪录

### 1.1 双零点更新卷积提升与 $\theta_{\mathrm{crit}}^{(2)} \equiv 1$（定理 1.1 `[T]+[C]`）

**定理 1.1（全域严格小于 2 书本定理 `[T]`）。** 对一切 $\theta \in (0, 1)$，无条件成立
$$M_{+,U}^*(\theta) \;\le\; 2 - \frac{4(e - 2)}{\bigl(2(e - 1)\bigr)^{2/(1-\theta)} + 4(e - 2)} \;<\; 2.$$
因此临界相变点恒为 $\theta_{\mathrm{crit}}^{(2)} := \inf\{\theta\in(0, 1] : M_{+,U}^*(\theta) = 2\} \equiv 1$，区间 $(0, 1)$ 内不存在变分常数坍缩到 $2$ 的内点阈值。

**证明概要（含逐项反审补强）：**
1. *更新密度与局部先验界：* 固定 $c := 1 - \theta \in (0, 1)$，任取 $[0, 1]$ 上有界非负概率密度 $\tilde{\rho}$（$\|\tilde{\rho}\|_\infty \le K$，满足 $\inf_{(1,2]} G > 0$），令 $\rho(w) := \frac{2}{c}\tilde{\rho}(2w/c)$ 支撑于 $[0, c/2]$，定义规模不变更新函数
   $$G(u) \;:=\; \sum_{n=1}^\infty \frac{u}{n}\,\tilde{\rho}^{*n}(u) \qquad (u > 0), \qquad G(1) := G(1^+) = \int_0^1 G(1 - v)\tilde{\rho}(v)\,dv.$$
   在有界区间 $(0, 2/c]$ 上，由 $\tilde{\rho}^{*n}(u) \le K^n u^{n-1}/(n-1)!$ 直接给出不依赖后续极值原理的局部先验界 $0 \le G(u)/u \le \frac{e^{2K/c}-1}{2/c} =: C_0(c)$。
2. *精确双零点正交性与逐点零化：* 令 $g_1(y) := -G(2y/c)$、$g_2(y) := -2G(2y/c)$，$H_j(\mathbf{x}) := \prod_{i=1}^k g_j(x_i)$。由 $|g_j(y)| \le (4 C_0(c)/c) y$，对任意满足 $|W(\mathbf{x})|\le A\cdot 4^k$ 的筛权 $W\in\mathcal{V}_\theta$，有超指数绝对收敛 $\sum_{k\ge 1} \frac{(16 C_0/c)^k}{k!(k-1)!} < \infty$，Fubini 定理无边界层适用。令 $\phi_{g_1}(y) := g_1(y)/y = -\sum_{n\ge 1}\frac{1}{n}\rho^{*n}(y)$，其 Laplace 变换满足 $\widehat{\phi}_{g_1}(s) = \ln(1 - \widehat{\rho}(s))$，故余纤维期望 $F_{g_j}(R) = \sum_{m\ge 1}\frac{1}{m!}\phi_{g_j}^{*m}(R)$ 满足 $1 + \widehat{F}_{g_1}(s) = 1 - \widehat{\rho}(s)$ 与 $1 + \widehat{F}_{g_2}(s) = (1 - \widehat{\rho}(s))^2$。因 $\phi_{g_j}$ 在 $(c/2,\infty)$ 上与有界密度卷积而连续，$F_{g_j}(R) = \phi_{g_j}(R) + \sum_{m\ge 2}\frac{1}{m!}\phi_{g_j}^{*m}(R)$ 在 $(c/2,\infty)$ 上连续，从而将 Laplace 几乎处处零化提升为**对一切 $R \ge c$ 逐点成立** $F_{g_2}(R) \equiv 0$（尤其涵盖空除子 $R = 1$ 与边界 $R = c$），故 $H_1, H_2 \in \mathcal{V}_\theta^\perp$。
3. *符号对齐混合与 $(1,\infty)$ 极值原理：* 在 $[1,\infty)$ 上 $G(u) = \int_0^1 G(u-v)\tilde{\rho}(v)\,dv$ 连续。若某 $T > 2$ 使 $M := \sup_{[1,T]} G > \sup_{(1,2]} G$，取最小极值点 $u_*\in (2, T]$，则对一切 $v\in (0, 1]$ 均有 $u_* - v \in (1, u_*)$ 且 $G(u_* - v) < M$，积分得 $M = G(u_*) < M$ 矛盾；同理下确界亦取在 $(1, 2]$。故 $\mathrm{range}_{(1,\infty)}(G) = \mathrm{range}_{(1,2]}(G)$，由此 $G(2/c) \ge \inf_{(1,2]} G > 0$。令 $h(\mathbf{x}) := (2 H_1 - \frac{1}{2}H_2)/G(2/c) = (-1)^k(2 - 2^{k-1})\frac{\prod G(2x_i/c)}{G(2/c)} \in \mathcal{V}_\theta^\perp$，则 $h(1) = -1$、$h|_{P_2}\equiv 0$、奇合数 $k\ge 3$ 上 $h\ge 0$、偶合数 $k\ge 4$ 上 $h\le 0$。与 Liouville 混合 $f = (1-\varepsilon)(1+(-1)^k) + \varepsilon(1+h)$ 即给出 $M_{+,U}^*(\theta) \le 2 - \varepsilon$。
4. *均匀核特化（$\tilde{\rho} = \mathbf{1}_{[0,1]}$）：* 精确解为 $G(u) = e^u - 1$（$u\in[0,1]$）与 $G(u) = (e - u)e^{u-1} - 1$（$u\in(1,2]$），在 $u_* = e - 1$ 处取唯一内极大 $e^{e-2}-1 < e - 1$，极小值在 $u=1^+$ 为 $e - 2$。记 $\Lambda_0 := \ln(2(e-1))$，验证 $\varphi(u) = e^{\Lambda_0 u} - 2(e^u - 1)$ 在 $[0,1]$ 单调递减且 $\varphi(1) = 0$，得 $2 G(u) \le (2(e-1))^u$ 对一切 $u > 0$ 成立，代入即得定理界。 $\square$

*(数值稳健性补强 `[C]`：`verify.py` 第 1.1 节对全部 $k = 3 \dots 120$ 验证大整数系数 $2^{k-1} - 2$ 经 `frac_to_iv` 的严格外向区间包含，彻底消除 $k \ge 56$ 超出 IEEE-754 53 位尾数精度时的隐式舍入风险。)*

### 1.2 $\theta = 1/2$ 100% 固定 $N$ 可转移零求积 Darboux PSD 新纪录（定理 1.2 与引理 1.3 `[T]+[C]`）

采用双断点三次基
$$\mathcal{B} \;=\; \bigl\{(7/32, 1),\; (1/4, 1),\; (1/4, 2),\; (1/4, 3)\bigr\}, \qquad \forall\, 1\le i,j\le 4:\; z_i + z_j \le \frac{1}{2}.$$
基元对全部满足固定 $N$ 可转移条件。$4\times 4$ 对称有理权阵 $M$ 与精确有理分裂 $M = M_+ - M_-$（分母 $10^{12}$）同时通过精确 $\mathbb{Q}$-$LDL^T$（$\min D_+ = 2.64\times 10^{-9} > 0$，$\min D_- = 1.88\times 10^{-8} > 0$）与精确 $\mathbb{Q}$ Sylvester 顺序主子式严格正定检验，且 $\mathbb{E}[W] = 5.258078571$、$\mathbb{E}[A] - 1 = 6.080508787$。

为避免 $r=4$ 上 14 个 $7/8$-超平面裁切引发的单形爆炸，在坐标 $y_j = 4x_j \in (0, 1]$ 中仅保留 `1`-腔室根剖分（$r=2$ 裁切 $7/8$ 得 10 根单形、体积 $1/2$；$r=3$ 得 10 根单形、体积 $1/6$；$r=4$ 在 $\sum y \in (1, 3)$ 上得 **270 根单形**、精确体积 $11/288$），对基元 $(7/32, 1)$ 使用零裁切凸包仿射下界与割线上界，并嵌入三次极化 Bernstein 与 $S = 65536$ 二进块 RMQ Buchstab 外包区间。

**引理 1.3（$\psi(u) = 1/\omega(u)$ 的分段凸性与 $u=2$ 折点 `[T]+[C]`）。** 定义 $\psi(u) := 1/\omega(u)$。则在 $[1, 2]$ 上 $\psi(u) = u$ 为线性函数（左导数 $\psi'(2^-) = +1$）；在 $(2, 3]$ 上 $\psi(u) = \frac{u}{1 + \ln(u-1)}$（右导数 $\psi'(2^+) = -1 < +1$，在 $u=2$ 处有向下凹折点），且二阶导数满足
$$\psi''(u) \;=\; \frac{2u - (u - 2)\bigl(1 + \ln(u - 1)\bigr)}{(u - 1)^2\bigl(1 + \ln(u - 1)\bigr)^3} \;\ge\; 0.2214 \;>\; 0 \qquad \forall\, u \in (2, 3].$$
因此只要根剖分显式按 $\sum y = 2$（对应 $u = 4 - \sum y = 2$）裁切、使任何单形均不跨越凹折点 $u = 2$，在非 `is_lt1` 腔室（$u\in[1,2]$ 或 $u\in[2,3]$）上对 $1/\omega(u)$ 作顶点仿射线性插值构成严格上界，而在 `is_lt1` 腔室（$u\in[3,4]$）上使用常数下界 $\omega_{\mathrm{lo}}$ 严格保向。 $\square$

**定理 1.2（$\theta = 1/2$ 固定 $N$ 可转移零求积新纪录 `[T]+[C]`）。** 丢弃全部 $r \ge 5$ 与 $\{r=4, \sum y < 1\}$ 层（因 $W_+ = A - \min(A,B)$ 且 $\min(A,B)\ge 0$，丢弃严格保下界方向），并对全部 **290 根单形**（含 $r=4$ 全部 **270/270 根**，1,160 个内点）逐点验证三次极化 Bernstein 凸包下界 $h(\lambda) \le \sqrt{\min(A,B)}$ 零违例后，以零求积缺口、零蒙特卡洛、100% 固定 $N$ 可转移证书确立：
$$M_{+,U}^*(1/2) \;\ge\; \mathbf{1.335047747832079}$$
（`verify.py` 实测更紧证书达 $1.335050521975792$）。该界超越 `SV-85` 的 $1.334324314145994120$ 达 **`+0.000723434`**，将超过古典 Selberg $4/3$ 的已证余量扩大至 `SV-85` 的 **`1.73x`**（并为此前单断点提升步幅 $1.334389870 - 1.334324314$ 的 **`11.0x`**）。

---

## 二、除子代数上的带号 Putinar / Lasserre 平方和层次 $\mathrm{Put}_d^{\pm}$

### 2.1 代数基础、Liouville 塌缩与 Palm–Billingsley 缩放对消

定义 $d$ 阶除子代数 Putinar 锥：在 `Ewens(L)` 上 $\mathrm{Put}_d(\mathcal{V}_r) := \mathrm{cone}\{\binom{\pi}{T} Q(T;\,\pi\setminus T)^2 : |T|\le d,\; \sigma(T) + 2\mathrm{supp}(Q) \le r\}$；在连续 $d\mu_1$ 模型上类似要求 $\sigma(T) + 2\mathrm{supp}(Q_T)\le \theta$。

- **定理 2.1（精确 $\mathcal{V}_r$-归属、全 $k$ 非负性与 100% 固定 $N$ 可转移性 `[T]+[C]`）：** 借重集二项恒等式 $\binom{m}{t}\binom{m-t}{k}\binom{m-t}{l} = \sum_{j=0}^{\min(k,l)}\binom{k+l-j}{k}\binom{k}{j}\binom{t+k+l-j}{t}\binom{m}{t+k+l-j}$，任意调制平方即便在含重复部分时亦严格属于 $\mathcal{V}_r$；任意 $|T|\ge 1$ 项在素数层 $P_1$ 恒为零并在全部合数层 $k\ge 2$ 逐点非负。在整数上（对一切正整数 $n\ge 1$，不限于无平方因子数），$t\mid n$ 且 $e_1,e_2 \mid (n/t)$ 等价于 $t\,\mathrm{lcm}(e_1,e_2)\mid n$，且有效模 $D = t\,\mathrm{lcm}(e_1,e_2) \le t e_1 e_2 \le N^\theta$（大素因子调制 $p > N^\delta$ 时 $p^2\mid n$ 密度仅 $O(N^{-\delta}) = o(1)$），故**每一有限阶 $\mathrm{Put}_d$ 对偶下界在 $\theta = 1/2^-$ 处均 100% 固定 $N$ 可转移**。
- **定理 2.2（Liouville 塌缩、纯非负 Putinar 塌缩与极化带号层次 `[T]+[C]`）：**
  1. 若同时要求 $U\in\mathcal{V}_\theta$ 与 $P_- := U - W\in\mathcal{V}_\theta$ 在合数上非负（有限 `Ewens(L)` 须 $r \le L-2$；$r = L-1$ 边界失效），则由 $f_{\mathrm{Liouv}} = 1 + (-1)^k \in 1 + \mathcal{V}_\theta^\perp$ 得 $\mathbb{E}[P_-] = \mathbb{E}_{\mathrm{comp}}[f_{\mathrm{Liouv}} P_-] \ge 0$，最优值塌缩回非负锥极值 $M_{\mathrm{nonneg}}^*(\theta)$。
  2. 对纯非负 Putinar 锥，$U = S_0 + \sum_{|T|\ge 1}\phi_T Q_T^2 \in \mathrm{Put}_d(\mathcal{V}_\theta)$ 中所有 $|T|\ge 1$ 项在素数上为零而向合数分母贡献非负值，故对**一切 $d\ge 0$ 完全塌缩**：$M_{\mathrm{Put}_d^+}^*(\theta) \equiv M_{\mathrm{Put}_0^+}^*(\theta)$。
  3. 真正打破 Level-0 Selberg 天花板的是**带号 Putinar 差锥** $\mathrm{Put}_d^{\pm}(\mathcal{V}_\theta) := \mathrm{Put}_d(\mathcal{V}_\theta) - \mathrm{Put}_d(\mathcal{V}_\theta)$（由极化恒等式 $4Q_1 Q_2 = (Q_1+Q_2)^2 - (Q_1-Q_2)^2$ 精确等于线性子空间 $\mathcal{W}_d(\theta) := \mathrm{span}(\mathrm{Put}_d(\mathcal{V}_\theta))$），配合全 $k$ 恒等式 $(A-B)_+ = A - \min(A,B)$ 形成单调爬升层次 $1 + \frac{\theta}{2-\theta} \le M_{\mathrm{Put}_0^{\pm}}^* \le M_{\mathrm{Put}_1^{\pm}}^* \le \cdots \le M_{+,U}^*(\theta)$。
  4. **Palm–Billingsley 精确缩放对消：** 对 $x + z_i(x) + z_j(x) \le \theta$，Palm 公式的 Jacobian $\frac{1}{1-x}$ 与 Selberg Gram 矩阵的 $(-1)$ 次齐次性精确对消：
     $$\mathbb{E}\!\left[\sum_{x\in\pi,\, x\le\theta}\phi(x)\Lambda^{(z_i(x),p_i)}(\pi\setminus\{x\})\Lambda^{(z_j(x),p_j)}(\pi\setminus\{x\})\right] \;=\; \int_0^\theta \frac{\phi(x)}{x}\,G\bigl(z_i(x),p_i;\, z_j(x),p_j\bigr)\,dx.$$

### 2.2 二进制级联深度分离（反审修复边界）与 `Ewens(L)` 精确阶梯

**定理 2.3（二进制级联 Putinar 深度分离定理，含 $\theta > 1/2$ 塌缩反例 `[T]+[C]+[X]`）。**
1. 任意满足 $x_j > \frac{1}{2}(\theta - \sum_{i<j} x_i)$（$j=1,\dots,d+1$）与 $\sum x_i \le \theta$ 的 $(d+1)$ 部二进制级联 $U_{d+1}$ 均不能写为 $T\uplus S_1\uplus S_2$（$|T|\le d$、$\sigma(S_i)\le \frac{1}{2}(\theta-\sigma(T))$）。
2. **$\theta \in (0, 1/2]$（及更一般 $\theta < \frac{1}{2 - 2^{-(d+1)}}$）的严格函数空间分离 `[T]`：** 取测试分割 $\pi_U := U_{d+1}\uplus (1 - \sigma(U_{d+1}))$，其唯一余因子 $1 - \sigma(U_{d+1}) > \theta$ 对 $\mathcal{V}_\theta$ 完全不可见，从而保证除子函数线性无关并严格推出 $\mathcal{W}_d(\theta) \subsetneq \mathcal{W}_{d+1}(\theta)$。在 `Ewens(14, r=7)`（$\theta = 1/2$）上精确验证严格秩链 `22 < 38 < 44 < 45 = dim(V_7)`，且单加级联 $U_3 = (4, 2, 1)$ 即把 $\mathrm{Put}_2$ 秩从 `44` 抬至 `45`。
3. **$\theta > 1/2$ 朴素推论的塌缩反例 `[X]+[C]`：** 当 $\theta > 1/2$ 时，约束 $\sum_{x\in\pi} x = 1$ 会引发除子函数线性相关，形式不可分解**不再**保证函数空间分离。显式反例：
   - `Ewens(12, r=9)`（$\theta = 3/4$）：存在级联 $(5, 3)$，但 $\mathrm{rk}(\mathrm{Put}_1) = 70 = \mathrm{rk}(\mathrm{Put}_2) = \dim(\mathcal{V}_9)$；
   - `Ewens(18, r=14)`（$\theta = 7/9$）：存在级联 $(8, 4)$，但 $\mathrm{rk}(\mathrm{Put}_1) = 348 = \mathrm{rk}(\mathrm{Put}_2) = \dim(\mathcal{V}_{14})$。

**定理 2.4（`Ewens(L)` Putinar 阶梯与精确 $\mathbb{Q}$-$LDL^T$ / Sylvester PD 证书 `[T]+[C]`）。** 在 $\theta = 1/2$ 处，$\mathrm{Put}_1^{\pm}$ 单阶即闭合 Level-0 $\mathrm{Put}_0^{\pm}$ 到 Full LP 整合间隙的 `36.5%–62.9%`（`Ewens(6,3)`: `1.500000 -> 1.764706 -> 1.935484` [`60.8%`]；`Ewens(8,4)`: `1.692137 -> 1.741935 -> 1.828571` [`36.5%`]；`Ewens(10,5)`: `1.465436 -> 1.636106 -> 1.736767` [`62.9%`]；`Ewens(12,6)`: `1.552795 -> 1.607155 -> 1.663786` [`49.0%`]）。对 `Ewens(8, 4)` 与 `Ewens(10, 5)`，`verify.py` 构造显式精确有理 Gram 对 $(G_T^+, G_T^-)\succ 0$ 并通过精确 $\mathbb{Q}$-$LDL^T$ 与 Sylvester 顺序主子式验真，精确认证：
$$M_{\mathrm{Put}_1^{\pm}}^*(\mathrm{Ewens}(8), 4) \;\ge\; \mathbf{1.741935448}, \qquad M_{\mathrm{Put}_1^{\pm}}^*(\mathrm{Ewens}(10), 5) \;\ge\; \mathbf{1.636106086}.$$

### 2.3 连续 $\theta = 1/2$ Level-1 Putinar 突破与自然筛法证明 `< 2` 壁垒

**定理 2.5（零求积纯 Level-1 Putinar 严格打破 Selberg $4/3$ `[T]+[C]`）。** 取 $A_0 = (\Lambda^{(1/4, 1)})^2$（$B_0 \equiv 0$）并减去单个二进薄片 $I = (1/4, 33/128]$ 上的 Level-1 Putinar 项 $B_1(\pi) = \sum_{x\in\pi\cap I} c\,(\Lambda^{(z_1, 1)}(\pi\setminus\{x\}))^2$（$z_1 = 31/256$，$c = 1/32$，精确满足 $b + 2z_1 = 1/2$）。因 $4\times 1/4 = 1$，任意分割落入 $I$ 的部数 $m \in \{0, 1, 2, 3\}$；由凹性 $\min(a, \sum_{j=1}^m b_j) \ge \sum_{j=1}^m \min(a/m, b_j)$ 与 Palm 公式得到零重复计数下界，且余量 $R < 3/4$ 的粗余因子至多两部（无需 Buchstab $\omega$）。在反审修复负顶点严格下向舍入（使用 `inv_s2_hi`, `inv_s3_hi`, `sc_hi` 消除全部 368 个叶子方向瑕疵）后，单形 Cauchy–Schwarz 外向区间认证**逐位不变**：
$$M_{\mathrm{Put}_1^{\pm}}^*(1/2) \;\ge\; M_{A_0 - B_1} \;\ge\; \mathbf{1.333374488509291} \;>\; \frac{4}{3} = 1.333333333333 \qquad \bigl(D_{1,\mathrm{lo}} / \mathbb{E}[B_1]_{\mathrm{hi}} = 0.76164 > 3/4\bigr).$$

**命题 2.6（`[C]` 审计光滑求积：固定 $N$ 可转移 Level-1 叠层抬升）。** 利用恒等式 $\min(A_0, B_0 + B_1) = \min(A_0, B_0) + \min((W_0)_+, B_1)$，在定理 1.2 的 Level-0 基线（$1.335047747832079$）之上叠加三片薄片 $(1/4, 33/128]$（$\phi=0.05$）、$(33/128, 35/128]$（$\phi=0.02$）、$(35/128, 9/32]$（$\phi=0.02$），每点取 $z_1(x) = (1/2-x)/2$（恒满足 $x + 2z_1(x) \equiv 1/2$）。改用精确解析闭式（修正原中点规则因凸性导致的 $-5.33\times 10^{-7}$ 低估）：
$$\mathbb{E}[B_1] \;=\; \sum 4\phi \ln\!\left(\frac{b(1/2 - a)}{a(1/2 - b)}\right) \;=\; \mathbf{0.027607597100}.$$
在 $r = 0..4$ 粗层与不相交的 $1/4$-光滑余因子层 $k' = 4, 5$（其上 $m\equiv 1$）上做多分辨率光滑求积：`Lvl2` 中点给出 $1.335186233$，细化 `Lvl3` 给出 $1.335188214$，独立 Gauss–Legendre `GL-2` 收敛至 **`~1.335189`**（即便彻底删去光滑层仅留 $r\le 4$ 仍达 $1.335124678 > 1.335048$）。*证据边界说明：* 本项因 $D_1$ 采用审计光滑求积而非五维外包 Darboux 区间，严格标为 **`[C]`** 而非零求积 `[T]+[C]`。另已核验零集符号陷阱 $W_0(0.04, 0.05, 0.05, 0.06) \equiv 0$（正号项 $+A_1$ 在 $\{W_0=0\}$ 上 100% 计入正部）与高层尾覆盖瓶颈（$x_0 = 0.254$ 处 $r\le 4$ 加 $k'=4$ 覆盖 $91.2\%$，余 $8.8\%$ 落入更高层）。

**定理 2.7（自然筛法证明 / SoS 奇偶壁垒 `[T]`）。** 因对一切有限阶 $d\ge 0$ 均有 $\mathrm{Put}_d^{\pm}(\mathcal{V}_\theta) \subseteq \mathcal{V}_\theta$，结合定理 1.1 与下文定理 3.5 立得：对一切有限 $d\ge 0$ 与一切 $\theta\in(0,1)$ 严格有 $M_{\mathrm{Put}_d^{\pm}}^*(\theta) \le M_{+,U}^*(\theta) < 2$；在满 EH 端点 $\theta = 1^-$ 上由 Liouville 正交性锁定 $M_{\mathrm{Put}_d^{\pm}}^*(1^-) \le 2$。Putinar 层次可在奇偶壁垒内部显著放大可转移下界，但任何有限阶 $d$ 均不可能越过 $M = 2$。

---

## 三、超 GRH 奇偶裂隙双侧突破（$\forall\, c \in (0, 1/2)$）

记 $c := 1 - \theta \in (0, 1/2)$ 与奇偶裂隙 $\Delta(c) := 2 - M_{+,U}^*(1 - c)$。整合本节双侧突破，对**一切实数 $c \in (0, 1/2)$** 无条件成立零计算机双侧定理：
$$1.53\,e^{-1/c} \;\le\; \frac{1.6720}{e^{1/c} + 0.6721} \;\le\; 2 - M_{+,U}^*(1 - c) \;\le\; 2\tan^2\!\left(\frac{\pi c}{2}\right) \;=\; \frac{\pi^2}{2}\,c^2 + O(c^4),$$
且对**一切 $c \in (0, 1/6]$**（即 $\theta \in [5/6, 1)$），认证下界进一步锐化为
$$3.187\,e^{-1/c} \;\le\; \frac{3.204}{e^{1/c} + 2.134} \;\le\; 2 - M_{+,U}^*(1 - c).$$

### 3.1 从上方夹紧：5 行 Selberg 折半、棋盘余弦 $O(c^2)$、逐点非负 $W_{\mathrm{pos},c}\ge 0$ 与双线性 $\Omega(c^2)$ 地板

**定理 3.1（互补对偶、半截断奇合数湮灭与 5 行 Selberg 折半 `[T]`）。**
1. *互补对偶：* 对一切 $z\in(0,1)$ 与合数 $k\ge 2$，$\Lambda^{(z,1)}(\mathbf{x}) \equiv (-1)^k \frac{1-z}{z}\Lambda^{(1-z,1)}(\mathbf{x})$。
2. *自对偶奇合数湮灭（$z = 1/2$）：* $\Lambda^{(1/2,1)}(\mathbf{x}) \equiv 0$ 恒成立于**一切奇合数 $k=3,5,7,\dots$** 以及**一切含最大部 $\max x_i \ge 1/2$ 的 $k\ge 3$ 合数**。
3. *5 行无计算机折半：* 令 $W_{1/2,c} := L_0 L_{1/2} := \Lambda^{(1/2-c,1)}\Lambda^{(1/2,1)} \in \mathcal{V}_{1-c}$。由精确 Gram 等距 $\mathbb{E}[L_0^2] = \frac{2}{1-2c}$、$\mathbb{E}[L_0 L_{1/2}] = \mathbb{E}[L_{1/2}^2] = 2$ 及 $L_{1/2}$ 在全部奇合数上为零，对任意 $\alpha > 0$ 的 PSD 分裂 $B_\alpha = \frac{1}{4\alpha}(\alpha L_0 - L_{1/2})^2$ 有精确偶合数期望 $\mathbb{E}_{\mathrm{even}}[B_\alpha] = \frac{1}{4\alpha}(\frac{\alpha^2}{1-2c} - 2\alpha + 1)$。取均值不等式最优点 $\alpha_* = \sqrt{1-2c}$ 得：
   $$M_{+,U}^*(1 - c) \;\ge\; \frac{4\sqrt{1 - 2c}}{1 + \sqrt{1 - 2c}} \qquad\Longleftrightarrow\qquad 2 - M_{+,U}^*(1 - c) \;\le\; \frac{2\bigl(1 - \sqrt{1 - 2c}\bigr)}{1 + \sqrt{1 - 2c}} \;=\; c + c^2 + \frac{5}{4}c^3 + O(c^4) \qquad \forall\,c\in(0,1/2),$$
   将古典 Selberg 的 $\frac{2c}{1+c}\sim 2c$ 线性速率**精确折半**。（注：在全部因子化半截断权 $A\cdot L_{1/2}$ 中，$L^2$ 折角极小值在 $A = L_0$ 处精确等于 $\frac{4c}{1-2c} > 4c$，无法突破 $O(c)$。） $\square$

**定理 3.2（无计算机全实 $c$ 棋盘余弦 $O(c^2)$ 定理 `[T]`）。** 对**一切实数 $c \in (0, 1/2)$**，构造非因子化奇湮灭双线性权 $W_{\mathrm{cb}, c} \in \mathcal{V}_{1-c}$ 证明：
$$M_{+,U}^*(1 - c) \;\ge\; \frac{4\cos(\pi c)}{1 + \cos(\pi c)} \qquad\Longleftrightarrow\qquad 2 - M_{+,U}^*(1 - c) \;\le\; 2\tan^2\!\left(\frac{\pi c}{2}\right) \;=\; \frac{\pi^2}{2}\,c^2 + O(c^4).$$
*证明要点：* 取 $M := \lceil 1/(2c) \rceil \ge 2$，$r := \frac{1}{2} - (M-1)c \in (0, c]$，将 $[0, 1/2]$ 分为 $I_0 = [0, r]$ 与等宽 $c$ 块 $I_j$，右端点 $x_j = r + (j-1)c$。令 $V_A, V_B \subset L^2([0,1/2])$ 分别为仅在奇/偶下标端点跳变的阶梯函数空间，则任意奇偶端点对 $(x_{2a-1}, x_{2b})$ 均满足 $|x_{2a-1} - x_{2b}| \ge c$ 与 $x_{2a-1} + x_{2b} \le 1 - c$，所生成的奇湮灭双线性基 $E_{u,v} = \Lambda^{(u,1)}[(1-v)\Lambda^{(1-v,1)} + v\Lambda^{(v,1)}] \in \mathcal{V}_{1-c}$ 在全部奇合数上恒为零、在偶合数上等于 $2 v\Lambda^{(u,1)}\Lambda^{(v,1)}$。令 $K := \lfloor M/2 \rfloor$，取 $b_k := \cos(\pi(r + 2kc))$（$k=0,\dots,K-1$）定义 $f_B \in V_B$ 并取投影 $f_A = P_{V_A} f_B$，借三项特征方程 $2b_k - b_{k-1} - b_{k+1} = 4\sin^2(\pi c)b_k$ 对奇偶 $M$ 统一伸缩对消全部内项，仅余边界项
$$\|f_B - P_{V_A} f_B\|_2^2 - \sin^2(\pi c)\|f_B\|_2^2 \;=\; c\sin(\pi c)\cos^2(\pi r)\cos(\pi c)\left[\tan(\pi r) - \frac{r}{c}\tan(\pi c)\right] \;\le\; 0,$$
因 $x\mapsto \tan(\pi x)/x$ 在 $(0, 1/2)$ 严格递增且 $0 < r \le c < 1/2$。从而 $\cos\theta = \langle f_A, f_B\rangle / (\|f_A\|_2\|f_B\|_2) \ge \cos(\pi c)$，AM–GM 分裂即得结论。 $\square$

**定理 3.3（逐点非负交替奇偶完全平方权 $W_{\mathrm{pos},c}\ge 0$ 与精确有理新纪录 `[T]+[C]`）。** 对 $c\in(0, 1/3)$，取 $K := \lceil (1-c)/(2c) \rceil \ge 2$ 及等距 $c$ 断点 $x_j := \frac{1 - (2(K-j)-1)c}{2} \in (0, \frac{1-c}{2}]$，定义
$$W_{\mathrm{pos}, c}(\mathbf{x}) \;:=\; \sum_{i\equiv j\!\!\pmod 2} t_i t_j \Lambda^{(x_i,1)}\Lambda^{(x_j,1)} \;+\; \sum_{i\not\equiv j\!\!\pmod 2} t_i t_j \frac{1-\max(x_i,x_j)}{\max(x_i,x_j)}\,\Lambda^{(\min(x_i,x_j),1)}\Lambda^{(1-\max(x_i,x_j),1)} \in \mathcal{V}_{1-c}.$$
则在全部偶合数上 $W_{\mathrm{pos},c} \equiv (\sum t_j \Lambda^{(x_j,1)})^2 \ge 0$，在全部奇合数上 $W_{\mathrm{pos},c} \equiv (\sum (-1)^j t_j \Lambda^{(x_j,1)})^2 \ge 0$（负部恒为零，且在素数层 $W_{\mathrm{pos},c}((1)) = \mathbb{E}_{\mathrm{even}} - \mathbb{E}_{\mathrm{odd}\ge 3} > 0$ 亦非负！）。记 $f_\pm := \sum_{j=0}^{K-1} (\pm 1)^j \frac{t_j}{x_j}\mathbf{1}_{[0,x_j]}$，其精确连续比值无需任何求积或 PSD 松弛：
$$M(W_{\mathrm{pos},c}) \;=\; \frac{2}{1 + \rho_{\mathrm{odd}}}, \qquad \rho_{\mathrm{odd}} \;=\; \frac{\|P_{\mathbf{1}^\perp} f_-\|_{L^2([0,1/2])}^2}{\|f_+\|_{L^2([0,1/2])}^2},$$
在 $\theta = 3/4, 4/5$ 处给出精确代数极值 $\frac{15+\sqrt{33}}{12}$ 与 $\frac{5+\sqrt{5}}{4}$。经显式有理向量 $\mathbf{t}\in\mathbb{Q}^K$（并在 `Ewens(8,10,12,16)` 上 `0/1` 精确核验）与 60 位 `Decimal` 严格下取整，刷新 7 处纪录，另两处保留三维零求积半截断下界（全部严格下取整）：
- 精确有理 $W_{\mathrm{pos},c}\ge 0$（零求积）：`3/4 >= 1.7287135`、`5/6 >= 1.8690975`、`7/8 >= 1.9246193`、`9/10 >= 1.9512998`、`11/12 >= 1.9660237`、`15/16 >= 1.9808085`、`19/20 >= 1.9876959`（在 `19/20` 将裂隙上界从 `0.04488` 压至 `0.01231`，收窄 `3.65x`）；
- 三维精确超平面裁切零求积半截断 $W_{1/2,c}$（严格下取整）：`2/3 >= 1.5288834`、`4/5 >= 1.8131473`（$W_{\mathrm{pos}}$ 在 `4/5` 为 `1.8090169`）。

**定理 3.4（无穷维精确极小极大与全双线性锥普适 $\Omega(c^2)$ 地板 `[T]+[X]`）。** 在 Selberg–Billingsley 等距 $\Lambda^{(u,1)}\leftrightarrow \frac{1}{u}\mathbf{1}_{[0,u]} \in L^2([0,1/2])$ 下，任意连续双线性筛权 $W = \iint_{u+v\le 1-c} \Lambda^{(u,1)}\Lambda^{(v,1)}\,d\mu(u,v) \in \mathcal{V}_{1-c}$ 在偶/奇合数上分别对应算子 $T_{\mathrm{even}} = T_A + T_B$ 与 $T_{\mathrm{odd}} = T_A - T_B$，其中 $A$ 支撑于 $R_A = \{(u,v)\in(0,1/2]^2 : u+v\le 1-c\}$、$B$ 支撑于 $R_B = \{(u,v)\in(0,1/2)^2 : |u-v|\ge c,\; u+v\le 1-c\}$。记 $P_{\mathbf{1}^\perp} := I - 2|\mathbf{1}_{[0,1/2]}\rangle\langle \mathbf{1}_{[0,1/2]}|$，在归一化 $\mathbb{E}_{\mathrm{even}}[W] = \frac{1}{2}\mathrm{Tr}(T_{\mathrm{even}}) = 1$ 下，显式定义双线性 PSD 裂隙代价泛函：
$$\tau_{\mathrm{PSD}}(W) \;:=\; \frac{1}{2}\mathrm{Tr}\bigl((T_{\mathrm{even}})_-\bigr) \;+\; \frac{1}{2}\mathrm{Tr}\bigl((P_{\mathbf{1}^\perp} T_{\mathrm{odd}} P_{\mathbf{1}^\perp})_+\bigr).$$
1. *奇湮灭双线性锥的精确极小极大：* 对 $c = \frac{1}{2M}$（$M\ge 2$），在 $L^2([0,1/2])$ 上取反射-平移算子 $Y_{\mathrm{cont}} = \frac{1}{4}I + \frac{1}{8\cos(\pi c)}J_{\mathrm{cont}}$，其每条轨道纤维为反周期 $2M$-圈，谱落入 $[0, 1/2]$，且对一切 $(u,v)\in\mathcal{S}_c$ 恒有 $\langle Y_{\mathrm{cont}}, T_{u,v}\rangle \equiv -\frac{1-\cos(\pi c)}{2\cos(\pi c)}$。结合定理 3.2 得精确等式：
   $$\inf_{\substack{W = \iint_{\mathcal{S}_c} w(u,v)E_{u,v} \\ \iint w = 1}} \frac{1}{2}\mathrm{Tr}\bigl((T_W)_-\bigr) \;\equiv\; \frac{1 - \cos(\pi c)}{2\cos(\pi c)} \;=\; \frac{\pi^2}{4}\,c^2 + O(c^4).$$
2. *无奇湮灭假设的全双线性锥普适 $\Omega(c^2)$ 地板：* 对一切 $c = \frac{1}{M}$（$M\ge 2$，含奇偶 $M$），取半步长 $h := c/2 = \frac{1}{2M}$ 与 $\beta_h := \frac{1}{8\cos(\pi h)}$，定义纯平移算子与路径 Laplacian：
   $$(Y_{\mathrm{ev}}^{\mathrm{shift}}(h)f)(s) := \tfrac{1}{4}f(s) + \beta_h\bigl(-\mathbf{1}_{s<h}f(s) + \mathbf{1}_{s\ge \frac{1}{2}-h}f(s) - \mathbf{1}_{s\ge h}f(s-h) - \mathbf{1}_{s<\frac{1}{2}-h}f(s+h)\bigr),$$
   $$(Y_{\mathrm{od}}^{\mathrm{cont}}(h)f)(s) := \beta_h\bigl((\mathbf{1}_{s\ge h}+\mathbf{1}_{s<\frac{1}{2}-h})f(s) - \mathbf{1}_{s\ge h}f(s-h) - \mathbf{1}_{s<\frac{1}{2}-h}f(s+h)\bigr).$$
   在 $[0, 1/2]$ 内的每条**精确 $M$-点纤维** $\{x + jh\}_{j=0}^{M-1}$（$x\in(0, h)$）上，$Y_{\mathrm{ev}}^{\mathrm{shift}}(h)$ 谱落入 $[0, 1/2]$，$Y_{\mathrm{od}}^{\mathrm{cont}}(h)\mathbf{1} = 0$ 且谱落入 $[0, \frac{1}{2}\cos(\pi h)]\subset[0, 1/2]$。因 $(Y_{\mathrm{ev}}^{\mathrm{shift}} - Y_{\mathrm{od}}^{\mathrm{cont}})f(s) \equiv (\frac{1}{4} - 2\beta_h)f(s)$ 在全部 $[0, \frac{1-c}{2}]$ 上恒成立，而 $R_B$ 上恒有 $v - u \ge c = 2h > h$，故对全部 $R_A, R_B$ 零角点例外地给出：
   $$\tau_{\mathrm{PSD}}(W) \;\ge\; \frac{1 - \cos(\pi c/2)}{2\cos(\pi c/2)} \;=\; \frac{\pi^2}{16}\,c^2 + O(c^4).$$
   因此仅靠双线性 PSD 分裂不可能突破 $O(c^2)$ 进入 $o(c^2)$。 $\square$

### 3.2 从下方夹紧：对称 `< 1.7500` 更新、不对称速率 1 突破、有号测度唯一性与 $\alpha = 1/2$ 反例

**定理 3.5（对称更新壁垒、`< 1.7500` 速率与不对称 Liouville–更新速率 1 突破 `[T]+[C]`）。**
1. *对称 $m$-零点壁垒与 `< 1.7500` 零反演认证：* 对任意有界非负概率密度 $\tilde{\rho}$ 上的对称双零点提升 $(1-\widehat{\rho})^2$，由极值原理 $\sup_{(0,\infty)} G = \sup_{(0,1]} G \ge 1$ 恒有 $2\Lambda(\tilde{\rho}) \ge 2\ln 2 \approx 1.3863$；对任意 $m\ge 3$ 阶零点提升（即便允许系数 $a_j(c)$ 依赖 $c$），由 Vandermonde 非对消仍受 $m\Lambda_2 \ge m\ln 2 \ge 3\ln 2 \approx 2.0794$ 限制；另对任意仅支撑于 $k \le \lfloor 1/c \rfloor$ 层的 $h \in \mathcal{V}_{1-c}^\perp$，由最大部递降归纳恒有 $h \equiv 0$ a.e.（有限层零化壁垒）。在 Lévy–Khintchine 奇异核极限 $m(v)\sim v^{b-1}$ 下有精确 Tauberian 壁垒 $G(0^+) = 1 - b$（$b=1/2$ 处爆破）；在 $b = 0.60$ 附近构造 $[6/2048, 1]$ 截断有理分段常密度（$M = 2048$，无需 Volterra 反演），严格外向区间认证 **$2\Lambda_{\mathrm{hi}} \le 1.749949 < 1.7500$** 与 $4 G_{\min, >1} \ge 3.911858 > 3.911$。
2. *不对称 Liouville–更新提升（速率 $A = 1.000000$ 精确打破 $2\ln 2$）：* 对称 $(1-\widehat{\rho})^2$ 浪费了一半支撑宽度 $[0, c/2]$。将其中一个因子替换为离散极窄 Liouville 因子 $(1 - z)$，取 $\tilde{\rho} = \mathrm{Unif}[0, 1]$ 铺满整个 $[0, c]$，记 $U := 1/c$，其闭式更新函数 $G(u) = e^u - 1$（$[0,1]$）、$G(u) = e^u - 1 - u e^{u-1}$（$(1, 2]$）满足 $1 + G(u) \le e^u$ 处处成立且 $(1,\infty)$ 上 $G(u)\in [e-2, e^{e-2}-1]$。由有限 `Ewens(L)` 原问题 $f^{(L)} = 1 + (-1)^k + \varepsilon h_{L, m}$（$m = \lfloor cL \rfloor - 2$）取极限 $L\to\infty$，对 $\eta \in (0, \frac{3}{e-1}]$ 定义
   $$D_\eta(\mathbf{x}) \;:=\; \eta G(U) + \sum_{\emptyset\ne T\subsetneq [k]}\prod_{i\in T} g_i - \eta\prod_{i=1}^k g_i, \qquad g_i := G(x_i/c).$$
   对一切 $k\ge 2$ 有 $D_\eta \le \eta G(U) + e^{1/c} - 1$；对 $k\ge 3$ 有 $D_\eta \ge \eta G(U) + (1 - \frac{\eta(e-1)}{3})(e-2)$（因 1-子集与 $(k-1)$-子集不相交，实更强地有 $\eta G(U) + (e-2)$）。取 $\eta = \frac{2}{e-1}$ 立得无计算机全域界 $\Delta(c) \ge \frac{4(e-2)/(e-1)}{e^{1/c} - 1 + 4(e-2)/(e-1)} \ge \frac{1.6720}{e^{1/c} + 0.6721} \ge 1.53\,e^{-1/c}$（$c\in(0,1/2)$）。再以 $M=256$（5,120 格，4 倍细网格 `0/20,480` 漏包）配 $\eta = 1.53$ 认证 $c\le 1/6$ 锐化界 $3.187\,e^{-1/c}\le\frac{3.204}{e^{1/c}+2.134}$ 及 9 个 12 位零缺口严格上取整 $M_{\mathrm{UB}}$（表见 §4），对比 `< 1.7500` 未取整裂隙下界，在 $\theta = 15/16$ 与 $19/20$ 分别放大 **`134,368x`** 与 **`2,698,263x`**（`verify.py` Higham 防护实时核算给出 `134,366x` 与 `2,698,270x`，5 位有效数字一致）。 $\square$

**定理 3.6（普适有号测度速率 1 唯一性壁垒与 $\alpha = 1/2$ 双核零缺口反例 `[T]+[C]+[X]`）。**
1. *有号测度速率 1 地板与 $\mathrm{Unif}[0,1]$ 唯一性 `[T]`：* 设 $\tilde{\rho}\in L^\infty([0,1])$ 为**任意有界带号密度**（允许 $\tilde{\rho} < 0$ 甚至 $1 + G < 0$）且 $\int_0^1 \tilde{\rho}(u)\,du = 1$，$G(u) = u\tilde{\rho}(u) + (G*\tilde{\rho})(u)$。则
   $$A(\tilde{\rho}) \;:=\; \sup_{u\in(0, 1]} \frac{\ln_+\bigl(1 + G(u)\bigr)}{u} \;\ge\; 1,$$
   且等号成立**当且仅当** $\tilde{\rho} \equiv \mathbf{1}_{[0,1]}$ 几乎处处成立。
   *5 行证明：* 若 $G(u) \le e^{Au} - 1$，令 $h(u) := G(u)/u$、$h_0(u) := (e^{Au}-1)/u$，则余项 $r(u) := h_0(u) - h(u) \ge 0$ 无条件非负（不依赖 $\tilde{\rho}$ 或 $1+G$ 的符号！），故 $E_r := \sum_{n\ge 1}\frac{1}{n!} r^{*n} \ge 0$。由 $[0,1]$ 上 Volterra 卷积指数恒等式 $\exp_*(-h) = \delta_0 - \tilde{\rho}$、$\exp_*(-h_0) = \delta_0 - A\mathbf{1}_{(0,\infty)}$ 及 $\exp_*(-h) = \exp_*(-h_0)*\exp_*(+r)$ 得 $\tilde{\rho}(u) = A(1 + \int_0^u E_r(t)\,dt) - E_r(u)$。两端在 $[0,1]$ 积分并用 Fubini 得精确恒等式
   $$1 \;=\; \int_0^1 \tilde{\rho}(u)\,du \;=\; A \;+\; \int_0^1 \bigl(A(1 - t) - 1\bigr) E_r(t)\,dt.$$
   若 $A < 1$ 则被积函数处处 $\le A - 1 < 0$，矛盾于 $1 \le A < 1$；若 $A = 1$ 则 $\int_0^1 t E_r(t)\,dt = 0$ 迫使 $E_r\equiv 0$ a.e.，故 $r\equiv 0$ 且 $\tilde{\rho}\equiv \mathbf{1}_{[0,1]}$ a.e.。 $\square$
2. *一般双核分裂的精确边界与 $\alpha = 1/2$ 零缺口反例 `[C]+[X]`：* 对 Liouville 主导型 $(1-z)(1-\widehat{\rho}_2)$（$\mathrm{supp}(\rho_2)\subset[0,(1-\alpha)c]$），伸缩定理 3.6(1) 给出速率 $\ge \frac{1}{1-\alpha}$。但对**一般双核分裂** $(1-\widehat{\rho}_1)(1-\widehat{\rho}_2)$，该下界**不成立**——原因在于双核乘性因子为 $G_1 + G_2$ 而非 $1 + G_2$，且任意有界密度均满足 $G_1(0^+) = 0 < 1$。在 $\alpha = 1/2$（$\frac{1}{1-\alpha} = 2$）处，`verify.py` 以 100% 零缺口 IEEE-754 外向区间直接认证显式有理密度反例（$M = 1024$，2 倍细网格 `0/4,096` 漏包）达到 **`A \le 1.763815 < 2`**，与定理 3.5(1) 的 **`< 1.7500`**（$1.749949 < 2$）速率证书相互印证。

### 3.3 有限 `Ewens(L)` 精确闭式与 $\mathcal{V}_{L-k}^\perp$ 幂和代数（定理 3.7–3.8 `[T]+[C]`）

**定理 3.7（`Ewens(L)` 精确闭式与 $(k-1)$ 元幂和基 `[T]+[C]`）。**
1. 对一切 $L\ge 3$ 精确有 $M^*(\mathrm{Ewens}(L), L-2) \equiv 2$（唯一可行原函数为 $f_{\mathrm{Liouv}}$）；对一切 $L\ge 4$ 精确有闭式等式：
   $$M^*\bigl(\mathrm{Ewens}(L),\, L - 3\bigr) \;\equiv\; 2 - \frac{2}{2^{L-1} - \mathbf{1}_{2\mid L}},$$
   由显式正交对偶 $W_L^*((L)) = \frac{2^{L-1}-2}{L-1}$、$W_L^*((a, L-a)) = \binom{L-2}{a-1}$、$W_L^*|_{3\le|\pi|\le L-1}\equiv 0$、$W_L^*((1^L)) = (-1)^{L-1}(L-2)!$ 借二项式定理直接达到等号（`verify.py` 已在 $L=4..10$ 上精确 `0/1` 核验）。
2. 对一切 $k\ge 2$ 与 $L\ge k$，令 $H_{\mathbf{r}}(\pi) := (-1)^{|\pi|}\prod_{a\in\pi} p_a(\mathbf{r})$（$p_a(\mathbf{r}) = \sum_{j=1}^{k-1} r_j^a$），则
   $$\mathcal{V}_{L-k}^\perp \;=\; \mathrm{span}_{\mathbb{Q}}\bigl\{H_{r_1,\dots,r_{k-1}} : r_i\in\mathbb{Q}\bigr\}, \qquad \dim\bigl(\mathcal{V}_{L-k}^\perp\bigr) \;=\; p_{\le k-1}(L) \;=\; [q^L]\prod_{j=1}^{k-1}\frac{1}{1 - q^j}.$$
   *证明要点：* 按 $|\pi|$ 递降归纳得 $\dim\mathcal{V}_{L-k}^\perp \le p_{\le k-1}(L)$；反之 $\sum_{R\ge 0} z^R \mathbb{E}_{\mathrm{Ewens}(R)}[H_{\mathbf{r}}] = \prod_{j=1}^{k-1}(1 - r_j z)$ 次数为 $k-1$，故 $H_{\mathbf{r}}\in\mathcal{V}_{L-k}^\perp$，由 Newton 恒等式 $p_1,\dots,p_{k-1}$ 代数独立即得下界。 $\square$

**定理 3.8（离散均匀不对称原问题与 $k=4, 5$ 精确 $\mathbb{Q}$ 强对偶单纯形表 `[T]+[C]`）。** 对任意固定缺口 $k\ge 3$（令 $m := k - 2$），取生成多项式 $P_2(z) = (1-z)(1 - \frac{1}{m}\sum_{j=1}^m z^j)$ 诱导的离散更新序列 $g_m(a) = (1 + 1/m)^a - 1$（$1\le a\le m$），可得 $2 - M^*(\mathrm{Ewens}(L), L-k) = \Omega_k(((k-2)/(k-1))^L)$，其连续极限 $k = cL \to\infty$ 正好给出 $(1 - \frac{1}{cL-1})^L \to e^{-1/c}$。下表全部 14 项均由 `verify.py` 在精确 $\mathbb{Q}$ RREF 空间中以强对偶（同时核验 $A_B x_B = b,\, x_B\ge 0$ 与 $c - A^\top y \ge 0$ 逐列成立）无浮点误差地精确认证：

| $L$ | $k=4$: $\dim\mathcal{V}_{L-4}^\perp$ | 精确 $\mathbb{Q}$ $M^*(\mathrm{Ewens}(L), L-4)$ | 数值 | $\mathrm{gap}\cdot(3/2)^L$ | $k=5$: $\dim\mathcal{V}_{L-5}^\perp$ | 精确 $\mathbb{Q}$ $M^*(\mathrm{Ewens}(L), L-5)$ | 数值 | $\mathrm{gap}\cdot(4/3)^L$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `5` | `5` | `24/17` | `1.41176471` | `4.4669` | — | — | — | — |
| `6` | `7` | `8/5` | `1.60000000` | `4.5563` | `9` | `80/61` | `1.31147541` | `3.8686` |
| `7` | `8` | `408/235` | `1.73617021` | `4.5078` | `11` | `84/59` | `1.42372881` | `4.3172` |
| `8` | `10` | `64/35` | `1.82857143` | `4.3935` | `15` | `560/367` | `1.52588556` | `4.7358` |
| `9` | `12` | `5648/3015` | `1.87330017` | `4.8708` | `18` | `560/341` | `1.64222874` | `4.7649` |
| `10` | `14` | `288480/150421` | `1.91781733` | `4.7391` | `23` | `1428840/822701` | `1.73676706` | `4.6744` |
| `11` | `16` | `314000/161533` | `1.94387525` | `4.8547` | `27` | `2775960/1546223` | `1.79531672` | `4.8463` |
| `12` | `19` | `6081906600/3097780297` | `1.96331115` | `4.7602` | — | *(未列入)* | — | — |

---

## 四、统一超 GRH 相图总表与残余裂隙结构解剖

下表所有展示位数均经 60 位 `Decimal` 严格外向取整（所有下界 `M_LB` 与 `Gap LB` 严格 `ROUND_FLOOR`，所有上界 `M_UB` 与 `Gap UB` 严格 `ROUND_CEILING`），零四舍五入反向误差：

| $\theta$ | $c=1-\theta$ | Selberg $\frac{2}{1+c}$ | 零求积认证 `M_LB` (`[T]+[C]`) | 零缺口认证 `M_UB` (`[T]+[C]`) | 裂隙下界 $2-M_{\mathrm{UB}}$ | 裂隙上界 $2-M_{\mathrm{LB}}$ | 相对 `< 1.7500` 未取整放大倍数 |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`1/2`** | `1/2` | `1.33333` | **`1.3350477`** *(固定 $N$ 可转移，实证 `1.3350505`)* | `1.3886000` *(历史对照)* | `6.113e-01` | `0.664953` | — |
| **`2/3`** | `1/3` | `1.50000` | **`1.5288834`** *(3D 半截断零求积)* | **`1.852915912972`** | `1.470e-01` | `0.471117` | `7.3x` |
| **`3/4`** | `1/4` | `1.60000` | **`1.7287135`** *($W_{\mathrm{pos},c}\ge 0$ 精确 $\mathbb{Q}$)* | **`1.942998503052`** | `5.700e-02` | `0.271287` | `16.0x` |
| **`4/5`** | `1/5` | `1.66667` | **`1.8131473`** *(3D 半截断；$W_{\mathrm{pos}}$: `1.8090169`)* | **`1.978532286769`** | `2.146e-02` | `0.186853` | `34.6x` |
| **`5/6`** | `1/6` | `1.71429` | **`1.8690975`** *($W_{\mathrm{pos},c}\ge 0$ 精确 $\mathbb{Q}$)* | **`1.992031063891`** | `7.968e-03` | `0.130903` | `74.0x` |
| **`7/8`** | `1/8` | `1.77778` | **`1.9246193`** *($W_{\mathrm{pos},c}\ge 0$ 精确 $\mathbb{Q}$)* | **`1.998916505543`** | `1.083e-03` | `0.075381` | `333.0x` |
| **`9/10`** | `1/10` | `1.81818` | **`1.9512998`** *($W_{\mathrm{pos},c}\ge 0$ 精确 $\mathbb{Q}$)* | **`1.999853273682`** | `1.467e-04` | `0.048701` | `1,493x` |
| **`11/12`** | `1/12` | `1.84615` | **`1.9660237`** *($W_{\mathrm{pos},c}\ge 0$ 精确 $\mathbb{Q}$)* | **`1.999980141080`** | `1.985e-05` | `0.033977` | `6,691x` |
| **`15/16`** | `1/16` | `1.88235` | **`1.9808085`** *($W_{\mathrm{pos},c}\ge 0$ 精确 $\mathbb{Q}$)* | **`1.999999636267`** | `3.637e-07` | `0.019192` | **`134,368x`** |
| **`19/20`** | `1/20` | `1.90476` | **`1.9876959`** *($W_{\mathrm{pos},c}\ge 0$ 精确 $\mathbb{Q}$)* | **`1.999999993338`** | `6.662e-09` | `0.012305` | **`2,698,263x`** |
| **`1^-`** | `0^+` | `2.00000` | $2 - 2\tan^2(\pi c/2)$ | $2 - 3.187\,e^{-1/c}$ | $3.187\,e^{-1/c}$ | $2\tan^2(\pi c/2)$ | $e^{+0.75/c}$ |

*(注：$\theta=1/2$ 处另有两个 Level-1 Putinar 成果——零求积纯 Level-1 $M_{\mathrm{Put}_1^{\pm}}^*(1/2)\ge 1.333374488509291 > 4/3$，及 `[C]` 审计光滑求积叠层抬升 `~1.335189 > 1.335048`；因后者为光滑求积，不混入零求积总表。)*

**残余裂隙与公开缺口（`[N]`）：**
1. **为何仍留 $[3.187\,e^{-1/c},\; 2\tan^2(\pi c/2)]$ 裂隙：** 定理 3.4 证明全部连续双线性 PSD 权必遭 $\Omega(c^2)$ 地板锁定，突破 $O(c^2)$ 必须引入三次及以上多线性筛权或非 PSD 逐点对消；定理 3.6 证明全部单测度有号乘性更新提升必遭速率 $A = 1$ 锁定，突破 $e^{-1/c}$ 进入多项式衰减 $c^p$ 必须构造避开乘积指数爆炸的真正非乘性原函数。
2. **真素数转移鸿沟：** 仅 $\theta = 1/2$ 处满足 $z_i + z_j \le 1/2$ 或 $x + 2z_1(x) \le 1/2$ 的结果可在已证 GL(1) Dirichlet GRH 下转移到固定偶数 $N$ 的移位素数 $\{N-p\}$；全部 $\theta > 1/2$ 变分极值与 `Ewens(L)` 精确值均为理想筛法模型上的结构定理，不能绕过逐偶数 $w_- = 1 - \lambda\otimes\lambda$ 奇偶壁垒。

---

## 五、独立复算

本专题复算脚本 [verify.py](verify.py) 仅使用 Python 3.12+ 标准库，全程离线、确定性执行（不读外部数据，不依赖蒙特卡洛）：

```powershell
py -3 -E -S -B -X utf8 verify.py
```

脚本按顺序独立运行 6 组核验套件（总耗时 `< 25s`）：
1. **Suite 1**：`Ewens(6/8, L-2)` 满秩、全域 `< 2` 均匀核外向区间、$k=3..120$ `frac_to_iv` 大整数硬化、$\psi = 1/\omega$ 在 $(2,3]$ 严格凸性、$S=65536$ 二进 $\omega$ 区间、精确 $\mathbb{Q}$-$LDL^T$ 与 Sylvester 主子式、全部 290 根单形（含 $r=4$ 全部 270 根）逐点 Bernstein 审计，以及 $\theta=1/2$ 零求积下界 $\ge 1.335047747832079$；
2. **Suite 2**：Putinar 重集归属与整数整除性、Liouville 与纯非负塌缩、Palm–Billingsley 精确对消、二进制级联 $\theta\le 1/2$ 分离（`Ewens(14,7)`）与 $\theta=3/4, 7/9$ 塌缩反例（`Ewens(12,9)/(18,14)`）、`Ewens(8,4)/(10,5)` 精确有理 PD 证书、修复负顶点舍入的零求积纯 Level-1 $\ge 1.333374488509291$、精确 $\mathbb{E}[B_1]=0.027607597100$ 的 `[C]` 叠层光滑求积与零集反例；
3. **Suite 3**：互补对偶与奇合数湮灭、499 点全实 $c$ 棋盘余弦恒等式、全部 9 组精确有理 $W_{\mathrm{pos},c}\ge 0$ 与 `Ewens(8,10,12,16)` `0/1` 核验、`2/3` 与 `4/5` 三维零求积下界、奇湮灭极小极大与全双线性 $M$-点纤维（奇偶 $M=2..7$）零角点地板；
4. **Suite 4**：不对称速率 1 外向区间（`0/20,480` 细网格漏包）、全域与 $c\le 1/6$ 显式常数、9 组 12 位零缺口 $M_{\mathrm{UB}}$、`< 1.7500` 对称更新与未取整放大倍数、`alpha=1/2` 零缺口反例 $A\le 1.763815 < 2$（`0/4,096` 漏包），及含 $1+G<0$ 极端带号密度的普适速率 1 恒等式；
5. **Suite 5**：`Ewens(L, L-3)`（$L=4..10$）精确闭式、$\mathcal{V}_{L-k}^\perp$ 幂和正交性、$k=4$（$L=5..12$）与 $k=5$（$L=6..11$）全部 14 项精确 $\mathbb{Q}$ 强对偶单纯形，以及离散均匀不对称原问题；
6. **Suite 6**：60 位 `Decimal` 严格外向取整的统一超 GRH 相图总表与跨表不等式回归检查。
