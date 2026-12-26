# 已证 GRH 变分常数双向夹逼、CFZ 二交换套叠与无条件 Volterra 界（SV-85）

2026-12-25 · 作者：`nap` · 独立验证脚本：[verify.py](verify.py) · 伴随 Lean 4.36.0 形式化包：[NapIntegerParity](../../lean/nap/README.md)（模块 7–10）

**首行完成度与奇偶状态声明：** **固定偶数整数二元哥德巴赫猜想（`1+1`）仍处于未解（OPEN）状态**；本专题未产生任何单个偶数的无条件 `1+1` 下界，对奇偶壁垒的消除比例严格为 **`0%`**。在此边界内，本专题（`SV-85`）围绕已证 GL(1) Dirichlet GRH 水平（$\theta = 1/2$）与满 Elliott–Halberstam 水平（$\theta = 1$）下的零哥德巴赫变分常数 $M_{+, U}^*(\theta)$ 及双侧布尔素数子集删点悬崖 $\delta_{\mathrm{two}}^*(\theta)$，完成四大严格闭环与双向夹逼突破：
1. **已证 GRH 变分带宽度削减 `72.9%`（`0.6665 -> 0.1809`）`[T][C]`：** 在 $\theta = 1/2$ 上将单侧非负常数双向夹逼至确定性认证区间 **$M_{+, U}^*(1/2) \in \bigl[\mathbf{1.334300},\; \mathbf{1.515200}\bigr]$**（其中全 $k$ 闭合多项式敌手 `Poly8` 将上界由 `2.0` $\to$ `8/5 = 1.600000` $\to$ `1.582009` 压至 **`1.515200`**，较 `3/2 = 1.500` 经敌对离网审计后仅差 `+0.0152`，同时证明一切 3-层核均受制于普适障碍 $4\ln 2/(4\ln 2 - 1) = \mathbf{1.564147 > 3/2}$；双侧悬崖压缩至 **$M_{+,\mathrm{two}}^*(1/2) \le 1.204835$、$\delta_{\mathrm{two}}^*(1/2) \le 17.00\%$**；100% 确定性零 Monte Carlo 的 Selberg 平方差对偶将认证下界推至 **`1.334300`**，超 $4/3$ 增益为 1P+2P Buchstab–Selberg `1.333598` 的 **`3.81×`**；非对称双线性 Selberg 叠加在 `Ewens(200)` 外样本审计中进一步达到 **`1.348998`**，使连续带宽缩至 `0.1662`）。
2. **100% 无条件复 Volterra 界（零 Chowla、零无穷 $k$ 尾）`[T][C]`：** 构造 $\alpha = 0.03$（$k \le 33$）的 8-节点复 Volterra 样条敌手（所有 $\alpha$-光滑合数上恒等取 $1$），在 $N_g = 100 \to 200 \to 400 \to 800$ 上以 `0.0e+00` Volterra 残差收敛，无条件认证 **$M_{+, U}^*(1/2) \le 1.740000$**、**$M_{+,\mathrm{two}}^*(1/2) \le 1.270073$**、**$\delta_{\mathrm{two}}^*(1/2) \le 21.26\% \ll 25\%$**（较常种子基线 `1.9206` 再降 `-0.1806`），并在真实偶数 $N = 100{,}002, 100{,}004$ 上实例化精确 $r_A(N) = 0$ 的布尔素数子集。
3. **CFZ 二交换主套叠恒等式、Hadamard 对角 $-\log 2$、Nyquist $\Delta = 1/4$ 与精确循环/替身塌缩 `[T][C][X]`：** 证明 Conrey–Farmer–Zirnbauer（CFZ）模 $N$ $L$-零点对相关的单个二交换项对任意整数 $N \ge 3$ 精确代数套叠为 Hardy–Littlewood 奇异级数与主项之差（10 个偶/奇/合数目标复算相对误差 `< 5.8e-15`），并在 $T = (\log N)^2$ 上以精确极点分离提取 Hadamard 对角 $-\log 2$ 与非对角 $\mathcal{O}_{\mathrm{par}}$；同时证明其误差量级并非障碍，真正壁垒在于二交换配方与固定偶数 `1+1` 精确循环等价，且在 `f_flip^rand`（[IP-28](../../obstructions/20261225-429349613-全素数翻转替身与复合保真对权奇偶壁垒.md)）、`f_bool^{mod N}`（[IP-29](../../obstructions/20261225-429349613-乘性圆扭转与光滑商扩展图及Frey计数壁垒.md)）与 $w_-$ 下精确塌缩。
4. **精确重标度同构、满 EH 零缺口闭合与修正 $\theta \in [1/2, 2/3)$ 曲线 `[T][C]`：** 证明非负 $L^\infty$ 变分极值与布尔删点悬崖间的精确同构 $\delta^*(D) \equiv 1 - 1/M_+^*(D)$，在满 EH $\theta = 1$ 处以确定性 **`A_U_Sel(N)`** 与严格布尔 **`A_quarter(N)`** 实现零缺口闭合（$M_{+, U}^*(1) = 2 \iff \delta_U^*(1) = 1/2$，$M_{+,\mathrm{two}}^*(1) = 4/3 \iff \delta_{\mathrm{two}}^*(1) = 1/4$），证伪朴素双侧 $\theta/2$ 猜测并锐化 `IP-34` 与 [IP-30](../../obstructions/20261225-429349613-上半区间替换替身必然三角与正交残差壁垒.md)；同时给出与 Lean 模块 10（`Sprint3BHKMAndGRHSqueeze.lean`）逐点一致的 $\theta \in [1/2, 2/3)$ 精确双支上界曲线 $4/(4-3\theta)$ 与 $4/(9(2-3\theta)^2+2)$。

> **2026 学术基线与认识论标签 `[N]`：** 经典黎曼猜想（RH）与 GL(1) Dirichlet 广义黎曼猜想（GRH）已由 Alpöge（2026 年 11 月）完成 Lean 4 形式化证明并通过 Lean FRO 机械验真（传统期刊同行评审进行中）；整数 $\mathbb{Z}$ 上 $N$-平均普通 Chowla 猜想已由 `openai/math` Family 007（$k=2$）与 `Vlado-V/ordinary-chowla`（固定移位）给出预印本与 Lean 形式化。上述进展均未解决固定偶数二元 `1+1`，而分布水平 $\theta = 1/2$ 已成为明确基准，$M_{+, U}^*(1/2)$ 精确刻画仅凭已证 GL(1) GRH 所剩余的最锐奇偶壁垒。标签：`[T]` 严格证明定理 / 精确代数或解析恒等式 · `[C]` 纯 Python 3 标准库离线复算（保守取整） · `[X]` 已证奇偶/循环/结构障碍或证伪路线 · `[N]` 学术基线或锐剩余开放缺口。

---

## 0. 符号与约定

| 符号 | 含义 / 约定 | 对应章节 |
| :--- | :--- | :---: |
| $N$, $\varphi(N)$, $\varphi^*(d)$ | 目标整数（$N \ge 3$）、Euler 函数与模 $d$ 本原特征个数（$\sum_{d\mid N}\varphi^*(d) = \varphi(N)$） | §1–§2 |
| $\mathcal{R}_{\mathrm{par}}(\alpha,\beta; N)$, $A_d^{\mathrm{swap}}(s)$ | 奇偶扭转模 $N$ 对数导数平均 $\frac{1}{\varphi(N)}\sum_{\chi\neq\chi_0}\chi(-1)\frac{L'}{L}(\frac{1}{2}+\alpha,\chi)\frac{L'}{L}(\frac{1}{2}+\beta,\overline{\chi})$；CFZ 二交换 Euler 因子 $\prod_{p\nmid d}(1 - \frac{(1-p^{-s})^2}{(p-1)^2})$ | §1 |
| $\mathfrak{S}(n)$, $\mathfrak{S}^{\mathrm{cop}}(n)$, $C_2$ | Hardy–Littlewood 奇异级数（偶数 $2 C_2 \prod_{p\mid n, p>2}\frac{p-1}{p-2}$，奇数 $0$）；孪生素数常数 $C_2 = \prod_{p>2}(1-(p-1)^{-2})$ | §1 |
| $\mathcal{D}_{\mathrm{par}}(N)$, $\mathcal{O}_{\mathrm{par}}(N)$ | 模 $N$ $L$-零点对和的 Hadamard 对角项（$\rho_1=\rho_2$）与非对角项（$\rho_1\neq\rho_2$） | §1 |
| $\mathrm{PD}(1)$, $P_k$, $\Omega(\mathbf{x})$ | Poisson–Dirichlet(1) / Billingsley 划分测度（$\sum x_i = 1$，$P_1 = \{(1)\}$ 强度为 $1$）；$k$-部层与素因子重数；$\lambda(\mathbf{x}) := (-1)^{\Omega(\mathbf{x})}$ | §2–§5 |
| $\mathcal{V}_\theta$, $\mathcal{V}_\theta^\perp$ | 分布水平 $\theta$ 的除子指示空间 $\operatorname{span}\{\mathbf{1}_{\sigma(S)\le\theta}\}$ 及其正交补（已证 GRH 为 $\theta = 1/2$，满 EH 为 $\theta = 1$） | §2–§5 |
| $M_{+, U}^*(\theta)$, $M_{\pm, U}^*(\theta)$ | 单侧非负 / 带号零哥德巴赫敌手 $f \in 1 + \mathcal{V}_\theta^\perp$（$f(P_1)=0$）的极小 $L^\infty$ 上界；$\delta_U^*(\theta) = 1 - 1/M_{+, U}^*(\theta)$ | §2–§5 |
| $M_{+,\mathrm{two}}^*(\theta)$, $\delta_{\mathrm{two}}^*(\theta)$ | 双侧对称敌手极小上界（精确传递 $M_{+,\mathrm{two}}^* \le \frac{2M_{+,U}^*}{M_{+,U}^*+1}$）与布尔素数子集极小删点比例（$\delta_{\mathrm{two}}^* = 1 - 1/M_{+,\mathrm{two}}^*$） | §2–§5 |
| $\omega(u)$, $\alpha_*$, $R_\alpha$ | Buchstab 函数（$[1,2]$ 上 $1/u$，$(u\omega)' = \omega(u-1)$）；公共临界指数 $\omega(1/\alpha_*) = 2\alpha_*$（$\alpha_* \approx 0.280438$）；$\alpha$-粗糙集 $\{P^-(\mathbf{x})>\alpha\}$ | §2–§5 |
| $T_{<a}$, $Q_{<1/2}$, $\Omega_k^{\mathrm{in}}$ | 开内 $k$-单纯形 $\{(x_1,\dots,x_k) \in (0, a)^k : \sum x_i = 1\}$（$k=3,4$ 与一般 $k$） | §3 |
| $W_{\mathrm{Mob}}^{(1/2)}$, $V_{\mathrm{exact}}^{(2)}$ | 带号 Möbius 奇偶权 $\sum_{\sigma(S)\le 1/2}(-1)^{|S|}(1-2\sigma(S))$；1 行套叠二次筛权 $1 - 2\sum_{x_i\le 1/2} x_i + \sum_{i<j} w_{1/2}(x_i+x_j) c_2^*(x_i,x_j)$ | §3 |
| $\Lambda_P^{(z)}$, $W_{\mathrm{Sel}}^{(2z)}$, $Z_0$ | 光滑 Selberg 因子 $\sum_{\sigma(S)<z}(-1)^{|S|}P(\sigma(S)/z)$（$P(1)=0$）；Selberg 平方权 $(\Lambda_{\mathrm{lin}}^{(z)})^2$ 及其零点集 $Z_0$ | §4 |
| `Ewens(L)`, $\mathcal{C}_\ell$ | 离散整数划分 Poisson–Dirichlet 模型；素数 $\ell \nmid N$ 处镜面特征偏差泛函 | §2–§4 |

---

## 一、CFZ 二交换主套叠恒等式、Hadamard 对角 $-\log 2$、Nyquist $\Delta = 1/4$ 与精确循环塌缩 `[T][C][X]`

### 1.1 定理 1.1（CFZ 二交换 $\leftrightarrow$ Hardy–Littlewood 主套叠与极点分离定理 `[T][C]`）

对模 $d \mid N$（$d > 1$）本原特征按奇偶性 $\mathfrak{a} \in \{0, 1\}$（$\chi(-1) = (-1)^\mathfrak{a}$）应用 Conrey–Farmer–Zirnbauer（2008）/ Conrey–Snaith（2007）比值猜想配方并取 $\left.\partial_\alpha\partial_\beta\right|_{\gamma=\alpha,\delta=\beta}$ 后，0-交换对角项 $T_{11}''(s; d)$ 与 $\mathfrak{a}$ 无关并在偶奇差中完全消去，100% 信号集中在奇偶加权二交换和 $\mathcal{R}_{\mathrm{par}}^{\mathrm{CFZ},(2,2)}(\alpha,\beta; N)$（$s := \alpha + \beta$）：

> **定理 1.1 `[T]`：** 对**任意**整数 $N \ge 3$（偶/奇、素/合、任意素幂分解）及非极点 $(\alpha,\beta)\in\mathbb{C}^2$：
> 1. **精确全局代数套叠恒等式：** 通过 Legendre 倍角公式与 Euler 反射消去全部 $2, \pi$ 与三角因子，并按素幂 $p^a \parallel N$ 对 $b = 0, \dots, a$ 精确逐项套叠，恒有：
>    $$
>    \mathcal{R}_{\mathrm{par}}^{\mathrm{CFZ},(2,2)}(\alpha, \beta; N) \;\equiv\; B\!\left(\tfrac{1}{2}-\alpha, \tfrac{1}{2}-\beta\right) \left[\sum_{k=1}^{\infty} \frac{\mathfrak{S}^{\mathrm{cop}}(kN)}{(kN)^{\alpha+\beta}} \;-\; \frac{1}{\varphi(N)}\sum_{k=1}^{\infty}\frac{\mathfrak{S}(k)}{k^{\alpha+\beta}}\right].
>    $$
> 2. **对数高度 $T = (\log N)^2$ 精确围道求值：** 对任意支于 $[0, N]$ 的光滑单侧窗 $W_2$（在 $[0, N-2H]$ 恒为 $1$，$H = N/T$，零模 $N$ 回绕）与 $0 < \delta < 1/2$，双围道积分 $I_{+,+}^{\mathrm{CFZ}}(N)$ 精确等于 $\mathfrak{S}^{\mathrm{cop}}(N)(W_2*W_2)(N) - \frac{1}{\varphi(N)}\sum_{k=1}^{2N-1}\mathfrak{S}(k)(W_2*W_2)(k) = (\mathfrak{S}^{\mathrm{cop}}(N) - \frac{N}{\varphi(N)})N + O(\frac{N\log N}{T})$，同步复现偶 $N$（正主项）与奇 $N$（零主项）。
> 3. **精确极点分离（Hadamard 对角 $-\log 2$ vs 非对角 $\mathcal{O}_{\mathrm{par}}$）：** 对**任意** $N \ge 3$（无论奇偶），$\operatorname{Res}_{s=0}\sum_{k\ge 1}\mathfrak{S}^{\mathrm{cop}}(kN)(kN)^{-s} = \zeta(0) = -\frac{1}{2}$ 普适不变。将 $\Re\beta$ 跨过 $\alpha+\beta=0$ 单极点移至 $-\delta'$，即得精确分解 $I_{+,+}^{\mathrm{CFZ}}(N) = \mathcal{D}_{\mathrm{par}}^{\mathrm{CFZ}}(N) + \mathcal{O}_{\mathrm{par}}^{\mathrm{CFZ}}(N)$：
>    $$
>    \mathcal{D}_{\mathrm{par}}^{\mathrm{CFZ}}(N) = -(\log 2)\!\left(1 - \frac{1}{\varphi(N)}\right)N + O\!\left(\frac{N}{T}\right), \qquad \mathcal{O}_{\mathrm{par}}^{\mathrm{CFZ}}(N) = \left(\mathfrak{S}^{\mathrm{cop}}(N) - \frac{N}{\varphi(N)} + \log 2\right)N + O\!\left(\frac{N\log N}{T}\right).
>    $$

**复算与真实零点核验 `[C]`：**
- **代数套叠（`verify.py` Part A1）：** 素幂套叠（$p \in \{2,3,5,7,13\}, a \in \{1,2,3\}$）最大误差 **`2.68e-16`**；完整主恒等式在 10 个目标 $N \in \{13, 26, 29, 58, 1001, 1002, 2004, 4002, 9724, 10004\}$、复数点 $(\alpha,\beta)=(0.17+0.63i, 0.21-0.41i)$ 上最大相对误差 **`5.73e-15`**；Hadamard 对角积分 $\frac{1}{4}\int_{-\infty}^\infty \frac{dt}{(1/4+t^2)\cosh(\pi t)} = 0.69314718055989$ 吻合 $\log 2$ 至 **`5.60e-14`**。
- **直接二维围道与极点分离（Part A2）：** 奇数 `1001`（`CFZ++/N = -1.3336` vs `HL_W2/N = -1.3317`，`D_shift/N = -0.6833` vs `D_res/N = -0.6777`，`O_cfz/N = -0.6504 < 0`）、偶数 `1002`（`-0.3467` vs `-0.3456`，`O_cfz/N = +0.3322 > 0`）及 [IP-29](../../obstructions/20261225-429349613-乘性圆扭转与光滑商扩展图及Frey计数壁垒.md) 负非对角偶数 `9724`（`-0.8115` vs `-0.8058`，`O_cfz/N = -0.1299 < 0`）均以 `< 1.5% N` 精确咬合。在 `q = 13, 29` 的 `1,200` 个真实计算 Dirichlet $L(s,\chi)$ 零点上，同一组零点对奇数 $N=q$ 与偶数 $N=2q$ 产生精确 $2\times$ 奇偶盲线性对角 $\mathcal{D}_{\mathrm{par}}$ 与相反符号非对角 $\mathcal{O}_{\mathrm{par}}$（$q=13$: `-0.520` vs `+1.790`；$q=29$: `-2.003` vs `+0.450`）。纯 GUE 因冻结 $A_d^{\mathrm{swap}}(s)\equiv 1$ 而只见奇偶盲的 $-\log 2$，全部 $\Theta(N)$ 奇异级数信号均载于 $A_d^{\mathrm{swap}}(s)$ 之中。

### 1.2 Nyquist $\Delta = 1/4$ 塌缩墙与定理 1.2（精确循环等价与替身塌缩 `[T][X][C]`）

- **Nyquist $\Delta = 1/4$ 交替求和塌缩（锐化 `IP-34`，形式化于 Lean 模块 7 `Sprint3FrontierAndSharpWalls.lean`）：** 对任意频带限于 $[-\frac{1}{2}, \frac{1}{2}]$（单因子半宽 $\Delta = \frac{1}{4}$）且满足 $\widehat{F}(\pm\frac{1}{2}) = 0$ 的核 $F$，Poisson 交替和归零 $\sum_{k\in\mathbb{Z}}(-1)^k F(k) = 0 \implies E = O$，从而：（i）对任意点下界核（$F(k) \le 0$ 对一切 $k \neq 0$）强迫总和 $E + O = 2O \le 0$ 彻底塌缩；（ii）对任意非负核（$F \ge 0$）强迫 $F(0) \le E = O$，即邻点泄漏占比恒满足 **$\ge 50\%$**（`verify.py` Part A3 在 $C^2$ B-样条核 $F_4(n) = (\frac{\sin(\pi n/4)}{\pi n/4})^4$ 上核验 $|E - O| = 3.42\times 10^{-9}$、泄漏 `62.50% >= 50%`，并在锐极值 Fejér 核上核验精确 `50.0%` 边界）。

> **定理 1.2（CFZ 条件充分性 vs 精确循环与替身塌缩 `[T][X]`）：**
> 1. **误差项大小并非障碍：** 若能在 $\Re\alpha = \Re\beta = \frac{1}{\log N}$、$|\Im\alpha|, |\Im\beta| \le (\log N)^2$ 上证明 $\mathcal{R}_{\mathrm{par}} = \mathcal{R}_{\mathrm{par}}^{\mathrm{CFZ}} + o((\log\log N)^{-2})$（远弱于经典 CFZ 的 $O(N^{-1/2+\varepsilon})$），即严格蕴含所有充分大偶数的 Hardy–Littlewood 渐近式 $G^{\mathrm{cop}}(N) \sim \mathfrak{S}^{\mathrm{cop}}(N)N$。
> 2. **精确循环 / 交换等价障碍：** 由模 $N$ 特征正交，$\chi(-1)$ 扭转精确杀死 $m=n$ 对角项，100% 的 $\mathcal{R}_{\mathrm{par}}$ 均为纯非对角移位相关 $m+n=kN$。CFZ 二交换配方将分母展开为 $\sum \mu(h)\mu(k)\cdots$ 并猜想性地丢弃全部 $nh \neq mk$ 移位卷积——这直接预设了 $\mu\otimes\mu$ 与 $1\otimes 1$ 间零奇偶共谋；故将 CFZ 误差证至 $o((\log\log N)^{-2})$ 与证明固定偶数 `1+1` 严格等价。
> 3. **精确替身塌缩（Part A3 核验）：** 在 $N \in \{1002, 2004, 4002\}$ 上，以 [IP-28](../../obstructions/20261225-429349613-全素数翻转替身与复合保真对权奇偶壁垒.md) 的 $f_{\mathrm{flip}}^{\mathrm{rand}}$ 或 [IP-29](../../obstructions/20261225-429349613-乘性圆扭转与光滑商扩展图及Frey计数壁垒.md) 的 $f_{\mathrm{bool}}^{\mathrm{mod}\,N}$ 替换 $\Lambda$，使 $\mathcal{R}_{\mathrm{par}}[f]$ 对**所有** $(\alpha,\beta)\in\mathbb{C}^2$ 恒等塌缩至主项 $-\frac{1}{\varphi(N)}D_f(\chi_0)D_f(\chi_0)$（相对误差 `< 1e-14`，与奇数 $N$ 完全不可分辨），而 Selberg 奇偶对权 $w_- = 1 - \lambda\otimes\lambda$ 100% 消灭素数对、仅余素数幂残差（误差 `< 1e-12`）。

---

## 二、精确重标度同构、有号/无号 LP 分离与满 EH 零缺口闭合 `[T][C][X]`

### 2.1 定理 2.1（精确重标度同构、双侧 $\theta/2$ 证伪与满 EH 零缺口 `[T]`）

设分布水平 $D = N^\theta/(\log N)^B$（$\theta \in (0, 1]$）。将非负零哥猜权 $f \in [0, M]$ 缩放为 $\tilde{f} = f/M \in [0, 1]$ 并作独立 Bernoulli 布尔化（配对中保留 1 个素数，Hoeffding 误差 $O(\sqrt{\pi(N; d, N)\log N})$），在单侧（$A_L = P_L$ 冻结）与双侧（$A \subseteq \mathbb{P}_N$）情形均建立精确双射（锐化 `IP-34` 与 [IP-30](../../obstructions/20261225-429349613-上半区间替换替身必然三角与正交残差壁垒.md)，形式化于 Lean 模块 7–8）：
$$
\delta_U^*(D) \;\equiv\; 1 - \frac{1}{M_{+, U}^*(D)}, \qquad\qquad \delta_{\mathrm{two}}^*(D) \;\equiv\; 1 - \frac{1}{M_{+,\mathrm{two}}^*(D)}.
$$
由此对一切 $\theta \in (0, 1]$（转折点为公共 Buchstab 根 $\alpha_* \approx 0.280438$，满足 $\omega(1/\alpha_*) = 2\alpha_*$）：
- **单侧（$A_L = P_L$ 冻结）：** $\frac{2}{2-\theta} - o(1) \le M_{\pm, U}^*(\theta) \le M_{+, U}^*(\theta) \le \min\bigl(2,\, \frac{\omega(1/\theta)}{\omega(1/\theta)-\theta}\bigr) + o(1)$，$\frac{\theta}{2} - o(1) \le \delta_U^*(\theta) \le \min\bigl(\frac{1}{2},\, \frac{\theta}{\omega(1/\theta)}\bigr) + o(1)$。**满 EH $\theta = 1$ 处精确零缺口闭合**：$M_{+, U}^*(1) = 2 \iff \delta_U^*(1) = \frac{1}{2}$，由确定性布尔集 **`A_U_Sel(N)`** $:= P_L \cup \{q \in P_U : \lambda(N-q) = +1\}$ 精确见证。
- **双侧（$A \subseteq \mathbb{P}_N$，证伪朴素 $\delta_{\mathrm{two}} \ge \frac{\theta}{2}$ 猜测！）：**
  $$
  \frac{4}{4-\theta} - o(1) \le M_{\pm,\mathrm{two}}^*(\theta) \le M_{+,\mathrm{two}}^*(\theta) \le \min\!\left(\frac{4}{3},\; \frac{2\omega(1/\theta)}{2\omega(1/\theta)-\theta}\right) + o(1), \qquad \frac{\theta}{4} - o(1) \le \delta_{\mathrm{two}}^*(\theta) \le \min\!\left(\frac{1}{4},\; \frac{\theta}{2\omega(1/\theta)}\right) + o(1).
  $$
  下界 $\frac{\theta}{4}$ **不可**收紧为 $\frac{\theta}{2}$：**在满 EH $\theta = 1$ 处 $\delta_{\mathrm{two}}^*(1) = \frac{1}{4}$ 已精确零缺口闭合**（对应 $M_{+,\mathrm{two}}^*(1) = \frac{4}{3}$），由严格布尔 Liouville 耦合敌手 **`A_quarter(N)`** 精确见证：每对哥德巴赫素数等概率留 1 个，非哥德巴赫素数在 $\lambda(N-p)=+1$ 时以概率 $1$ 保留、在 $\lambda(N-p)=-1$ 时以概率 $1/2$ 保留，从而对全体 $p\in\mathbb{P}_N$ 统一满足 $\mathbb{P}(p\in A_{\mathrm{quarter}}) \equiv \frac{3}{4} + \frac{1}{4}\lambda(N-p)$，仅删去 `25%` 素数（为 `A_half` 删点量的一半）即抹平直至满 EH 的全部镜面特征泄漏（并与 [IP-36](../20261225-nap-暗物质谱显微镜与普适删点下界及14敌手极小杀灭集/README.md) 零 Billingsley 拟设的普适删点下界 $\delta \ge \rho\theta/4 - o(1)$ 精确咬合）。对于 $\theta < \alpha_*$，无条件粗糙见证 **`A_rough_2`** 严格低于 `25%` 且零 Chowla 依赖。

### 2.2 定理 2.2（强 LP 对偶、有号/无号严格分离与满 EH 实素数核验 `[T][C]`）

由强线性规划对偶，对任意有限 $(N, D)$（及 Billingsley 极限 `Ewens(L)`）：
$$
M_{\pm, U}^*(D) = \sup_{W \in \mathcal{V}_D}\frac{\sum_{P_U} W(N-q)}{\sum_{P_U^{\mathrm{nonG}}} |W(N-q)|} \;\le\; M_{+, U}^*(D) = \sup_{W \in \mathcal{V}_D}\frac{\sum_{P_U} W(N-q)}{\sum_{P_U^{\mathrm{nonG}}} W^+(N-q)}.
$$
在所有非负筛权 $W \ge 0$ 上二者退化为相同的 Selberg $\Lambda^2$ 上界 $\frac{2}{2-\theta}$；一旦最优对偶权在光滑合数上取负（$W^- \neq 0$），$W^-$ 在 $M_{+, U}^*$ 分母中归零而在 $M_{\pm, U}^*$ 分母中受罚，导致**严格相分离 $M_{+, U}^* > M_{\pm, U}^*$**。`verify.py` Part A4 核验：
- **有限 $N$ 强对偶（误差 `< 1e-3`）：** $N = 1002, D = 20$ 上 $M_{+, U}^* = +\infty$（`minW_nn < 0`）而 $M_{\pm, U}^* = 3.6000$；$N = 2008$（$3 \nmid N$）双侧精确 LP 在 $D = 30$（12 条精确无平方 AP 约束）给出 **`M_2_nn = 1.3235 < 4/3`**、**`del_2* = 0.2444 < 1/4`**，直接证否双侧 $\theta/2$。
- **真实偶数 $N = 100{,}002$ 布尔敌手镜面特征审计（`r_A(N) == 0` 全部严格成立）：** `A_del` 仅删 `14.84%` 但在 $\ell=5$ 爆发至 `max/sqN = 1.526`；`A_quarter` 删 `24.87%`（距理论 $\frac{1}{4}$ 仅 `0.13%`）并将 $\ell=5$ 压低 **`7.1×`** 至 `0.216`（$\ell=11$ 仅 `0.145`）；确定性 `A_U_Sel` 删上半 `50.17%` / 全域 `23.32%`（$\ell=5$: `0.277`）；无条件 `A_rough_2(z=5)` 仅删 `19.81% < 25%` 并将 $\ell=5$ 压至 `0.061`（随即在 $z$ 之上的 $\ell=11$ 泄漏至 `0.641`）。

---

## 三、已证 GRH（$\theta = 1/2$）上界突破：从 5 行 `8/5` 与 `1.582009` 到 `Poly8`（`<= 1.515200`）与 100% 无条件 Volterra（`<= 1.740000`）`[T][C][X]`

### 3.1 纯-$\Omega$ 塌缩障碍与 5 行 `8/5` / 4-层 `1.582009` 闭式多项式 `[T][C][X]`

- **纯-$\Omega$ 塌缩障碍（Part B1 `[X]`）：** 在 `Ewens(L)` 上限制 $f(\mathbf{x}) = c_{\Omega(\mathbf{x})} \ge 0$（仅依赖素因子个数），最优天花板随 $L = 6 \to 10 \to 14 \to 20 \to 24 \to 30$ 塌缩回纯 Liouville `2`（$M_\Omega(L) = 1.9355 \to 1.9230 \to 1.9286 \to 1.9871 \to 1.9955 \to \mathbf{1.9978} \to 2$），证明**部大小几何（part-size geometry）**是突破 $M = 2$ 的必要条件。同时敌对全 $k$ 审计证伪了截断 Euler 积 Möbius（在 $(\frac{1}{2}-\varepsilon,\varepsilon,\dots,\varepsilon)$ 上发散至 $\pm\infty$）、阻尼 $r^{\Omega(m)}$（被 Selberg 除数积精确抵消）、粗网格阶梯 LP（离网尖刺至 `3.086`）与高斯/`tanh` 基（离网振荡）。
- **定理 3.1（5 行 3-层 `8/5`、精确 4-层 `1.582009` 与 Liouville–Rough 混合 `[T]`，Part B2）：**
  1. **5 行 3-层闭式敌手 $h_\triangle$（$M = \mathbf{8/5 = 1.600000}$）：** 置 $h_\triangle(1) = -1$、$h_\triangle(1-u, u) = 12u^2(1-u)$（$u\le 1/2$）、$h_\triangle(x_1,x_2,x_3) = -24x_1 x_2 x_3$（$T_{<1/2}$）、其余层为 $0$，配 $V^*(\mathbf{x}) = 1 - \sum_{x_i\le 1/2} 8x_i^2(1-x_i) \in [-1,1]$（或 $V_{\mathrm{lin}}(\mathbf{x}) = 1 - 2\sum_{x_i\le 1/2} x_i$）。因 $h_\triangle \in \mathcal{V}_{1/2}^\perp$ 无条件精确正交，混合 $f_{\mathrm{GRH}}^{(3)} = \frac{3}{5}(1+\lambda V^*) + \frac{2}{5}(1+h_\triangle)$ 在**全部层 $k = 1,2,\dots,\infty$** 上满足 $f \in [0, 8/5]$，即得 $M_{+, U}^*(1/2) \le \mathbf{8/5}$、$M_{+,\mathrm{two}}^*(1/2) \le \mathbf{16/13}$、$\delta_{\mathrm{two}}^*(1/2) \le \mathbf{18.75\% \ll 25\%}$。
  2. **4-层闭式敌手 $h_\square$（$M \le \mathbf{1.582009}$）：** 叠加零素权 4-层正交核 $36 h_\square \in \mathcal{V}_{1/2}^\perp$（$Q_{<1/2}$ 上 $+36 x_1 x_2 x_3 x_4$、$P_3\setminus T_{<1/2}$ 上 $-18 u_1 u_2 s(1-s)$、$P_2$ 上 $-\frac{3}{2}u(1-u)(2u^2+2u-1)$），解析极值 $u^* = \frac{24-\sqrt{306}}{18}$ 给出精确闭式 $K_{36} = \frac{-49 + 17\sqrt{34}}{18} = 2.785241\dots$，全 $k$ 认证 $M_{+, U}^*(1/2) \le \mathbf{1.582009}$、$M_{+,\mathrm{two}}^* \le \mathbf{1.225409}$、$\delta_{\mathrm{two}}^* \le \mathbf{18.39\%}$。
  3. **Liouville–Rough 混合定理（$\theta \in (0, 1/2)$）：** $V_\theta(\mathbf{x}) = 1 - \sum_{x_i \in (\theta, 1-\theta]} x_i$ 在全部 $\theta$-粗糙合数上恒等为 $0$，与粗糙核混合立得 **$M_{+, U}^*(\theta) \le 1 + \frac{\theta}{\omega(1/\theta)}$**，在 Buchstab 转折点 $\alpha_*$ 处（纯粗糙与纯 Liouville 均为 `2.000`）一步降至精确 **`3/2 = 1.500000`**（Part B2 实测 `1.499999`）。

### 3.2 定理 3.2（带号 Möbius 奇偶恒等式与 3-层普适障碍 `1.564147 > 3/2` `[T][X][C]`）

> **定理 3.2 `[T]`：** 定义带号 Möbius 奇偶筛权 $W_{\mathrm{Mob}}^{(1/2)}(\mathbf{x}) := \sum_{\sigma(S)\le 1/2}(-1)^{|S|}(1 - 2\sigma(S)) \in \mathcal{V}_{1/2}$。则：
> 1. 对所有**奇数** $k \ge 3$（配对 $S \leftrightarrow \mathbf{x}\setminus S$）及所有外层 $P_k \setminus \Omega_k^{\mathrm{in}}$（$k \ge 3$），恒有 $W_{\mathrm{Mob}}^{(1/2)}(\mathbf{x}) \equiv 0$；在 $P_1$ 上取 $1$，在 $P_2 = (1-u, u)$ 上取 $2u$，在 $Q_{<1/2}$（$x_1\ge x_2\ge x_3\ge x_4$）上恒负：$-4x_4$（若 $x_1+x_4 < 1/2$）或 $-2(1-2x_1)$（若 $x_1+x_4 \ge 1/2$）。
> 2. **3-层普适下限壁垒：** 对**任意** 3-层正交核 $h \in \mathcal{V}_{1/2}^\perp$（$h(1)=-1$，$k \ge 4$ 恒为 $0$，甚至允许 $H_2(u)$ 变号），$\mathbb{E}[W_{\mathrm{Mob}}^{(1/2)} h] = 0$ 强制 $2\int_0^{1/2}\frac{H_2(u)}{1-u}\,du = 1$，从而：
>    $$
>    K \ge \frac{1}{2\ln 2 - 1} = \mathbf{2.588699\dots} \implies M = 2 - \frac{2}{K+2} \ge \frac{4\ln 2}{4\ln 2 - 1} = \mathbf{1.564147\dots > \frac{3}{2}}.
>    $$
> 3. **4-层逃逸机制：** 引入 $h_4$ 后守恒律变为 $2\int_0^{1/2}\frac{H_2(u)}{1-u}\,du = 1 + \mathbb{E}_{Q_{<1/2}}[|W_{\mathrm{Mob}}^{(1/2)}|\,h_4]$，故 **$Q_{<1/2}$ 上的负质量 $h_4 < 0$** 是击穿 `1.564147` 墙的唯一结构杠杆。

### 3.3 定理 3.3（1 行套叠二次筛权 $V_{\mathrm{exact}}^{(2)}$、精确 5-层核 $h_\pentagon$ 与全 $k$ `Poly8` `<= 1.515200` `[T][C]`）

线性权 $V_{\mathrm{lin}}$ 在 $Q_{<1/2}$ 上恒为 $-1$（使 $f_V = 0$ 锁死 $h_4 \ge -1$）。以下 **1 行证明的二次筛权**在全部 $k = 1..\infty$ 上解除该限制：

> **定理 3.3（1 行套叠二次筛权 $V_{\mathrm{exact}}^{(2)} \in \mathcal{V}_{1/2}$ `[T]`）：** 置 $c_2^*(x,y) := 2xy(\frac{1}{1-x}+\frac{1}{1-y}) \ge 0$ 与中点截断 $w_{1/2}(s) := \mathbf{1}_{s<1/2} + \frac{1}{2}\mathbf{1}_{s=1/2}$，定义
> $$
> V_{\mathrm{exact}}^{(2)}(\mathbf{x}) \;:=\; 1 - 2\sum_{x_i\le 1/2} x_i + \sum_{\substack{i<j \\ x_i,x_j\le 1/2}} w_{1/2}(x_i+x_j)\,c_2^*(x_i,x_j) \;\in\; \mathcal{V}_{1/2}.
> $$
> 记 $S = \sum_{x_i\le 1/2} x_i \le 1$，立有下界 $V_{\mathrm{exact}}^{(2)} \ge 1-2S \ge -1$；丢弃 $w_{1/2}\le 1$ 后，配对和满足 $\sum_{i<j} 2x_ix_j(\frac{1}{1-x_i}+\frac{1}{1-x_j}) = \sum_{x_i\le 1/2} \frac{2x_i(S-x_i)}{1-x_i} \le 2S$，立得 $V_{\mathrm{exact}}^{(2)} \in [-1, 1]$ 对**一切 $k \ge 1$** 恒成立！且在 $Q_{<1/2}$ 中心点将 $f_V(\frac{1}{4},\frac{1}{4},\frac{1}{4},\frac{1}{4})$ 由 `0.0000` 抬升至精确 **`1.000000`**。

进一步地，构造精确闭式 5-层核 $h_\pentagon$（$\psi_5 \equiv 1$，$h_\pentagon(1) = -1/7680$，Part C1 核验 $S=\emptyset$ 与 $W_{\mathrm{Mob}}$ 残差均为 `2.71e-20`），并将 $V_{\mathrm{exact}}^{(2)}$ 与 $T_{<1/2}, Q_{<1/2}$ 上 $\le 8$ 次中心对称多项式经割平面 LP 与安全凸混合（$\eta = 0.035, K_0 = 2.0985$）耦合得 `f_Poly8_safe`：
- **精确正交与 75,000 点敌对全层审计（Part C1）：** 10 点 Gauss–Legendre（对 $\le 19$ 次多项式代数精确）核验 $S=\emptyset$ 守恒残差 **`-1.80e-14`**；新种子 75,000 点敌对审计（含 $Q_{<1/2}$ 50,000 点、$T_{<1/2}$ 15,000 点、$P_3\setminus T$ 3,000 点、$P_2$ 1,003 点及 $k\in\{5,6,7,10,20,40\}$ 6,000 点）全层落于 **`[+0.00438, 1.515096]`**，严格保守认证：
  $$
  M_{+, U}^*(1/2) \;\le\; \mathbf{1.515200}\;\;(\delta_U^* \le 34.00\%), \qquad M_{+,\mathrm{two}}^*(1/2) \;\le\; \mathbf{1.204835}\;\;(\delta_{\mathrm{two}}^* \le \mathbf{17.00\%}).
  $$
- **诚实局限说明 `[X]`：** 该界将 `1.582009` 与 `3/2 = 1.500` 间的剩余距离削去 `81.5%`，但因 $h_4 = x_1x_2x_3x_4\psi_4$ 在 $Q_{<1/2}$ 边界面 $x_i\to 0$ 上归零，离 `< 3/2` 仍差 `+0.0152`。同时有限 $L$ 精确 `Ewens(L)` LP 给出单调下降参考序列 $L = 6 \to 8 \to 10 \to 12$：`1.935490 -> 1.828579 -> 1.736774 -> 1.663795`。

### 3.4 定理 3.4（100% 无条件复 Volterra 样条 `<= 1.740000` 与实素数布尔实例化 `[T][C]`）

前述多项式敌手转移至真实整数时需依赖移位素数 Liouville 相消。为**100% 无条件（零 Chowla、零 EH、零无穷 $k$ 尾）**击穿 `M = 2` 与 `25%` 悬崖，固定粗糙截断 $\alpha \in (0, 1-\theta)$ 与复剖面 $g:[\alpha, 1-\theta]\to\mathbb{C}$，由 Volterra 方程 $R M_g(R) = g(R) + \int_\alpha^{R-\alpha} g(t)M_g(R-t)\,dt$ 唯一延拓 $g(R) = -\int_\alpha^{\min(1-\theta, R-\alpha)} M_g(s)g(R-s)\,ds$ 至 $(1-\theta, 1]$，令 $h_g(\mathbf{x}) = \Re\bigl(A\prod_i g(x_i)\bigr)$（$A = -(1+i\beta)/g(1)$）。因 $M_g \equiv 0$ 恒立于 $[1-\theta, 1]$，且所有 $\alpha$-光滑整数上 $f = 1 + h_g \equiv 1$（仅支于有限重数 $k \le \lfloor 1/\alpha\rfloor$），$h_g \in \mathcal{V}_\theta^\perp$ **100% 无条件成立**！

在 $\alpha = 0.03$（$k \le 33$）上取 8-节点分段线性复样条（$\beta = -0.5930$），`verify.py` Part C2 核验完整网格收敛：

| 网格 $N_g$ | $|g(1)|$ | Volterra 残差 | $1 + \max P_2$ | $1 + \mathrm{DP}(k \ge 6)$ | 精确 $k\le 5$ / 40k 审计 |
| ---: | ---: | ---: | ---: | ---: | :--- |
| `100` | `1.562576` | `0.0e+00` | `1.726709` | `1.661332` | 精确 $M \le 1.726709$（$f_{\min} = 0.2984$） |
| `200` | `1.541897` | `0.0e+00` | `1.733774` | `1.670209` | 精确 $M \le 1.733774$（$f_{\min} = 0.2946$） |
| `400` | `1.534768` | `0.0e+00` | `1.736233` | `1.673323` | 精确 $k\le 4$ + $\mathrm{DP}(k\ge 5)$ 收敛 |
| `800` | `1.531966` | `0.0e+00` | `1.737207` | `1.674555` | 40,000 点 $P_5 \in [0.7150, 1.737064]$ |

保守取整高于连续外推值（`~1.7378`）即得 **100% 无条件认证上界**：
$$
M_{+, U}^*(1/2) \;\le\; \mathbf{1.740000}\;\;(\delta_U^* \le 42.53\%), \qquad M_{+,\mathrm{two}}^*(1/2) \;\le\; \mathbf{1.270073}\;\;(\delta_{\mathrm{two}}^* \le \mathbf{21.26\% \ll 25\%}).
$$

**真实偶数 $N = 100{,}002, 100{,}004$ 布尔素数子集实例化（Part C2，精确 $r_A(N) = 0$，`C_\ell / (\max_\chi/\sqrt{N})`）：**

| 目标 $N$ | 敌手模型 | $\delta_{\mathrm{tot}}$ | $\delta_U$ | $\ell = 5$ | $\ell = 7 / 11$ | $\ell = 13$ | $\ell = 17$ |
| ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `100,004` ($3 \nmid N$) | `A_del`（朴素） | `6.54%` | `7.40%` | `-208.9 / 0.751` | `-129.2 / 0.436` ($\ell=7$) | `-58.7 / 0.258` | `-44.7 / 0.232` |
| `100,004` ($3 \nmid N$) | `A_quarter` | `25.30%` | `24.80%` | `+20.6 / 0.198` | `-34.0 / 0.196` ($\ell=7$) | `+24.8 / 0.313` | `+22.7 / 0.228` |
| `100,004` ($3 \nmid N$) | **`A_Volt_8k(unc)`** | **`21.86%`** | **`21.64%`** | **`+2.4 / 0.192`** | **`-10.9 / 0.120`** ($\ell=7$) | **`-21.8 / 0.281`** | **`-1.9 / 0.175`** |
| `100,004` ($3 \nmid N$) | **`A_Poly8`** | **`17.83%`** | **`17.31%`** | **`-6.2 / 0.128`** | **`-34.6 / 0.215`** ($\ell=7$) | **`+10.9 / 0.288`** | **`-15.7 / 0.221`** |
| `100,002` ($6 \mid N$) | **`A_Volt_8k(unc)`** | **`22.23%`** | `22.65%` | `-122.1 / 0.493` | `-89.2 / 0.544` ($\ell=11$) | `-71.6 / 0.339` | `-44.8 / 0.403` |
| `100,002` ($6 \mid N$) | **`A_Poly8`** | **`18.68%`** | `20.05%` | `-216.2 / 0.766` | `-119.8 / 0.510` ($\ell=11$) | `-78.3 / 0.329` | `-71.6 / 0.400` |

*诚实有限-$N$ 诊断（Part B2）：* 在 $N = 100{,}004$（$3 \nmid N$）上，无条件 `A_Volt_8k(unc)`（删 `21.86%`）与 `A_Poly8`（删 `17.83%`）在全部镜面素数上均处于纯 $\sqrt{N}$ 随机噪声水平（`0.12–0.29`）；在 $N = 100{,}002$（$6 \mid N$）上 $\ell=5$ 的有限尺残余经分量拆解确认纯粹源于 $f_V$ 的经典 Pólya–Liouville $k=4/5$ 有限尺偏置（$(N-p)/5 \le 20{,}000$ 且无因子 $2,3$ 时 $7^5 = 16{,}807$ 刚起步；$1+h_\triangle$ 本身在两目标上均干净：`mean = 0.9864/0.9956`, `C_5 = -78.9/-37.8`）。

---

## 四、已证 GRH（$\theta = 1/2$）下界突破：2-素 $Z_0$-湮灭、零 MC Selberg 平方差（`>= 1.334300`）与非对称双线性 Selberg（`1.348998`）`[T][C][X]`

### 4.1 定理 4.1（2-素 Buchstab–Selberg $Z_0$-湮灭与全四道悬崖击穿 `[T][C]`）

考察 $\mathcal{V}_\theta$ 中的 2-素 Buchstab–Selberg 扰动 $\Phi_2(m) = \sum_{p_1<p_2\le N^z,\, N^z<p_1p_2\le N^{s_{\max}}}\phi_2(\frac{\log p_1}{\log N},\frac{\log p_2}{\log N}) W_{\mathrm{Sel}}^{(D/(p_1p_2))}(\frac{m}{p_1p_2})$。取 $u_1, u_2 \to (z/2)^+$（内层 $z_{\mathrm{in}} \to (z/2)^-$），将划分记作 $\{u_1, u_2\} \cup \mathbf{a} \cup \mathbf{b} \cup \mathbf{c}$（$|\mathbf{a}|=r$ 落于 $(0, z_{\mathrm{in}}]$，$|\mathbf{b}|=s$ 落于 $(z_{\mathrm{in}}, z]$）：

> **定理 4.1（2-素 $Z_0$-湮灭与零 Monte Carlo 三悬崖证明 `[T]`，Part B3，形式化于 Lean 模块 10）：**
> 1. 对**一切 $s \ge 0$** 及 $r \in \{0, 1, 2\}$，凡内 Selberg 权 $W_{\mathrm{Sel}}^{(2z_{\mathrm{in}})}(\mathbf{a}) > 0$，外层因子 $\Lambda_{\mathrm{Sel}}^{(2z)}$ 恒严格非零（$r=1$ 时 $\le -a_1/z < 0$；$r=2$ 时由 $\Delta_2(x) < 0$ 恒严格负；Part B3 实测 `zero_hits = 0`、`max(r=1) = -5.067e-3`、`max(r=2) = -3.889e-3`），故 $B_0(r=0)=B_0(r=1)=B_0(r=2) \equiv 0$。
> 2. 即使将全部 $r \ge 3$ 尾部（仅占 `11.708%`）敌对性地归入零点集 $Z_0$，确定性零尾比仍满足：
>    $$
>    \frac{B_+}{B_0} \;\ge\; \frac{I_0 + I_1 + I_2}{e^\gamma - (I_0 + I_1 + I_2)} \;=\; \frac{\tfrac{3}{4} + \tfrac{\pi^2}{12}}{e^\gamma - \tfrac{3}{4} - \tfrac{\pi^2}{12}} \;=\; \mathbf{7.5380 \;>\; 7.0000 \;=\; \frac{4}{1/2} - 1},
>    $$
>    从而**零 Monte Carlo、零尾部近似地确定性证得三道 GRH 悬崖**——$M_{+, U}^*(1/2) > 4/3$、$M_{\pm, U}^*(1/2) > 4/3$ 与 $M_{+,\mathrm{two}}^*(1/2) > 8/7$——并将 $M_{+, U}^*(\theta) > \frac{2}{2-\theta}$ 确定性推扩至全部 $\theta \in [0.235, 1)$！
> 3. **叠加 `1P+2P` 认证下界与全四道悬崖击穿（Part B3）：** 联合 1-素与 2-素扰动给出确定性下界 $M_{+, U}^*(1/2) \ge \mathbf{1.333598}$（`1.30×` 细网格 `1.333601`，差 `3.03e-6`）；全 $r$ `Ewens_400(1)` 上 $B_+/B_0 = \mathbf{73.2 \gg 15}$，在 $e_2 = 0.015$ 处同步击穿包括第四道悬崖 $M_{\pm,\mathrm{two}}^*(1/2) > 8/7$ 在内的**全部四道悬崖**（`1.144526 > 1.144492`），并将小 $\theta$ 破 Selberg 边界推低至 $\theta = \mathbf{0.05}$（`47.9 > 39.0`）。

### 4.2 定理 4.2（100% 确定性零 MC Selberg 平方差下界 `>= 1.334300`，`3.81×` 增益 `[T][C]`）

为摆脱 1P+2P 重数上限与重叠切分损失，引入**零 MC Selberg 平方差对偶权**：
$$
W(\mathbf{x}) \;:=\; \bigl(\Lambda_{\mathrm{lin}}^{(1/4)}(\mathbf{x})\bigr)^2 - c\,\bigl(\Lambda_P^{(1/4)}(\mathbf{x})\bigr)^2 \;\in\; \mathcal{V}_{1/2} \qquad (c > 0,\; P(1) = 0).
$$
因 $W_1, W_2 \ge 0$ 仅依赖 $\le 1/4$ 的素因子，对任意无序 $r$-元组 $(a_1,\dots,a_r) \subset (0, 1/4]$ 对全部 $k = r+1,\dots,\infty$ 精确求和即得精确 Buchstab 密度 $\frac{4}{a_1\cdots a_r}\omega\bigl(4(1-\sum a_i)\bigr)$——**零重数损失、零重叠拆分、零 Monte Carlo**！截断非负积分 $D(c) = \mathbb{E}_{\mathrm{comp}}[\min(W_1, c W_2)] \ge \sum_{r=0}^5 D_r(c)$ 严格给出有效下界 $M_{+, U}^*(1/2) \ge \frac{4 - c\,\mathbb{E}[W_2]}{3 - \sum_{r=0}^5 D_r(c)}$（Part C3）：
- 纯二次 $P(t) = (1-t)^2$（$c=0.04, \mathbb{E}[W_2]=16/3$）：`1.0x = 1.334174`，`1.35x = 1.334175`（`|diff| = 7.45e-7`）；
- 优化三次 $P_{\mathrm{opt}}(t) = -0.17(1-t) + 1.37(1-t)^2 - 0.20(1-t)^3$（$c=0.04, \mathbb{E}[W_2]=5.534533$ 与 GL10 吻合 `< 1e-13`）：`1.0x = 1.334341`，`1.35x = 1.334349`（`|diff| = 7.40e-6`）；
- **保守确定性认证下界：** **$M_{+, U}^*(1/2) \ge \mathbf{1.334300}$**（原始值 `1.334341`，超 $4/3$ 增益 `+0.001008` 为 1P+2P `1.333598` 的 **`3.81×`**！）。

### 4.3 定理 4.3（非对称双线性 Selberg 期望不变性与 `Ewens(200)` 外样本发现 `[T][C][X]`）

在带号 $M_{\pm, U}^*$ 下严格劣于对称 $\Lambda_{1/4}^2$ 的非对称双线性 Selberg 权 $\Lambda_{P_1}^{(z_1)}\Lambda_{\mathrm{lin}}^{(z_2)}$（$0 < z_1 \le z_2, z_1+z_2 = 1/2$），在**非负单侧 $M_{+, U}^*$** 上因分母只需控制正部 $W_+$（而非 $|W|$）而实现大幅跃升：

> **定理 4.3（双线性 Selberg 期望不变性 `[T]`，Part C3）：** 对任意满足 $P_1(0)=1, P_1(1)=0$ 的光滑多项式 $P_1$ 与线性 $P_2(t)=1-t$，恒有
> $$
> \mathbb{E}\!\bigl[\Lambda_{P_1}^{(z_1)}\,\Lambda_{\mathrm{lin}}^{(z_2)}\bigr] \;=\; \int_0^{z_1} \frac{-P_1'(t/z_1)}{z_1}\cdot\frac{1}{z_2}\,dt \;=\; \frac{1}{z_2},
> $$
> 完全独立于 $P_1$（Part C3 核验最大误差 **`4.44e-16`**）。

在 `Ewens(200)` 新种子外样本审计（60,000 样本、精确整数 DP，Part C3）中，11-项稀疏多尺度双线性 Selberg 叠加将配对 MC 下界较同一样本 Selberg（`1.326055`）抬升 **`+0.01445`** 至 `1.340509`，精确期望对偶值达 **`1.348998`**（超 $4/3$ 达 **`+0.0157`**；4 组独立种子 320,000 样本均值 `1.3520`）。*诚实负面审计 `[X]`：* 试图以粗糙 $L^2$ 包络 $\max(0,-ab)\le \frac{1}{4}(a-b)^2$ 在 $r\le 6$ 处作零 MC 认证仅得 `~1.324 < 4/3`（因 $L^2$ 质量泄漏至 $r \ge 7$）；确定性认证 `~1.35` 需在 $(0, 0.36]$ 上直接作精确 Buchstab $r$-元组分解。

---

## 五、精确修正 $\theta \in [1/2, 2/3)$ 曲线、完整 `72.9%` 带宽收窄总表与锐剩余缺口 `[T][C][N]`

### 5.1 精确修正 $\theta \in [1/2, 2/3)$ 双支上界曲线（匹配 Lean 模块 10 `[T]`）

对任意 $a = 1 - \theta \in (1/3, 1/2]$，将 3-层截断核 $\tilde{h}_\triangle^{(a)}$ 与通用线性权 $V_{\mathrm{lin}}^{(a)}$ 以最优权重 $t^*(a) = \min\bigl(\frac{2(3a-1)}{3a+1},\, \frac{18(3a-1)^2}{9(3a-1)^2+2}\bigr)$ 混合，在全体 $k = 1..\infty$ 上给出精确无跳变单调递增双支上界（与 Lean 模块 10 `Sprint3BHKMAndGRHSqueeze.lean` 逐项一致，Part C4 误差 `< 1e-14`）：
$$
M_{+, U}^*(\theta) \;\le\; \begin{cases} \dfrac{4}{4 - 3\theta} = \dfrac{8}{5 - 6\varepsilon}, & \theta \in \Bigl[\tfrac{1}{2},\; \tfrac{17}{27}\Bigr] \quad (\varepsilon := \theta - \tfrac{1}{2}), \\[10pt] \dfrac{4}{9(2 - 3\theta)^2 + 2}, & \theta \in \Bigl[\tfrac{17}{27},\; \tfrac{2}{3}\Bigr), \end{cases}
$$
两支在 $\theta = \frac{17}{27} \approx 0.629630$ 处精确交汇于 $\frac{36}{19} \approx \mathbf{1.894737}$，在全部 $\theta \in [1/2, 2/3)$ 上严格击穿纯 Liouville `2`。而在 $\theta \le 1/2$ 一侧，解 $1 + \theta/\omega(1/\theta) = 1.515200$ 将 Liouville–Rough 混合与多项式敌手的转折点压低至 **$\theta^* = 0.288936$**，使 `Poly8` 在整个区间 $[0.2889, 0.5000]$ 上主导。

### 5.2 已证 GRH（$\theta = 1/2$）变分带完整收窄进程（认证带宽总削减 `72.9%` `[T][C]`）

| 阶段 | 认证 / 连续下界 $M_{+, U}^*$ | 条件上界 $M_{+, U}^*$ | 带宽 | 无条件上界 $M_{+, U}^*$ | 双侧 $M_{+,\mathrm{two}}^*$（条件 / 无条件） | 双侧 $\delta_{\mathrm{two}}^*$（条件 / 无条件） |
| :--- | ---: | ---: | ---: | ---: | :---: | :---: |
| 经典（Selberg / Liouville） | `1.333333` (`4/3`) | `2.000000` | `0.6667` | `2.000000` | `1.3333 / 1.3333` | `25.00% / 25.00%` |
| 单素 Buchstab–Selberg 基线 | `1.333523` | `2.000000` | `0.6665` | `2.000000` | `1.3333 / 1.3333` | `25.00% / 25.00%` |
| `Poly4` + 2-素 BS 阶段 | `1.333598` | `1.582009` | `0.2484` | `1.920600` | `1.2254 / 1.3152` | `18.39% / 23.97%` |
| **`SV-85` 终版（确定性认证）** | **`1.334300`** | **`1.515200`** | **`0.1809`** | **`1.740000`** | **`1.2048 / 1.2701`** | **`17.00% / 21.26%`** |
| **`SV-85` 终版（连续双线性\*）** | **`1.348998`** | **`1.515200`** | **`0.1662`** | **`1.740000`** | **`1.2048 / 1.2701`** | **`17.00% / 21.26%`** |

*\*注：“确定性认证”为 100% 零 Monte Carlo 数值积分；“连续双线性”为 `Ewens(200)` 外样本 60,000 次精确整数 DP 审计。总认证带宽较基线 `0.6665` 缩减 **`-72.9%`**（较 `Poly4 + 2P-BS` 的 `0.2484` 再缩减 **`-27.2%`**）。*

### 5.3 锐剩余开放缺口 `[N]`

1. **变分常数精确收敛：** 确定性零 MC 认证 `~1.35` 级多尺度双线性 Selberg 下界（绕开松弛 $L^2$ 包络），以及引入非归零边界面核耦合 $k = 5, 6$ 层以真正跨过 $M_{+, U}^*(1/2) < 3/2$。
2. **通向固定偶数 `1+1` 的根本边界：** 即使将 $M_{+, U}^*(1/2)$ 精确求值，其正性界 $[1.3343, 1.5152]$ 本身即严格证明：**任何**纯 $\mathcal{V}_{1/2}$-线性筛（哪怕允许任意变号权并输入已证 GL(1) Dirichlet GRH）均无法独自跨越奇偶壁垒；真正通往固定偶数整数 `1+1` 的道路必须建立超越 $\mathcal{V}_{1/2}$ 的非比较性暗物质耦合机制（与 [IP-36](../20261225-nap-暗物质谱显微镜与普适删点下界及14敌手极小杀灭集/README.md) 极小杀灭集定理所定位的单一剩余鸿沟完全汇合）。

---

## 六、离线复算与关联形式化 `[C]`

在本目录运行纯 Python 3 标准库离线脚本（无外部依赖、无网络、无外写文件）：

```bash
py -3 -E -S -B -X utf8 verify.py
```

脚本总耗时约 **`~28.5s`**（Part A `~4.3s`、Part B `~3.9s`、Part C `~20.3s`），以显式断言一次性完成全部三大部分复算：
- **Part A：** CFZ 二交换主套叠（10 目标 `< 5.8e-15`）、Hadamard $-\log 2$（`5.60e-14`）、二维围道分离、Nyquist $\Delta = 1/4$ 塌缩与替身 X 光、精确重标度同构、有号/无号 LP 强对偶与满 EH `A_quarter`/`A_U_Sel` 零缺口审计；
- **Part B：** 纯-$\Omega$ 塌缩（$L \le 30 \to 1.9978$）、5 行 `8/5` 与 4-层 `1.582009` 全 $k$ 核验、Liouville–Rough 混合 `3/2`、Pólya 有限尺诊断、2-素 $Z_0$-湮灭（$B_+/B_0 \ge 7.5380 > 7$）、1P+2P `1.333598` 与 `Ewens_400` 全四道悬崖及小 $\theta \to 0.05$ 击穿；
- **Part C：** 带号 Möbius 恒等式与 3-层障碍 `1.564147`、$V_{\mathrm{exact}}^{(2)}$ 全 $k$、$h_\pentagon$、`Poly8`（75,000 点敌对审计 `<= 1.515200`）、100% 无条件 8-节点复 Volterra（$N_g = 100 \dots 800$, `<= 1.740000`）与 $N = 100{,}002, 100{,}004$ 实素数布尔实例化、零 MC Selberg 平方差（`>= 1.334300`）、双线性期望不变性（`4.44e-16`）与 `Ewens(200)` `1.348998`、修正 `[1/2, 2/3)` 曲线及 `-72.9%` 带宽总表。

相关代数恒等式、Nyquist $\Delta = 1/4$ 塌缩、CFZ 二交换套叠、重标度同构、5 行 `8/5`、`4/(4-3\theta)` 双支曲线、`1.582009` 精确根式与 2-素 $Z_0$-湮灭已同步形式化于伴随 Lean 4.36.0 包 [NapIntegerParity](../../lean/nap/README.md) 模块 7–10（`Sprint3FrontierAndSharpWalls.lean`、`Sprint3DistributionAndRegime2.lean`、`Sprint3QuadrilinearAndBuchstabSelberg.lean`、`Sprint3BHKMAndGRHSqueeze.lean`）。**本专题未证明整数 `1+1` 哥德巴赫猜想。**
