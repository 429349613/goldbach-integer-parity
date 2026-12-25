# B22 分离短因子与广义奇偶障碍

2026-12-25 · 作者：`nap` · 独立验证脚本：[verify.py](verify.py)

本专题系统封存了 `L-goldbach-b22-separated-short-factor-residual`（`B22Separated`）的双向进展与精确壁垒（`[T1]`–`[T5]`、`[X0]`–`[X13]`），以及针对固定偶数奇偶核心 $[Z_{\le Y}, Z_{\le Y}]_I$ 的 $\mathrm{GL}_1 / \mathrm{GL}_2$ 谱不确定性守恒律与三类非调和机制（双线性伸缩/熵递减、高阶 Gowers $U^2/U^3/U^4$ 与二次相位、$\mathbb{F}_p[T]\to\mathbb{Z}$ Frobenius 与 Witt 进位）的严格障碍定理。**`B22Separated` 与整数 $1+1$ 哥德巴赫猜想均仍处于未解（OPEN）状态。**

## 主要结论

### 1. `B22Separated` 的 Type-I 升级、真整数四环与 `[X0]`–`[X13]` 壁垒

- **Type-I 指数升级（`[T2]`–`[T3]`）：** 保持官方硬截断权 $c(a)$ 不变，在仅假设 $\zeta$-RH 下用精确 Poisson + CRT Kloosterman 将全局 Type-I 阈值推至 $N^{1/24}$（右上 $N^{5/72} > U$，左下 $N^{1/8}$）；在 $\zeta$-RH + Dirichlet GRH 下推至全局 **$N^{1/6}$**（左下 $N^{1/4}$），将整个开问题归约至纯**双 Type-II 核心** $a u_1 v_1 + b u_2 v_2 = N$（$u_i, v_i > N^{1/12-\varepsilon}$）。
- **不可摧毁的 `U-rough × U-rough` 正地板（`[T4]`）：** 精确求值 $c_0 = \left(\frac{19}{3}\omega\left(\frac{19}{3}\right) - 5\omega(5)\right)^2 = \mathbf{0.56045847806966\ldots}$，封死一切无符号/密度论证（`[X5]`）。
- **真实整数 $U=5$ 逐除数四环反例（`[T5]`）：** 在 $N = 1{,}171{,}986{,}337{,}612$（$U=5$，$2\mid N$，$3,5\nmid N$）给出四素数见证，满足所有 $d \in \{1..5\}$ 的单边行/列边际全为零、交叉行列式 $30N \neq 0$，却使 $\Delta\sum c(a)c(b)w = +\varepsilon \neq 0$。
- **Schatten-$2k$ 迹矩与全变量分组封锁（`[X6]`–`[X13]`）：** 缺少 $(p, N)=(q, N)=1$ 会触发 Selberg 筛内确定性幂次尖峰；补上后 Lock 1 与 Lock 2（$k=4$）均通过，并分类出正定非树族与共线对径 6-环平方族；但 Lock 3 上圆法 $L^1$、$2k$ 变量 Poisson 对偶格 Parseval（$\Omega((AB)^k)$）与 Selberg Ramanujan 展开（额外暴涨 $\Omega(Z^{4k}L^{-8k})$）彻底封死 Fourier/Poisson 迹路线。穷举双 Type-II 核心的圆法、色散、`thm:DI12` 与光滑 $a'$ Poisson 分组亦全遇正幂亏缺（`[X11]`–`[X13]`）。

### 2. $\mathrm{GL}_2$ 谱不确定性守恒律与度-2 导子惩罚

- **无平方因子不可约性：** $\lambda_f(p^2)=\lambda_f(p)^2-1$ 仅在非无平方因子整数上区分 $w_- = 1-\lambda\otimes\lambda$ 与 $w_-^\mu = 1-\mu\otimes\mu$，而 $[Z_{\le Y}, Z_{\le Y}]_I$ 100% 支撑在无平方因子对上。
- **度-2 惩罚定理：** 将 $\mathrm{GL}_1$ 特征换成 $\mathrm{GL}_2$ 新形式使对偶长度从 $q c T/X$ 暴涨为 $q c^2 T^2/X$（在 $c=\sqrt{X}$ 处惩罚指数 $\alpha + 1/2 \ge 1/2$）。即使同时假定未证的 $\mathrm{GL}_2$ GRH 与满 Ramanujan–Petersson（$\theta=0$），全部 $\mathrm{GL}_2$ 架构仍锁死在 $L^1 / \text{Target} \ge X^{1/2}$。

### 3. 三类非调和奇偶障碍定理

- **轴 1（双线性伸缩与熵递减）：** 内素数伸缩 $(e,q)\mapsto(pe,q/p)$ 在 $M_{\le Y}(pm_0)$ 上逐对精确抵消为零（仅留边界环带）；外伸缩 $m\mapsto pm$ 将目标移至 $pX$，而 $w_-$ 严格伸缩不变（$I(V_{pX}; \mathbf{1}_{p\mid m'})\equiv 0$）；Ramaré–CS 归约在 $w_-$ 下恒等于 $+1$，超出 `Family 007`、MRT 与 Parseval 可及范围。
- **轴 2（高阶 Gowers $U^2/U^3/U^4$ 与二次相位）：** 精确平移 $g_{w_-} = g_{\mathrm{true}} - 1$ 令全部中心化 $U^s$（$s \ge 2$）与 $E_4$ 严格不变；二次相位满足 $Q_{w_-} = Q_{\mathrm{true}} - \sum_I \Phi$，而二次 Gauss 和/Fresnel 对偶的 $L^1$ 复杂度 $\sqrt{q} \asymp X^{1/2}$ 原样复原 $\mathrm{GL}_1$ 不确定性守恒律。
- **轴 3（$\mathbb{F}_p[T]\to\mathbb{Z}$ Frobenius 与 Witt 进位）：** 对所有 $p \ge 2$ 与数字 $X_k$，普适 $2\times 2$ 进位转移矩阵满足 $\det = 1/p$ 及公共特征向量 $(1,-1)^T$（衰减 $p^{-\Delta}$），偶 $X$ 恒有 $\deg_{\mathrm{ANF}}(c_k)=k$；即使在无进位切片上，本原 Dirichlet 特征到 Walsh/Vilenkin 基的变换仍以 $\|U_{\chi,\cdot}\|_1/\sqrt{\varphi}$ 饱和于 `0.457`（$p=2$）与 `0.744`（$p=3$），重新退化为 $\Theta(p^{k/2})$ 不相干壁垒。

## 离线复核

运行 `python -E -S -B -X utf8 verify.py`（仅用 Python 标准库），依次执行 `B22Separated` 有理指数/Buchstab/$U=5$ 四环与实偶诊断、Schatten-$2k$ 谱与迹分解、`GL_2` 新形式与度-2 指数、以及三轴非调和障碍全部断言。配套的 Lean 4.36.0 形式化见 [lean/nap/](../../lean/nap/README.md) 的 [U4BeurlingAndDeskObstructions.lean](../../lean/nap/NapIntegerParity/U4BeurlingAndDeskObstructions.lean)、[SV68GL2AndAngularBounds.lean](../../lean/nap/NapIntegerParity/SV68GL2AndAngularBounds.lean) 与 [NonHarmonicObstructionsAndChenMilestone.lean](../../lean/nap/NapIntegerParity/NonHarmonicObstructionsAndChenMilestone.lean)。
