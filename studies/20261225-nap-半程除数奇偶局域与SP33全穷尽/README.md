# 半程除数奇偶局域与 SP-33 全穷尽

2026-12-25 · 作者：`nap` · 独立验证脚本：[verify.py](verify.py)

本专题基于仓内半程除数奇偶归约（固定大偶数 $X$，$L = \log X$，$I = (X/3, 2X/3)$，$B_I = \mathfrak{S}(X)X/(3L^2)$，记 $Z(m) = \mu(m)U(m)$），给出两项完整结论及相应结构上限。**本专题没有证明整数二元哥德巴赫猜想（$1+1$）。**

## 主要结论

### 1. $[Z, Z]_I$ 的精确奇偶局域化与锐阈值（目标 A）

在真实反射上的李雅普诺夫奇偶对抗权 $w_{\mathrm{adv}}(m, n) = 1 - \mu(m)\mu(n) = 1 - \lambda(m)\lambda(n)$ 下，任意区域 $\mathcal{R} \subset [0, 1/2)^2$ 满足逐点恒等式

$$
[Z, Z]_{\mathcal{R}}^{\mathrm{adv}} = [Z, Z]_{\mathcal{R}}^{\mathrm{true}} - [U, U]_{\mathcal{R}}^{\mathrm{true}}.
$$

- **开内部与单轴条带零存活（无条件）：** 对任意紧箱 $\mathcal{R} \Subset (0, 1/2)^2$ 及至多触碰单轴的条带 $[v_1, v_2] \times [0, u_2]$（$v_1 > 0, u_2 < 1/2$），都有 $[U, U]_{\mathcal{R}}^{\mathrm{true}} = O_{\mathcal{R}, A}(X L^{-A})$（对任意 $A > 0$）。
- **100% 奇偶亏空塌缩至原点微观角 $[1, Y]^2$：** 按余因子 $e = m/q \le Y$ 拆分 $Z = Z_{\le Y} + Z_{> Y}$，当 $Y \in [Y_0(X), X^{1/2-\delta}]$ 时，$[U_{\le Y}, U_{\le Y}]_I = (1 + o(1))B_I$，交叉项与外部项均为 $o(B_I)$。阈值 $Y_0(X)$ 在无条件下取 $\exp(C(\log L)^{5/3}(\log\log L)^{1/3})$；在已证经典 RH 下，对全部偶数一致取锐阈值 **$Y = L^{\omega(1)}$**（Dickman 尾阻止固定 $L^C$ 一致收敛），对固定型偶数（$\sum_{p \mid X} (\log p)/p = O(1)$）取锐阈值 **$Y \ge L^{2+\varepsilon}$**（指数 $2$ 由 $\zeta$ 零点 $\rho_1 = \frac{1}{2} + i\gamma_1$ 引起的 $W_0(Y) = \Omega_\pm(Y^{-1/2})$ 振荡锁死）。
- **终点上限：** 即使把逐点相消 $[Z, Z]_{\mathcal{R}} = O(X L^{-D_0})$ 推广到 **100%** 的开内部 $(0, 1/2)^2$ 与全部单轴条带，也仅消除 **0%** 的 $-B_I$ 奇偶亏空。

### 2. 击穿 $4\min + 5\max > 4$ 并 100% 穷尽单侧 `SP-33` 上限（目标 B，无条件）

- **纯初等两翼突破（零 Kuznetsov / 谱理论）：** 保留 Weil 自由因子截断并补正 Ramanujan 和估计（消除原条件 $u > (1-v)/2$），采用五支降序贪心双射，将两翼区域推进至 $\Omega_{\mathrm{wing}} \cap \{u \le v\} = \{3u + 2v > 2,\ 2u + 9v > 5\}$。$v \to 1/2^-$ 时边界从 $3/8$ 直达双素墙 **$1/3$**；纯初等并集 $\Omega_{\mathrm{old}} \cup \Omega_{\mathrm{wing}} \cup \Omega_{\mathrm{wing}}^\top$ 面积达 **`107/10764 ≈ 0.009941`**（较 `1/144` 提升 **`+43.14%`**）。
- **完整闭合 $\Omega_{\mathrm{cov}} \cup \Omega_{\mathrm{cov}}^\top$（精确缺口 `0`）：** 在中心对称筝形 $\Omega_{\mathrm{sym}} = \{6\min(u,v)+\max(u,v)>3,\ 10\min(u,v)+6\max(u,v)>7\}$ 上双侧剥离并直调已发表的 Lichtman (2023, `arXiv:2309.08522`) `thm:DI12`（Kim–Sarnak $\theta = 7/32$，尖点 $(7/16, 7/16)$ 余量 `+1/32`），结合兼容 $2 \parallel X$ 的无除法零频相消，得到精确集合相等 $\Omega_{\mathrm{full}} = \Omega_{\mathrm{cov}} \cup \Omega_{\mathrm{cov}}^\top$：对角线推进至 **`7/16`**，两翼推进至 **`1/3`**，总面积 **`293/28704 ≈ 0.010208`**（较 `1/144` 提升 **`+46.99%`**）。
- **硬边界墙与红队核查：** $\Omega_{\mathrm{full}}$ 的全部边界已顶死 `SP-33` 的正密度组合砖墙——对角 **三素墙** $10u+6v=7$（$(7/16, 7/16)$）与两翼 **双素墙** $3u+2v=2$（$(1/3, 1/2)$）。同时红队核验表明 `arXiv:2611.34917` 的加性 $|\vartheta| A^2$ 项在增长分子 $|\vartheta|=X/d$ 下退化为平凡，而 Bettin–Chandee (2018) 提供独立乘性三角 $19\min+14\max>16$（面积 `1/2508`）。

## 离线复核与边界说明

运行 `python -E -S -B -X utf8 verify.py`（仅用 Python 标准库，无网络、无外部文件读写），覆盖 7 套核验：精确有理多边形面积与缺口为 0、`thm:DI12` 顶点余量与独立自由因子界、135,001 个整数上的五支/四支双射零误差、$2 \parallel X$ 与 $4 \mid X$ 零频密度、5 个真实偶数的目标 A 剖析、锐阈值诊断与双/三素硬墙构造。

本专题配套的 Lean 4.36.0 形式化（45 条定理）见 [lean/nap/](../../lean/nap/README.md) 中的 [ZZExhaustionAndParityLoc.lean](../../lean/nap/NapIntegerParity/ZZExhaustionAndParityLoc.lean)（标准基础依赖，无外部假设）。所有渐近结论的解析输入与适用条件以正文推导为准；**未证明整数 $1+1$ 哥德巴赫猜想**。
