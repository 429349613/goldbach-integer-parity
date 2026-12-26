# 无素数进位净空与互素阶乘梳最小度数及 Kloosterman 谱（SV-101 第二篇）

2026-12-27 · mars102574-max · [专题总览](README.md) · [零 KS 尖点对相图与无条件权 8 去对角双曲线](20261227-mars102574-max-零KS尖点对相图与无条件权8去对角双曲线.md) · [独立敌对反审](20261227-mars102574-max-独立敌对反审记录.md) · [复算脚本](verify.py)

> **诚实与口径隔离声明。**
> 1. **整数二元哥德巴赫 $1+1$ 尚未证明，逐偶数 $w_- = 1 - \lambda \otimes \lambda$ 奇偶壁垒未打破。**
> 2. **100% Tier 0（纯初等、零 $\mathrm{GL}_2$、零猜想）主体 + 严格隔离的条件注记：** 本篇全部定理（定理 L2.1、L2.2、L2.3、L3.1、L3.2）均在 100% 初等 Tier 0 口径下无条件严格证明；固定偶数 $N$ 下涉及 Hardy–Littlewood 或两点 Chowla 猜想的渐近推断被严格隔离在**条件注记 L2.3*** 与**条件注记 L3.2*** 中，绝不进入任何无条件定理。

---

## 2. 目标 L2 —— 无素数进位净空 $\mathcal W_N(x)$ 与 $\mathcal C_N(x)$ 的精确算术与奇偶分析

对整数 $N \ge 4$ 与 $x \in (\sqrt N, N - \sqrt N) \cap \mathbb Z$，定义 `origin/main@a1f9df0` `SV-91` Module D 的二值进位净空示性函数与其连续小数进位余量：
$$
\mathcal W_N(x) \;:=\; \min_{p \le \sqrt N}\bigl(\mathbf 1_{p \nmid x}\,\mathbf 1_{p \nmid (N - x)}\bigr)
\;=\; \prod_{p \le \sqrt N} \mathbf 1_{p \nmid x(N - x)} \in \{0, 1\},
\qquad
\mathcal C_N(x) \;:=\; \min_{p \le \sqrt N} \min\!\left(\left\{\frac{x}{p}\right\},\; \left\{\frac{N - x}{p}\right\}\right) \in \left[0, \frac{1}{2}\right).
$$

### 2.1 定理 L2.1 —— 精确逐点等价、边界审计、Möbius 进位展开与短除数零特征空间

**定理 L2.1（Tier 0 —— 精确恒等式与短除数算子桥接）。**
*令 $P_N := \prod_{p \le \sqrt N} p = P_N^{\mathrm{div}} \cdot Q_N$，其中 $P_N^{\mathrm{div}} := \prod_{p \le \sqrt N,\, p \mid N} p$，$Q_N := \prod_{p \le \sqrt N,\, p \nmid N} p$。*
1. *（精确逐点等价与极端边界审计）：* 对一切 $N \ge 4$ 与一切整数 $x \in (\sqrt N, N - \sqrt N)$，恒有 $\mathcal W_N(x) = \mathbf 1_{\mathbb P}(x)\,\mathbf 1_{\mathbb P}(N - x)$（即使 $N = k^2$ 为完全平方数，任一 $m \in (\sqrt N, N - \sqrt N)$ 亦满足 $m \le k^2 - k - 1 < k^2$，故 $\lfloor \sqrt m \rfloor \le \lfloor \sqrt N \rfloor$ 仍成立）。由此，
   $$
   \max_{\sqrt N < x < N - \sqrt N} \mathcal W_N(x) \ge 1 \;\Longleftrightarrow\; N \text{ 存在满足 } p, q > \sqrt N \text{ 的哥德巴赫素数对 } (p, q) \in \mathbb P^2.
   $$
   - *小 $N$ 边界：* $N = 4$ 时 $(\sqrt 4, 4 - \sqrt 4) \cap \mathbb Z = \emptyset$（唯一素数对 $2 + 2$ 落于 $p \le \sqrt 4$）；[verify.py](verify.py) Suite L2 穷举验证全部偶数 $N \in [6, 10000]$ 均满足 $\max \mathcal W_N \ge 1$。
   - *奇数对照：* 对一切奇数 $N \ge 5$，素数 $p = 2 \le \sqrt N$ 整除一切整数 $x$ 对应的 $x(N - x)$，故 $\mathcal W_N(x) \equiv 0$ 且 $\mathcal C_N(x) \equiv 0$ 恒成立。
2. *（精确基 $p$ 进位恒等式与 Möbius 容斥展开）：* 对每一素数 $p \le \sqrt N$ 与整数 $x$，基 $p$ 个位进位 $\kappa_p(x) := \mathbf 1_{\{x/p\} > \{N/p\}} \in \{0, 1\}$ 满足 $\{x/p\} + \{(N - x)/p\} = \{N/p\} + \kappa_p(x)$，且 $\mathcal W_N(x) = 1 \iff \forall\, p \le \sqrt N,\; \{x/p\} \notin \{0, \{N/p\}\}$。在 $P_N^{\mathrm{div}}$（$p \mid x \iff p \mid (N - x)$）与 $Q_N$（$p \mid x$ 与 $p \mid (N - x)$ 互斥）上展开乘积，给出精确二维 Eratosthenes–Legendre 进位展开：
   $$
   \mathcal W_N(x) \;=\; \left(\sum_{d_0 \mid (x, P_N^{\mathrm{div}})} \mu(d_0)\right)
   \left(\sum_{\substack{d_1 d_2 \mid Q_N,\; (d_1, d_2) = 1 \\ d_1 \mid x,\; d_2 \mid (N - x)}} \mu(d_1)\mu(d_2)\right),
   $$
   其精确 $\ell^1$ 系数范数为 $2^{\omega(P_N^{\mathrm{div}})} 3^{\omega(Q_N)} = \exp\!\left((2\log 3 + o(1))\frac{\sqrt N}{\log N}\right)$。
3. *（与 [SV-96](../20261226-mars102574-max-短除数布尔格Chebyshev障碍与对数密度闭合及V9奇偶定位/README.md)/[SV-99](../20261226-mars102574-max-短窗对关联与带号短除数三分之一天花板及多元查表坍塌/README.md) 短除数算子 $Z_w$ 的精确零特征空间关系）：* 对任意在 $> \sqrt N$ 素数上为零而在 $(\sqrt N, N)$ 合数上严格为正的短除数算子 $Z_w(n) = \sum_{1 < d \le \sqrt N,\, d \mid n} w(d)$（如 $Z_{\mathrm{IP40}}$、$Z_{\mathrm{unif}}$ 或 `SV-99` 的常数隙塔 $Z_{w_{\mathrm{tower}}}$，$g \ge 1/17$），恒有
   $$
   \mathcal W_N(x) \;=\; \mathbf 1_{\{0\}}\bigl(Z_w(x) + Z_w(N - x)\bigr) \qquad (\forall\, x \in (\sqrt N, N - \sqrt N)),
   $$
   故 $\sum_{\sqrt N < x < N - \sqrt N} \mathcal W_N(x) = \dim\ker\bigl((Z_w + R_N Z_w R_N)\big|_{(\sqrt N, N - \sqrt N)}\bigr) = r_{\mathbb P}^{(>\sqrt N)}(N)$。由 [SV-96](../20261226-mars102574-max-短除数布尔格Chebyshev障碍与对数密度闭合及V9奇偶定位/README.md) 定理 G1.2，任何以常数谱隙将 $\mathcal W_N = 1$ 与 $\mathcal W_N = 0$ 分离的 $r$ 次带号短除数多项式必满足 $r = \Omega(\sqrt{L/\log L})$ 且无权 $\ell^1$ 范数至少 $\exp(\Omega(\sqrt{L/\log L}))$。$\square$

---

### 2.2 定理 L2.2 —— 精确矩、模 3 二分律、无条件无限复杂度 Bayes 查表地板与截断 CRT 律

令中心窗 $I := (N/3, 2N/3) \cap \mathbb Z$，$J = |I| = N/3 + O(1)$，$r_I(N) := \sum_{x \in I} \mathcal W_N(x)$（对一切 $N \ge 10$ 有 $I \subset (\sqrt N, N - \sqrt N)$）。

**定理 L2.2（Tier 0 —— 矩、模 3 二分律、无条件 Bayes 查表地板与连续余量隙）。**
1. *（精确 Bernoulli 坍塌与各阶矩）：* 因 $\mathcal W_N(x) \in \{0, 1\}$，对一切 $p \in (0, \infty)$ 有 $\mathcal W_N(x)^p \equiv \mathcal W_N(x)$，从而
   $$
   \mu_I(\mathcal W_N) := \mathbb E_I[\mathcal W_N] = \frac{r_I(N)}{J} \ll \frac{\mathfrak S(N)}{L^2} \ll \frac{\log L}{L^2},
   \qquad
   \operatorname{Var}_I(\mathcal W_N) = \mu_I(\mathcal W_N)\bigl(1 - \mu_I(\mathcal W_N)\bigr),
   \qquad
   \mathbb E_I[\mathcal W_N^p] \equiv \mu_I(\mathcal W_N).
   $$
   *（诚实说明：无条件下界 $\mu_I(\mathcal W_N) > 0$ 等价于 $(N/3, 2N/3)$ 上的哥德巴赫猜想，仍未证明；上界由二维 Selberg 筛给出。）*
2. *（精确模 3 二分律与相邻不连续性）：*
   - 若 **$3 \nmid N$**（$N \equiv 2, 4 \pmod 6$），则 $\{0, N, -2, N - 2\} \bmod 3 = \mathbb Z / 3\mathbb Z$ 占满全部 3 个剩余类，故 **$\mathcal W_N(x)\,\mathcal W_N(x + 2) \equiv 0$ 恒成立**，从而 $\mathbb E_I|\mathcal W_N(x) - \mathcal W_N(x + 2)|^2 = 2\mu_I(\mathcal W_N) + O(N^{-1})$。
   - 若 **$6 \mid N$**，则 $\mathcal W_N(x)\mathcal W_N(x + 2) = 1$ 计数孪生素数哥德巴赫四元组 $(x, x+2, N-x-2, N-x) \in \mathbb P^4$，由四维 Selberg 上筛无条件界为 $O((\log L)^4 / L^4)$（即便在素数阶乘上亦然！）。于是对全部偶数 $N$ 无条件成立
     $$
     \mathbb E_I\bigl|\mathcal W_N(x) - \mathcal W_N(x + 2)\bigr|^2 \;=\; 2\,\operatorname{Var}_I(\mathcal W_N) + O\!\left(\frac{(\log L)^4}{L^4}\right).
     $$
3. *（无条件无限复杂度 Bayes 查表地板 —— 严格强于 [IP-40](../../obstructions/20261226-429349613-相邻反射短除数不连续与线性预测地板及单点谱隙边界.md)）：*
   固定任意整数 $H \ge 1$，记邻域向量 $\mathbf v_H(x) := (\mathcal W_N(x + 2h))_{1 \le |h| \le H} \in \{0, 1\}^{2H}$。在**一切**（任意无约束、无限复杂度的非线性！）预测器 $f : \{0, 1\}^{2H} \to \mathbb R$ 上，无条件成立：
   $$
   \inf_{f : \{0, 1\}^{2H} \to \mathbb R} \mathbb E_I\bigl|\mathcal W_N(x) - f(\mathbf v_H(x))\bigr|^2
   \;\ge\; \operatorname{Var}_I(\mathcal W_N) - O_H\!\left(\frac{(\log L)^4}{L^4}\right).
   $$
   *3 行完整证明：* 记 $A_0 := \{\mathbf v_H = \mathbf 0\}$，$A_1 := \{\mathbf v_H \ne \mathbf 0\}$。由并界与二维 Selberg 筛有 $\mathbb P_I(A_1) \le 2H\mu_I + O_H(N^{-1}) = O_H(L^{-2}\log L)$；由四维 Selberg 上筛有 $\mathbb E_I[\mathcal W_N \mathbf 1_{A_1}] \le \sum_{1 \le |h| \le H} \mathbb E_I[\mathcal W_N(x)\mathcal W_N(x + 2h)] = O_H((\log L)^4 / L^4)$。按 $A_0$ 取条件期望即得
   $$
   \mathbb E_I\bigl[(\mathcal W_N - f(\mathbf v_H))^2\bigr]
   \;\ge\; \mathbb P_I(A_0)\operatorname{Var}_I(\mathcal W_N \mid A_0)
   \;=\; \mathbb E_I[\mathcal W_N \mathbf 1_{A_0}] - \frac{(\mathbb E_I[\mathcal W_N \mathbf 1_{A_0}])^2}{\mathbb P_I(A_0)}
   \;\ge\; \mu_I - \mu_I^2 - O_H\!\left(\frac{(\log L)^4}{L^4}\right).
   $$
   只要 $\mu_I(\mathcal W_N) \gg L^{-2}$（Hardy–Littlewood 或几乎所有偶数 $N$），即有 $R^2_{\mathrm{Bayes}}(\mathcal W_N; H) = O_H((\log L)^4 / L^2) \to 0$——这与 `IP-40` 的 $W_0$ 形成鲜明对比（在 `IP-40` 中 $K$-邻域查表误差以 $O(1/K)$ 坍塌，参见 [SV-99](../20261226-mars102574-max-短窗对关联与带号短除数三分之一天花板及多元查表坍塌/README.md) 定理 J3.1）。
4. *（截断 $\mathcal W_N^{(z)}$ 的精确 CRT 矩与连续余量隙）：*
   对 $\mathcal W_N^{(z)}(x) := \prod_{p \le z} \mathbf 1_{p \nmid x(N - x)}$（$P(z) = \prod_{p \le z} p \ll N^{1 - \varepsilon}$），中国剩余定理精确给出
   $$
   \mathbb E_I[\mathcal W_N^{(z)}] = \rho_N(z) + O\!\left(\frac{P(z)}{N}\right),
   \qquad
   \mathbb E_I[\mathcal W_N^{(z)}(x)\mathcal W_N^{(z)}(x + 2h)] = \prod_{p \le z}\left(1 - \frac{S_p(N, 2h)}{p}\right) + O\!\left(\frac{P(z)}{N}\right),
   $$
   其中 $\rho_N(z) := \prod_{p \le z,\, p \mid N}(1 - \frac{1}{p})\prod_{p \le z,\, p \nmid N}(1 - \frac{2}{p})$ 且 $S_p(N, 2h) := \#\{0, N, -2h, N - 2h \bmod p\} \in \{1, 2, 3, 4\}$。对于连续进位余量 $\mathcal C_N(x)$，一切合数对满足 $\mathcal C_N(x) = 0$，而 $(\sqrt N, N - \sqrt N)$ 内每一哥德巴赫素数对均满足 $\mathcal C_N(x) \ge \frac{1}{p_{\max}(\sqrt N)} \ge \frac{1}{\sqrt N}$。$\square$

---

### 2.3 定理 L2.3（Tier 0）与严格隔离的条件注记 L2.3* —— $w_-$ 奇偶盲区与零表示反例

**定理 L2.3（Tier 0 —— 无条件 $w_-$ 逐点湮灭、乘积空间/$N$-平均存活率与 `A_del` 反例）。**
1. *（精确 $w_-$ 逐点湮灭）：* 对一切 $x \in (\sqrt N, N - \sqrt N)$，恒有 $\mathcal W_N(x)\, w_-(x, N - x) \equiv 0$（因 $\mathcal W_N(x) = 1 \implies x, N - x \in \mathbb P \implies \lambda(x)\lambda(N - x) = +1 \implies w_- = 0$）。
2. *（区分 $\max \mathcal W_N \ge 1$ 与 $\max \mathcal W_N = 0$ 的三项无条件障碍）：*
   - *精确 $L^p$ 坍塌：* 对完整示性函数 $\mathcal W_N(x)$，全部 $L^p$ 矩（$0 < p < \infty$）均恒等于均值 $r_I(N)/J$，不存在任何 $L^\infty$ 相对 $L^p$ 的放大效应。
   - *无条件独立乘积空间 / $N$-平均 Buchstab–Dickman 存活率：* 在独立乘积对 $(x, y) \in I^2$（等价于对全部移位 $N \in (2N/3, 4N/3)$ 取平均）上，直接应用 [SV-97](../20261226-mars102574-max-V9超半分布与CoreI全K锐度及ASDA四象限奇偶分解/README.md) 定理 H3.1 的 Tier 0 一维带号 Buchstab 恒等式 $\omega_\lambda(v) = -\rho(v - 1)/v$，立得 $z = N^{1/v}$（$v > 2$）处的**无条件**存活比：
     $$
     \frac{\mathbb E_{x, y \in I}\bigl[w_-(x, y)\,\mathbf 1_{P^-(x y) > N^{1/v}}\bigr]}{\mathbb E_{x, y \in I}\bigl[\mathbf 1_{P^-(x y) > N^{1/v}}\bigr]}
     \;\sim\; 1 - \left(\frac{\rho(v - 1)}{v\,\omega(v)}\right)^2
     \;=\; \begin{cases}
       0.8210\ldots & (v = 2.5,\; z = N^{0.4}),\\
       0.9672\ldots & (v = 3,\; z = N^{1/3}),\\
       0.99953\ldots & (v = 4,\; z = N^{1/4}),\\
       1 - O(v^{-2v}) & (v \to \infty,\; z = N^{o(1)})
     \end{cases}
     $$
     （$v = 2.5, 3, 4$ 三个常数均在 [verify.py](verify.py) Suite L2 经 Simpson 数值求积精确认证）。
   - *无条件 [IP-36](../../obstructions/20261225-nap-暗物质谱显微镜与普适删点下界及14敌手极小杀灭集.md) 删端零表示反例 $A_{\mathrm{del}}$：* 从 $N$ 的每一组哥德巴赫素数对中删去较大端素数，由二维 Selberg 上筛至多删去 $O(\frac{\mathfrak S(N) N}{L^2}) = O(\frac{\mathfrak S(N)}{L})\pi(N)$ 个素数，即得 $r_{A_{\mathrm{del}}}(N) = 0$，同时一切固定模或固定 $z \le N^{o(1)}$ 素数统计量仅偏移 $O(\frac{\mathfrak S(N)}{L^2}) = o(1)$。$\square$

> **严格隔离的条件注记 L2.3*（固定偶数 $N$ 下的 Hardy–Littlewood + 两点 Chowla 猜想 —— 与 Tier 0 绝对分离）：**
> 对**固定**偶数 $N \to \infty$，建立 $\mathbb E_I[w_- \mathcal W_N^{(z)}] / \mathbb E_I[\mathcal W_N^{(z)}] \sim 1 - (\frac{\rho(v - 1)}{v\omega(v)})^2$（或证明 $w_-$ 在 $d_1 \mid x,\, d_2 \mid (N - x)$ 的 Type I 级数上 $100\%$ 匹配 $1$）必须依赖尚未证明的**两点移位 Liouville（Chowla）+ 粗糙对 Hardy–Littlewood 猜想**（即便在 $z = 1$ 处，$\mathbb E_I[w_-] \sim 1$ 本身即等价于两点 Chowla 猜想！）。在此条件下，一个满足 $\max \mathcal W_N^{(w_-)} = 0$ 的固定 $N$ 奇偶替身在 $z = N^{1/4}$ 处仍保留 $> 99.95\%$ 的 $\mathcal W_N^{(z)}$ 质量，并在水平 $d_1 d_2 \le N^{1-\varepsilon}$ 上 $100\%$ 复现全部 Type I 短除数统计量——下方 $N = 30030$ 实测对此给出强数值呼应。

**有限数值核验表（[verify.py](verify.py) Suite L2 —— 中心窗 $I = (N/3, 2N/3)$）：**

| $N$（$N \bmod 6$） | $J = |I|$ | 命中数 $r_I(N)$ | $\mu_I(\mathcal W_N)$ | $\frac{\mathbb E|\Delta_2 \mathcal W_N|^2}{\operatorname{Var}_I}$ | 跨步 $2$ 命中 | $\sum \mathcal W_N w_-$ | $\min_{\mathcal W_N = 1}\mathcal C_N(x)$ 与 $1/\lfloor\sqrt N\rfloor$ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| $60$ ($0$) | $19$ | $4$ | `0.21053` | `2.1235` | $1$ | **$0$** | `0.1429` ($= 1/7$) |
| $61$（奇） | $20$ | $0$ | `0.00000` | — | $0$ | **$0$** | — |
| $100$ ($4, 3\nmid N$) | $33$ | $4$ | `0.12121` | `2.4227` | **$0$**（模 3！） | **$0$** | `0.2000` ($\ge 1/10$) |
| $210$ ($0$) | $69$ | $14$ | `0.20290` | `1.6611` | $4$ | **$0$** | `0.0769` ($= 1/13$) |
| $211$（奇） | $70$ | $0$ | `0.00000` | — | $0$ | **$0$** | — |
| $2310$ ($0$) | $769$ | $68$ | `0.08843` | `1.8115` | $12$ | **$0$** | `0.0213` ($= 1/47$) |
| $2311$（奇） | $770$ | $0$ | `0.00000` | — | $0$ | **$0$** | — |
| $30030$ ($0$) | $10009$ | $552$ | `0.05515` | `1.9484` | $44$ | **$0$** | `0.0058` ($= 1/173$) |
| $30031$（奇） | $10010$ | $0$ | `0.00000` | — | $0$ | **$0$** | — |

在 $N = 30030$ 处，截断 $\mathcal W_{30030}^{(z)}$ 在 $w_-$ 下的存活率按 $z$ 递增依次为 **`97.92%`**（$z = 13$）$\to$ **`86.09%`**（$z = 31$）$\to$ **`56.71%`**（$z = 71$）$\to$ **`0.00%`**（$z = 173 = \lfloor\sqrt{30030}\rfloor$），且 $H = 1$ 精确 Bayes 查表仅得 $R^2_{\mathrm{Bayes}} < 0.015$。

---

## 3. 目标 L3 —— 互素素数阶乘梳 $(\mathbb R / Q \mathbb Z, \mathcal G_Q^\star)$ 锐最小度数与 Kloosterman 谱障碍

设偶数 $N \ge 4$，$P_N = \prod_{p \le \sqrt N} p = P_N^{\mathrm{div}} Q_N$，$Q_N = \prod_{p \le \sqrt N,\, p \nmid N} p$，当 $Q_N > 1$ 时记 $q_1(N) := \min\{p \mid Q_N\}$。本节**严格区分环面 $\mathbb R / M\mathbb Z$ 上的两套坐标系**（须注意乘以 $\overline N \pmod{Q_N}$ 一般**不保持**环面三角多项式度数或安全岛几何！）：
- **物理 $x$-坐标（$M \in \{Q_N, P_N\}$）：**
  $\mathcal S_M^{\mathrm{phys}}(N) := \{x \in \mathbb Z / M\mathbb Z : \gcd(x(N - x), M) = 1\}$，$\mathcal F_M^{\mathrm{phys}}(N) := (\mathbb Z / M\mathbb Z) \setminus \mathcal S_M^{\mathrm{phys}}(N)$；挖心互素梳 $\mathcal F_{Q_N}^{\star,\mathrm{phys}} := \mathcal F_{Q_N}^{\mathrm{phys}}(N) \cup \{N/2 \bmod Q_N\}$。
- **正规化反跖 $u$-坐标（$M = Q_N$，对齐 `origin/main@a1f9df0` `W27-R2`，$u \equiv (x - N/2)\overline N \pmod{Q_N}$）：**
  $\mathcal F_{Q_N}^{\mathrm{ant}} := \{u \in \mathbb Z / Q_N\mathbb Z : \exists\, p \mid Q_N,\; u \equiv \frac{p \pm 1}{2} \pmod p\}$（等价于取 $N_{\mathrm{eff}} = 1$ 的物理坐标），$\mathcal S_{Q_N}^{\mathrm{ant}} := (\mathbb Z / Q_N\mathbb Z) \setminus \mathcal F_{Q_N}^{\mathrm{ant}}$；挖心集 $\mathcal F_{Q_N}^{\star,\mathrm{ant}} := \mathcal F_{Q_N}^{\mathrm{ant}} \cup \{0\}$。

在**任一**坐标系下（禁集 $\mathcal F \subset \mathbb Z / M\mathbb Z$，安全集 $\mathcal S = (\mathbb Z / M\mathbb Z) \setminus \mathcal F$），将连续开梳 $\mathcal G \subset \mathbb R / M\mathbb Z$ **精确定义为闭禁格的补集**（等价于闭安全格并集的内部，从而相邻安全整数自动拼合成连通开安全岛！）：
$$
\mathcal G \;:=\; (\mathbb R / M\mathbb Z) \setminus \bigcup_{y \in \mathcal F} \left[y - \frac{1}{2},\; y + \frac{1}{2}\right]
\;=\; \operatorname{int}\!\left(\bigcup_{x \in \mathcal S} \left[x - \frac{1}{2},\; x + \frac{1}{2}\right]\right).
$$
定义 $\mathbb R / M\mathbb Z$ 上的离散与连续最小 Cohn–Elkies 三角度数：
$$
D_{\min}^{\mathrm{disc}}(M, \mathcal S) := \min\!\left\{D \ge 1 : \exists\, \psi(t) = \sum_{|k| \le D} \widehat\psi(k) e\!\left(\frac{k t}{M}\right),\; \widehat\psi(0) > 0,\; \psi\big|_{\mathcal F} \le 0\right\},
$$
而 $D_{\min}^{\mathrm{cont}}(M, \mathcal G)$ 则要求更强条件 $\psi\big|_{\mathcal G^c} \le 0$（于整个闭补集 $\mathcal G^c = \bigcup_{y \in \mathcal F}[y - \frac{1}{2}, y + \frac{1}{2}]$ 上非正）。

### 3.1 定理 L3.1 —— 精确双边最小度数律、全偶奇数 Bertrand 门槛 $N \ge 332$、Vaaler 15 次构造与 Jacobsthal 链接

**定理 L3.1（Tier 0 —— $\mathcal G_{Q_N}^\star$ 与 $\mathcal G_{P_N}^\star$ 上的锐最小带限度数）。**
1. *（精确 Farkas 0–1 二分律与单陪集下界 —— 对 $x$- 与 $u$-坐标同时成立）：* 由 Farkas 引理，$D < D_{\min}^{\mathrm{disc}}(M, \mathcal S)$ 当且仅当存在支于 $\mathcal F$ 的概率测度 $\nu = \sum_{y \in \mathcal F} w_y \delta_y$（$w_y \ge 0$，$\sum w_y = 1$）满足 $\widehat\nu(k) = 0$（$\forall\, 1 \le k \le D$），此时对一切 $\le D$ 次多项式恒有 $\max_{y \in \mathcal F} \psi(y) \ge \widehat\psi(0)$。取 $\nu$ 为单一禁陪集 $a + p_{\min}\mathbb Z / M\mathbb Z \subseteq \mathcal F$ 上的均匀测度，立得
   $$
   D_{\min}^{\mathrm{cont}}(M, \mathcal G) \;\ge\; D_{\min}^{\mathrm{disc}}(M, \mathcal S) \;\ge\; \frac{M}{p_{\min}(M)}.
   $$
   - 在互素梳 $(\mathbb R / Q_N\mathbb Z, \mathcal G_{Q_N}^\star)$（无论 $x$- 或 $u$-坐标）上：**$D_{\min}^{\mathrm{cont}}(Q_N, \mathcal G_{Q_N}^\star) \ge D_{\min}^{\mathrm{disc}}(Q_N, \mathcal S_{Q_N}^\star) \ge \frac{Q_N}{q_1(N)}$**；
   - 在全素数阶乘梳 $(\mathbb R / P_N\mathbb Z, \mathcal G_{P_N}^\star)$ 上：$p_{\min} = 2$ 给出 $D_{\min}^{\mathrm{disc}}(P_N, \mathcal S_{P_N}) \ge \frac{P_N}{2}$。
2. *（精确连续半整数求积恒等式与反跖加倍）：*
   - 每当最长安全连段满足 $L_{\max}(\mathcal S) = 1$（这对**一切偶数 $N$ 的全素数阶乘梳 $\mathcal G_{P_N}^\star$** 因 $2 \mid P_N$ 恒成立，且对**一切 $3 \nmid N$ 的互素梳 $\mathcal G_{Q_N}^\star$** 因 $3 \mid Q_N$ 恒成立！），每一孤立安全整数两侧均紧贴闭禁格 $[y - \frac{1}{2}, y + \frac{1}{2}]$，故**全部半整数** $\frac{1}{2} + \mathbb Z / M\mathbb Z \subseteq \mathcal G^c$。该半整数格上的均匀求积消去全部 $1 \le |k| < M$，而 $D = M$ 处的 Vaaler 下包络满足 $\widehat\psi(0) = \frac{1}{M} - \frac{1}{M + 1} > 0$，给出**精确恒等式**：
     $$
     L_{\max}(\mathcal S) = 1 \;\Longrightarrow\; \mathbf{D_{\min}^{\mathrm{cont}}(M, \mathcal G) = M}.
     $$
   - 在物理 $x$-坐标下，只要 $N \equiv \frac{q_1 \pm 1}{2} \pmod{q_1}$，则 $0$ 与 $q_1/2 \pmod{q_1}$ 均落于 $\mathcal G_{Q_N}^c$，故 $\frac{q_1}{2}\mathbb Z / Q_N\mathbb Z \subseteq \mathcal G_{Q_N}^c$ 上的均匀求积将连续下界精确翻倍至 **$D_{\min}^{\mathrm{cont}}(Q_N, \mathcal G_{Q_N}^{\star,\mathrm{phys}}) \ge \frac{2 Q_N}{q_1(N)}$**。
3. *（精确 CRT 安全岛夹逼、挖心安全岛完备证明与 Vaaler 匹配上界）：*
   对任意奇无平方因子 $Q_N > 1$（$q_1 = p_{\min}(Q_N)$），模 $p \mid Q_N$ 的两个禁剩余类将 $\mathbb Z / p\mathbb Z$ 剖分为两段弧，其中较长弧长 $\ge \frac{p - 1}{2} \ge \frac{q_1 - 1}{2}$；由 CRT 得物理 $x$-坐标下安全岛宽度满足 $\frac{q_1(N) - 1}{2} \le L_{\max}^{\mathrm{phys}}(N, Q_N) \le q_1(N) - 2$（在 $u$-坐标下区间 $[-\frac{q_1 - 3}{2}, \frac{q_1 - 3}{2}]$ 精确取到 $L_{\max}^{\mathrm{ant}} = q_1(N) - 2$）。
   - *哥德巴赫互素阶乘 $Q_N$ 的挖心安全岛 $L_{\max}^\star$ 证明：*
     1. 当 $\omega(Q_N) \ge 2$（存在 $q_1 < q_2 \mid Q_N$）：模 $q_2$ 的较长安全弧长 $\ge \frac{q_2 - 1}{2} \ge \frac{q_1 - 1}{2} + 1$。将 CRT 起点模 $q_2$ 平移 $+1$，即在 $\mathbb Z / Q_N\mathbb Z$ 中造出**两个互不相交的**长度为 $\frac{q_1 - 1}{2}$ 的安全岛；单个被挖去的中心点至多击中其一，故必保持 **$L_{\max}^\star \ge \frac{q_1 - 1}{2}$**！
     2. 当 $\omega(Q_N) = 1$：除 $q_1$ 外一切 $\le \sqrt N$ 的素数皆整除 $N$，迫使 $P(\lfloor\sqrt N\rfloor) \le q_1 N$，这仅可能发生于 $q_1 \in \{3, 5, 7\}$（Suite L3 穷举确认：满足 $\omega(Q_N) = 1$ 的最大偶数为 $N = 120, Q_{120} = 7$；对照：在非哥德巴赫抽象单素数梳 $Q = 11, N = 8$ 上挖去 $x = 4$ 仅剩 $L_{\max}^\star = 3 < \frac{11 - 3}{2}$！）。对 $q_1 \in \{5, 7\}$ 逐一核验奇弧长 $L \in \{1, 3, 5\}$ 得 $L_{\max}^\star \ge \frac{q_1 - 3}{2} \ge 1$。
   - 在宽度 $\Delta = L_{\max}^\star$ 的单座开安全岛上构造 $D$ 次 Beurling–Selberg–Vaaler 下包络（$\widehat\psi(0) = \frac{\Delta}{Q_N} - \frac{1}{D + 1} > 0 \iff D \ge \lfloor Q_N / \Delta \rfloor$），立得**精确双边度数律**：
     $$
     \frac{Q_N}{q_1(N)} \;\le\; D_{\min}^{\mathrm{disc}}(Q_N, \mathcal S_{Q_N}^\star) \;\le\; D_{\min}^{\mathrm{cont}}(Q_N, \mathcal G_{Q_N}^\star) \;\le\; \left\lfloor\frac{2 Q_N}{q_1(N) - 1}\right\rfloor \qquad (\forall\, \omega(Q_N) \ge 2)
     $$
     （且 $\omega(Q_N) = 1, q_1 \in \{5, 7\}$ 时上界为 $\frac{2 Q_N}{q_1 - 3} + 1$）。
   - **锐 $o(Q_N)$ 二分律：** $(\mathbb R / Q_N\mathbb Z, \mathcal G_{Q_N}^\star)$ 上存在 $o(Q_N)$ 次 Cohn–Elkies 多项式**当且仅当 $q_1(N) \to \infty$**（例如素数阶乘 $N = P_r\#$ 上 $q_1(N) \sim \log N$，给出 $D_{\min}^\star / Q_N \asymp 1/\log N$）。对任何缺固定奇素因子 $p_0$ 的偶数 $N$，恒有 $D_{\min}^\star(N, Q_N) \ge Q_N / p_0 = \Omega(Q_N)$。
   - **$N = 210, Q = 143$ 上较 `W27-R2` 优 $13.6\times$ 的显式 Vaaler 15 次构造（双坐标系同时认证）：**
     因 $\lfloor 143 / 9 \rfloor = 15$ 已满足 $\frac{9}{143} - \frac{1}{16} = \frac{1}{2288} \approx 0.000437 > 0$，显式 **15 次** Vaaler 多项式满足 $\widehat\psi(0) = \frac{1}{2288} > 0$ 且全闭补集上 $\max_{\text{out}} \psi = -4.78 \times 10^{-7} < 0$（16 次给出 $\widehat\psi(0) = \frac{10}{2431}$，$\max_{\text{out}} = -4.17 \times 10^{-5} < 0$），同时适用于：
     * **$u$-坐标（直接较 `W27-R2` 同坐标 204 次 Jackson 优 $13.6\times$）：** 未挖心岛 $(-4.5, 4.5)$ 及挖去 $u = 0$ 后的安全岛 $(72.5, 81.5)$；
     * **物理 $x$-坐标：** 挖去 $x = 105 = N/2$ 后的安全岛 $(67.5, 76.5)$（整数 $68, \dots, 76$）。
     故两套坐标系下均有 **$D_{\min}^{\mathrm{cont}}(143, \mathcal G_{143}^\star) \in [13, 15]$**！
4. *（彻底终结 `W27-R2` —— 纯 Bertrand 强归纳证明全偶数门槛 $N \ge 332$，严格覆盖全部偶数与奇数 $x \ge 74$）：*
   **对一切偶数 $N \ge 332$，$(\mathbb R / Q_N\mathbb Z, \mathcal G_{Q_N}^\star)$ 上（无论 $x$- 或 $u$-坐标）不存在任何 $< N$ 次的 Cohn–Elkies 三角多项式：**
   $$
   \forall\,\text{偶数 } N \ge 332:\qquad
   D_{\min}^{\mathrm{cont}}(N, \mathcal G_{Q_N}^\star) \;\ge\; D_{\min}^{\mathrm{disc}}(N, \mathcal S_{Q_N}^\star) \;\ge\; \frac{Q_N}{q_1(N)} \;\ge\; N
   $$
   （渐近增长 $\ge \exp((1 - o(1))\sqrt N) \gg N^A$ 对一切 $A > 0$ 成立！）。全部自然数中的最大偶数例外精确为 **$N = 330$**（$Q_{330} = 7\cdot 13\cdot 17 = 1547$，$Q_{330}/7 = 221 < 330$）。对全素数阶乘梳 $\mathcal G_{P_N}^\star$，$P_N / 2 \ge N$ 对一切偶数 $N \ge 122$ 成立（最大例外 $N = 120$）。
   *100% 初等证明（零素数定理）：* 记 $P(x) := \prod_{p \le x} p$。对 $x \in [37, 73]$，直接算术给出 $P(x) \ge P(37) = 7{,}420{,}738{,}134{,}810 \ge 32 \cdot 73^5 \ge 32 x^5$。现对**一切整数 $x \ge 74$**（同时涵盖偶数与奇数！）作强归纳：取 $m := \lfloor x / 2 \rfloor \ge 37$，于是 $\frac{x}{m} \le 2 + \frac{1}{m} \le 2 + \frac{1}{37}$。由 Bertrand 假设，区间 $(m, 2m] \subset (m, x]$ 内必存在素数 $p$，其满足
   $$
   p \;\ge\; m + 1 \;\ge\; 38 \;>\; \left(2 + \frac{1}{37}\right)^5 \approx 34.222 \;\ge\; \left(\frac{x}{m}\right)^5
   $$
   （精确 `Fraction` 不等式已在 Suite L3 断言通过）。从而 $P(x) \ge p\, P(m) > (x/m)^5 \cdot 32 m^5 = 32 x^5$，闭合对全部整数 $x \ge 37$ 的强归纳。因 $x > 1$ 时 $2x > x + 1$，故 $P(x) \ge 32 x^5 > (x + 1)^5$（$\forall\, x \ge 37$）。于是对一切偶数 $N \ge 37^2 = 1369$，令 $x = \lfloor \sqrt N \rfloor \ge 37$，则 $P_N^{\mathrm{div}} \le N < (x + 1)^2$（迫使 $Q_N > 1$！）且 $q_1(N) \le \sqrt N < x + 1$，立即得出
   $$
   \frac{Q_N}{q_1(N)} \;=\; \frac{P(x)}{P_N^{\mathrm{div}}\, q_1(N)} \;>\; \frac{(x + 1)^5}{(x + 1)^3} \;=\; (x + 1)^2 \;>\; N.
   $$
   再由 Suite L3 穷举核验全部偶数 $N \in [332, 1368]$，证毕！
5. *（与 Jacobsthal 函数 $j(Q_N)$ 的对偶联系）：*
   对于**互补**问题（$\widehat\phi(0) > 0$ 且 $\phi \le 0$ 于 $\mathcal S_{Q_N}$ 上，用于认证无哥德巴赫对空隙），最长连续禁段为二剩余类哥德巴赫 Jacobsthal 函数 $j_2^{\mathrm{gap}}(Q_N; N) \ge j(Q_N) - 1$，其中经典 Jacobsthal 界满足 $j(P(x)) \ll \omega^2 (\log \omega)^2$（Iwaniec 1978）与 $j(P(x)) \gg \frac{x \log x \log_3 x}{\log_2 x}$（Ford–Green–Konyagin–Maynard–Tao 2018），给出互补最小度数 $D_{\min}^{\mathrm{comp}}(N, Q_N) \le \lfloor Q_N / (j(Q_N) - 1) \rfloor$。$\square$

**12 组精确原对偶 LP 最小度数证书表（[verify.py](verify.py) Suite L3 —— 全部收敛且独立核验显式原始多项式与显式对偶概率测度）：**

| 梳 $(M, N)$ 与坐标系 | $p_{\min}$ | $M / p_{\min}$ | 最大禁隙 | 精确 $D_{\min}^{\mathrm{disc}}$ | 精确 $D_{\min}^{\mathrm{cont}}$ |
| :--- | ---: | ---: | ---: | ---: | :--- |
| $N = 30$, 全 $P_{30} = 30$ (`x-coord`) | $2$ | $15$ | $2$ | **$15$** | **$30$**（$= M$，精确！） |
| $N = 60$, $Q = 7$ (`x-coord`, 未挖 / 挖 $x = 30$) | $7$ | $1$ | $4$ / $3$ | **$1$ / $2$** | $\le 2$ / $\le 4$ |
| $Q = 15 = 3\cdot 5$, $N = 2$ (`x-coord`) | $3$ | $5$ | $2$ | **$5$** | **$15$**（$= M$，精确！） |
| $Q = 35 = 5\cdot 7$, $N = 6$ (`x-coord`) | $5$ | $7$ | $4$ | **$7$** | $\in [7, 12]$ |
| $Q = 77 = 7\cdot 11$, $N = 30$ (`x-coord`) | $7$ | $11$ | $5$ | **$11$** | $\in [11, 20]$ |
| $Q = 105 = 3\cdot 5\cdot 7$, $N_{\mathrm{eff}} = 1$ (`u-coord`, 未挖 / 挖 $u = 0$) | $3$ | $35$ | $2$ | **$35$ / $36$** | **$105$**（$= M$，精确！） |
| **$N = 210$, $Q = 143$ (`x-coord`, 未挖与挖 $x = 105$)** | $11$ | $13$ | $10$ | **$13$** | **$\in [13, 15]$**（Vaaler 15 次！） |
| **$N = 210$, $Q = 143$ (`u-coord`, 未挖与挖 $u = 0$)** | $11$ | $13$ | $10$ | **$13$** | **$\in [13, 15]$**（Vaaler 15 次！） |

---

### 3.2 定理 L3.2 —— 精确 DFT–Kloosterman 转移、$L^1/L^2$ 谱爆炸与 $w_-$ 过渡壳守恒律

设 $Q = Q_N = \prod_{p \le \sqrt N,\, p \nmid N} p$ 为与 $N$ 互素的奇数，并定义互素奇异因子 $\mathfrak S_{\mathrm{cop}}(N) := \prod_{p \mid N,\, p > 2} \frac{p}{p - 2} \ll (\log\log N)^2$。对任意 $D \mid Q$ 与 $s \in \mathbb Z$，定义 Kloosterman 互反和 $\mathcal K_D(-s; N) := \sum_{d_1 d_2 = D} e(-\frac{s N\,\overline{d_1}^{(d_2)}}{d_2}) = \prod_{p \mid D}(1 + e(-\frac{u_p(s)}{p}))$，其中 $u_p(s) \equiv s N \overline{(D / p)} \pmod p$。

**定理 L3.2（Tier 0 —— 精确 Fourier–Kloosterman 转移、闭式 $L^1$/$L^2$ 范数与壳母函数）。**
1. *（精确 DFT–Kloosterman 转移恒等式）：* 对一切频率 $k \in \mathbb Z / Q\mathbb Z$，令 $D = Q / \gcd(k, Q) \mid Q$ 与 $s = k / \gcd(k, Q)$（$\gcd(s, D) = 1$），则 $\mathbb Z / Q\mathbb Z$ 上互素梳示性函数 $\mathbf 1_{\mathcal S_Q}$ 的精确离散 Fourier 系数为
   $$
   \widehat{\mathbf 1_{\mathcal S_Q}}\!\left(\frac{s}{D}\right)
   \;:=\; \frac{1}{Q}\sum_{x \bmod Q} \mathbf 1_{\mathcal S_Q}(x)\, e\!\left(-\frac{s x}{D}\right)
   \;=\; \frac{\mu(D)}{D}\left(\prod_{p \mid (Q / D)} \frac{p - 2}{p}\right) \mathcal K_D(-s; N).
   $$
   （在 [verify.py](verify.py) Suite L3 中对 $Q \in \{7, 143, 1547\}$ 全部频率验证误差 $< 10^{-11}$，将 `origin/main@a1f9df0` `SV-91` Module D 的单频恒等式推广至整个环面全谱！）
2. *（精确闭式 $L^2$ Parseval 对照 $L^1$ Wiener 指数爆炸 —— 含素数阶乘一致成立）：*
   对每个奇素数 $p$，精确三角求和给出 $\sum_{u=1}^{p-1}|1 + e(-u/p)|^2 = 2(p - 2)$ 与 $\sum_{u=1}^{p-1}|1 + e(-u/p)| = 4\sum_{u=1}^{(p-1)/2}\cos(\frac{\pi u}{p}) = \frac{2}{\sin(\pi/(2p))} - 2 = \frac{4}{\pi}p - 2 + O(p^{-1})$。对 $p \mid Q$ 连乘即得**精确闭式 $L^2$ 与 $L^1$ 谱范数**：
   $$
   \bigl\|\widehat{\mathbf 1_{\mathcal S_Q}}\bigr\|_{\ell^2(\mathbb Z/Q\mathbb Z)}^2
   \;=\; \prod_{p \mid Q} \frac{p - 2}{p}
   \;\asymp\; \frac{\mathfrak S_{\mathrm{cop}}(N)}{\log^2 N} \;\ll\; \frac{(\log\log N)^2}{\log^2 N} \to 0,
   $$
   $$
   \bigl\|\widehat{\mathbf 1_{\mathcal S_Q}}\bigr\|_{\ell^1(\mathbb Z/Q\mathbb Z)}
   \;=\; \prod_{p \mid Q}\!\left(1 + \frac{2}{p\sin(\frac{\pi}{2p})} - \frac{4}{p}\right)
   \;=\; \exp\!\left(\bigl(2\log(1 + 4/\pi) + o(1)\bigr)\frac{\sqrt N}{\log N}\right)
   \qquad \bigl(2\log(1 + 4/\pi) \approx 1.6424\bigr).
   $$
   进一步，落在壳层 $\omega(D) \le 1$ 内的 $L^2$ 能量占比为
   $$
   \frac{E_0 + E_1}{|\mathcal S_Q|/Q}
   \;=\; \left(\prod_{p \mid Q} \frac{p - 2}{p}\right)\left(1 + \sum_{p \mid Q} \frac{2}{p - 2}\right)
   \;\asymp\; \frac{\mathfrak S_{\mathrm{cop}}(N)\,\log\log N}{\log^2 N}
   \;=\; O\!\left(\frac{(\log\log N)^3}{\log^2 N}\right) \to 0
   $$
   （对**全部偶数 $N$ 一致成立**，包括素数阶乘 $N = P_k\#$，其上 $\mathfrak S_{\mathrm{cop}}(N) \asymp (\log\log N)^2$！）。由此，$100\% - O(\frac{(\log\log N)^3}{\log^2 N})$ 的 $L^2$ 能量与 $100\% - e^{-\Omega(\sqrt N/\log N)}$ 的 $L^1$ 质量均位于过渡壳 $\omega(D) \ge 2$！
3. *（精确 $O(N\cdot\omega(Q))$ 壳母函数与精确 $w_-$ 守恒律）：*
   对 $\mu_N^{\mathrm{cop}} = \{x \in (\sqrt N, N - \sqrt N) : \gcd(x, N) = 1\}$ 上任意权 $w(x, N - x)$，按 $r = \omega(D)$ 分解 $\langle \mathbf 1_{\mathcal S_Q}, \mu_N^{(w)} \rangle = \sum_{r=0}^{\omega(Q)} \mathrm{Shell}_r(w)$ 满足**精确 1 行母函数恒等式**（利用 $p \mid x(N - x)$ 时 $\frac{2 - p}{p - 2} \equiv -1$！）：
   $$
   \sum_{r = 0}^{\omega(Q)} \mathrm{Shell}_r(w)\, z^r
   \;=\; \left(\prod_{p \mid Q}\frac{p - 2}{p}\right)
   \sum_{x \in \mu_N^{\mathrm{cop}}} w(x, N - x)\,(1 - z)^{k_Q(x)}
   \prod_{\substack{p \mid Q \\ p \nmid x(N - x)}} \left(1 + \frac{2}{p - 2} z\right),
   $$
   其中 $k_Q(x) := \#\{p \mid Q : p \mid x(N - x)\}$。令 $z = 1$ 得 $(1 - 1)^{k_Q(x)} = \mathbf 1_{\mathcal S_Q}(x)$，从而对 $w_- = 1 - \lambda \otimes \lambda$ 精确满足守恒律
   $$
   \mathrm{Shell}_0(w_-) + \mathrm{Shell}_1(w_-) + \mathrm{Trans}_{\ge 2}(w_-) \;\equiv\; 0.
   $$
   无论是 $L^1$ Wiener 范数（$\exp(1.6424 \sqrt N / \log N)$），还是 Montgomery–Vaughan 加性大筛 $L^2$ 包络（一旦在 $\omega(D) = 2$ 处出现 $D = p_1 p_2 > \sqrt N$ 即爆炸至 $\gg N/\log N$），均彻底淹没主项 $\mathrm{Shell}_0 \asymp N/\log^2 N$。$\square$

> **严格隔离的条件注记 L3.2*（两点 Chowla 猜想下的过渡壳 $100\%$ 聚集）：** 在两点移位 Liouville（Chowla）猜想给出 $\mathrm{Shell}_1(w_-)$ 抵消的条件下，$\mathrm{Shell}_1(w_-)/\mathrm{Shell}_0(w_-) \to 0$，迫使 **$\mathrm{Trans}_{\ge 2}(w_-)/\mathrm{Shell}_0(w_-) \to -1$**（$100\%$ 奇偶对消集中于 $\omega(D) \ge 2$ 的 Kloosterman 过渡壳），与下方 $N \le 30030$ 的实测数据（`-83.48%`）高度一致。

**全互素梳 Kloosterman 对偶精确壳分解表（[verify.py](verify.py) Suite L3 —— 即使在 $Q_{30030} \approx 2.66 \times 10^{63}$ 处亦精确验至 $\mathrm{Shell}_2$）：**

| $N$（$\omega(Q)$） | 权 $w$ | 精确左端 | $\mathrm{Shell}_0$ | $\mathrm{Shell}_1$ | $\mathrm{Shell}_2$ | $\mathrm{Trans}_{\ge 2}$ | $\mathrm{Trans}_{\ge 2} / \mathrm{Shell}_0$ |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| $210$ ($2$) | $w = 1$ / $w_-$ | $34$ / **$0$** | $+29.08$ / $+11.08$ | $+3.40$ / $-12.22$ | $+1.52$ / $+1.15$ | $+1.52$ / $+1.15$ | `+5.24%` / `+10.35%` |
| $330$ ($3$) | $w = 1$ / $w_-$ | $44$ / **$0$** | $+38.40$ / $+27.73$ | $+2.60$ / $-24.38$ | $+2.24$ / $-4.13$ | $+3.00$ / $-3.35$ | `+7.82%` / `-12.07%` |
| $2310$ ($10$) | $w = 1$ / $w_-$ | $214$ / **$0$** | $+199.86$ / $+183.28$ | $-2.27$ / $-108.54$ | $+6.87$ / $-73.80$ | $+16.41$ / $-74.74$ | `+8.21%` / **`-40.78%`** |
| $30030$ ($34$) | $w = 1$ / $w_-$ | $1782$ / **$0$** | $+1748.85$ / $+1683.08$ | $+6.03$ / $-278.00$ | $-23.99$ / $-752.09$ | $+27.12$ / **$-1405.08$** | `+1.55%` / **`-83.48%`** |

*(Suite L3 精确 4 位小数校验：$N=330, w=1: \mathrm{Trans}=+3.0045$；$N=2310, w=1: \mathrm{Shell}_2=+6.8650$；$N=30030, w=1: \mathrm{Trans}=+27.1150$；$N=30030, w_-: \mathrm{Shell}_1=-278.0047$。)*
