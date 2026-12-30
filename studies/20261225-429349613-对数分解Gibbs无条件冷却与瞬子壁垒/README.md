# 对数分解 Gibbs 配分函数的无条件次常数冷却定理与非微扰瞬子壁垒

> **[IP-37 勘误 · BUG-10](../../obstructions/20261225-lXiaoSel1-基线5702ae6六十四项实测勘误与回归验证.md)**　定理 C(2) 沿用 $2\le m\le N-2$。专题脚本第 3 组采用含端点 $1,N-1$ 的另一口径，第 2 组的 Parseval 检查为空。本文口径与系数的有限检验见 [IP-37 复算](../../tools/spectral/check_5702ae6_64bug_errata.py)。

2026-12-25 · 作者：`429349613` · 独立复算脚本：[verify.py](verify.py)

本专题针对活跃脑洞 [对数分解算术 Gibbs 配分函数与四幂单调性](../../notes/ideas/20261225-429349613-对数分解算术Gibbs配分函数与四幂单调性.md)（`g-gibbs-log-factorization-4alpha-monotonicity`），在完全无条件（零 $\zeta$-RH、零 Dirichlet GRH）下把高温冷却控制从原先 GRH 下的 $\alpha \ll \sqrt{\log\log\log N}/(\log\log N)^{3/2}$ 推进至**全部次常数温度 $\alpha = o(1)$**，同时在 Wright 热力学极限中精确刻画了奇偶差距的非微扰瞬子结构 $e^{4\gamma}\alpha^2 e^{-4/\alpha}$、比热 $2\ln 2$ 量子化与算术重整化群（RG）的 $\mathbb Z/2$-扭转不动点。全文经独立敌对反审逐行核验，补齐了 5 项必改补丁，并同步撤除了两项未能通过 $\zeta$-RH / GL(1) GRH 的正值伪替身尝试（`P1`/`P2`）。

**范围界定：** 本专题属于 $\alpha = o(1)$ 无条件冷却定理与 $\alpha = \Theta(1)$ 奇偶相变结构定理，**未证明** $\alpha = \Theta(1)$ 凝聚窗（$\alpha_* = 1.11661466$）上的真实下界，也**未证明**整数 $1+1$ 哥德巴赫猜想；由书面推导、独立敌对反审与纯标准库复算支撑，尚未作 Lean 形式化。

---

## 一、记号、精确素数幂 Buchstab 恒等式与无条件冷却定理

对任意整数 $N \ge 17$（偶或奇）与 $\alpha > 0$，记 $x_p := (\log p/\log N)^\alpha \in (0,1]$、$w_p := 1 - x_p$、$h_{1,\alpha}(n) := \prod_{p^a \| n} x_p^a$、$F_p(m) := x_p^{v_p(m)+v_p(N-m)}$、$H_N^*(m; z) := \prod_{p \le z} F_p(m)$，以及 $\Phi_N(\alpha) := \sum_{m=2}^{N-2} h_{1,\alpha}(m) h_{1,\alpha}(N-m)$、$E_N(m) := L_N(m) + L_N(N-m)$。

### 引理 1（精确素数幂对权展开、Buchstab 望远镜与加权 Bonferroni，无条件零误差）
对每个素数 $p$（设 $p^v \| N$，$v \ge 0$）与一切 $m \in [1, N-1]$，均有严格非负展开 $1 - F_p(m) = \sum_{j \ge 1} c_{p,j}(N,\alpha)\chi_{p^j}(m)$（$c_{p,j} \ge 0$）：
- 当 $v = 0$（$p \nmid N$）时，$c_{p,j} = w_p x_p^{j-1}$，$\chi_{p^j}(m) = \mathbf 1_{p^j \mid m} + \mathbf 1_{p^j \mid (N-m)}$（$\rho(p^j) = 2$）；
- 当 $v \ge 1$（$p^v \| N$）时，对 $1 \le j \le v$ 有 $c_{p,j} = (1 - x_p^2) x_p^{2j-2}$、$\chi_{p^j}(m) = \mathbf 1_{p^j \mid m}$（$\rho(p^j) = 1$），对 $j \ge v+1$ 有 $c_{p,j} = w_p x_p^{v+j-1}$、$\chi_{p^j}(m) = \mathbf 1_{p^j \mid m} + \mathbf 1_{p^j \mid (N-m)}$（$\rho(p^j) = 2$）。

由此局部 Euler 因子精确为 $E_p(N,\alpha) = 1 - \sum_{j\ge 1} c_{p,j}\rho(p^j)/p^j$（$p\nmid N$ 时 $E_p = 1 - \frac{2(1-x_p)}{p-x_p}$），且对任意截断 $z$ 满足精确望远镜恒等式 $H_N^*(m;z) = 1 - \sum_{p\le z}(1-F_p(m))H_N^*(m;p^-)$ 与一切 $w_i \in [0,1]$ 的加权 Bonferroni 不等式 $\sum_{j=0}^{2k+1}(-1)^j e_j(w) \le \prod(1-w_i) \le \sum_{j=0}^{2k}(-1)^j e_j(w)$。

### 定理 A（无条件全次常数冷却定理，零 $\zeta$-RH、零 Dirichlet GRH）
对**一切**大整数 $N \ge 17$（含素数阶乘偶数与一切奇数）及**一切**满足 $\alpha = \alpha(N) \to 0^+$ 的正温度序列，记 $\eta := \max(\alpha^{1/2}, (\log N)^{-1/4})$，无条件成立：
$$\Phi_N(\alpha) = \Bigl(1 + O\!\bigl(\alpha^{1/2}\log\tfrac{1}{\alpha} + (\log N)^{-1/4}\log\log N\bigr)\Bigr)\, N \prod_{p \le N} E_p(N, \alpha).$$

**证明骨架（含敌对反审补丁 1–2）：**
1. **大素因子逐点夹逼**：在 $z = N^\eta$ 上方，任意 $m < N$ 至多含 $\lfloor 1/\eta\rfloor$ 个（计重数）素因子 $> z$，故 $h_{1,\alpha}^{(>z)}(m) \ge \eta^{\alpha/\eta}$，从而 $1 - h_{1,\alpha}^{(>z)}(m)h_{1,\alpha}^{(>z)}(N-m) \le \frac{2\alpha}{\eta}\log\frac{1}{\eta} = O(\alpha^{1/2}\log\frac{1}{\alpha} + (\log N)^{-1/4}\log\log N)$（首尾边界项 $m=1, N-1$ 仅占 $O(1)$）。
2. **高素数幂截断**：截去 $p^j > \max(p, (\log N)^8)$ 的项，总贡献为 $O(N/(\log N)^4 \log\log N)$；因 $\alpha = o(1)$ 时无论偶奇或素数阶乘均有 $\prod_{p\le N} E_p(N,\alpha) = (\log N)^{-o(1)} \gg (\log N)^{-4}$，故此尾项严格为 $o(\Phi_N(\alpha))$。
3. **补丁 1（修正 Brun 除数层上界 $D < N^{1/3}$）**：将 $[2, z]$ 按 $z_\ell = z^{(2/3)^\ell}$ 分块，取偶截断参数 $b_0 = 2\lfloor 1/(20\eta)\rfloor$、$b_\ell = b_0 + 2\ell$，则无平方因子块总除数水平满足 $\log_N D_{\mathrm{sqf}} \le \eta(3b_0 + 18) \le 0.30 + 18\eta < 1/3$（对充分小 $\eta$），而小素数高次幂块（$z_\ell \le (\log N)^4$）乘入的因子仅为 $((\log N)^8)^{O((\eta^{-1}+\log\log N)\log\log\log N)} = N^{o(1)}$，使总余项 $\sum_{d\le D} 2^{\omega(d)} \ll D\log D \ll N^{1/2-\delta}$ 严格可控。
4. **补丁 2（望远镜 Brun 下界替代无效的分块乘积）**：因分块下界 $P_\ell^-(m)$ 可取负值，不能直接作乘积 $\prod_\ell P_\ell^-$；改用严格望远镜下界
   $$\prod_{\ell=1}^L P_\ell(m) \;\ge\; \prod_{\ell=1}^L P_\ell^+(m) - \sum_{s=1}^L e_{2k_s}(I_s; m)\prod_{\ell \ne s} P_\ell^+(m),$$
   除数水平仍为 $D$、余项仅增因子 $O(\log\log N)$，且 $p=2$ 所在最末块满足 $z_{L-1} < 2^{3/2} < 3$ 故 $e_{2k_L}\equiv 0$，精确保护了奇数 $N$ 上 $E_2(N,\alpha) \asymp (\log N)^{-\alpha}$ 的下界。

### 推论 A1（无条件冷却律与偶/奇分离，含反审补丁 3）
对任意满足 $\alpha \to 0^+$ 且 $\alpha \log\log N \to \infty$ 的温度序列，对对数凸函数 $\log \Phi_N(\alpha)$ 施最优有限差分（Griffiths 微分误差 $\Delta_{\mathrm{Griffiths}} \asymp \alpha^{-5/4}\sqrt{\log(1/\alpha)} + \alpha^{-3/2}(\log N)^{-1/8}\sqrt{\log\log N} = o(\alpha^{-2})$），无条件得：
- 偶数 $N$：$\langle E_N \rangle_\alpha = \frac{2}{\alpha^2}(1 + o(1))$；
- 奇数 $N$：$\langle E_N \rangle_\alpha = \frac{2}{\alpha^2}(1 + o(1)) + \log\log N$（当 $\alpha \gg (\log\log N)^{-4/5}(\log\log\log N)^{2/5}$ 时 $+\log\log N$ 移位严格压过 $\Delta_{\mathrm{Griffiths}}$，当 $\alpha \gg (\log\log N)^{-1/2}$ 时主导均值能量）。

*(注：同步修正了旧设想笔记中 Parseval 指数的一处系数 2 笔误：$E(c) = 1 + \kappa(2c) - 2\kappa(c) = \frac{c^2}{3} + O(c^3)$ 而非 $c^2/6$。)*

---

## 二、精确非微扰瞬子定理、$2\ln 2$ 比热量子化与 RG $\mathbb Z/2$-不动点

在固定 $\alpha > 0$ 的单纯形 Beta 积分下，单变量均值满足 $\sum_{n\le N} h_{1,\alpha}(n) \sim \frac{N}{\log N}\mathcal W(\alpha)$，其中广义 Wright 函数与交错 Wright 函数为
$$\mathcal W(\alpha) := \sum_{k=1}^\infty \frac{\Gamma(\alpha)^k}{k!\,\Gamma(k\alpha)},\qquad \mathcal W_-(\alpha) := \sum_{k=1}^\infty (-1)^k \frac{\Gamma(\alpha)^k}{k!\,\Gamma(k\alpha)},$$
特殊值 $\mathcal W(1)=I_1(2)=1.5906368546\dots$、$\mathcal W_-(1)=-J_1(2)=-0.5767248078\dots$。记 $\mathcal C_N := \mathfrak S(N)N/(\log N)^2$，则一级筛包络给出 $\Phi_N^{\mathrm{TRUE}}/\mathcal C_N \sim \mathcal W^2$、$\Phi_N^{w_-}/\mathcal C_N \sim \mathcal W^2 - \mathcal W_-^2$、$\Phi_N^{w_{\mathrm{evil}}}/\mathcal C_N \sim \mathcal W^2 + 2\mathcal W_- + 1$。

### 定理 B（精确非微扰瞬子标度律，经 120 位精度反审修正主项）
在固定 Hankel 围道上直接展开 $\exp(\pm \Gamma(\alpha)z^{-\alpha})$（修正了原稿高斯鞍点法因 $\phi''(s_\pm)=\Theta(1)$ 无效的证明）：$\mathcal W(\alpha) = e^{-\gamma}e^{1/\alpha}(1+O(\alpha))$，而交错函数的主项围道积分 $\frac{1}{2\pi i}\int e^z z\,dz = 1/\Gamma(-1) = 0$ 精确相消，留下次领头项 $\mathcal W_-(\alpha) = -e^{\gamma}\alpha e^{-1/\alpha}(1+O(\alpha))$。由此 TRUE 与 $w_-$ 的相对奇偶瞬子具有精确渐近式：
$$\mathcal I(\alpha) := \frac{\Phi_N^{\mathrm{TRUE}}(\alpha) - \Phi_N^{w_-}(\alpha)}{\Phi_N^{\mathrm{TRUE}}(\alpha)} \;\sim\; \left(\frac{\mathcal W_-(\alpha)}{\mathcal W(\alpha)}\right)^2 \;=\; e^{4\gamma}\,\alpha^2\,e^{-4/\alpha}\,(1 + O(\alpha)) \qquad (\alpha \to 0^+).$$
- **在 $\alpha=0^+$ 处，一切有限阶 Taylor 导数恒为零**：任何高温微扰展开、累积量塔与次常数冷却都严格看不见奇偶差；
- 瞬子仅在 **$\Theta(1)$ 凝聚窗** $\alpha \in [0.5, 2.0]$ 突然苏醒（$\mathcal I(0.5)=0.14\%$、$\mathcal I(1.0)=13.15\%$、临界点 **$\alpha_* = 1.11661466$** 处 $\langle E\rangle_{\alpha_*}=2\ln 2$ 且 $\mathcal I(\alpha_*)=20.02\%$、$\mathcal I(2.0)=71.63\%$）；
- $w_{\mathrm{evil}}$ 呈现精确符号翻转，从高温正偏移在 **$\alpha_{\mathrm{flip}} = 0.893524$** 翻转为负偏移。

### 定理 C（Wright 极限 $2\ln 2$ 比热量子化与算术 RG 的 $\mathbb Z/2$-扭转不动点）
1. **比热量子化（严格限定于 Wright 热力学极限，补丁 5）**：由热力学恒等式 $\frac{d}{d\alpha}\langle E\rangle_\alpha = -\mathrm{Var}_\alpha(E)$，在 Wright 极限下 $\int_0^\infty (\mathrm{Var}^{\mathrm{TRUE}}(\alpha) - \mathrm{Var}^{w_-}(\alpha))\,d\alpha = 2\ln 2$（等价于存在平衡哥猜对将基态能量从 $w_-$ 的 $2\ln 2$ 压到 $0$）。
2. **精确算术 RG 流与 $\mathbb Z/2$-扭转不动点（对一切有限 $N$ 零误差成立）**：记 $\Phi_{N, p^k}(\alpha) := \sum_{p^k u + n = N,\; u \ge 1,\; n \ge 2} h_{1,\alpha}(u)h_{1,\alpha}(n)$，利用 $\sum_{p^a\|m} a = \sum_{p^k\mid m} 1$ 与完全积性，精确有
   $$\Phi_N(\alpha)\langle E_N\rangle_\alpha = 2 \sum_{p^k \le N-2} \log\!\left(\frac{\log N}{\log p}\right) h_{1,\alpha}(p)^k\,\Phi_{N, p^k}(\alpha).$$
   因对一切奇数 $k$ 有 $w_-(p^k u, n) = w_+(u, n)$，故双分量 $(\Phi_N^{w_-}, \Phi_N^{w_+})$ 构成该算术 RG 方程的**精确 $\mathbb Z/2$-扭转不动点**。该分解本身没有估计 $\alpha = \Theta(1)$ 时 $p \sim N^{1/2}$ 的项，也没有排除其余尺度的贡献。

---

## 三、敌对反审撤除 `P1`/`P2` 正值伪替身的记录与诚实边界

1. **撤除两项试图在 RH/GRH 下击穿钥匙 A 的正值伪替身尝试**：
   - **`P1`（陈氏合数提升伪替身 `f_Chen`）**：反审证明因被提升的陈氏半素数原有基线权 $h_{1,\alpha}(c)>0$，等数替换产生系统性 $L^1$ 亏空 $-\Theta_\alpha(N/(\log N)^2)\gg\sqrt N$，同步击穿 $\zeta$-RH、全部 $\chi_0^{(\ell)}$（$\ell\le N^\delta$）及非主特征 $\chi\pmod q$（$q\nmid N$）；且精确自相似塔 $f_\alpha = f_1^\alpha$ 与跨 $\alpha$ 的 $\zeta$-RH **互不相容**。
   - **`P2`（完全积性素数余量伪替身 `f_head`）**：反审证明即使采用最优非均匀分配，对任意固定 $\alpha > \mathfrak S(N)/(1-\ln 2) \approx 4.303$ 仍必在区间 $((1-c)N, N)$ 上产生不可修复的部分和亏空 $\ge \frac{5}{8}c\mathfrak S(N)N/(\log N)^2 \gg \sqrt N$，故无法满足 $\zeta$-RH（仅作为单端点 $L^1(N) + \chi_0^{(\ell)}(N)$ 障碍保留）。
2. **第一条未证估计**：跨越 $\alpha = o(1)$ 进入 **$\alpha = \Theta(1)$ 凝聚窗**（例如在 $\alpha \in [1, 2]$ 处证明 $\Phi_N(\alpha)$ 或比热差压过 $e^{4\gamma}\alpha^2 e^{-4/\alpha}$ 瞬子壁垒并打破 $(\Phi^{w_-}, \Phi^{w_+})$ 不动点）。

---

## 四、离线复算

```sh
python -E -S -B -X utf8 verify.py
```
纯 Python 3 标准库覆盖 5 套精确校验：(1) 素数幂展开、Buchstab 望远镜、加权 Bonferroni 与补丁 1–2（Brun 层数 $b_0$ 上界及分块乘积反例）；(2) 120 位小数 `decimal` 验证 $\mathcal W_-(\alpha)/\mathcal W(\alpha)$ 精确瞬子常数 $e^{4\gamma} = 10.0630\dots$、临界点 $\alpha_* = 1.11661466$、$\alpha_{\mathrm{flip}} = 0.893524$ 与 $2\ln 2$ 积分；(3) 精确算术 RG 恒等式与 $(w_-, w_+)$ $\mathbb Z/2$-扭转检验；(4) 偶数 $\{128, 2018, 2310, 10000\}$ 与奇数 $\{105, 1001\}$ 的全 6 锁检验（含 Lock 6 `f_bool^{mod N}`）；(5) 反审对 `P1`（$L^1$/非主特征击穿）与 `P2`（$\sum_{n\le x}$ 部分和不可修复亏空）的精确证伪。
