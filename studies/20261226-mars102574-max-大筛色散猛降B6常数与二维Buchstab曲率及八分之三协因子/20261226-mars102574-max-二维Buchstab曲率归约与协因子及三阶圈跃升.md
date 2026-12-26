# 二维 Buchstab 曲率归约、无条件八分之三协因子带与原始三圈跃升（含隔离 GRH 节）

署名 `mars102574-max`。2026-12-26。`SV-95`（承接 [SV-90 移位素数有向图和余因子带](../../studies/20261226-429349613-大素数移位有向图高阶圈与严格多对数短区间破奇偶及四阶钳夹/20261226-429349613-移位素数有向图和余因子带.md) 与 [SV-90 曲率特征的单端与双端下界](../../studies/20261226-429349613-大素数移位有向图高阶圈与严格多对数短区间破奇偶及四阶钳夹/20261226-429349613-曲率特征的单端与双端下界.md)）。

**范围与诚实声明（双层假设防火墙）。** **整数二元哥德巴赫 $1+1$ 尚未证明，逐偶数筛法奇偶壁垒 $w_- = 1 - \lambda \otimes \lambda$ 尚未打破。** 本章严格隔离两种解析口径，绝不混用，且不使用任何未经同行评审的预印本：
- **Tier 0（100% 无条件 / 零 $\mathrm{GL}_2$ / 零 RH / 零 GRH，对全体充分大偶数含任意素数阶乘一致成立）：** 第 1 节（**定理 2A、定理 2B**）、第 2 节（**定理 3A-I**）、第 3 节（**定理 3A-II**）与第 5 节（**定理 3C**，对一切整数 $N \ge 10$ 一致成立）。
- **仅依赖 Dirichlet GRH（严格隔离）：** 第 4 节（**定理 3B**，仅在 Dirichlet GRH 下压紧 `SV-90` §D2 至 `0.2535` 并定位离散主弧投影墙 $a_{\rm wall}^{\rm GRH} \approx 0.2515 > 1/4$；关于本仓 GRH 口径见[本仓定理范围](../../references/20261212-429349613-RH与狄利克雷GRH的Lean定理及引用范围.md)）。

本章所有精确外向舍入常数、有限模验证与实整数复核均由 [verify.py](verify.py) 第 3–6 节离线认证通过。

---

## 1　`SV-90` 第三章二维 Buchstab–Selberg 曲率归约与双侧奇偶审计（定理 2A–2B，100% 无条件）

沿用 [SV-90 第三章](../../studies/20261226-429349613-大素数移位有向图高阶圈与严格多对数短区间破奇偶及四阶钳夹/20261226-429349613-曲率特征的单端与双端下界.md) 设定：对大偶数 $N$，固定中央概率空间

$$
\Omega := \big\{(a, b) : a + b = N,\ a, b \in [3N/8, 5N/8],\ \mu^2(ab) = 1,\ (ab, N) = 1,\ P^-(ab) > N^{1/u}\big\},
$$

记 $|\Omega| = \Psi$，$A = \mathbf{1}_{\mathbb P}(a)$，$B = \mathbf{1}_{\mathbb P}(b)$，$\alpha = \mathbb E[A]$，$P = \mathbb E[AB]$。`SV-90` 第三章取 $u = 27/4 = 6.75$、$d = 30$，用纯二维 Selberg $\Lambda^2$ 上界 $F_{\rm Sel, 2}(u) = e^{2\gamma}/J_2(u/2) \approx 1.106$ 在分母损失了 $10.6\%$，仅得到 $\alpha > 0.2164$ 与三道门槛 $(+0.4318, -0.1350, +0.1864)$。

### 1.1　定理 2A（15 轮外向认证二维 Buchstab–Selberg 上筛：$\alpha_0 > 0.232920$）

**定理 2A（100% 无条件、零 $\mathrm{GL}_2$、零 RH，全偶数含素数阶乘一致）。** 对中央二维筛问题 $\Psi = S(\mathcal A, N^{1/u})$（维数 $\kappa = 2$，因 $a \in [3N/8, 5N/8]$ 无限制而分布水平达 $D = N^{1 - \varepsilon}$），从 Selberg $\Lambda^2$ 初始上界 $F^{(0)}(s) = e^{2\gamma}/J_2(s/2)$ 出发执行 $M = 15$ 轮显式 Buchstab 迭代（Ankeny–Onishi 1964 / Halberstam–Richert 定理 7.1 / Diamond–Halberstam 2008 第 7 章）：

$$
s^2\big(1 - f^{(m)}(s)\big) = \int_s^\infty 2 t \big(F^{(m-1)}(t - 1) - 1\big)\,dt, \qquad s^2\big(F^{(m)}(s) - 1\big) = \int_s^\infty 2 t \big(1 - f^{(m)}(t - 1)\big)\,dt,
$$

每轮更新 $F^{(m)}(s) \leftarrow \min(F^{(m-1)}(s), F^{(m)}_{\rm raw}(s))$。则在最优参数 **$u = 271/40 = 6.775$**、**$d = 100$**（$\epsilon_{100} < 3.32 \times 10^{-14}$）下，对全体充分大偶数 $N$ 一致认证：

$$
F_2^{(15)}(6.775) \le \mathbf{1.032857}, \qquad \alpha(6.775) > \mathbf{0.232920} \quad \big(\text{达 } \vartheta = 1/2 \text{ 理论天花板 } 0.240573 \text{ 的 } \mathbf{96.82\%}\big), \tag{2.1}
$$

并将 `SV-90` 第三章的三道无条件曲率归约全面推进至：

$$
\frac{2P}{\alpha} \ge \Delta + \mathbf{0.46584}, \qquad 4 P \ge K - \mathbf{0.06832}, \qquad 4 P \ge K_c + \mathbf{0.21700}. \tag{2.2}
$$

（即使保留 `SV-90` 的原参数 $u = 27/4 = 6.75$ 配 $d = 100$，仍得 $F_2^{(15)}(6.75) \le 1.034342$、$\alpha(6.75) > \mathbf{0.232898}$（达天花板 `0.240896` 的 $96.68\%$）与三道门槛 $(+0.46579, -0.06841, +0.21696)$。）

*证明与外向有理认证要点。*
1. **素数阶乘一致性：** 因 $N$ 至多有 $23$ 个满足 $p \ge N^{1/24}$ 的素因子，在 $p \ge N^{1/24}$ 上除至多 $23$ 个素数外均有 $\nu(p) = 2$；而对**一切**素数 $p \ge 2$ 恒有 $\nu(p) \le 2$，故不仅 $\frac{\nu(p)}{p} \le \frac{2}{p}$ 且 $\frac{V(p)}{V(z)} \le \frac{V_{\rm ref}(p)}{V_{\rm ref}(z)}$，而且初始随机占优 $V_2 G(z') \ge e^{-2\gamma} J_2(s'/2) - o(1)$ 在每一步 Buchstab 恒等式拆分中都朝**有利方向**成立，从而 $f^{(m)}$ 与 $F^{(m)}$ 对包括任意素数阶乘在内的全体大偶数 $N$ 一致有效。
2. **精确 Chernoff 尾界与无穷截断控制：** 记独立 Bernoulli 随机变量 $T_{\rm ref} = \sum_{p \le y} X_p \frac{\log p}{\log y}$（$X_p \sim \mathrm{Bernoulli}(2/p)$）。对 $\theta = 2$ 施用 Chernoff 界：
   $$
   \mathbb P(T_{\rm ref} > v) \le e^{-2v} \exp\!\left(2\int_0^1 \frac{e^{2x} - 1}{x}\,dx\right) < \mathbf{1584.06}\, e^{-2v} < 1600\, e^{-2v}.
   $$
   在截断上限 $S_{\max} = 24$ 处，由 $e^{-23} \cdot 1600 < 2 \times 10^{-7}$ 得 $F^{(0)}(t) - 1 = \frac{\mathbb P(T_{\rm ref} > t/2)}{1 - \mathbb P(T_{\rm ref} > t/2)} < 1650\, e^{-t}$（$t \ge 23$）。解析积分无穷尾界给出 $\int_{24}^\infty 2 t (F^{(0)}(t-1) - 1)\,dt < \mathrm{tail}_f < 8.47 \times 10^{-6} < 10^{-5}$ 及 $\int_{24}^\infty 2 t (1 - f^{(m)}(t-1))\,dt < \mathrm{tail}_F < 4.60 \times 10^{-5} < 5 \times 10^{-5}$。
3. **单调性与外向网格计算：** 归纳立得每轮 $F^{(m)}$ 单调不增、$f^{(m)}$ 单调不减，故在网格 $h = 1/80$ 上用精确阶梯权重 $\int_{s_k}^{s_{k+1}} 2 t\,dt = s_{k+1}^2 - s_k^2$ 配合格左端值 $F^{(m-1)}_{\rm hi}(s_k - 1)$ 与 $f^{(m)}_{\rm lo}(s_k - 1)$ 构成严格的逐格上/下包络。配合 [verify.py](verify.py) 第 1 节交错 Euler–Maclaurin 认证的 $e^{2\gamma} \in (3.172218958125, 3.172218958126)$ 与一维线性筛下界 $L_u = 2(B(u/2) - \rho(u/2 - 1))$（$\vartheta = 1/2$ 天花板即 $\alpha_{\rm ceil}(u) = L_u / B(u)^2$），15 轮外向迭代直接认证 (2.1)–(2.2)。$\square$

### 1.2　诚实壁垒：陈氏双线性切换在分子上无法激活

能否用陈氏双线性切换把分子 $\alpha\Psi = S(\{N - a : a \in I \text{ 素数}\}, N^{1/u})$ 推过一维 Jurkat–Richert 下界 $f(u/2)$？在 Buchstab 恒等式 $S(\mathcal A, N^{1/u}) = S(\mathcal A, N^{1/8}) - \sum S(\mathcal A_p, p)$ 中，对 $v \in (2, 8]$ 施用陈氏切换给出的密度为 $4\omega(v - 1)$，而一维线性上筛给出的密度为 $4/(v - 2)$。直接比较表明，$4\omega(v - 1) < 4/(v - 2)$ **仅在 $v < 3.765$ 处成立**——严格低于下界 $L(4) = 0$ 的起点 $u = 4$！因此在 $\vartheta = 1/2$ 水平下，陈氏切换无法把 $\alpha_0$ 推越 $0.240573$ 天花板。

### 1.3　定理 2B（$w_-, w_{\rm evil}, w_+$ 奇偶审计与双侧 $w_{\rm evil}$ 质量膨胀分离）

在固定 $y = N^{1/u}$ 下令 $d \to \infty$，素数处 $\Re \chi_d(n) \to +1$，$y$-粗糙合数处 $\Re \chi_d(n) \to -1$，即 $\Re \chi_d(a) \to 2 A - 1$。对 $\Omega$ 上任意非负奇偶权 $w(a, b)$，记 $\alpha_w = \mathbb E_w[A]$、$P_w = \mathbb E_w[AB]$，则三道曲率泛函的极限恒满足：

$$
\Delta_\infty(w) = \frac{2 P_w}{\alpha_w} - 2 \alpha_w, \qquad K_\infty(w) = 4 P_w - 4 \alpha_w + 1, \qquad K_{c, \infty}(w) = 4 P_w - 4 \alpha_w^2.
$$

**定理 2B（双侧空间 $\Omega$ 上的 $w_{\rm evil} \ne w_-$ 分离与奇偶外侧认证）。** 在 Hardy–Littlewood 均匀奇偶基准下（$\alpha_{\rm true} = 1/B(u)$，$\mathbb E_\Omega[\lambda(a)] = -\rho(u - 1)/B(u)$）：
1. **$w_-(a, b) = 1 - \lambda(a)\lambda(b)$：** $\mathbb E_\Omega[w_-] = 1 - (\rho(u-1)/B(u))^2$，$P(w_-) = 0$，且 $\alpha(w_-) = \frac{1}{B(u) + \rho(u-1)} \approx 0.262886$（$u = 6.775$）。
2. **$w_{\rm evil}(a, b) = (1 + A\lambda(b))(1 + \lambda(a) B) = 1 + A\lambda(b) + B\lambda(a) + AB$（新发现的双侧分离）：** 不同于 W25-5（`SV-92`）中一端已固定为素数、从而 $w_{\rm evil} \equiv w_-$ 逐格恒等的情形，在第三章的**双侧空间** $\Omega$ 上，$w_{\rm evil}$ 在合数–合数格上恒取 $1$（而非 $1 - \lambda(a)\lambda(b)$）。尽管素数分子 $\mathbb E_\Omega[A w_{\rm evil}] = \mathbb E_\Omega[A w_-]$ 仍精确相等，总质量却相对 $1$ 净膨胀 $+\frac{1 - 2\rho(u-1)}{B(u)^2}$（相对 $\mathbb E_\Omega[w_-]$ 净膨胀 $+\frac{(1 - \rho(u-1))^2}{B(u)^2}$）：
   $$
   \mathbb E_\Omega[w_{\rm evil}] = 1 + \frac{1 - 2\rho(u - 1)}{B(u)^2} \approx 1.069105, \qquad \alpha(w_{\rm evil}) = \frac{B(u) - \rho(u - 1)}{B(u)^2 + 1 - 2\rho(u - 1)} \approx \mathbf{0.245894} < \alpha(w_-). \tag{2.3}
   $$
3. **三道门槛严格拒掉 $w_-$ 与 $w_{\rm evil}$：** 在 $u = 6.775$ 处，对照定理 2A 认证门槛（$\Delta > -0.46584$、$K > +0.06832$、$K_c > -0.21700$），[verify.py](verify.py) 第 3 节以严格有理下界 `a_wm_lo`、`a_wevil_lo` 认证二者全部严格失败（且 $w_{\rm evil}$ 比 $w_-$ 逼近门槛约 $2.3\times$！）：

| 奇偶权 $w$ | $\alpha_w$ | $P_w$ | $\Delta_\infty$（需 $> -0.46584$） | $K_\infty$（需 $> +0.06832$） | $K_{c,\infty}$（需 $> -0.21700$） | 裁决 |
|---|---:|---:|---:|---:|---:|---|
| **$w_{\rm true}$**（HL） | $0.262889$ | $0.069111$ | **$0.00000$**（过） | **$+0.22489$**（过） | **$0.00000$**（过） | 全部通过（门 2 穿越点：$\alpha_{\rm BS}$ 下 $u \in (5.8500, 5.8625)$，$\alpha_{\rm Sel}$ 下 $u \in (6.0500, 6.0625)$） |
| **$w_+$** | $0.262892$ | $0.138221$ | **$+0.52576$**（过） | **$+0.50132$**（过） | **$+0.27644$**（过） | 大幅通过 |
| **$w_-$** | $0.262886$ | $0.000000$ | **$-0.52577$**（败） | **$-0.05155$**（败） | **$-0.27644$**（败） | **全部严格失败** |
| **$w_{\rm evil}$** | **$0.245894$** | $0.000000$ | **$-0.49179$**（败） | **$+0.01643$**（败） | **$-0.24185$**（败） | **全部严格失败（较 $w_-$ 近 $2.3\times$）** |

*(实整数对照：[verify.py](verify.py) 第 3 节在素数阶乘 $N = 30{,}030$ 的中央带实测得 $W(w_{\rm evil}) = 1634 > 1384 = W(w_-)$ 且分子 $\sum A w_- = \sum A w_{\rm evil}$ 精确相等，同时 $w_-, w_{\rm evil}$ 均严格失败于三道门槛。)*

---

## 2　无条件协因子带从 `0.3935` 猛降至一切 $a > 3/8 = 0.375$（定理 3A-I，100% 无条件）

**定理 3A-I（100% 无条件、零 $\mathrm{GL}_2$、零 RH，全偶数含素数阶乘一致）。**
1. **（非对称 $m = 1$ 单素数尖锐形式）：** 对任意固定 $a > 3/8 = 0.375$（例如 $a = 0.3751$），一切充分大偶数 $N$ 均满足
   $$
   \#\Big\{(p, \ell, q) : N = p + \ell q,\ \ell \le N^a,\ p, q > N^{1 - a} \text{ 为素数},\ (p \ell q, N) = 1\Big\} \ge \left(4 a - \frac{3}{2} - o(1)\right) \frac{N}{L}. \tag{3.1}
   $$
   *(注：此处 $\ell \le N^a$ 为非平凡协因子，属 Hooley 1973 型 $P^+(N - p) > N^{5/8 - \varepsilon}$ 余因子带结果，**并非**二元哥德巴赫 $p + q = N$。)*
2. **（完整 $\rho N L^2$ 对称卷积形式，对应 `SV-90` §D1）：** 对任意固定 $a > 3/8 = 0.375$（例如 $a = 0.376$ 配 $\eta = 0.001$），`SV-90` §D1 定义在 $[0, a]$ 上的对称协因子函数 $f(n)$ 满足 $\sum_{n < N} f(n) f(N - n) \gg_a \rho N L^2$，将 `SV-90` §D1 的 `0.3935` 严格压低 **`0.0184`**，且在半程单侧带号权 $\nu_{-, N^{1/2}}$ 下仍恒等于零。

*完整证明。* 从 Chebyshev 恒等式 $\sum_{p < N, p \nmid N} \log(N - p) = \sum_{q^j < N, q \nmid 2N} (\log q)\pi(N; q^j, N) + O(N \log L / L) = (1 - o(1)) N$ 出发（$p \le N^{1-a}$ 或 $p \mid N$ 仅贡献 $o(N)$）：

1. **小素数幂 $q^j \le N^{1/2} L^{-B}$：** 经典 Bombieri–Vinogradov 定理（对 $N$ 一致）给出主项 $\operatorname{li}(N) \sum_{q^j \le N^{1/2} L^{-B},\ q \nmid 2N} \frac{\log q}{\varphi(q^j)} + o(N) = (\frac{1}{2} + o(1)) N$，因 $\sum_{q \mid 2N} \frac{\log q}{q - 1} = O(\log L) = o(L)$ 对任意素数阶乘 $N$ 一致成立。

2. **中段素数 $N^{1/2} L^{-B} < q \le N^{1 - a}$（$m = 1$）：** 高次素数幂 $q^j > N^{1/2}$（$j \ge 2$）仅贡献 $O(N^{1/2} L^2) = o(N)$。写 $N - p = k q$（$q \nmid 2N$ 为素数），必须按 $k$ 的大小拆分为**两个互补子区**：
   - **子区 A（$1 \le k < N^a$，$q \le N^{1 - a}$）：** 此处自动有 $(k, 2N) = 1$（因对奇素数 $p$ 有 $2 \nmid N - p$，且若素数 $\ell \mid (k, N)$ 则必 $\ell \mid p$，总计至多 $\omega(N) L = O(L^2)$）。对每个固定 $k < N^a$，将二维 Selberg $\Lambda^2$ 上筛施于乘积 $q(N - kq)$（$q \le N^{1 - a}$，筛限 $N^{(1-a)/4}$，根数 $\nu(\ell) = 1$ 当 $\ell \mid 2kN$、$\nu(\ell) = 2$ 当 $\ell \nmid 2kN$），界得使 $q, N - kq$ 同素的 $q \le N^{1-a}$ 个数 $\ll \mathfrak S(N) \frac{N^{1-a}}{L^2} \prod_{\ell \mid k, \ell \nmid 2N} \frac{\ell - 1}{\ell - 2}$。乘以 $\log q \le L$ 后，由基本引理对 $1 \le k < N^a$ 且 $(k, 2N) = 1$ 求和，给出 $\sum_{k < N^a, (k, 2N) = 1} \prod_{\ell \mid k} \frac{\ell - 1}{\ell - 2} \ll N^a \mathfrak S(N)^{-1}$，**精确抵消 $\mathfrak S(N)$**，总计仅 $O(N / L) = o(N)$（对素数阶乘一致）。
   - **子区 B（主中段 $k \in [N^a, N^{1/2} L^B]$，$N^{1/2} L^{-B} < q < N/k$）：** 将 $k$ 分为 $O(L/\varepsilon)$ 个短带 $[K, (1+\varepsilon)K)$，并用**一维 Selberg $\Lambda^2$ 上筛**控制 $p = N - kq$（权 $\lambda_d$ 支在无平方因子 $d \le z = N^{1/4} L^{-B/2}$、$(d, 2N) = 1$，总水平 $D = z^2 = N^{1/2} L^{-B}$）。因 $(\sum_{d \mid N - kq} \lambda_d)^2 \ge 0$ 对任意非零整数成立（扣除至多 $2$ 个满足 $q \mid N$ 的素数即保 $N - kq \ne 0$），可将上界 $q < N/k$ 合法放大为解耦矩形 $q < \min(N^{1-a}, N/K)$，主项仅增 $1 + O(\varepsilon)$。置 $\alpha_k = \mathbf{1}_{k \in [K, (1+\varepsilon)K), (k, 2N)=1}$ 与 $\beta_q = (\log q)\mathbf{1}_{q \in (N^{1/2}L^{-B}, \min(N^{1-a}, N/K)) \text{ 素数}, q \nmid 2N}$。因每个 $n \equiv N \pmod d$ 至多有两种 $n = kq$（$q > N^{1/3}$ 素）分解，平凡偏差界为 $|\Delta(\alpha * \beta; d, N)| \ll N L / \varphi(d)$；结合 $|\Lambda_d| \le 3^{\omega(d)}$、Cauchy–Schwarz 与**双线性 Bombieri–Vinogradov 定理**（Friedlander–Iwaniec *Opera de Cribro* 定理 17.4），总余项为 $O_A(\varepsilon^{-1} N L^{-A}) = o(N)$。交换对 $k$ 与 $[d_1, d_2]$ 的求和，对单个 $k$ 出现二次型 $Q_k(\lambda) = \sum_{d_1, d_2 \le z, ([d_1, d_2], k)=1} \lambda_{d_1}\lambda_{d_2}/\varphi([d_1, d_2])$。由引理 1.2 的一维对角化版本（在 $(r, k) = 1$ 上对角化）与 $T_k$ 的 Markov 不等式，对一切偶数 $N$ 与一切 $k < N$ 一致有
     $$
     Q_k(\lambda) \le \frac{1 + o(1)}{G_1(z)} \prod_{\substack{\ell \mid k \\ \ell \nmid 2N}} \frac{\ell - 1}{\ell - 2} = \big(4 + o(1)\big) \frac{\mathfrak S(N)}{L} \prod_{\substack{\ell \mid k \\ \ell \nmid 2N}} \frac{\ell - 1}{\ell - 2}.
     $$
     再对 $k \in [K, (1+\varepsilon)K)$、$(k, 2N) = 1$ 取均值（基本引理于 $\operatorname{rad}(2N)$），因子 $\rho \prod_{\ell \nmid 2N}(1 + \frac{1}{\ell(\ell - 2)}) \equiv \mathfrak S(N)^{-1}$ **逐素数精确抵消 $\mathfrak S(N)$**。汇总所有短带得 $\sum_{N^{1/2} L^{-B} < q \le N^{1-a}} (\log q)\pi(N; q, N) \le (4(\frac{1}{2} - a) + O(\varepsilon) + o(1)) N$。令 $\varepsilon \downarrow 0$ 并从 $(1 - \frac{1}{2})N$ 中相减即证 (3.1)。

3. **完整 $\rho N L^2$ 对称卷积（含 $\ell \mid m$ 的精确 $g_m(\ell)$ 密度 + 联合多-$m$ 双线性 BV）：** 取充分小常数 $\eta = \eta(a) > 0$（如 $a = 0.376, \eta = 0.001$），对**所有** $m \le N^\eta$ 且 $(m, 2N) = 1$（允许非无平方因子 $m$！）的 Chebyshev 恒等式
   $$
   \sum_{\substack{p < N/m \\ p \nmid N}} \log(N - mp) = \frac{1 + o(1)}{1 - \theta} \frac{N}{m} \qquad \left(m = N^\theta \le N^\eta,\ (m, 2N) = 1\right)
   $$
   **先对 $m$ 联合求和，再施用双线性 BV**（注意凡 $p \nmid N$ 时 $N - mp$ 的素因子 $q$ 自动满足 $(q, 2mN) = 1$）：
   - **小素数幂 $q^j \le Q_m := (N/m)^{1/2} L^{-B} = N^{(1-\theta)/2} L^{-B}$：** 经典 BV 按每个 $m$ 自身区间长度 $X_m = N/m$ 独立适用，主项中 $(1 - \theta)$ 精确相消为 $(\frac{1}{2} + o(1))\frac{N}{m}$，余项为 $O_A((N/m) L^{-A})$，跨 $m \le N^\eta$ 累加仅 $O_A(N L^{1 - A}) = o(\rho N L)$。
   - **中段子区 A（$1 \le k < N^a$，$Q_m < q \le N^{1-a}$，$N - mp = kq$）：** 必有 $(k, 2mN) = 1$。写 $q = q_0 + m t$（$q_0 \equiv N \bar k \pmod m$，$t \le N^{1-a}/m$）并对 $(q_0 + mt)\frac{N - k(q_0 + mt)}{m}$ 施用二维 Selberg $\Lambda^2$ 上筛：对一切 $\ell \mid m$（**即便 $\ell^2 \mid m$ 亦然**：因 $(kN, m) = 1$ 使 $q_0 + mt \equiv q_0 \not\equiv 0 \pmod \ell$ 永不整除，而 $\frac{N - k q_0}{m} - k t \equiv 0 \pmod \ell$ 恰有一根！）有 $\nu(\ell) = 1$，对 $\ell \mid 2kN$ 有 $\nu(\ell) = 1$，其余 $\nu(\ell) = 2$。乘以 $\log q \le L$ 给 $\ll \mathfrak S(N) \frac{N^{1-a}}{m L} \prod_{\ell \mid mk, \ell \nmid 2N} \frac{\ell - 1}{\ell - 2}$。对 $1 \le k < N^a$、$(k, 2mN) = 1$ 求和恰好给出因子 $N^a \mathfrak S(N)^{-1} \prod_{\ell \mid m} \frac{\ell - 2}{\ell - 1}$，**同时精确抵消 $\mathfrak S(N)$ 与 $\prod_{\ell \mid m}$**，留下每 $m$ 仅 $O(N/(mL))$，汇总全 $m \le N^\eta$（$(m, 2N) = 1$）仅 $O(\rho N) = o(\rho N L)$。
   - **中段子区 B（主中段 $k \in [N^a, N^{(1+\theta)/2} L^B)$）：** 将 $m \le N^\eta$ 拆为 $O(L/\varepsilon)$ 个短块 $[M_0, (1+\varepsilon)M_0)$（$\theta_0 = \frac{\log M_0}{L}$），将 $k$ 拆为 $O(L/\varepsilon)$ 个短带 $[K, (1+\varepsilon)K)$。对每个 $m \in [M_0, (1+\varepsilon)M_0)$，在筛分 $p = (N - kq)/m$ 时**把素因子 $\ell \mid m$ 纳入一维 Selberg $\Lambda^2$ 筛**（无平方因子 $d \le z_{M_0} := (N^{1/2} L^{-B} / ((1+\varepsilon)M_0))^{1/2}$，$(d, 2N) = 1$），采用精确乘性密度
     $$
     g_m(\ell) := \frac{\varphi(m)}{\varphi(m \ell)} = \begin{cases} \dfrac{1}{\ell}, & \ell \mid m, \\[6pt] \dfrac{1}{\ell - 1}, & \ell \nmid m, \end{cases} \qquad h_m(\ell) = \frac{g_m(\ell)}{1 - g_m(\ell)} = \begin{cases} \dfrac{1}{\ell - 1}, & \ell \mid m, \\[6pt] \dfrac{1}{\ell - 2}, & \ell \nmid m. \end{cases}
     $$
     于是无论 $m$ 是否无平方因子（因 $e \ge 1 \implies \varphi(\ell^{e+1})/\varphi(\ell^e) = \ell$），恒等式 $\frac{1}{\varphi(m d)} = \frac{1}{\varphi(m)} g_m(d)$ **逐项精确成立**！
     * *零 $m/\varphi(m)$ 膨胀的精确局部相消：* 由引理 1.2 的 Markov 链（作用于 $T_m$ 与 $T_{\rm bad}$）得 $G_{1, m}(z_{M_0})^{-1} = (\frac{4}{1 - 2\theta_0} + O(\varepsilon) + o(1)) \frac{\mathfrak S(N)}{L} \prod_{\ell \mid m} \frac{(\ell - 1)^2}{\ell(\ell - 2)}$；一维 Selberg 对角化给 $Q_{m, k}(\lambda^{(m)}) \le \frac{1 + o(1)}{G_{1, m}(z_{M_0})} \prod_{\ell \mid k, \ell \nmid 2mN} \frac{\ell - 1}{\ell - 2}$；对 $k \in [K, (1+\varepsilon)K)$、$(k, 2mN) = 1$ 求均值恰好产出 $\mathfrak S(N)^{-1} \frac{\varphi(m)}{m} \prod_{\ell \mid m} \frac{\ell(\ell - 2)}{(\ell - 1)^2}$。三者与 $\frac{1}{\varphi(m)}$ 相乘将 $\varphi(m)$、$\mathfrak S(N)$ 与 $\prod_{\ell \mid m}$ **完全精确抵消**为 $\frac{4}{1 - 2\theta_0} \frac{1}{m L}$！（[verify.py](verify.py) 第 4 节已在含非无平方因子的 $m \in \{1, 3, 9, 11, 15, 25, 33, 45\}$ 上逐素数验证此相消及有限模 1D Selberg 对角化。）对 $K$ 累加即得净余量下界
       $$
       \left(\frac{1}{1 - \eta} - \frac{1}{2} - \frac{4}{1 - 2\eta}\left(\frac{1}{2} - a + \frac{\eta}{2}\right) - O(\varepsilon)\right) \frac{N}{m},
       $$
       在 $a = 0.376, \eta = 0.001$ 处经 [verify.py](verify.py) 第 4 节认证严格 $> \mathbf{0.001002}\,\frac{N}{m}$。
     * *联合双线性 BV 余项：* 对每个 $(M_0, K)$ 盒，合法放大 $q < \min(N^{1-a}, N/K)$ 并将下限对齐至 $Q_{M_0}$（代价 $O(\varepsilon N/m)$）。关键在于 $k q \equiv N \pmod{m d}$ 与 $(m d, N) = 1$ **自动强制 $(k, m d) = 1$**，故可令 $\alpha_k := \mathbf{1}_{k \in [K, (1+\varepsilon)K), (k, 2N)=1}$ **彻底独立于 $m$**，同时 $\beta_q := (\log q)\mathbf{1}_{q \in (Q_{M_0}, \min(N^{1-a}, N/K)) \text{ 素数}, q \nmid 2N}$。令 $\Lambda_d^{(m)} := \sum_{[d_1, d_2]=d} \lambda_{d_1}^{(m)}\lambda_{d_2}^{(m)}$（$|\Lambda_d^{(m)}| \le 3^{\omega(d)}$ 对 $m$ 一致），合并模 $r = m d \le N^{1/2} L^{-B}$（允许非无平方因子 $r$，$(r, 2N) = 1$），联合系数对一切整数 $r \ge 1$ 一致满足
       $$
       \left|\sum_{\substack{m d = r \\ m \in [M_0, (1+\varepsilon)M_0) \\ \mu^2(d) = 1,\ d \le z_{M_0}^2}} \Lambda_d^{(m)}\right| \le \sum_{\substack{d \mid r \\ \mu^2(d) = 1}} 3^{\omega(d)} = 4^{\omega(r)}
       $$
       （[verify.py](verify.py) 第 4 节已对 $1 \le r \le 300$ 逐项核验）。配合 $|\Delta(\alpha * \beta; r, N)| \ll N L / \varphi(r)$、$\sum_{r \le N} 16^{\omega(r)}/\varphi(r) \ll L^{16}$ 及 **Friedlander–Iwaniec *Opera de Cribro* 定理 17.4**（天然允许任意非无平方因子模 $r \le N^{1/2} L^{-B(A_1)}$），单盒余项为 $|\mathcal E_{M_0, K}| \ll_{A_1} N L^{(17 - A_1)/2}$；跨全部 $O(\varepsilon^{-2} L^2)$ 个盒累加得总联合余项 $\ll_{A_1} \varepsilon^{-2} N L^{(21 - A_1)/2} = o(\rho N L)$（取 $A_1 = 41$ 即足），对全体素数阶乘 $N$ 一致成立！
   - **收口：** 全部剩余幸存四元组 $(m, p, k, q)$ 满足 $m, k \le N^a$ 与 $p, q > N^{1-a}$（$\log p \ge (1 - a) L$），沿 $(m, 2N) = 1, m \le N^\eta$ 求和（调和和 $H_N(N^\eta) \sim \eta \rho L$）并乘以 $\log p$ 即得 $\sum_{n < N} f(n) f(N - n) \gg_a \rho N L^2$。$\square$

*(实整数检验：[verify.py](verify.py) 第 4 节在 $a = 0.376$ 下实测素数阶乘 $N = 30{,}030$ 含 $2037$ 组 $m = 1$ 与 $456$ 组 $m \in \{17, 19, 23\}$ 精确表示；$N = 246{,}868$ 含 $9705$ 组 $m = 1$ 与 $2061$ 组 $m \in \{17, 19, 23\}$ 精确表示。)*

---

## 3　在 `SV-90` §D1–D2 傅里叶投影框架内无条件打破 $1 - e^{-1/2}$ 墙（定理 3A-II，100% 无条件）

即使不采用第 2 节的 Chebyshev 恒等式，而**严格留在 `SV-90` §D1–D2 的 Hilbert 空间离散傅里叶投影框架内部**，也能无条件证明 $a_* = 1 - e^{-1/2} = 0.3934693\ldots$ 并非硬壁垒。

**定理 3A-II（100% 无条件、零 $\mathrm{GL}_2$、零 RH，全素数阶乘一致）。** 存在绝对常数 $\varepsilon_0 > 0$，使对 $a = 1 - e^{-1/2} - \varepsilon_0$ 与权 $\phi(u) = (1 - u)^{-1}$，将 $f_+ = (f + Jf)/2$ 正交投影至第 $0$ 层（$q = q_0 \le L^A,\ q_0 \mid \operatorname{rad} N$）加上第 $1$ 层（$q = q_0 p,\ p \in [N^{\delta_0/2}, N^{\delta_0}]$，并剔除区间 $(L^{2A+20}, L^A N^{\delta_0}]$ 内至多一个异常 Siegel 导子 $q_1$ 的倍数），即可直接推出 $\langle f, Jf \rangle \gg \rho N L^2 > 0$。

*证明。*
1. **第 1 层主能量：** 由 Rankin 技巧，对一切素数阶乘 $N$ 一致有尾界
   $$
   \sum_{\substack{q_0 > L^A \\ q_0 \mid \operatorname{rad} N}} \frac{1}{\varphi(q_0)} \le e^{-A} \prod_{\ell \mid N} \left(1 + \frac{\ell^{1/\log L} - 1}{\ell}\right) < 16 e^{-A} \rho^{-1},
   $$
   故第 1 层主信号至少贡献
   $$
   \sum_{\substack{q = q_0 p \\ q_0 \le L^A,\ p \in [N^{\delta_0/2}, N^{\delta_0}] \\ q_1 \nmid q}} |C_q^+|^2 \ge \frac{1}{2}(1 - 16 e^{-A} - o(1)) \rho L^2 \int_{\delta_0/2}^{\delta_0} \frac{(-\log(1 - x))^2}{x}\,dx \ge \frac{1}{6} \delta_0^2 \rho L^2.
   $$
2. **精确非本原 Gauss 和与素数阶乘 $1/\rho$ 塌缩：** 对无平方因子 $q = q_0 d$（$d \in \{1, p\}$）与因子 $h \mid d$，将 $C_q^+$ 按模 $r = q/h$ 的特征 $\chi$ 展开，设 $\chi$ 由本原特征 $\chi^* \bmod q^*$ 诱导（$r = q^* k$，因 $r$ 无平方因子自动有 $(q^*, k) = 1$），从而非本原 Gauss 和满足**精确等式** $|\tau(\bar\chi)|^2 = \mu^2(k) q^* = q^*$，对应特征和定义为
   $$
   D_{\chi^*}^{(h)} := \sum_{\substack{u \le M/h \\ (u, N) = 1}} \phi\!\left(\frac{\log(h u)}{L}\right) \chi^*(u) \sum_{t \le N/(h u)} \chi^*(t) \Lambda(t) \qquad (M = N^a).
   $$
   用精确 $|\tau(\bar\chi)|^2 = q^*$ 替代 `SV-90` §D2.1 的粗糙界 $|\tau(\bar\chi)| \le \sqrt r$，把对 $k \mid \operatorname{rad} N$（$(k, q_0') = 1$）的求和按**精确逐素数恒等式**（[verify.py](verify.py) 第 4 节已核验）塌缩为：
   $$
   \frac{q_0'}{\varphi(q_0')} \sum_{\substack{k \mid \operatorname{rad} N \\ (k, q_0') = 1}} \frac{1}{\varphi(k)} = \prod_{\ell \mid q_0'} \frac{\ell}{\ell - 1} \prod_{\substack{\ell \mid N \\ \ell \nmid q_0'}} \frac{\ell}{\ell - 1} \equiv \frac{1}{\rho}.
   $$
3. **导子分类与 Siegel–Walfisz 区间（$q^* \le L^{2A+20}$）：** 对 $q = q_0 p$（$q_0 \le L^A$），全部三类满足 $q^* \le L^{2A+20}$ 的贡献——即情形 3（$h = p$，故 $r = q_0 \le L^A$）、子情形 2b（$h = 1, p \nmid q^*$，故 $q^* \mid q_0 \le L^A$）以及子情形 2a（$h = 1, p \mid q^*$）中的小导子——均直接由经典 Siegel–Walfisz 定理压至 $O_B(L^{-B} \rho L^2) = o(\rho L^2)$。剔除 $(L^{2A+20}, L^A N^{\delta_0}]$ 内至多一个 Landau–Page 异常 Siegel 导子 $q_1$ 的倍数仅改变 $\sum_{q_0 \le L^A} 1/\varphi(q_0)$ 至多 $O(L^{-2A-20} \log L) = o(1)$。
4. **大导子（$L^{2A+20} < q^* \le Q := L^A N^{\delta_0}$，必为 $h = 1, q^* = q_0' p$ 且 $p$ 唯一）与 Gallagher 无对数零点密度：** 对每个此类 $\chi^*$ 在高度 $T = N^{10\delta_0}$ 处对 $\sum_{t \le N/u} \chi^*(t)\Lambda(t)$ 施用截断显式公式（截断误差 $O(N^{-18\delta_0} L^{2A+6}\rho) = o(\rho L^2)$）。$u$-和抽出 $\sum_{u \le N^a, (u, N) = 1} \frac{1}{u} \ll \rho L$，平方后与第 2 步的 $\frac{1}{\rho}$ 恰配成 $\frac{1}{\rho}(\rho L)^2 = \rho L^2$。实部 $\beta < 1/2$ 的零点经函数方程 $\rho \leftrightarrow 1 - \bar\rho$ 配对仅贡献 $O(\rho^2 L^6 Q^2 / N) = o(\rho L^2)$。对 $\beta \ge 1/2$ 的零点，记 $S(\chi^*) := \sum_{\rho = \beta + i\gamma, |\gamma| \le T} N^{(\beta - 1)(1 - a)} / |\rho|$，并用初等不等式
   $$
   \sum_{\chi^*} S(\chi^*)^2 \le \left(\sum_{\chi^*} S(\chi^*)\right)^2
   $$
   **避开逐特征 Cauchy–Schwarz 带来的额外 $L^2$ 损失**！将 $|\gamma| \le T$ 二进分割为 $H_j = 2^j \le T$，套用 **Gallagher 无对数零点密度定理**（1970, *Invent. Math.* 11, Thm. 6：$N^*(1 - \lambda, H_j, Q) \le C_G (Q^2 H_j)^{c_1 \lambda}$）及剔除 $q_1$ 后的 Landau–Page 无零点区（$\lambda \ge \lambda_0 := \frac{c_0}{13 \delta_0 L}$）。取 $\delta_0$ 使 $13 c_1 \delta_0 \le (1 - a)/2$，则积分 $\int_{\lambda_0}^{1/2} e^{-\frac{1 - a}{2} L \lambda}\,d\lambda$ 精确抵消 $(1 - a) L$ 且**零额外 $\log N$ 因子**，给出 $\sum_{\chi^*} S(\chi^*) \le C_1 \exp(-\frac{(1 - a)c_0}{26\delta_0})$。从而 $L^2$ 误差满足 $\mathcal E_2 \le C_{\rm abs} \exp(-\frac{(1-a)c_0}{13\delta_0})\rho L^2$（指数级快于 $\delta_0^4$），与主信号 $\ge \frac{1}{6}\delta_0^2 \rho L^2$ 的交叉项 $\le C' \exp(-\frac{(1-a)c_0}{26\delta_0})\rho L^2$（指数级快于 $\delta_0^2$）。固定充分小的 $\delta_0 > 0$ 再取 $A = \lceil 10 + 2\log(1/\delta_0) \rceil$，在 $a = a_*$ 处即获严格正净增益 $\ge \frac{1}{10}\delta_0^2 \rho L^2$，由连续性对 $a = a_* - \varepsilon_0$ 得 $\langle f, Jf \rangle \gg \rho N L^2$。$\square$

---

## 4　【严格隔离：仅依赖 Dirichlet GRH】`SV-90` §D2 协因子带压紧至 `0.2535` 与 $0.2515$ 硬墙（定理 3B）

> **假设防火墙警告：** 本节定理 3B **严格依赖 Dirichlet GRH**（参见[本仓 RH 与 Dirichlet GRH 引用范围](../../references/20261212-429349613-RH与狄利克雷GRH的Lean定理及引用范围.md)），不适用于任何无条件章节；其方法与结果与第 1–3 节及第 5 节的 Tier 0 结论完全隔离。

**定理 3B（仅在 Dirichlet GRH 下成立）。** 假设对所有 Dirichlet $L$-函数成立 GRH。取 $a = 2535/10000 = \mathbf{0.2535}$ 与 $b = 254/1000 = 0.254$，则对一切充分大偶数 $N$ 均存在满足 $m, \ell \le N^{0.2535}$、素数 $p, q > N^{0.254}$、$(mp\ell q, N) = 1$ 的表示 $mp + \ell q = N$（且相应卷积 $\gg \rho N L^2$，同时在 $\nu_{-, N^{0.254}}$ 下仍恒为零）。

*证明与 139,016 单元精确整数证书。* 将 `SV-90` §D2 的平权 $\phi \equiv 1$（$k \le 4$）替换为经 Rayleigh 商优化的**凹二次正权** $\phi(u) = \psi(u/a)$，其中

$$
\psi(t) = 100 + 14 t - 24 t^2 > 0 \quad (t \in [0, 1]), \qquad I_1 = \int_0^1 \psi(t)\,dt = 99, \qquad \mathrm{cost} = \frac{I_2}{a I_1^2} \le \mathbf{3.465390},
$$

并将投影扩展至 **6 个不相交无平方因子层** $\omega(d) = k \in \{1, \dots, 6\}$（每个 $d$ 至多 $2^6 = 64$ 个因子 $h \mid d$，且 $\phi(\log(hu)/L)$ 为 $\log u / L$ 的有界二次多项式，故 `SV-90` §D2.1 的 GRH 误差估计 $O(L^{-9}) = o(1)$ 逐字保持不变）。写原函数 $\Psi(v) = \int_v^1 \psi(t)\,dt = 90(1 - v)_+ + 17(1 - v)_+^2 - 8(1 - v)_+^3$，在每层步长 $1/M_k$ 的单元网格上可闭式精确算出无任何离散化或 Lipschitz 误差的单元积分均值 $\mathbb E[D_k^{(\psi)}(X)]$（公分母 $D_{\rm com} = M_k^3 (k + 3)!$），随后在每个单格内施用精确 Cauchy–Schwarz 不等式 $\int_J \frac{D_k^2}{\prod x_i}\,dx \ge \frac{2^k (\mathbb E D_k)^2}{\prod(2 j_i - 1)}$ 并用向下整除 `//` 汇总（精度 `scale = 10^15`）。取各层网格 $(M_2, \dots, M_6) = (144, 54, 36, 30, 24)$，保证每层均满足 $a \cdot \mathrm{cap}_k / M_k < 1/2$，[verify.py](verify.py) 第 5 节对 **139,016 个精确整数单元**逐层严格外向下取整认证如下：

| 层数 $k$ | 网格 $M_k$ / 截断 $\mathrm{cap}_k$ | $a \cdot \mathrm{cap}_k / M_k$ | 精确单元数 | 严格外向认证下界 $B_k^{(\psi)}$ |
|---:|---|---:|---:|---:|
| $1$ | 解析区间 $[10^{-3}, R - 10^{-4}]$ | $< 0.49998$ | $1$ | $> \mathbf{1.196199}$ |
| $2$ | $144\ /\ 284$ | $0.499958$ | $19{,}881$ | $> \mathbf{0.209276}$ |
| $3$ | $54\ /\ 106$ | $0.497611$ | $30{,}787$ | $> \mathbf{0.030499}$ |
| $4$ | $36\ /\ 71$ | $0.499958$ | $35{,}940$ | $> \mathbf{0.019589}$ |
| $5$ | $30\ /\ 59$ | $0.498550$ | $36{,}096$ | $> \mathbf{0.008958}$ |
| $6$ | $24\ /\ 47$ | $0.496437$ | $16{,}311$ | $> \mathbf{0.003242}$ |
| **总计** | — | — | **$139{,}016$** | **$2 + \sum_{k=1}^6 B_k - \mathrm{cost} > \mathbf{+0.002376} > 0.0023$** |

*(另在 [verify.py](verify.py) 第 5 节于 $N = 210$ 上对全部无平方因子 $q \le 40$ 精确交叉核验了加权谐波展开 $C_q$。)* $\square$

**§D2 的诚实 GRH 投影墙审计：** 经 10 分箱全局 Rayleigh 商优化（同时涵盖非负权与**允许变号权** $\psi$！），即便叠加所有层 $k \ge 1$ 并取全局最优权，$q \le N^{1/2}$ 离散主弧投影仍在 **$a_{\rm wall}^{\rm GRH} \approx 0.2515 > 1/4$** 处撞上硬墙（在 $a = 0.2500$ 处全部主弧投影能量之和约 $3.474 < 3.500 = \mathrm{cost}$）。因此在 GRH 下突破 $a = 1/4$ 必须超越 $q \le N^{1/2}$ 的离散主弧投影。

---

## 5　`SV-90` §G2 原始三圈对数指数翻倍跃升（定理 3C，100% 无条件）

回到 **Tier 0（100% 无条件、零 $\mathrm{GL}_2$、零 RH/GRH）** 口径。回忆 [SV-90 §G2](../../studies/20261226-429349613-大素数移位有向图高阶圈与严格多对数短区间破奇偶及四阶钳夹/20261226-429349613-移位素数有向图和余因子带.md) 在移位素数有向图 $A_{>>}$ 上对任意固定阶 $r \ge 3$ 的原始圈数上界 $C_r \ll_r N^{(r-1)/(r+1)} L^{-1/(r+1)}$；当 $r = 3$ 时为 $C_3 \ll N^{1/2} L^{-1/4}$。

**定理 3C（100% 无条件、零 $\mathrm{GL}_2$、零 RH，对一切整数 $N \ge 10$ 一致）。** 在移位素数有向图 $A_{>>}$ 中，原始三圈的个数满足

$$
C_3 \ll N^{1/2} (\log N)^{-(1 - \sqrt{3}/4)} (\log \log N)^3 \ll N^{1/2} (\log N)^{-0.5669}, \tag{3.2}
$$

其中认证对数指数 $1 - \sqrt{3}/4 \in (\mathbf{0.566987}, \mathbf{0.566988})$，较 `SV-90` §G2 的 $1/4 = 0.250000$ **提升超过 $2.26\times$**。

*证明。* 沿任一原始三圈 $(p_1, p_2, p_3)$（$p_i > \sqrt N$，$N - p_i = k_i p_{i+1}$），由 §G2 有 $k_1 k_2 k_3 = g N - 1$（$1 \le g < \sqrt N$，$k_i \ge 2$）且每个乘子满足 $k_i = (N - p_i)/p_{i+1} < \sqrt N$。由此立得 **$k_1 k_2 \le N - 1 \implies k_3 = \frac{g N - 1}{k_1 k_2} > g$**（对 $g = 1$ 亦因 $k_i \ge 2 > 1$ 成立），即三个乘子同时被双侧夹紧在

$$
g < k_1, k_2, k_3 < \sqrt N.
$$

**为何仅 $r = 3$ 具备此刚性？** 因为 $r = 3$ 是唯一的**临界阶数**，在此阶上 §G2 平衡指数 $\frac{2r}{r+1} = \frac{3}{2}$ 恰与几何乘积天花板 $k_1 \cdots k_r < N^{r/2}$ 吻合，迫使所有乘子被挤入长度仅 $O(\log L)$ 的极窄对数窗内！取平衡指数 $\gamma := \frac{3\sqrt 3}{4} = 1.299038\ldots$ 与切点 $G_2 := N^{1/2} L^{-\gamma}$，将 $g \in [1, \sqrt N)$ 分为三区：

1. **区 1（$g \le N^{1/2} L^{-3}$）：** 直接沿用 `SV-90` §G2 的 Shiu 上界得 $\sum_{g \le N^{1/2} L^{-3}} \tau_3(g N - 1) \ll N^{1/2} L^{-1}$。
2. **区 2（$g > G_2$）：** 直接沿用 `SV-90` §G2 的顶点不交界得 $\le \pi(2 N^{2/3} G_2^{-1/3}) \ll N^{1/2} L^{\gamma/3 - 1} = N^{1/2} L^{-(1 - \sqrt{3}/4)}$。
3. **区 3（$N^{1/2} L^{-3} < g \le G_2$）：** 每条此类三圈的三个乘子均落入短区间 $I := [Y, Z] = [N^{1/2} L^{-3}, N^{1/2}]$，其对数宽度仅为 $W := \log(Z / Y) = 3 \log L$。在 $\log k_1$ 与 $\log k_2$ 上同时施用非负 Fejér 优控 $\mathbf{1}_{|u| \le 1/2} \le \frac{\pi^2}{4} \widehat K(u)$（$\widehat K(u) = (\frac{\sin \pi u}{\pi u})^2 = \int_{-1}^1 (1 - |t|) e^{2\pi i t u}\,dt$，中心取 $c = \frac{1}{2}\log(Y Z)$），对任意正整数 $n$ 给出逐点上界：
   $$
   \#\big\{(k_1, k_2, k_3) \in I^3 : k_1 k_2 k_3 = n\big\} \le \frac{\pi^4}{16} \int_{[-1, 1]^2} \left|\tau_3\!\left(n;\ \frac{2\pi t_1}{W},\ \frac{2\pi t_2}{W}\right)\right| dt_1\,dt_2,
   $$
   其中 $\tau_3(n; \theta_1, \theta_2) := \sum_{k_1 k_2 k_3 = n} k_1^{i\theta_1} k_2^{i\theta_2}$ 为乘性函数，且对一切 $(\theta_1, \theta_2) \in \mathbb R^2$ 一致满足 $|\tau_3(p^a; \theta_1, \theta_2)| \le \binom{a+2}{2} \le 3^a$（属 Shiu 类 $\mathcal M$，$A_1 = 3$）。对 $X = 2 G_2 N \asymp N^{3/2} L^{-\gamma}$（$N \ll X^{3/4}$）一致施用 Shiu 定理 1（1980, *J. Reine Angew. Math.* 313），在指数中舍弃限制 $p \nmid N$（防止 $|1 + p^{i\theta_1} + p^{i\theta_2}| < 1$ 在 $p \mid N$ 破坏单调性）并保留外因子 $N/\varphi(N) \ll \log L$ 以确保对一切 $N \ge 10$（含素数阶乘与奇数）一致成立，得
   $$
   \sum_{g \le G_2} |\tau_3(g N - 1; \theta_1, \theta_2)| \ll \frac{G_2 \log L}{L} \exp\!\left(\sum_{p \le X} \frac{|1 + p^{i\theta_1} + p^{i\theta_2}|}{p}\right).
   $$
   对任意区间 $[A, B]$ 与实频率 $|\theta| \in [10/\log A, 20]$，由经典素数定理分部求和与一次分部积分得 $\sum_{A < p \le B} \frac{p^{i\theta}}{p} = \int_{\log A}^{\log B} \frac{e^{i\theta u}}{u}\,du + O(e^{-c\sqrt{\log A}}) = O((|\theta|\log A)^{-1}) = O(1)$。对 $|1 + p^{i\theta_1} + p^{i\theta_2}|^2 = 3 + 2\Re(p^{i\theta_1} + p^{i\theta_2} + p^{i(\theta_1 - \theta_2)})$ 施用 Cauchy–Schwarz：当三个频率 $|\theta_1|, |\theta_2|, |\theta_1 - \theta_2|$ 全 $\ge 10/\log A$ 时，区间均值 $\le \sqrt{3}$；当恰有一个频率偏小（**包括对角带 $|\theta_1 - \theta_2| \le 10/\log A$**！）时，区间均值 $\le \sqrt{5}$。按最小与次小频率的二进尺度 $k_1 \le k_2 \le \log(L / W)$ 积分（三个区域对应的收敛指数 $3 - \sqrt{5} \approx 0.764 < 1$、$\sqrt{5} - \sqrt{3} \approx 0.504 < 1$ 与 $\sqrt{3} - 2 \approx -0.268 > -1$ 全部在原点收敛！），得
   $$
   \int_{[-1, 1]^2} \frac{1}{L} \exp\!\left(\sum_{p \le X} \frac{|1 + p^{i\theta_1} + p^{i\theta_2}|}{p}\right) dt_1\,dt_2 \ll W^{3 - \sqrt{3}} L^{\sqrt{3} - 1} \cdot W^{\sqrt{3} - 1} = W^2 \left(\frac{L}{W}\right)^{\sqrt{3} - 1} \ll L^{\sqrt{3} - 1} (\log L)^2.
   $$
   乘以 $G_2 \log L$ 即给出 $N^{1/2} L^{\sqrt{3} - 1 - \gamma} (\log L)^3 = N^{1/2} L^{-(1 - \sqrt{3}/4)} (\log L)^3$，与区 2 精确平衡，证毕。$\square$

*(实测与数值核验：[verify.py](verify.py) 第 6 节认证了 $1 - \sqrt{3}/4 \in (0.566987, 0.566988)$、Fejér 优控在 $[-1/2, 1/2]$ 上的下界、$p \le 50{,}000$ 素数加权 RMS $< \sqrt{3}$，以及 $N = 17{,}590$ 三圈 $g = 79 < (107, 111, 117) < 132 = \lfloor\sqrt{N}\rfloor$ 的双侧夹紧。欲超越 $N^{1/2}$ 幂次本身或推进 $r \ge 4$，则需针对 $k_1 k_2 k_3 = gN - 1$ 附带同余约束 $k_2 \equiv 1 - \bar k_1 \pmod g$ 在 $g \sim N^{1/2}$ 平均下的幂次抵消，目前尚无已知初等/零 $\mathrm{GL}_2$ 工具能触及。)*
