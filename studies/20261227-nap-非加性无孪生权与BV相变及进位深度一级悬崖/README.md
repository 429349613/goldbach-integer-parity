# SV-105　非加性无孪生权、BV 精确相变、H 元 Polignac 标度与进位深度一级悬崖

**固定偶数的整数二元哥德巴赫猜想（`1+1`）与孪生素数猜想均仍未解决**（逐偶数 Selberg 奇偶壁垒 $w_- = 1 - \lambda \otimes \lambda$ 消除率 `0%`，在二进最小进位与四进无进位子立方上依然 `100%` 完好）。

2026-12-27 · 作者 `nap` · 完整定理与证明：[非加性无孪生权与 H 元 Polignac 及进位一级悬崖](20261227-nap-非加性无孪生权与H元Polignac及进位一级悬崖.md) · 独立敌对反审：[独立敌对反审记录](20261227-nap-独立敌对反审记录.md) · 离线复算：[verify.py](verify.py)

> **2026 学术口径基准 `[N]`**：经典黎曼猜想（RH）与有理数域 $\mathrm{GL}(1)$ 狄利克雷广义黎曼猜想（GRH）已由 Alpöge 于 2026 年 11 月给出完整形式化证明并通过机械验真（传统期刊同行评审进行中）；整数 $\mathbb{Z}$ 上普通平均 Chowla 猜想已有 2026 年预印本与形式化结果（两点 $k = 2$ 及 GRH 下的固定移位任意阶）。移位素数算术级数上的 Liouville 相消 $\sum_{p \le x,\, p \equiv a (q)}\lambda(p+2) = o(\pi(x)/\varphi(q))$、固定偶数整数 `1+1` 与孪生素数猜想均仍开放。

---

## 一、经独立敌对反审修净后的核心成果总览

本专题整合两部分经**零共享代码独立敌对反审**逐行核验并全部修净的纯数学研究；凡被反审否决的旧宣称与错误闭式均已彻底删改，完整反审记录与撤回边界见 [独立敌对反审记录](20261227-nap-独立敌对反审记录.md)。

| 模块 | 经敌对反审修净后的精确结论 | 证据级别 | 未证缺口与反审定界 |
| :--- | :--- | :---: | :--- |
| **I.A 非加性无孪生权与无条件哥猜存活** | $f_\lambda(p) = (1 + \lambda(p+2))\mathbf{1}_{\mathbb{P}}(p) \in \{0, 2\}$ 彻底坍塌加性 BV 带号壁垒（$q \le 400$ 上 $\sum E_f(q, -2)$ 由 `+4,483.5 / +3,257.6 / +2,832.8` 跌至 `-252.0`），`[10k, 100k]` 零哥猜失败且修正标准误 $\mathrm{sd}=\sqrt{2}$（实测 `1.4118`）后 $T_2^{\mathrm{off}}$ 零同余共振（最大 $|z| = 1.01\sigma$）。平滑次-$2$ 权 $f_{\mathrm{sub2}} \in [0, 1.60]$（非孪生 $[\frac{2}{5}, \frac{8}{5}]$）与 $f_{\mathrm{sub2},36} \in [0, 1.5820]$（非孪生解析收紧至 $[t_{36}, 2-t_{36}] = [0.4180, 1.5820]$）实现 `100%` 孪生全灭、`L1_p(400)/\pi_2 = 0.8112x / 0.7994x < 1.00x`，并由逐点 $\ge 2/5$ 无条件经三维 Selberg 给出二元哥猜存活（`[630, 100k]` 零失败，精确 `28` 小例外，`0` Chowla 假设） | `[T]+[C]+[N]` | 实素数上 $\mathcal{V}_{1/2}$ 转移仍需移位素数 AP 上的 Liouville 相消；$f_{\mathrm{sub2}}$ 在 $X=200\mathrm{k}$ 存在小模离散偏差（$E(3,-2)=+146.3$，均值 `0.9936`） |
| **I.B 封口 `SV-85` `Poly8` 保矩缺口** | 在 $\sigma$-有限 Billingsley 强度 $d\mu_1$（**非** $\mathrm{PD}(1)$）上证出 $C_{\mathrm{notwin}}^*(\theta) \equiv M_{+,U}^*(\theta)$，并用 Palm + Dickman 截断 $B_\varepsilon^\lambda(R) = -\rho(R/\varepsilon-1)/R$ 严格补完次-$\theta$ Liouville 调制正交引理，**封口 [SV-85](../20261225-nap-已证GRH变分常数双向夹逼与CFZ套叠及Volterra/README.md) 的 `Poly8` 保矩缺口**：$1.335047747832079 \le C_{\mathrm{notwin}}^*(1/2^-) \equiv M_{+,U}^*(1/2^-) \le \frac{6209621}{4098500} = 1.51509601 < 1.5152 < 2$ | `[T]+[C]` | 仅在 $d\mu_1$ 连续模型封口；已明示 `Ewens(2m)` 离散边界 $s=m, r=m-1$ 失败 $-\frac{1}{m(m-1)}$ 与 $\theta=1/2$ 阶跃核 `0` 对 `-2` 跳变 |
| **I.C 同步 $H$ 元 Polignac 标度** | 证出多维 Maynard–Tao 全合数算子 $\mathcal{M}_\theta^{(H)} = \prod_{h=1}^H(I - \frac{\theta}{2}K_h)$ 与闭式有理矩阵 $G_{a,b}, M_{a,b}$：精确有理界在 **`H = 17`** 首次越过 `2`（5 项 **`2.001954 > 2`**，8 项 `2.002039 > 2`；**`H = 16`** 即使 8 项仍 `1.986130 < 2`），单项式在 `H = 24` 越 `2`（`2.003773`）；证出无条件渐近 $H^{\theta/2 - o(1)} \le C_{\mathrm{Pol},H}^{\mathrm{tot}}(\theta) \le C_{\mathrm{Pol},H}^{\otimes}(\theta) \le (M_{+,U}^*(\theta))^H \le 2^H$；原对偶强对偶认证 `Ewens(5)^2` 严格分离 `72000/26293 < 225/64` | `[T]+[C]` | $C_{\mathrm{Pol},H}^{\mathrm{tot}}(\theta)$ 在 $H \to \infty$ 时的真实增速（多项式对指数）仍为连续变分开放问题 |
| **I.D 加性重权 BV 精确相变与强化 No-Go** | 证出加性重权 $f = \mathbf{1}_{\mathbb{P}_{\mathrm{notwin}}} + g$（$0 \le g \le C$）的精确 Buchstab 相变曲线 $c_C(\theta) = (1 - C(\frac{\omega(1/\theta)}{\theta} - 1))_+$，阈值 $\theta_{\mathrm{crit}}(C) = \frac{1}{1+e^{1/C}}$（$C \ge 1/\ln 2$；$C=1$ 为 `0.28043831`），对带号 $a=-2$ 和仅素数模 $L^1$ 锐达；**经反审强化**：对全部奇无平方因子模与全模 BV $L^1$，对**任意** $\theta > \theta_{\mathrm{crit}}(C)$ 有 $\liminf \frac{1}{\pi_2}\sum_{\text{奇无平方}}\max_a |E_f| = +\infty$！离散镜像 $C_{\mathrm{add}}^*(\mathrm{Ewens}(2m), m-1) \equiv m$ | `[T]+[C]` | 原“合数模与全模 $L^1$ 亦锐达 $c_C(\theta)$”已被反审证伪并替换为 $+\infty$ 发散强化定理 |
| **II.A 进位深度一级悬崖（$t^* = 1$）** | 证出进位超前公式与唯一逆减法 $N -_t x$ 在偶数 $N$ 上的**瞬时 $t^* = 1$ 反馈爆炸** $d_{\mathrm{ANF}}(c_j^{(t)}(x;N)) \equiv j$（及精确饱和深度 $t_{\max}(N) = 1 + \max(\text{第 } 0 \text{ 位之上连 } 0 \text{ 游程})$）；将零进位 Frobenius 切片延拓至 $k=12$（Swan `5/12 = 2.12%`，不可约 `10/12`），并在进位形变切片 $F_a^{(t)}$ 证出精确一步阶跃（$t=0 \to 1$ 时 $\mu_{\mathbb{F}_2}^2$ 从 `0/12` 跳至 `11/12 (48.7%, L1=50.23)`） | `[T]+[C]+[X]` | 进位跳乘法原群 $(\mathbb{N}_{\ge 1}, \star_t^{\mathrm{hop}})$ 在 $m=10, t=7\to 8$ 出现 `UFD_par_ambig` 非单调回弹（`n=1025`），已撤回单调性与 $\lambda_t$ 规范性宣称 |
| **II.B 单进位比特爆炸与 $\mathbb{Z}$ 显式下界** | 证出在 $W_2(\mathbb{F}_2)$ 中仅注入单个进位比特即可无条件令 $d_{\mathrm{ANF}}(\mu_{\mathbb{F}_2}^2) \equiv k - 1$（$\forall k \ge 4$；明示奇 $k$ 时最高位 $T^{2k-1}$ 坍缩至 $\ell_0+1$，而真实次高位 $W_2$ 进位比特 $c_{2k-3}^{(1)}T^{2k-3}$ 精确达 $k-1$）；奇特征 Pellet 次数 `1` 严格限定于**素数域 $\mathbb{F}_p$**（非素数域 $\mathbb{F}_{p^r}, r \ge 2$ 次数为 $p$）；在 $\mathbb{Z}$ 上无条件证出 $d_{\mathrm{ANF}}(\mathbf{1}_{3\mid(2a+1)}) \equiv k$、精确 Walsh $L^1 \sim \frac{1+\sqrt{3}}{6}(\frac{1+\sqrt{3}}{2})^k$ 及仿射子空间 $V_3$ 素性下界 $d_{\mathrm{ANF}}(\mathbf{1}_{\mathbb{P}}(2a+1)) \ge \lfloor(k-1)/2\rfloor$ | `[T]+[C]` | 整数 $\lambda_{\mathbb{Z}}(2a+1)$ 与 $\mu_{\mathbb{Z}}^2(2a+1)$ 的全 $k$ 无条件 $\Omega(k)$ ANF 下界及一致 Walsh 相消仍开放 |
| **II.C 无进位/最小进位整数哥猜与 $w_-$ 不变性** | 严格二进无进位偶哥猜恒 `0` 解；最小进位子立方 $|S_{\mathrm{mc}}(N)| = 2^{v_2(N)+w_2(N)-2}$、四进无进位 $|S_{\mathrm{cf4}}(N)| = \prod_{j\ge 1}(N_j+1)$；精确 $2\times 2$ 转移矩阵 $P_N(z)$ 与经反审修正的闭式期望 $\mathbb{E}[c_2(2^m-2)] = 2 - \frac{m-1}{2^{m-1}-1}$、$\mathbb{E}[c_2(2^m+2)] = m-1 - \frac{m-3}{2^{m-1}+1}$；局部因子 $R_{\mathrm{mc}}(N; L_{\mathrm{cut}})$ 须显式截断于 $L_{\mathrm{cut}} \ll \sqrt{N}$（无穷乘积按 $(\log L)^2$ 发散至 $+\infty$）；Selberg 敌手 $w_-$ 在全部进位子集上恒有 $r_{\mathbb{P}, w_-}^S(N) \equiv 0$ | `[T]+[C]+[X]+[N]` | 截断后的耦合 Hardy–Littlewood 预测属启发式 `[C]/[N]`；固定-$N$ 子集上的 $\lambda\otimes\lambda$ 算术级数正交仅作实证校验 `[C]` |

---

## 二、离线复算入口

在专题目录运行纯 Python 3 标准库脚本（离线、确定性、无外部依赖，实测运行时间 `< 22s`）：

```powershell
py -3 -E -S -B -X utf8 verify.py
```

脚本按顺序执行 8 个完整套件（`Suites 1–5` 覆盖第一编全部实测、精确有理、原对偶 LP、Buchstab 求解与合数模发散反审；`Suites 6–8` 覆盖第二编全部 ANF/Walsh、DDF/Berlekamp、Sylvester 素数域与 $\mathbb{F}_9$ 反例、转移矩阵闭式修正、$R_{\mathrm{mc}}$ 发散对比与 $w_-$ 不变性），并强制在开启断言条件下运行。
