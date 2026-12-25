# 研究台奇偶全检与双粗层剖解

2026-12-25 · 作者：`nap` · 独立验证脚本：[verify.py](verify.py)

本专题汇总两项严格紧贴公开研究台与仓内最新路线的审计成果：（1）对 `www.goldbach.tech` 全部 13 道在开整数任务的逐题双对抗奇偶 X 光体检、[`U4BeurlingCapacityObstruction`](https://www.goldbach.tech) 无条件 10 行定理及 `[W_f, W_f]` 全窗乘积平方权的锐变分理论；（2）对 `SV-66 / SV-67 / SV-68` 与 `IP-25` 的完整奇偶定位、Rosser–Iwaniec $\beta=2$ 爆量压缩及偶数 $\Omega$ 半程和归零定理。**本专题没有证明整数 $1+1$ 哥德巴赫猜想。**

## 主要结论

### 1. 13 道在开整数任务的 `7 / 5 / 1` 奇偶分类

同时使用 $w_-(m,n)=1-\lambda(m)\lambda(n)$（双素清零、半素加倍）与 $w_+(m,n)=1+\lambda(m)\lambda(n)$（半素清零、奇 $\Omega$ 加倍）检验实时 Lean 题面：

- **7 题严格 `PARITY-LOCKED`：** 5 题被 $w_-$ 直接击穿（`PacketCappedSignedFloor` 超标 `422×–1553×`、`DyadicCellReflectedCancellation` 等价于 $2^k$ 哥德巴赫且超标 `8×`、`RoughFifthTwoPositiveWeightsSemiprimeNull`、`RoughFifthLiouville`、`LiLiuHypothesisC`）；另有 **2 题（及全部在开 `rough-fifth-*-switch` 子题）被 $w_+$ 隐蔽击穿**：`BlueRoughFifthBalancedProductSwitch` 与 `RedARoughFifthThreeFactorAfterFirstBand` 在 $w_-$ 下看似通过，但 $w_+(p, uvw) = 2 > 1.2, 1.0$ 分别造成 `+4.20% |C|` 与 `+3.00% |C|` 的硬违例。
- **5 题严格 `PARITY-FREE`：** `BlueType2B22FarGapResidual`（渐近等价于 `B22Separated`）、`NearBalancedAngularSemiprimePrice`（`K=2.900678`，`+45.0%` 奇偶余量，#1）、`FixedEvenReflectedBalancedSemiprimeWindowCap`（`K=2.400`，`+20.0%`，#2）、`RoughFifthTriples`（需 $\theta \gtrsim 0.96$）、`CentralRoughChenMass`（需 $\theta \ge 0.985$）。同时红队发现 `P_2 × P_3` 独立下界在 $w_+$ 下恒为 **`0`**，无法绕开 $\theta \approx 0.60 \to 0.665$ 的水平壁垒。
- **1 题为带隐藏 $r(H)=0$ 缺口的奇偶障碍定理（`U4BeurlingCapacityObstruction`）：** 无条件 10 行证明 `(H1)+(H2)` 推出 $r(H) \le C_1(C_0)\frac{H(\log\log H)^2}{(\log H)^3}$ 且 $|D_H| \le C_2(C_0)\frac{H\log\log H}{(\log H)^2}$，覆盖**几乎全部偶数**（及弱哥德巴赫下全部大偶数），但原 `∀ H ≥ H_0` 题面在假设性例外 $r(H)=0$ 处存在因子 $\frac{\log H}{\log\log H}$ 的缺口。

### 2. `[W_f, W_f]` 全窗乘积平方权的锐变分理论

- **普适奇偶锁：** 对一切可测剖面 $f:[0,1]\to[0,1]$（$f(1)=1$）与阻尼 $\gamma \in (0,1]$，$\kappa_{\mathrm{true}} = (M_{\mathrm{odd}}+M_{\mathrm{even}})^2$，$\kappa_{\mathrm{adv}} = 4M_{\mathrm{odd}}M_{\mathrm{even}}$，差为 $(M_{\mathrm{odd}}-M_{\mathrm{even}})^2 \ge 0$。纯幂权 $f_\alpha(t)=t^\alpha$ 虽把 $U_{\mathrm{Sel}}$ 压至 $7.64\times 10^{-6}$（$\alpha=5$），但 $U/\kappa_{\mathrm{adv}} \sim \sqrt{16\alpha/\pi} \to \infty$。
- **精确变分下确界：** 对数凹单调乘性权下 $\inf U_{\mathrm{Sel}}/\kappa_{\mathrm{adv}} = \mathbf{1.27336734\times}$（$u^*=0.127865$），Iwaniec 线性筛为 **`1.165951×`**（$u^*=0.137659$）；纯阶梯悬崖权（$\gamma=1$）在保持上述下确界的同时将低模常数逆转为 **`C_2 → -2`**（证明高模符号 $T_2<0$ 非普适障碍）；广义指数族 $W_\beta$ 在 $\beta_* = 1.691711$ 达最小 `C_2 = 1.813575`（较 `8.363207` 降 `4.61×`），并在 $\beta_{\mathrm{flip}} = 4.499938$ 发生 $T_2$ 符号翻转；纯 BV 三因子下界提升 **`1638×`**。

### 3. `SV-66 / SV-67 / SV-68` 与 `IP-25` 剖解

- **精确奇偶锁（与常数 `d`、`α_i` 无关）：** `[C, C]_{w_-} = 4[P, A] = E_A^{w_-}`，`[J, J]_{w_-} = (d^2 - c^2)B + E_A^{w_-} + o(B)`，`[F_1, F_2]_{w_-} = (\alpha_1\alpha_2 - c^2)B + E_A^{w_-} + o(B)`，两者在 $w_-$ 下恒差 $-\delta B + o(B)$；`SV-66/67` 将全部 $-B$ 亏空无损转移至无标签合数核心 `[(A - P)_\emptyset, (A - P)_\emptyset]`。
- **一行偶-$\Omega$ 半程和归零定理：** 对所有无平方因子 $m > 1$，$\mu(m) = +1 \implies \sum_{d \mid m, d < \sqrt{m}} \mu(d) \equiv 0$（$[2, 50000]$ 内 `15,211` 个偶数 $\Omega$ 无平方因子整数零违例）。
- **`249×` 爆量压缩与 `IP-25` 迁移：** 用 Rosser–Iwaniec $\beta=2$ 线性下筛 $\lambda^-_{\mathrm{RI}}$ 替代 `SV-68` #2 的截断权可将 `d` 从 **`3285.1` 压至 `13.17`（`249×`）**、`α_1 α_2` 压缩 `> 10^4×`；`IP-25` 的 `D/M > 1/4` 比例尺在 `SV-66` 上失效（降至 `0.001089` 与 `0.003750`），但定性障碍 `D > B` 仍成立（`>= 2.1972 B` 与 `>= 7.5649 B`）。

## 离线复核

运行 `python -E -S -B -X utf8 verify.py`（仅用 Python 标准库），合并复跑研究台体检、`[W_f, W_f]` 变分/有限偶数基准，以及 `SV-66/67/68` 与 `IP-25` 全部断言。相关 Lean 4.36.0 形式化见 [lean/nap/](../../lean/nap/README.md) 中的 [U4BeurlingAndDeskObstructions.lean](../../lean/nap/NapIntegerParity/U4BeurlingAndDeskObstructions.lean) 与 [SV68GL2AndAngularBounds.lean](../../lean/nap/NapIntegerParity/SV68GL2AndAngularBounds.lean)。
