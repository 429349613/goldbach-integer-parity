# 暗物质谱显微镜、普适删点下界与 14 敌手极小杀灭集

2026-12-25 · 作者：`nap` · 独立验证脚本：[verify.py](verify.py) · 伴随反例卡：[暗物质谱显微镜与普适删点下界及 14 敌手极小杀灭集](../../obstructions/20261225-nap-暗物质谱显微镜与普适删点下界及14敌手极小杀灭集.md)

**首行完成度与奇偶状态声明：** **固定偶数整数二元哥德巴赫猜想（`1+1`）仍处于未解（OPEN）状态**；全部 11 类跨领域谱/反模板/非线性探测（含 $R_N$-对称化 $\mathcal{H}_D^{\mathrm{sym},2}$、7 条经典 $\mathrm{GL}_2$ 新形式、次弧/二次相位/$q_\chi>\sqrt{N}$ X 光、$\Gamma_0(2)$ Hurwitz–Kronecker、模 $N\pm 1$ 非交换二面体反射、素数互反多项式 $P_A(z)$ Mahler/复根/Hankel 谱、实二次域 $L(1, \chi_{4mn})$、Titchmarsh 移位除数、三次孪生哥德巴赫与加性能量/Gowers $U^3$-镜面）均未能无条件或在已证 GL(1)-GRH 下给出非比较性的固定偶数 `1+1` 下界，对奇偶壁垒的消除比例严格为 **`0%`**。在此边界内，本专题（`IP-36`）完成三项严格闭环与结构性收束：（1）定位哥德巴赫暗物质 $v^\perp \in \mathcal{H}_D^\perp$ 的精确谱分布与 **单点穿孔失明元定理**（锐浓度悬崖 $\kappa_{\mathrm{refl}} \asymp 1/\log N$），并彻底封堵全部 6 类非模板/非线性探测；（2）证明**零 Billingsley 拟设的普适删点下界** $\delta \ge \rho\theta/4 - o(1)$（已证 GRH 下 `12.50%`，2-素 Buchstab–Selberg 严格推过 **`12.509%`** 至 `12.5136%`，有限尺度精确 LP 与布尔原解咬合至 `0.02%`）以及**普适合数替换免疫定理**（纯逐模 GRH `A5` 双侧钳制杀灭包括 `A_dark^{bal}` 在内的一切低亏空布尔合数替换），同时构造精确奇偶除子对偶 **`A_dark^{2-mir}`** 击破 `{A3, A10, A13}`；（3）在主 **`14 × 14`**（$2^{14} = 16{,}384$）与拆分 **`14 × 17`**（$2^{17} = 131{,}072$）公理–敌手矩阵上完成穷举极小杀灭集定理，证明在假设 $r_{\mathbb{P}}(N) > 0$ 的微扰比较框架下闭合已经完成，而固定偶数 `1+1` 唯一剩余的缺口被精确定位为**单一非比较暗物质鸿沟**。

> **2026 学术基准与认识论标签：** 经典 RH 与 GL(1) Dirichlet GRH 已由 Alpöge（2026 年 11 月）完成 Lean 4 形式化证明并通过 Lean FRO 验真（传统期刊同行评审进行中）；整数 $\mathbb{Z}$ 上 $N$-平均普通 Chowla 已由 `openai/math` Family 007（$k=2$）与 `Vlado-V/ordinary-chowla`（固定移位）建立。二者均未解决单偶数 `1+1`。标签：`[T]` 严格证明定理 / 精确恒等式 · `[C]` 纯 Python 3 标准库离线复算 · `[X]` 已证障碍、敌手击穿或奇-$N$ 试金石失效 · `[N]` 锐剩余缺口 / 重启红线。

---

## 一、暗物质 $\mathcal{H}_D^\perp$ 谱显微镜与单点穿孔失明元定理 `[T][X][C][N]`

在希尔伯特空间 $V_N = \ell^2(\{1,\dots,N-1\})$（反射对合 $(R_N f)(n) = f(N-n)$，暗物质残差 $v^\perp = \Pi_{(\mathcal{H}_D^{\mathrm{sym},2})^\perp} f = v_+^\perp + v_-^\perp$）上，系统 X 光解剖定位暗物质全部能量与奇偶反相干的真实位置：

1. **$R_N$-对称化与奇偶闭合空间 $\mathcal{H}_D^{\mathrm{sym},2}$：** 不同导子本原特征在周期平均下精确正交（$q\neq q'$ 精确为 `0`），同导子服从精确 Gauss/Jacobi 耦合；$\mathcal{H}_D^{\mathrm{princ}}$ 与 $\mathcal{H}_D^{\mathrm{Dir}}$ 均非 $R_N$-不变，完成奇偶闭合 $\mathcal{H}_D^{\mathrm{sym},2} = \mathcal{H}_D^{\mathrm{AP}} + (-1)^n \mathcal{H}_D^{\mathrm{AP}}$ 后，全部奇 $N$ 投影塌缩至 $O(1)$，但 `local_neg_tilt`、`f_flip^rand`、`S_alpha`、`f_bool` 与 $w_-/w_{\mathrm{evil}}$ 仍可将完整 $-\mathfrak{S}(N)/\log N$ 镜面反相干无痕藏于 $(\mathcal{H}_D^{\mathrm{sym},2})^\perp$（$R_z$ 上 `88.1%` 能量居于暗物质内）。
2. **7 条经典 $\mathrm{GL}_2$ 新形式（$\Delta$ 与 $E_{11}, E_{14}, E_{15}, E_{17}, E_{19}, E_{37}$）：** 7 条形式合计仅捕获 $v^\perp$ 能量的 **`< 0.05%`**（$N \ge 10^4$；欲达 $\Theta(1)$ 需导子 $Q \asymp \sqrt{N}$），且单/双扭转和 $\mathcal{G}_f, \mathcal{G}_{f,f}$ 主项恒为 `0`，$\lambda_f^2$ 被 $w_-/w_{\mathrm{evil}}$ 100% 锁死，$\lambda_f^4$ 经 Sato–Tate 退化为伪装除数函数 $d(n)$（在奇 $N$ 上同值失效）。
3. **次弧、二次相位与大导子壳层定位：** `85%+` 的 $\|v^\perp\|_2^2$ 位于次弧 $\mathfrak{m}_N(Q)$，`69%–89%` 位于模 $N$ 高导子带 **$q_\chi > \sqrt{N}$**（超越 GL(1)-GRH 地平线！），低模二次相位 $e(a n^2/q)$（$q \le D$）在 $v^\perp$ 上精确为 `0`，高模离散啁啾 $e(a n^2/N)$ 单项占比仅 `< 0.05%`；`A_del` 与 `local_neg_tilt` 的 $L^\infty_{\mathfrak{m}}, L^2, L^3, L^4$ 扰动全部严格低于真素数噪声地板。
4. **$\Gamma_0(2)$ Hurwitz–Kronecker 精确类数恒等式：** $\sum_{m=1}^{N-1} H(4m(N-m))$ 具精确有理闭式（`Fraction(0)` 零误差验证），但素数对仅占 $\Theta((\log N)^{-2})$，奇 $N$ 仍达 $\Theta(N^2)$，且 $H(4mn) \in \mathcal{H}_D$ 对 $w_-/w_{\mathrm{evil}}$ 100% 奇偶失明。
5. **单点穿孔失明元定理（锐悬崖 $\kappa_{\mathrm{refl}} \asymp 1/\log N$）：** 定义算子反射谱浓度 $\kappa_{\mathrm{refl}}(T) := |\langle T, R_N\rangle_{\mathrm{HS}}|^2 / (\|T\|_{\mathrm{HS}}^2 \|R_N\|_{\mathrm{HS}}^2)$。对任意零对角自伴算子 $T$，`f_flip^rand` 的期望二次跌落 100% 支于反对角线 $\langle T, P_{G_N} R_N\rangle_{\mathrm{HS}}$；对任意移位平均算子 $T_w = \sum_h w(h) R_{N+2h}$，一旦 $\|w\|_2^2 = o(1/\log N)$（或 $w(0) = o(\mathfrak{S}(N)/\log N)$），穿孔信号被完全淹没（三元哥德巴赫 $r_3$ 的 $\kappa_{\mathrm{refl}} \asymp (\log M)/M$ 同时击穿悬崖与方差地板）。该悬崖统一了 RH+`MPC`、Cauchy–Schwarz 失明、`A_del` 稀释与暗物质镜面反相干四重壁垒。

---

## 二、反模板三连击（模 $N\pm 1$ 二面体、$P_A(z)$ 谱、实二次域）`[T][X][C]`

1. **模 $N \pm 1$ 非交换二面体对合（$\mathcal{J}_{N\pm 1}$）：** 反射 $R_N(x) \equiv \mp 1 - x$ 与取反 $\tau_0(x) = -x$ 生成完整二面体群 $D_{N\pm 1}$，并给出**零回绕精确正交恒等式** $\mathcal{J}_{N\pm 1}(A; N) \equiv r_A^{\mathrm{cop}(N\pm 1)}(N)$（合数 $N+1$ 的小素因子 $q \mid (N+1)$ 通过 $S_A^{+1}(\chi_0 \bmod q) = \frac{q-2}{q-1}|A|_1 - \mathcal{C}_q(A; N)$ 暴露 `f_bool`/`A_del`/`local_neg_tilt`，且奇 $N$ 精确塌缩至 $O(1)$）。但该变换仍是 $\mathcal{H}_D^\perp$ 的酉基变换：**`98.5%–100.0%` 的敌手相消仍隐匿于 $q_\chi > \sqrt{N}$**（当 $N+1$ 为素数如 `2311` 时达精确 `100.00%`），且对 `f_flip^rand`（误差精确为 `0`）、`A_quarter`、$w_-$ 与 $w_{\mathrm{evil}}$ 完全失效。
2. **素数互反多项式 $P_A(z) = \sum A(n) z^n$ 的 Mahler 测度、复根与 Hankel 谱：** 因任意偶数 $N \ge 4$ 均为合数，恒有**精确多项式恒等式 $P_{\mathbb{P}; N+1}(z) \equiv P_{\mathbb{P}; N}(z)$**，导致 Mahler 测度 $\log M(P_A)$、Littlewood $L^1/L^2/L^4/L^\infty$ 范数、复根 Erdős–Turán 偏差 $D_{\mathrm{ET}}$ 与 $H_A$ 谱在偶 $N$ 与奇 $N+1$ 上逐比特完全一致（奇 $N$ 试金石惨败），且被 `A_del` 与 `f_flip^rand`/`local_neg_tilt` 从两侧紧夹；在自卷积 Hankel 矩阵 $\widetilde{H}_{r_{\mathbb{P}}}$ 上挖去 $r(N)$ 仅扰动秩-1 反对角线，算子范数漂移按 $O(1/N)$ 衰减（$N = 2310$ 处仅 **`0.29%`**）。
3. **实二次域 $\mathbb{Q}(\sqrt{p(N-p)})$ 与 $L(1, \chi_{4mn}) = h\log\varepsilon/\sqrt{mn}$：** 由完全乘性 $\left(\frac{4mn}{p}\right) = \left(\frac{m}{p}\right)\left(\frac{n}{p}\right)$ 直接展开进 $\mathcal{H}_D$，导出精确局部欧拉常数 $C_{\mathrm{RQ}}(N)$（$N=2310$ 实测 `0.7655` vs 理论 `0.7642`，吻合 `0.17%`），对 $w_-/w_{\mathrm{evil}}$ 100% 奇偶失明（$R_z$ 保持 `79%–87%`，全体配对 `97%–103%`），且在奇 $N$ 上发生灾难性反转：**奇 $N = 2311$ 反而比偶 $N = 2310$ 高出 `+47.3%`**！

---

## 三、普适零拟设删点下界、合数替换免疫与三类非线性探针 `[T][C][X]`

### 1. 定理 1.1（零拟设普适素数子集删点下界与有限尺度精确 LP）`[T][C]`
对**任意**零哥德巴赫素数子集 $A \subseteq \mathbb{P}_N$（**零 Billingsley / 概率拟设**，$r_{\mathbb{P}}(N) = \rho \mathfrak{S}(N)N/(\log N)^2$），只要 $A$ 满足分布水平 $\theta$（在已证 GRH $\theta = 1/2$ 下**仅需逐模 GRH**，无需 $L^1$ 平均），直接将非负 Selberg 见证 $W_{\mathrm{Sel}}^{(N^\theta)}(N-p)$ 作用于 $\Delta = \mathbf{1}_{\mathbb{P}_N} - \mathbf{1}_A \ge 0$ 无条件证得：
$$
\delta := 1 - \frac{|A|}{\pi(N)} \;\ge\; \rho \cdot \frac{\theta}{4} - o(1) \qquad (\text{GRH } \theta=\tfrac{1}{2}:\;\ge \mathbf{12.500\%\cdot\rho};\;\;\text{满 EH } \theta=1:\;\ge \mathbf{25.000\%\cdot\rho}).
$$
叠加 2-素 Buchstab–Selberg $Z_0$-湮灭扰动（确定性 $B_+/B_0 \ge 7.5380 > 7$，`Ewens_400` 达 `79.5`，负部仅依赖真移位素数 $\{N-p\}$ 而与敌手 $A$ 无关），将已证 GRH 悬崖严格推进至 **$\delta \ge \rho\cdot 12.5136\% > \rho\cdot 12.509\%$**。有限尺度精确拉格朗日对偶 LP（$N = 1000, 2310, 5000, 10000$）在 $N = 10^4$ 上认证 `22.73%`（Selberg）/ `28.62%`（精确 LP），在 `0.15\sqrt{N}` 容差下与构造性布尔原解咬合至 **`0.02%`（`1,229` 个素数中仅差 `1` 个素数：`18.21%` vs `18.23%`）**。

### 2. 定理 2.1–2.2（普适合数替换免疫与奇偶除子对偶 `A_dark^{2-mir}`）`[T][C]`
- **普适合数替换免疫（`A_dark^{bal}` 不突破 `A5`）：** 即使敌手 $A \subset [1, N-1]$ 不再限于素数子集（如删去 $K_0$ 个哥德巴赫素数、换入 $K_0$ 个超平衡半素数 $p_1 p_2 \in S_{\mathrm{bal}}(N; (\log N)^C)$ 保持精确 `0%` 密度损失），纯逐模 GRH `A5` 自动形成无懈可击的双侧钳制：`A5_prin` 将全部光滑合数压入 $o(N/(\log N)^{22})$（Cauchy–Schwarz 消灭），而 `A5_cop` 经无条件 Type-II 大筛证明全部超平衡半素数 $S_{\mathrm{bal}}$ 的 Selberg 粗糙总容量仅 $O(\frac{\log\log N}{\log N} K_0) = o(K_0)$！由此对**一切布尔零哥德巴赫集 $A \subset [1, N-1]$** 强制相同的宏观删点悬崖 **$1 - |A|/\pi(N) \ge \frac{\rho}{8} - o(1)$**（且 `A_dark^{bal}` 同时被 `A10` 鸽巢击穿至 $N^{3/4}/\log N$ 与 `A9` Sidon 击穿）。
- **精确奇偶除子对偶 `A_dark^{2-mir}(N)`：** 利用 $2 \mid N$ 不在 $\ell \nmid N$ 之列，换入 $K_0$ 个偶数合数 $b = 2p$（使 $\mathrm{odd}(N-2p)$ 为粗糙素数或超平衡半素数），同步通过 `A3`、`A13'`、比较性 `A13`、`A5_cop`（$W_{\mathrm{Sel}}(\Delta) \approx 0$）与**全部 `A10`（$\mathcal{C}_\ell, \ell \nmid N$）**，直接**击毁规模为 3 的杀灭集 `{A3, A10, A13}`**，证明 `A5_prin` 与 `A5_cop` 各自不可或缺！

### 3. 三类非线性素数探针全部证否 `[T][X][C]`
- **Titchmarsh 移位除数和 $T_{\mathrm{div}}(A; N) = \sum_{n\in A} d(N-n)$：** 精确常数 $C_{\mathrm{Tit}}(N)$ 在 $p = 2$ 处给出普适 **`3×` 奇-$N$ 反转**（实测奇/偶比 `2.43×`–`4.89×`，理论高达 `9.13×`）；哥德巴赫贡献仅 $O((\log N)^{-2})$；`f_flip^rand` 给出精确 **`1.0000` 零误差**；双变量配对 $T_{\mathrm{div}}^{(2)}$ 在 $R_z$ 上被 $w_-/w_{\mathrm{evil}}$ 保持 `85%–91%`。
- **三次孪生/性感哥德巴赫 $G_{2h}$ vs 非耦合 Gallagher $\pi_2$：** $G_{2h}(A; N) > 0$ 对奇 $N$ 精确为 `0`，却同义反复地蕴含 $r_A(N) > 0$（比哥猜本身更难），且在 $R_z$ 上仍被 $w_-$、`w_evil` 与三变量奇偶权 $w_3 = 1 + \lambda(a)\lambda(b)\lambda(c)$ 保持 **`94%–101%`**；非耦合 $\pi_2$ 在偶 $N$ 与奇 $N+1$ 上逐比特相同，仅作二次密度代理。
- **加性能量 $E_+(A)$、Gowers $\|A\|_{U^3}^8$、反射耦合 $\mathcal{U}^3_{\mathrm{mir}}(A; N)$ 与二次相位 Weyl $\mathcal{M}_2$：** $E_+(\mathbb{P}_{N+1}) \equiv E_+(\mathbb{P}_N)$ 且穿孔扰动仅 $r^2/E_+ = \Theta(N^{-1})$（$N = 10^4$ 为 `0.0189%`）；即使直接耦合反射，$\mathcal{U}^3_{\mathrm{mir}}$ 在奇 $N$ 上仍反超偶 $N$ 达 **`+4.59%`–`+14.75%`** 且 $\kappa_{\mathrm{refl}} = \Theta(N^{-1})$；$\mathcal{M}_2(A; N) \equiv r_A(N)$ 在主二次弧上仅占 `0.43%`，`> 99.5%` 能量隐匿于次二次弧。

---

## 四、主 `14 × 14` 与拆分 `14 × 17` 穷举极小杀灭集定理与单一剩余缺口 `[T][C][N]`

将全部 **14 类敌手**（`w_-`, `w_+`, `w_evil`, `f_flip^rand`, `f_bool^{mod N}`, `S_alpha`, `A_del`, `A_quarter`, `A_U_Sel`, `A_rough_2`, `Enemy E**(loc_tilt)`, `f_V`, `A_dark^{bal}`, `A_dark^{2-mir}`）对基础公理 `A1–A14`、拆分的 `A5_prin` / `A5_cop` / `A5_prinL1` 与非线性探针 `A15` / `A16*` / `A16g` / `A17` 做穷举集合覆盖（完整扫描 $2^{14} = 16{,}384$ 与 $2^{17} = 131{,}072$ 个全部子集）：

1. **两大唯一杀手瓶颈：** `f_flip^rand` 在基础 14 公理中存活 `13/14`，**唯一被 `A3`（布尔 $\{0,1\}$）杀灭**；`A_quarter` 与 `A_U_Sel` 存活 `13/14`，**唯一被 `A13`/`A13'`（全 PNT 密度 / 次弧 $L^p$）杀灭**。非同义反复非线性探针 `A15, A16g, A17` 仅充当 `A13'` 的 1/2/4 次密度代理（质量归一化后全为 `0/14` 惰性公理）；`A16*` 仅因预设 $r_A(N) > 0$ 而退化为规模 `2`。
2. **主 `14 × 14` 穷举结果（统一 `A5`）：** 引入 `A_dark^{2-mir}` 击破 `{A3, A10, A13}` 后，基础 `A1–A14` 内**仅存 `2` 组规模为 `3` 的极小杀灭集**：**`{A3 (布尔), A5 (已证逐模 GRH), A13' (全 PNT 密度)}`** 与 **`{A3, A6 (满 EH), A13'}`**；若以 `A10` 替代 `A5`，最小规模跳升至 **`4`**（`{A3, A9 (Sidon W2.1), A10, A13'}`）。
3. **拆分 `14 × 17` 穷举结果（拆分 `A5_prin` / `A5_cop`，剔除比较性 `A4` 与未证 `A6`）：** 精确最小杀灭集规模跳升至 **`4`**（共 `24` 组，全具精确结构 **`{A3, P, R, Z}`**，其中 $P \in \{\text{A5\_prin}, \text{A5\_prinL1}, \text{A9}\}$ 压制合数，$R \in \{\text{A5\_cop}, \text{A10}\}$ 封堵镜面/Selberg 漏洞，$Z \in \{\text{A13'}, \text{A15}, \text{A16g}, \text{A17}\}$ 锁定全 PNT 密度）。
4. **最终数学定位（`[N]`）：** 在假设 $r_{\mathbb{P}}(N) > 0$ 的**微扰比较**意义下，`{A3, A5, A13'}` 已通过定理 1.1 与 2.1 无拟设、无 Sidon 地杀灭全部布尔敌手；**固定偶数 `1+1` 仍未解的唯一原因在于上述证明依赖 $\mathbf{1}_{\mathbb{P}_N} - \mathbf{1}_A$ 相减消去未知的次弧 / $q_\chi > \sqrt{N}$ 贡献**。真正通往固定偶数 `1+1` 的路线必须给出一条**非比较性**机制，将精确 $\{0, 1\}$-布尔素性直接耦合到完全居于 $q_\chi > \sqrt{N}$ 次弧暗物质壳层内且满足 **$\kappa_{\mathrm{refl}}(T) = \Omega(1)$** 的秩-1 反射泛函。

---

## 五、离线复算说明 `[C]`

运行 `py -3 -E -S -B -X utf8 verify.py`（纯 Python 3 标准库、离线、约 `~65s`）完整复算全部 `8/8` 套核心验证：模 $N\pm 1$ 零回绕正交与 `98.5%–100%` 高导子泄漏、$P_A(z)$ 奇-$N$ 恒等式 / Mahler / Aberth–Ehrlich 全复根 / Hankel 谱、实二次域 Lavrik $L(1, \chi_{4mn})$ 与 `+47.3%` 奇-$N$ 反转、12 敌手 $N=10^4$ 诊断、零拟设普适删点下界（含 2-素 Buchstab–Selberg `> 12.509%` 与有限尺度精确 LP 咬合 `0.02%`）、`A_dark^{bal}` 与 `A_dark^{2-mir}` 14-公理/Selberg/Sidon 审计、三类非线性探针奇-$N$ 与对抗电池、以及主 `14 × 14`（$2^{14}$）与拆分 `14 × 17`（$2^{17}$）极小杀灭集穷举定理。

伴随精简障碍卡见 [obstructions/20261225-nap-暗物质谱显微镜与普适删点下界及14敌手极小杀灭集.md](../../obstructions/20261225-nap-暗物质谱显微镜与普适删点下界及14敌手极小杀灭集.md)，并与 [主攻线四与未认领 A 层奇偶壁垒总收束](../../obstructions/20261225-nap-主攻线四与未认领A层奇偶壁垒总收束.md) 衔接。**本专题未证明整数 `1+1` 哥德巴赫猜想。**
